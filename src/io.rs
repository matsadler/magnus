//! Types and functions for working with Ruby IO semantics in Rust.
//!
//! This module provides safe wrappers and accessors for working with Ruby's IO system,
//! including file open flags (`OpenFlags`), mode flags (`FMode`), and encoding metadata
//! (`IoEncoding`).

use std::{ffi::CString, ptr};
#[cfg(ruby_gte_4_0)]
use std::{ffi::c_char, mem::transmute};

#[cfg(ruby_lt_3_3)]
use rb_sys::rb_io_enc_t as rb_io_encoding;
#[cfg(ruby_gt_3_4)]
use rb_sys::rb_io_mode;
use rb_sys::{
    FMODE_APPEND, FMODE_BINMODE, FMODE_CREATE, FMODE_DUPLEX, FMODE_EXCL, FMODE_READABLE,
    FMODE_READWRITE, FMODE_SETENC_BY_BOM, FMODE_SYNC, FMODE_TEXTMODE, FMODE_TRUNC, FMODE_TTY,
    FMODE_WRITABLE, OnigEncodingTypeST, VALUE, rb_io_extract_encoding_option,
    rb_io_extract_modeenc, rb_io_modestr_fmode, rb_io_modestr_oflags, rb_io_oflags_fmode,
    rb_lastline_get, rb_lastline_set,
};
#[cfg(ruby_gte_3_3)]
use rb_sys::{FMODE_EXTERNAL, rb_io_encoding};

use crate::{
    RHash, Ruby,
    encoding::{Encoding, RbEncoding},
    error::{Error, protect},
    into_value::IntoValue,
    try_convert::TryConvert,
    value::{ReprValue, Value, private::ReprValue as _},
};

// Neither pointer cast checks that the return value of rb_io_modestr_fmode
// and the output slot of rb_io_extract_encoding_option have the width of u32.
#[cfg(ruby_gte_4_0)]
const _: () = assert!(size_of::<rb_io_mode>() == size_of::<u32>());

/// Wrapper for Ruby's file open flag bits (`O_*`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpenFlags(pub i32);

impl OpenFlags {
    /// Constructs a new set of open flags.
    pub fn new(bits: i32) -> Self {
        Self(bits)
    }

    /// Returns the raw flag bits.
    pub fn bits(&self) -> i32 {
        self.0
    }

    /// Checks if a particular flag is set.
    pub fn contains(&self, flag: i32) -> bool {
        self.0 & flag != 0
    }

    /// Converts OS open flags to Ruby mode flags using the OS access mask.
    /// This handles `O_RDONLY` even when its value is zero. Encoding, newline,
    /// and BOM settings absent from the open flags cannot be recovered.
    pub fn fmode(self) -> FMode {
        FMode(unsafe { rb_io_oflags_fmode(self.0) as u32 })
    }
}

/// Ruby IO mode flags (`FMODE_*`), used to describe how a file or stream is opened.
///
/// These are internal Ruby VM flags describing the open mode and encoding behaviour
/// of an IO stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FMode(u32);

#[cfg(ruby_lt_3_3)]
const FMODE_EXTERNAL: u32 = 65536; // this was FMODE_PREP. rb-sys doesn't include this binding.

impl FMode {
    /// File is opened as readable (`"r"`, `"r+"`, etc.)
    pub const READ: u32 = FMODE_READABLE;
    /// File is opened as writable (`"w"`, `"a"`, `"r+"`, etc.)
    pub const WRITE: u32 = FMODE_WRITABLE;
    /// File is readable and writable (`"r+"`, `"w+"`, etc.)
    pub const READ_WRITE: u32 = FMODE_READWRITE;
    /// File is opened in binary mode (`"b"` modifier)
    ///
    /// Disables newline conversions and sets default external encoding to ASCII-8BIT.
    pub const BINARY_MODE: u32 = FMODE_BINMODE;
    /// File is opened with sync mode (`IO#sync = true`)
    pub const SYNC: u32 = FMODE_SYNC;
    /// The stream is connected to a terminal/TTY
    pub const TTY: u32 = FMODE_TTY;
    /// Duplex stream — supports both input and output on a single handle
    pub const DUPLEX: u32 = FMODE_DUPLEX;
    /// Append mode — all writes go to the end of the file
    pub const APPEND: u32 = FMODE_APPEND;
    /// Create mode — file is created if it doesn't exist
    pub const CREATE: u32 = FMODE_CREATE;
    /// Exclusive mode — fail if file exists
    pub const EXCLUSIVE: u32 = FMODE_EXCL;
    /// Truncate the file to 0 bytes on open
    pub const TRUNCATE: u32 = FMODE_TRUNC;
    /// File is opened in text mode (`"t"` modifier)
    ///
    /// Affects encoding and newline translation on some platforms.
    pub const TEXT_MODE: u32 = FMODE_TEXTMODE;
    /// External encoding explicitly specified
    pub const EXTERNAL_ENCODING: u32 = FMODE_EXTERNAL;
    /// Set encoding by inspecting BOM (Byte Order Mark)
    pub const BOM_ENCODING: u32 = FMODE_SETENC_BY_BOM;

    /// Constructs a new `FMode` from raw bits.
    pub fn new(bits: u32) -> Self {
        Self(bits)
    }

    /// Check if a given flag is set.
    pub fn contains(&self, flag: u32) -> bool {
        self.0 & flag != 0
    }

    /// Returns the raw flag bits.
    pub fn bits(&self) -> u32 {
        self.0
    }
}

/// The mode and encodings selected by [`Ruby::io_extract_encoding_option`].
///
/// A single name sets the external encoding. Ruby may also select its
/// default internal encoding. With `"ISO-8859-1:UTF-8"`, the stream uses
/// ISO-8859-1 and Ruby strings read from it use UTF-8.
pub struct IoEncodingOptions {
    /// The supplied mode with any changes to [`FMode::BOM_ENCODING`].
    pub mode: FMode,
    /// The encoding of bytes in the stream, if specified.
    pub external_encoding: Option<RbEncoding>,
    /// The encoding Ruby converts to on read and from on write, if configured.
    pub internal_encoding: Option<RbEncoding>,
}

/// Ruby-owned encoding metadata extracted from IO options.
///
/// This struct represents the result of parsing Ruby's file mode string and encoding-related
/// options (e.g., `:external_encoding`, `:internal_encoding`, or `:encoding`) using the
/// internal Ruby C API `rb_io_extract_modeenc`.
///
/// CRuby stores a single external encoding in `enc`. When it configures
/// transcoding, the external encoding moves to `enc2` and `enc` holds the
/// internal encoding. The public fields preserve this layout for compatibility.
/// Use [`Self::external_encoding`] and [`Self::internal_encoding`] to get the
/// encodings by role.
///
/// | Encoding specification | `internal` (`enc`) | `external` (`enc2`) |
/// | --- | --- | --- |
/// | `"ISO-8859-1"` | ISO-8859-1 | `None` |
/// | `"ISO-8859-1:UTF-8"` | UTF-8 | ISO-8859-1 |
///
/// # Example
///
/// ```rust
/// # use magnus::{Ruby, Value, RHash};
/// # fn parse_encoding(ruby: &Ruby, mode: &mut Value, perm: &mut Value, options: &RHash) {
/// let (_, mode, encoding) = ruby.io_extract_modeenc(mode, perm, options).unwrap();
///
/// if let Some(ext) = encoding.external_encoding(ruby, mode) {
///     println!("External encoding: {}", ext);
/// }
///
/// if let Some(hash) = &encoding.options {
///     println!("Encoding options: {:?}", hash);
/// }
/// # }
/// ```
///
/// # Safety
///
/// This struct should **not be stored beyond the stack frame** in which it was created.
/// The Ruby VM may deallocate or reuse internal objects such as the `options` hash,
/// which is **not automatically GC-pinned**. Copying this structure beyond a single
/// call boundary can lead to undefined behaviour or use-after-free.
///
/// Always extract the fields you need and clone or persist Ruby values separately if necessary.
pub struct IoEncoding {
    /// CRuby's `enc2`, the external side of a conversion pair. Use
    /// [`Self::external_encoding`] for the effective external encoding.
    pub external: Option<Encoding>,
    /// CRuby's `enc`, the internal side of a conversion pair or the single
    /// explicit encoding. See [`Self::internal_encoding`].
    pub internal: Option<Encoding>,
    /// Encoding flags describing transcoding behaviour (e.g., whether to
    /// use BOM detection, or newline modes).
    pub flags: i32,
    /// A Ruby hash of encoding options passed in by the user, if present.
    pub options: Option<RHash>,
}

impl IoEncoding {
    /// Returns the external encoding as reported by `IO#external_encoding`.
    /// With no explicit encoding, writable modes (including `r+`) return
    /// `None` and read-only modes use Ruby's current default external encoding.
    pub fn external_encoding(&self, ruby: &Ruby, mode: FMode) -> Option<Encoding> {
        if let Some(ext) = self.external {
            Some(ext)
        } else if let Some(single) = self.internal {
            Some(single)
        } else if mode.0 & FMODE_WRITABLE != 0 {
            None
        } else {
            Some(ruby.enc_default_external())
        }
    }

    /// Returns the internal encoding as reported by `IO#internal_encoding`.
    /// Only a conversion pair has an internal encoding. If its internal side
    /// is unset, Ruby uses the current default external encoding.
    pub fn internal_encoding(&self, ruby: &Ruby) -> Option<Encoding> {
        self.is_transcoding()
            .then(|| self.internal.unwrap_or_else(|| ruby.enc_default_external()))
    }

    /// Returns whether a transcoding pair is configured. A BOM request can
    /// preserve a pair of equal encodings. Newline or XML decorators can
    /// still require a converter when this returns `false`.
    pub const fn is_transcoding(&self) -> bool {
        self.external.is_some()
    }
}

/// # IO helper functions
///
/// See also [`IoEncoding`] type and [`FMode`] type.
impl Ruby {
    /// Get the value of the last line read from io, aka `$_`.
    pub fn lastline_get<T>(&self) -> Result<T, Error>
    where
        T: TryConvert,
    {
        protect(|| unsafe { Value::new(rb_lastline_get()) }).and_then(TryConvert::try_convert)
    }

    /// Set the value of the last line read from io, aka `$_`.
    pub fn lastline_set<T>(&self, value: T) -> Result<(), Error>
    where
        T: IntoValue,
    {
        let value = self.into_value(value);
        protect(|| {
            unsafe {
                rb_lastline_set(value.as_rb_value());
            }
            self.qnil()
        })?;
        Ok(())
    }

    /// Copies a Rust string into a NUL-terminated buffer for a CRuby call.
    /// Returns `ArgumentError` with `string contains null byte` if `s` contains
    /// a NUL, including at the end. Keep the buffer alive while C uses its pointer.
    fn c_string(&self, s: &str) -> Result<CString, Error> {
        CString::new(s)
            .map_err(|_| Error::new(self.exception_arg_error(), "string contains null byte"))
    }

    /// Parses a Ruby IO mode string such as `"rb"`, `"wx"`, or `"r:BOM|UTF-8"`
    /// into Ruby mode flags without resolving encoding names.
    ///
    /// Returns an `ArgumentError` for invalid modes or embedded NUL bytes.
    pub fn io_modestr_fmode(&self, mode: &str) -> Result<FMode, Error> {
        let mode = self.c_string(mode)?;
        let mut bits = 0;
        protect(|| unsafe {
            #[cfg(ruby_lt_4_0)]
            {
                bits = rb_io_modestr_fmode(mode.as_ptr()) as u32;
            }
            #[cfg(ruby_gte_4_0)]
            {
                // Change the return type before calling so that even combined
                // flags like `rb` never pass through a Rust enum value.
                let parse: unsafe extern "C" fn(*const c_char) -> u32 = transmute(
                    rb_io_modestr_fmode as unsafe extern "C" fn(*const c_char) -> rb_io_mode,
                );
                bits = parse(mode.as_ptr());
            }
            self.qnil()
        })?;
        Ok(FMode(bits))
    }

    /// Parses a Ruby IO mode string into OS open flags.
    ///
    /// Returns an `ArgumentError` for invalid modes or embedded NUL bytes.
    pub fn io_modestr_oflags(&self, mode: &str) -> Result<OpenFlags, Error> {
        let mode = self.c_string(mode)?;
        let mut flags = 0;
        protect(|| unsafe {
            flags = rb_io_modestr_oflags(mode.as_ptr());
            self.qnil()
        })?;
        Ok(OpenFlags(flags))
    }

    /// Extracts `:encoding`, `:external_encoding`, and `:internal_encoding`
    /// from `options`. The returned mode includes any changes to the BOM flag.
    /// This method leaves converter options such as `:invalid` and `:xml` alone.
    ///
    /// Returns `Ok(None)` when CRuby finds no encoding options. In that case,
    /// keep the original `mode`. CRuby ignores `encoding: nil` and
    /// `external_encoding: nil`. An explicit `internal_encoding: nil` alone
    /// returns `Some` with both encoding fields set to `None`.
    ///
    /// CRuby ignores an unknown name in an `:encoding` string and warns
    /// unless `$VERBOSE` is `nil`. An unknown name in `:external_encoding` or
    /// `:internal_encoding` returns `ArgumentError`.
    ///
    /// # Conflicting encoding options
    ///
    /// CRuby ignores a non-`nil` `:encoding` when `:external_encoding` is
    /// non-`nil` or `:internal_encoding` is present, even if its value is `nil`.
    /// It warns unless `$VERBOSE` is `nil`, even when the names match.
    /// For example, `{ encoding: "UTF-8", external_encoding: "UTF-8" }` produces
    /// `warning: Ignoring encoding parameter 'UTF-8': external_encoding is used`.
    ///
    /// The conflict itself does not raise `ArgumentError`. If `Warning.warn`
    /// raises, this method returns the exception as an [`Error`].
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let mode = ruby.io_modestr_fmode("r")?;
    ///     let options = ruby.eval("{ encoding: 'ISO-8859-1:UTF-8' }")?;
    ///     let result = ruby.io_extract_encoding_option(options, mode)?.unwrap();
    ///     assert_eq!(result.mode, mode);
    ///     assert_eq!(result.external_encoding.unwrap().name(), "ISO-8859-1");
    ///     assert_eq!(result.internal_encoding.unwrap().name(), "UTF-8");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn io_extract_encoding_option(
        &self,
        options: RHash,
        mode: FMode,
    ) -> Result<Option<IoEncodingOptions>, Error> {
        let mut enc = ptr::null();
        let mut enc2 = ptr::null();
        #[cfg(ruby_lt_4_0)]
        let mut fmode = mode.bits() as std::ffi::c_int;
        #[cfg(ruby_gte_4_0)]
        let mut fmode = mode.bits();
        let mut found = 0;
        protect(|| unsafe {
            #[cfg(ruby_lt_4_0)]
            let fmode_p = &mut fmode;
            #[cfg(ruby_gte_4_0)]
            let fmode_p = (&raw mut fmode).cast();
            found =
                rb_io_extract_encoding_option(options.as_rb_value(), &mut enc, &mut enc2, fmode_p);
            self.qnil()
        })?;
        if found == 0 {
            return Ok(None);
        }

        #[cfg(ruby_lt_4_0)]
        let fmode = fmode as u32;
        let mode = FMode(fmode);
        // With enc2 set, enc is the internal encoding. Otherwise enc
        // holds the single external encoding or is null for a reset.
        let enc = RbEncoding::new(enc.cast_mut());
        let options = match RbEncoding::new(enc2.cast_mut()) {
            Some(external) => IoEncodingOptions {
                mode,
                external_encoding: Some(external),
                internal_encoding: Some(enc.unwrap_or_else(|| self.default_external_encoding())),
            },
            None => IoEncodingOptions {
                mode,
                external_encoding: enc,
                internal_encoding: None,
            },
        };
        Ok(Some(options))
    }

    /// Extract open flags and IO encoding metadata from a Ruby method call.
    ///
    /// This wraps Ruby's `rb_io_extract_modeenc` function, which parses `mode`, `perm`, and `options`
    /// into a combination of open flags, mode flags, and encoding metadata.
    ///
    /// Can raise:
    /// - `TypeError` if passed unexpected objects (e.g., `Time`)
    /// - `ArgError` if conflicting options are provided
    pub fn io_extract_modeenc(
        &self,
        mode: &mut Value,
        permission: &mut Value,
        option: &RHash,
    ) -> Result<(OpenFlags, FMode, IoEncoding), Error> {
        // `rb_io_extract_modeenc` will fill these variables:
        let mut oflags: std::ffi::c_int = 0; // with O_ flags; flags are available in `File::Constants`.
        #[cfg(ruby_lte_3_4)]
        let mut fmode: std::ffi::c_int = 0; // with FMODE_ flags
        #[cfg(ruby_gt_3_4)]
        let mut fmode: rb_io_mode = rb_io_mode::RUBY_IO_MODE_EXTERNAL; // arbitrary initialisation value
        let mut io_encoding: rb_io_encoding = unsafe { std::mem::zeroed() }; // with IO encoding options

        // Can raise:
        // - `TypeError`: Unexpected object (e.g. Time) passed.
        // - `ArgError`: Contradiction inside of params.
        protect(|| unsafe {
            rb_io_extract_modeenc(
                &mut mode.as_rb_value() as *mut _,
                &mut permission.as_rb_value() as *mut _,
                option.as_rb_value(),
                &mut oflags as *mut _,
                &mut fmode as *mut _,
                &mut io_encoding as *mut _,
            );
            self.qnil()
        })?;

        // `rb_io_extract_modeenc` populated the values
        let open_flags = OpenFlags::new(oflags as i32);
        let fmode_flags = FMode::new(fmode as u32);

        // extracts and starts to manage objects for better user experience
        let internal: Option<Encoding> = {
            let ptr = io_encoding.enc as *mut OnigEncodingTypeST;
            RbEncoding::new(ptr).map(|r| r.into())
        };

        let external: Option<Encoding> = {
            let ptr = io_encoding.enc2 as *mut OnigEncodingTypeST;
            RbEncoding::new(ptr).map(|r| r.into())
        };

        let flags = io_encoding.ecflags;

        let options = {
            let value = Value::new(io_encoding.ecopts as VALUE);
            if value.is_nil() {
                None
            } else {
                RHash::from_value(value)
            }
        };

        let io_encoding = IoEncoding {
            external,
            internal,
            flags,
            options,
        };

        Ok((open_flags, fmode_flags, io_encoding))
    }
}
