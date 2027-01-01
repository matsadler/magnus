//! Types and functions for working with Ruby IO semantics in Rust.
//!
//! This module provides safe wrappers and accessors for working with Ruby's IO system,
//! including file open flags (`OpenFlags`), mode flags (`FMode`), and encoding metadata
//! (`IoEncoding`).

#[cfg(ruby_lt_3_3)]
use rb_sys::rb_io_enc_t as rb_io_encoding;
use rb_sys::{
    FMODE_APPEND, FMODE_BINMODE, FMODE_CREATE, FMODE_DUPLEX, FMODE_EXCL, FMODE_READABLE,
    FMODE_READWRITE, FMODE_SETENC_BY_BOM, FMODE_SYNC, FMODE_TEXTMODE, FMODE_TRUNC, FMODE_TTY,
    FMODE_WRITABLE, OnigEncodingTypeST, VALUE, rb_io_extract_modeenc, rb_lastline_get,
    rb_lastline_set,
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
}

/// Ruby IO mode flags (`FMODE_*`) describing how a file or stream is opened.
///
/// Start with [`FMode::empty`] or the flags returned by [`Ruby::io_extract_modeenc`].
/// Each builder returns a copy with the requested flags set or cleared. All
/// other bits, including unknown flags, are preserved.
///
/// # Example
///
/// ```
/// use magnus::io::FMode;
///
/// let mode = FMode::empty().writable(true).create(true).append(true);
/// assert!(mode.is_writable());
/// assert!(!mode.is_read_write());
///
/// let updated = mode.readable(true);
/// assert!(updated.is_read_write());
/// assert!(updated.is_append());
/// ```
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct FMode(u32);

#[cfg(ruby_lt_3_3)]
const FMODE_EXTERNAL: u32 = 65536; // this was FMODE_PREP. rb-sys doesn't include this binding.

impl FMode {
    /// Returns a mode with no flags set.
    pub const fn empty() -> Self {
        Self(0)
    }

    /// Constructs a mode from raw Ruby `FMODE_*` bits, including unknown bits.
    pub const fn from_bits(bits: u32) -> Self {
        Self(bits)
    }

    /// Returns the raw Ruby `FMODE_*` bits.
    pub const fn bits(&self) -> u32 {
        self.0
    }

    const fn set_flag(self, flag: u32, enabled: bool) -> Self {
        if enabled {
            Self(self.0 | flag)
        } else {
            Self(self.0 & !flag)
        }
    }

    /// Enables or disables reading.
    pub const fn readable(self, enabled: bool) -> Self {
        self.set_flag(FMODE_READABLE, enabled)
    }

    /// Returns whether the stream is open for reading.
    pub const fn is_readable(self) -> bool {
        self.0 & FMODE_READABLE != 0
    }

    /// Enables or disables writing.
    pub const fn writable(self, enabled: bool) -> Self {
        self.set_flag(FMODE_WRITABLE, enabled)
    }

    /// Returns whether the stream is open for writing.
    pub const fn is_writable(self) -> bool {
        self.0 & FMODE_WRITABLE != 0
    }

    /// Sets or clears both the read and write flags.
    ///
    /// Use [`Self::readable`] or [`Self::writable`] to change just one.
    pub const fn read_write(self, enabled: bool) -> Self {
        self.set_flag(FMODE_READWRITE, enabled)
    }

    /// Returns whether the stream is open for both reading and writing.
    pub const fn is_read_write(self) -> bool {
        self.0 & FMODE_READWRITE == FMODE_READWRITE
    }

    /// Sets or clears binary mode (`"b"`) without changing the text mode flag.
    ///
    /// Ruby treats the two modes as conflicting. To switch to binary mode,
    /// use `mode.binary_mode(true).text_mode(false)`.
    pub const fn binary_mode(self, enabled: bool) -> Self {
        self.set_flag(FMODE_BINMODE, enabled)
    }

    /// Returns whether the binary mode flag is set.
    pub const fn is_binary_mode(self) -> bool {
        self.0 & FMODE_BINMODE != 0
    }

    /// Sets or clears text mode (`"t"`) without changing the binary mode flag.
    ///
    /// Ruby treats the two modes as conflicting. To switch to text mode,
    /// use `mode.text_mode(true).binary_mode(false)`.
    pub const fn text_mode(self, enabled: bool) -> Self {
        self.set_flag(FMODE_TEXTMODE, enabled)
    }

    /// Returns whether the text mode flag is set.
    pub const fn is_text_mode(self) -> bool {
        self.0 & FMODE_TEXTMODE != 0
    }

    /// Enables or disables flushing after each write.
    pub const fn sync(self, enabled: bool) -> Self {
        self.set_flag(FMODE_SYNC, enabled)
    }

    /// Returns whether each write is flushed immediately.
    pub const fn is_sync(self) -> bool {
        self.0 & FMODE_SYNC != 0
    }

    /// Marks whether the stream is connected to a terminal.
    pub const fn tty(self, enabled: bool) -> Self {
        self.set_flag(FMODE_TTY, enabled)
    }

    /// Returns whether the stream is marked as a terminal.
    pub const fn is_tty(self) -> bool {
        self.0 & FMODE_TTY != 0
    }

    /// Marks whether the stream supports duplex IO.
    pub const fn duplex(self, enabled: bool) -> Self {
        self.set_flag(FMODE_DUPLEX, enabled)
    }

    /// Returns whether the stream is marked as duplex.
    pub const fn is_duplex(self) -> bool {
        self.0 & FMODE_DUPLEX != 0
    }

    /// Enables or disables writing at the end of the file.
    pub const fn append(self, enabled: bool) -> Self {
        self.set_flag(FMODE_APPEND, enabled)
    }

    /// Returns whether writes append to the file.
    pub const fn is_append(self) -> bool {
        self.0 & FMODE_APPEND != 0
    }

    /// Sets whether to create the file if it does not exist.
    pub const fn create(self, enabled: bool) -> Self {
        self.set_flag(FMODE_CREATE, enabled)
    }

    /// Returns whether opening the file should create it if it does not exist.
    pub const fn is_create(self) -> bool {
        self.0 & FMODE_CREATE != 0
    }

    /// Sets whether creation should fail if the file already exists.
    pub const fn exclusive(self, enabled: bool) -> Self {
        self.set_flag(FMODE_EXCL, enabled)
    }

    /// Returns whether creation should fail if the file already exists.
    pub const fn is_exclusive(self) -> bool {
        self.0 & FMODE_EXCL != 0
    }

    /// Sets whether to truncate the file to zero bytes on open.
    pub const fn truncate(self, enabled: bool) -> Self {
        self.set_flag(FMODE_TRUNC, enabled)
    }

    /// Returns whether opening the file should truncate it to zero bytes.
    pub const fn is_truncate(self) -> bool {
        self.0 & FMODE_TRUNC != 0
    }

    /// Sets or clears Ruby's `FMODE_EXTERNAL` flag for an externally owned
    /// file descriptor. This flag controls whether Ruby closes the descriptor
    /// during garbage collection. See [`IoEncoding::external`] for the encoding.
    pub const fn external_encoding(self, enabled: bool) -> Self {
        self.set_flag(FMODE_EXTERNAL, enabled)
    }

    /// Returns whether the file descriptor is marked as externally owned.
    pub const fn is_external_encoding(self) -> bool {
        self.0 & FMODE_EXTERNAL != 0
    }

    /// Enables or disables encoding detection from a byte order mark (BOM).
    pub const fn bom_encoding(self, enabled: bool) -> Self {
        self.set_flag(FMODE_SETENC_BY_BOM, enabled)
    }

    /// Returns whether Ruby should detect the encoding from a byte order mark (BOM).
    pub const fn is_bom_encoding(self) -> bool {
        self.0 & FMODE_SETENC_BY_BOM != 0
    }
}

impl From<FMode> for u32 {
    fn from(val: FMode) -> u32 {
        val.bits()
    }
}

impl From<u32> for FMode {
    fn from(val: u32) -> Self {
        Self::from_bits(val)
    }
}

impl FMode {
    /// File is opened as readable (`"r"`, `"r+"`, etc.)
    #[deprecated(note = "please use `FMode::readable` or `FMode::is_readable` instead")]
    pub const READ: u32 = FMODE_READABLE;
    /// File is opened as writable (`"w"`, `"a"`, `"r+"`, etc.)
    #[deprecated(note = "please use `FMode::writable` or `FMode::is_writable` instead")]
    pub const WRITE: u32 = FMODE_WRITABLE;
    /// File is readable and writable (`"r+"`, `"w+"`, etc.)
    #[deprecated(note = "please use `FMode::read_write` or `FMode::is_read_write` instead")]
    pub const READ_WRITE: u32 = FMODE_READWRITE;
    /// File is opened in binary mode (`"b"` modifier)
    ///
    /// Disables newline conversions and sets default external encoding to ASCII-8BIT.
    #[deprecated(note = "please use `FMode::binary_mode` or `FMode::is_binary_mode` instead")]
    pub const BINARY_MODE: u32 = FMODE_BINMODE;
    /// File is opened with sync mode (`IO#sync = true`)
    #[deprecated(note = "please use `FMode::sync` or `FMode::is_sync` instead")]
    pub const SYNC: u32 = FMODE_SYNC;
    /// The stream is connected to a terminal/TTY
    #[deprecated(note = "please use `FMode::tty` or `FMode::is_tty` instead")]
    pub const TTY: u32 = FMODE_TTY;
    /// Duplex stream — supports both input and output on a single handle
    #[deprecated(note = "please use `FMode::duplex` or `FMode::is_duplex` instead")]
    pub const DUPLEX: u32 = FMODE_DUPLEX;
    /// Append mode — all writes go to the end of the file
    #[deprecated(note = "please use `FMode::append` or `FMode::is_append` instead")]
    pub const APPEND: u32 = FMODE_APPEND;
    /// Create mode — file is created if it doesn't exist
    #[deprecated(note = "please use `FMode::create` or `FMode::is_create` instead")]
    pub const CREATE: u32 = FMODE_CREATE;
    /// Exclusive mode — fail if file exists
    #[deprecated(note = "please use `FMode::exclusive` or `FMode::is_exclusive` instead")]
    pub const EXCLUSIVE: u32 = FMODE_EXCL;
    /// Truncate the file to 0 bytes on open
    #[deprecated(note = "please use `FMode::truncate` or `FMode::is_truncate` instead")]
    pub const TRUNCATE: u32 = FMODE_TRUNC;
    /// File is opened in text mode (`"t"` modifier)
    ///
    /// Affects encoding and newline translation on some platforms.
    #[deprecated(note = "please use `FMode::text_mode` or `FMode::is_text_mode` instead")]
    pub const TEXT_MODE: u32 = FMODE_TEXTMODE;
    /// The file descriptor is owned outside Ruby.
    #[deprecated(
        note = "please use `FMode::external_encoding` or `FMode::is_external_encoding` instead"
    )]
    pub const EXTERNAL_ENCODING: u32 = FMODE_EXTERNAL;
    /// Set encoding by inspecting BOM (Byte Order Mark)
    #[deprecated(note = "please use `FMode::bom_encoding` or `FMode::is_bom_encoding` instead")]
    pub const BOM_ENCODING: u32 = FMODE_SETENC_BY_BOM;

    /// Constructs a new `FMode` from raw bits.
    #[deprecated(note = "please use `FMode::from_bits` instead")]
    pub const fn new(bits: u32) -> Self {
        Self::from_bits(bits)
    }

    /// Returns whether any bit in `flag` is set. Use [`Self::is_read_write`]
    /// to check that both read and write flags are set.
    #[deprecated(note = "please use the `is_*` predicates, such as `FMode::is_readable`, instead")]
    pub const fn contains(&self, flag: u32) -> bool {
        self.0 & flag != 0
    }
}

/// Ruby-owned encoding metadata extracted from IO options.
///
/// This struct represents the result of parsing Ruby's file mode string and encoding-related
/// options (e.g., `:external_encoding`, `:internal_encoding`, or `:encoding`) using the
/// internal Ruby C API `rb_io_extract_modeenc`.
///
/// The data here includes both Ruby-side encodings and flags that affect transcoding behaviour,
/// such as BOM handling or newline modes. The optional `options` hash contains additional
/// transcoding options as a Ruby `Hash`.
///
/// # Example
///
/// ```rust
/// # use magnus::{Ruby, Value, RHash};
/// # fn parse_encoding(ruby: &Ruby, mode: &mut Value, perm: &mut Value, options: &RHash) {
/// let (_, _, encoding) = ruby.io_extract_modeenc(mode, perm, options).unwrap();
///
/// if let Some(ext) = &encoding.external {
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
    /// The external encoding used for reading/writing to the file or stream.
    pub external: Option<Encoding>,
    /// The internal encoding used for transcoding, if any.
    pub internal: Option<Encoding>,
    /// Encoding flags describing transcoding behaviour (e.g., whether to
    /// use BOM detection, or newline modes).
    pub flags: i32,
    /// A Ruby hash of encoding options passed in by the user, if present.
    pub options: Option<RHash>,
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
        let mut fmode = 0_u32;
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
                // The inferred pointer type is *mut c_int on Ruby 3 and
                // *mut rb_io_mode on Ruby 4. Both write 32-bit FMODE_* flags.
                // Use u32 storage since some combinations have no Rust enum variant.
                (&raw mut fmode).cast(),
                &mut io_encoding as *mut _,
            );
            self.qnil()
        })?;

        // `rb_io_extract_modeenc` populated the values
        let open_flags = OpenFlags::new(oflags as i32);
        let fmode_flags = FMode::from_bits(fmode);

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
