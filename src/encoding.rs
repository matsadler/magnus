//! Types and functions for working with encodings.
//!
//! This module defines 3 types for working with encodings, these types can
//! be converted back and forth with [`From`]/[`Into`] like so:
//! ``` text
//! Encoding <-> RbEncoding <-> Index
//!       |______________________^
//! ```
//! Many functions that require an encoding take their arguments as
//! `Into<RbEncoding>` or `Into<Index>` to ease working with the different
//! types. The type specified for the `Into` conversion hints at the type the
//! function natively works with, and thus will avoid any conversion cost.
//!
//! [`Encoding`] and [`RbEncoding`] both implement [`TryConvert`] and
//! [`IntoValue`] so can be used as parameters and return values in functions
//! bound to Ruby. Both convert from either an instance of `Encoding` or a
//! string of an encoding name, and convert to an instance of `Encoding`.

use std::{
    ffi::{CStr, CString, c_char, c_int, c_uchar},
    fmt,
    ops::Range,
    ptr::{self, NonNull},
};

use rb_sys::{
    VALUE, rb_ascii8bit_encindex, rb_ascii8bit_encoding, rb_default_external_encoding,
    rb_default_internal_encoding, rb_econv_append, rb_econv_asciicompat_encoding, rb_econv_binmode,
    rb_econv_check_error, rb_econv_close, rb_econv_convert, rb_econv_decorate_at_first,
    rb_econv_decorate_at_last, rb_econv_encoding_to_insert_output, rb_econv_has_convpath_p,
    rb_econv_insert_output, rb_econv_make_exception, rb_econv_open, rb_econv_open_exc,
    rb_econv_open_opts, rb_econv_prepare_options, rb_econv_putback, rb_econv_putbackable,
    rb_econv_result_t, rb_econv_set_replacement, rb_econv_t, rb_enc_ascget, rb_enc_associate_index,
    rb_enc_check, rb_enc_codelen, rb_enc_codepoint_len, rb_enc_compatible, rb_enc_copy,
    rb_enc_default_external, rb_enc_default_internal, rb_enc_fast_mbclen, rb_enc_find,
    rb_enc_find_index, rb_enc_from_encoding, rb_enc_from_index, rb_enc_get_index, rb_enc_mbclen,
    rb_enc_precise_mbclen, rb_enc_set_index, rb_enc_to_index, rb_enc_uint_chr, rb_encoding,
    rb_filesystem_encindex, rb_filesystem_encoding, rb_find_encoding, rb_locale_encindex,
    rb_locale_encoding, rb_to_encoding, rb_to_encoding_index, rb_usascii_encindex,
    rb_usascii_encoding, rb_utf8_encindex, rb_utf8_encoding, ruby_econv_flag_type,
};

use crate::{
    RHash, Ruby,
    error::{Error, protect},
    exception::Exception,
    into_value::IntoValue,
    object::Object,
    r_string::RString,
    rb_len_t,
    try_convert::TryConvert,
    value::{
        NonZeroValue, ReprValue, Value,
        private::{self, ReprValue as _},
    },
};

/// # `Encoding`
///
/// Functions to access pre-defined Encodings.
///
/// See also the [`Encoding`] type.
impl Ruby {
    /// Returns the default internal encoding as a Ruby object.
    ///
    /// This is the encoding used for anything out-of-process, such as reading
    /// from files or sockets.
    pub fn enc_default_external(&self) -> Encoding {
        Encoding::from_value(Value::new(unsafe { rb_enc_default_external() })).unwrap()
    }

    /// Returns the default external encoding as a Ruby object.
    ///
    /// If set, any out-of-process data is transcoded from the default external
    /// encoding to the default internal encoding.
    pub fn enc_default_internal(&self) -> Option<Encoding> {
        Encoding::from_value(Value::new(unsafe { rb_enc_default_internal() }))
    }
}

/// Wrapper type for a Value known to be an instance of Ruby's Encoding class.
///
/// This is the representation of an encoding exposed to Ruby code.
///
/// See the [`ReprValue`] and [`Object`] traits for additional methods
/// available on this type. See [`Ruby`](Ruby#encoding) for methods to get an
/// `Encoding`.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct Encoding(NonZeroValue);

impl Encoding {
    /// Return `Some(Encoding)` if `val` is an `Encoding`, `None` otherwise.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{encoding::Encoding, eval};
    /// # let _cleanup = unsafe { magnus::embed::init() };
    ///
    /// assert!(Encoding::from_value(eval("Encoding::US_ASCII").unwrap()).is_some());
    /// assert!(Encoding::from_value(eval("nil").unwrap()).is_none());
    /// ```
    #[inline]
    pub fn from_value(val: Value) -> Option<Self> {
        unsafe {
            val.is_kind_of(Ruby::get_with(val).class_encoding())
                .then(|| Self(NonZeroValue::new_unchecked(val)))
        }
    }
}

impl fmt::Display for Encoding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", unsafe { self.to_s_infallible() })
    }
}

impl fmt::Debug for Encoding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.inspect())
    }
}

impl From<Encoding> for Index {
    fn from(val: Encoding) -> Self {
        let i = unsafe { rb_to_encoding_index(val.as_rb_value()) };
        if i == -1 {
            panic!("got encoding index -1");
        }
        Index(i)
    }
}

impl From<Encoding> for RbEncoding {
    fn from(val: Encoding) -> Self {
        let ptr = unsafe { rb_find_encoding(val.as_rb_value()) };
        RbEncoding::new(ptr).expect("got NULL rb_encoding")
    }
}

impl IntoValue for Encoding {
    #[inline]
    fn into_value_with(self, _: &Ruby) -> Value {
        self.0.get()
    }
}

impl Object for Encoding {}

unsafe impl private::ReprValue for Encoding {}

impl ReprValue for Encoding {}

impl TryConvert for Encoding {
    fn try_convert(val: Value) -> Result<Self, Error> {
        if let Some(enc) = Self::from_value(val) {
            return Ok(enc);
        }
        RbEncoding::try_convert(val).map(Into::into)
    }
}

/// # `RbEncoding`
///
/// Functions to access pre-defined encodings.
///
/// See also the [`RbEncoding`] type.
impl Ruby {
    /// Returns the encoding that represents ASCII-8BIT a.k.a. binary.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.ascii8bit_encoding().name(), "ASCII-8BIT");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn ascii8bit_encoding(&self) -> RbEncoding {
        RbEncoding::new(unsafe { rb_ascii8bit_encoding() }).unwrap()
    }

    /// Returns the encoding that represents UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.utf8_encoding().name(), "UTF-8");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn utf8_encoding(&self) -> RbEncoding {
        RbEncoding::new(unsafe { rb_utf8_encoding() }).unwrap()
    }

    /// Returns the encoding that represents US-ASCII.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.usascii_encoding().name(), "US-ASCII");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn usascii_encoding(&self) -> RbEncoding {
        RbEncoding::new(unsafe { rb_usascii_encoding() }).unwrap()
    }

    /// Returns the encoding that represents the process' current locale.
    ///
    /// This is dynamic. If you change the process' locale that should also
    /// change the return value of this function.
    pub fn locale_encoding(&self) -> RbEncoding {
        RbEncoding::new(unsafe { rb_locale_encoding() }).unwrap()
    }

    /// Returns the filesystem encoding.
    ///
    /// This is the encoding that Ruby expects data from the OS' file system
    /// to be encoded as, such as directory names.
    pub fn filesystem_encoding(&self) -> RbEncoding {
        RbEncoding::new(unsafe { rb_filesystem_encoding() }).unwrap()
    }

    /// Returns the default external encoding.
    ///
    /// This is the encoding used for anything out-of-process, such as reading
    /// from files or sockets.
    pub fn default_external_encoding(&self) -> RbEncoding {
        RbEncoding::new(unsafe { rb_default_external_encoding() }).unwrap()
    }

    /// Returns the default internal encoding.
    ///
    /// If set, any out-of-process data is transcoded from the default external
    /// encoding to the default internal encoding.
    pub fn default_internal_encoding(&self) -> Option<RbEncoding> {
        RbEncoding::new(unsafe { rb_default_internal_encoding() })
    }

    /// Returns the encoding with the name or alias `name`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.find_encoding("BINARY").unwrap().name(), "ASCII-8BIT");
    ///     assert_eq!(ruby.find_encoding("UTF-8").unwrap().name(), "UTF-8");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn find_encoding(&self, name: &str) -> Option<RbEncoding> {
        let name = CString::new(name).unwrap();
        let ptr = unsafe { rb_enc_find(name.as_ptr()) };
        RbEncoding::new(ptr)
    }
}

/// Ruby's internal encoding type.
///
/// This type contains the data for an encoding, and is used with operations
/// such as converting a string from one encoding to another, or reading a
/// string character by character.
///
/// See [`Ruby`](Ruby#rbencoding) for methods to get an `RbEncoding`.
#[repr(transparent)]
pub struct RbEncoding(NonNull<rb_encoding>);

impl RbEncoding {
    pub(crate) fn new(inner: *mut rb_encoding) -> Option<Self> {
        NonNull::new(inner).map(Self)
    }

    fn ruby(&self) -> Ruby {
        // self can only be created on a Ruby thread, and can't be
        // sent/referenced across threads, so we must be on a Ruby thread, so
        // this is safe
        unsafe { Ruby::get_unchecked() }
    }

    pub(crate) fn as_ptr(&self) -> *mut rb_encoding {
        self.0.as_ptr()
    }

    /// Returns the canonical name of the encoding.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.utf8_encoding().name(), "UTF-8");
    ///     assert_eq!(ruby.find_encoding("UTF-16").unwrap().name(), "UTF-16");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if the name is not valid UTF-8. Encoding names are expected to
    /// be ASCII only.
    pub fn name(&self) -> &str {
        self.name_cstr().to_str().unwrap()
    }

    fn name_cstr(&self) -> &'static CStr {
        // CRuby owns the canonical name for the lifetime of the VM. Both
        // rb_econv_open and rb_econv_set_replacement may retain its pointer.
        unsafe { CStr::from_ptr(self.0.as_ref().name) }
    }

    /// Returns the minimum number of bytes the encoding needs to represent a
    /// single character.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.usascii_encoding().mbminlen(), 1);
    ///     assert_eq!(ruby.utf8_encoding().mbminlen(), 1);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn mbminlen(&self) -> usize {
        unsafe { self.0.as_ref().min_enc_len as usize }
    }

    /// Returns the maximum number of bytes the encoding may need to represent
    /// a single character.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.usascii_encoding().mbmaxlen(), 1);
    ///     assert_eq!(ruby.utf8_encoding().mbmaxlen(), 4);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn mbmaxlen(&self) -> usize {
        unsafe { self.0.as_ref().max_enc_len as usize }
    }

    /// Returns the number of bytes of the first character in `slice`.
    ///
    /// If the first byte of `slice` is mid way through a character this will
    /// return the number of bytes until the next character boundary.
    ///
    /// If the slice ends before the last byte of the character this will
    /// return the number of bytes until the end of the slice.
    ///
    /// See also [`fast_mbclen`](RbEncoding::fast_mbclen) and
    /// [`precise_mbclen`](RbEncoding::precise_mbclen).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{EncodingCapable, RbEncoding},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 café");
    ///     let encoding: RbEncoding = s.enc_get().into();
    ///     let mut chars = 0;
    ///
    ///     unsafe {
    ///         let mut bytes = s.as_slice();
    ///         assert_eq!(bytes.len(), 10);
    ///
    ///         while !bytes.is_empty() {
    ///             chars += 1;
    ///             let len = encoding.mbclen(bytes);
    ///             bytes = &bytes[len..];
    ///         }
    ///     }
    ///
    ///     assert_eq!(chars, 6);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn mbclen(&self, slice: &[u8]) -> usize {
        let Range { start: p, end: e } = slice.as_ptr_range();
        unsafe { rb_enc_mbclen(p as *const c_char, e as *const c_char, self.as_ptr()) as usize }
    }

    /// Returns the number of bytes of the first character in `slice`.
    ///
    /// If the first byte of `slice` is mid way through a character this will
    /// return the number of bytes until the next character boundary.
    ///
    /// If the slice ends before the last byte of the character this will
    /// return the theoretical number of bytes until the end of the character,
    /// which will be past the end of the slice. If the string has been read
    /// from an IO source this may indicate more data needs to be read.
    ///
    /// See also [`mbclen`](RbEncoding::mbclen) and
    /// [`precise_mbclen`](RbEncoding::precise_mbclen).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{EncodingCapable, RbEncoding},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 café");
    ///     let encoding: RbEncoding = s.enc_get().into();
    ///     let mut chars = 0;
    ///
    ///     unsafe {
    ///         let mut bytes = s.as_slice();
    ///         assert_eq!(bytes.len(), 10);
    ///
    ///         while !bytes.is_empty() {
    ///             chars += 1;
    ///             let len = encoding.fast_mbclen(bytes);
    ///             bytes = &bytes[len..];
    ///         }
    ///     }
    ///
    ///     assert_eq!(chars, 6);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn fast_mbclen(&self, slice: &[u8]) -> usize {
        let Range { start: p, end: e } = slice.as_ptr_range();
        unsafe {
            rb_enc_fast_mbclen(p as *const c_char, e as *const c_char, self.as_ptr()) as usize
        }
    }

    /// Returns the number of bytes of the first character in `slice`.
    ///
    /// See also [`mbclen`](RbEncoding::mbclen) and
    /// [`fast_mbclen`](RbEncoding::fast_mbclen).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{EncodingCapable, MbcLen, RbEncoding},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 café");
    ///     let encoding: RbEncoding = s.enc_get().into();
    ///     let mut chars = 0;
    ///
    ///     unsafe {
    ///         let mut bytes = s.as_slice();
    ///         assert_eq!(bytes.len(), 10);
    ///
    ///         while !bytes.is_empty() {
    ///             chars += 1;
    ///             match encoding.precise_mbclen(bytes) {
    ///                 MbcLen::CharFound(len) => bytes = &bytes[len..],
    ///                 MbcLen::NeedMore(len) => panic!("Met end of string expecting {} bytes", len),
    ///                 MbcLen::Invalid => panic!("corrupted string"),
    ///             }
    ///         }
    ///     }
    ///
    ///     assert_eq!(chars, 6);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn precise_mbclen(&self, slice: &[u8]) -> MbcLen {
        let Range { start: p, end: e } = slice.as_ptr_range();
        let r =
            unsafe { rb_enc_precise_mbclen(p as *const c_char, e as *const c_char, self.as_ptr()) };
        if 0 < r {
            MbcLen::CharFound(r as usize)
        } else if r < -1 {
            MbcLen::NeedMore((-1 - r) as usize)
        } else if r == -1 {
            MbcLen::Invalid
        } else {
            unreachable!()
        }
    }

    /// If the first character in `slice` is included in ASCII return it and
    /// its encoded length in `slice`, otherwise returns None.
    ///
    /// Typically the length will be 1, but some encodings such as UTF-16 will
    /// encode ASCII characters in 2 bytes.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{EncodingCapable, RbEncoding},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     let encoding: RbEncoding = s.enc_get().into();
    ///     let mut chars = Vec::new();
    ///
    ///     unsafe {
    ///         let mut bytes = s.as_slice();
    ///
    ///         while !bytes.is_empty() {
    ///             match encoding.ascget(bytes) {
    ///                 Some((char, len)) => {
    ///                     chars.push(char);
    ///                     bytes = &bytes[len..];
    ///                 }
    ///                 None => panic!("string not ASCII"),
    ///             }
    ///         }
    ///     }
    ///
    ///     assert_eq!(chars, [101, 120, 97, 109, 112, 108, 101]);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn ascget(&self, slice: &[u8]) -> Option<(u8, usize)> {
        let Range { start: p, end: e } = slice.as_ptr_range();
        let mut len = 0;
        let c = unsafe {
            rb_enc_ascget(
                p as *const c_char,
                e as *const c_char,
                &mut len as *mut _,
                self.as_ptr(),
            )
        };
        if len == 0 {
            panic!("{:?}", slice);
        }
        (c > -1).then_some((c as u8, len as usize))
    }

    /// Returns the codepoint and length in bytes of the first character in
    /// `slice`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{EncodingCapable, RbEncoding},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 café");
    ///     let encoding: RbEncoding = s.enc_get().into();
    ///     let mut codepoints = Vec::new();
    ///
    ///     unsafe {
    ///         let mut bytes = s.as_slice();
    ///
    ///         while !bytes.is_empty() {
    ///             let (codepoint, len) = encoding.codepoint_len(bytes)?;
    ///             codepoints.push(codepoint);
    ///             bytes = &bytes[len..];
    ///         }
    ///     }
    ///
    ///     assert_eq!(codepoints, [129408, 32, 99, 97, 102, 233]);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn codepoint_len(&self, slice: &[u8]) -> Result<(u32, usize), Error> {
        let Range { start: p, end: e } = slice.as_ptr_range();
        let mut len = 0;
        let mut c = 0;
        protect(|| unsafe {
            c = rb_enc_codepoint_len(
                p as *const c_char,
                e as *const c_char,
                &mut len as *mut _,
                self.as_ptr(),
            );
            self.ruby().qnil()
        })?;
        Ok((c, len as usize))
    }

    /// Returns the number of bytes required to represent the code point `code`
    /// in the encoding of `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.utf8_encoding().codelen(97)?, 1);
    ///     assert_eq!(ruby.utf8_encoding().codelen(129408)?, 4);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn codelen(&self, code: u32) -> Result<usize, Error> {
        let handle = self.ruby();
        let code = code
            .try_into()
            .map_err(|e: <usize as TryInto<c_int>>::Error| {
                Error::new(handle.exception_arg_error(), e.to_string())
            })?;
        let mut len = 0;
        protect(|| {
            unsafe { len = rb_enc_codelen(code, self.as_ptr()) as usize };
            handle.qnil()
        })?;
        Ok(len)
    }

    /// Encode the codepoint `code` as a series of bytes in the encoding `self`
    /// and return the result as a Ruby string.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, eval};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let c = ruby.usascii_encoding().chr(97)?;
    ///     let res: bool = eval!(ruby, r#"c == "a""#, c)?;
    ///     assert!(res);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// ```
    /// use magnus::{Error, Ruby, eval};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let c = ruby.utf8_encoding().chr(129408)?;
    ///     let res: bool = eval!(ruby, r#"c == "🦀""#, c)?;
    ///     assert!(res);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn chr(&self, code: u32) -> Result<RString, Error> {
        protect(|| unsafe {
            RString::from_rb_value_unchecked(rb_enc_uint_chr(code, self.as_ptr()))
        })
    }

    /// Returns `true` if the first character in `slice` is a newline in the
    /// encoding `self`, `false` otherwise.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert!(ruby.utf8_encoding().is_mbc_newline(&[10]));
    ///     assert!(!ruby.utf8_encoding().is_mbc_newline(&[32]));
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn is_mbc_newline(&self, slice: &[u8]) -> bool {
        let Range { start: p, end: e } = slice.as_ptr_range();
        unsafe {
            self.0.as_ref().is_mbc_newline.unwrap()(p as *const _, e as *const _, self.as_ptr())
                != 0
        }
    }

    /// Returns whether the given codepoint `code` is of the character type
    /// `ctype` in the encoding `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, encoding::CType};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert!(ruby.utf8_encoding().is_code_ctype(9, CType::Space)); // "\t"
    ///     assert!(ruby.utf8_encoding().is_code_ctype(32, CType::Space)); // " "
    ///     assert!(!ruby.utf8_encoding().is_code_ctype(65, CType::Space)); // "A"
    ///     assert!(ruby.utf8_encoding().is_code_ctype(65, CType::Alnum)); // "A"
    ///     assert!(ruby.utf8_encoding().is_code_ctype(65, CType::Upper)); // "A"
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn is_code_ctype(&self, code: u32, ctype: CType) -> bool {
        unsafe { self.0.as_ref().is_code_ctype.unwrap()(code, ctype as _, self.as_ptr()) != 0 }
    }
}

/// Return value for [`RbEncoding::precise_mbclen`].
pub enum MbcLen {
    /// Found a valid char, value is the char's length.
    CharFound(usize),
    /// The slice ended before the end of the current char. Value is the
    /// theoretical total length of the char.
    NeedMore(usize),
    /// The bytes at the start of the slice are not valid for the encoding.
    Invalid,
}

/// A character type.
#[repr(u32)]
#[derive(Debug, Copy, Clone)]
pub enum CType {
    /// Newline.
    Newline = 0,
    /// Alphabetical.
    Alpha = 1,
    /// Blank.
    Blank = 2,
    /// Control.
    Cntrl = 3,
    /// Digit.
    Digit = 4,
    /// Graph.
    Graph = 5,
    /// Lowercase.
    Lower = 6,
    /// Printable.
    Print = 7,
    /// Punctuation.
    Punct = 8,
    /// Whitespace.
    Space = 9,
    /// Uppercase.
    Upper = 10,
    /// Xdigit.
    Xdigit = 11,
    /// Word.
    Word = 12,
    /// Alphanumeric.
    Alnum = 13,
    /// ASCII.
    Ascii = 14,
}

impl From<RbEncoding> for Encoding {
    fn from(val: RbEncoding) -> Self {
        Encoding::from_value(Value::new(unsafe { rb_enc_from_encoding(val.as_ptr()) })).unwrap()
    }
}

impl From<RbEncoding> for Index {
    fn from(val: RbEncoding) -> Self {
        Index(unsafe { rb_enc_to_index(val.as_ptr()) })
    }
}

impl IntoValue for RbEncoding {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        Encoding::from(self).into_value_with(handle)
    }
}

impl TryConvert for RbEncoding {
    fn try_convert(val: Value) -> Result<Self, Error> {
        let mut ptr = ptr::null_mut();
        protect(|| unsafe {
            ptr = rb_to_encoding(val.as_rb_value());
            Ruby::get_with(val).qnil()
        })?;
        Ok(Self::new(ptr).unwrap())
    }
}

/// # Encoding Index
///
/// Functions to access pre-defined encodings.
///
/// See also the [`encoding::Index`](Index) type.
impl Ruby {
    /// Returns the index for ASCII-8BIT a.k.a. binary.
    pub fn ascii8bit_encindex(&self) -> Index {
        Index(unsafe { rb_ascii8bit_encindex() })
    }

    /// Returns the index for UTF-8.
    pub fn utf8_encindex(&self) -> Index {
        Index(unsafe { rb_utf8_encindex() })
    }

    /// Returns the index for US-ASCII.
    pub fn usascii_encindex(&self) -> Index {
        Index(unsafe { rb_usascii_encindex() })
    }

    /// Returns the index for the process' current locale encoding.
    ///
    /// This is dynamic. If you change the process' locale that should also
    /// change the return value of this function.
    pub fn locale_encindex(&self) -> Index {
        Index(unsafe { rb_locale_encindex() })
    }

    /// Returns the index for filesystem encoding.
    ///
    /// This is the encoding that Ruby expects data from the OS' file system
    /// to be encoded as, such as directory names.
    pub fn filesystem_encindex(&self) -> Index {
        Index(unsafe { rb_filesystem_encindex() })
    }

    /// Returns the index for the encoding with the name or alias `name`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert!(ruby.find_encindex("UTF-8").is_ok());
    ///     assert!(ruby.find_encindex("BINARY").is_ok());
    ///     assert!(ruby.find_encindex("none").is_err());
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn find_encindex(&self, name: &str) -> Result<Index, Error> {
        let name = CString::new(name).unwrap();
        let mut i = 0;
        protect(|| {
            unsafe { i = rb_enc_find_index(name.as_ptr()) };
            self.qnil()
        })?;
        if i == -1 {
            return Err(Error::new(
                self.exception_runtime_error(),
                format!("Encoding {:?} exists, but can not be loaded", name),
            ));
        }
        Ok(Index(i))
    }
}

/// The index of an encoding in Ruby's internal encodings table.
///
/// This is the type Ruby uses to label encoding capable types, so is used with
/// operations that require reading or setting that label.
///
/// See [`Ruby`](Ruby#encoding-index) for methods to get an `encoding::Index`.
#[derive(Clone, Copy, Eq, PartialEq)]
#[repr(transparent)]
pub struct Index(c_int);

impl Index {
    pub(crate) fn to_int(self) -> c_int {
        self.0
    }
}

impl From<Index> for RbEncoding {
    fn from(val: Index) -> Self {
        RbEncoding::new(unsafe { rb_enc_from_index(val.to_int()) }).expect("no encoding for index")
    }
}

impl TryConvert for Index {
    fn try_convert(val: Value) -> Result<Self, Error> {
        let i = unsafe { rb_to_encoding_index(val.as_rb_value()) };
        if i == -1 && RString::from_value(val).is_some() {
            return Err(Error::new(
                Ruby::get_with(val).exception_runtime_error(),
                format!("ArgumentError: unknown encoding name - {}", val),
            ));
        } else if i == -1 {
            return TryConvert::try_convert(RString::try_convert(val)?.as_value());
        }
        Ok(Index(i))
    }
}

/// Possible states of how a string matches its encoding.
#[repr(u32)]
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Coderange {
    /// It is unknown if the string is valid for its encoding.
    Unknown = 0,
    /// The string is entirely within the 0 to 127 ASCII range.
    SevenBit = 1048576,
    /// The string is valid for its encoding.
    Valid = 2097152,
    /// The string holds values that are invalid for its encoding.
    Broken = 3145728,
}

/// Trait that marks Ruby types cable of having an encoding.
pub trait EncodingCapable: ReprValue + Copy {
    /// Get the encoding of `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, encoding::EncodingCapable};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert!(ruby.str_new("example").enc_get() == ruby.utf8_encindex());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    fn enc_get(self) -> Index {
        let i = unsafe { rb_enc_get_index(self.as_rb_value()) };
        if i == -1 {
            panic!("{} not encoding capable", self.as_value());
        }
        Index(i)
    }

    /// Set `self`'s encoding.
    ///
    /// Returns `Err` if `self` is frozen or the encoding can not be loaded.
    ///
    /// See also [`EncodingCapable::enc_associate`].
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, encoding::EncodingCapable};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     assert!(s.enc_get() == ruby.utf8_encindex());
    ///     s.enc_set(ruby.usascii_encindex())?;
    ///     assert!(s.enc_get() == ruby.usascii_encindex());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    fn enc_set<T>(self, enc: T) -> Result<(), Error>
    where
        T: Into<Index>,
    {
        protect(|| unsafe {
            rb_enc_set_index(self.as_rb_value(), enc.into().to_int());
            Ruby::get_with(self).qnil()
        })?;
        Ok(())
    }

    /// Set `self`'s encoding, along with performing additional fix-up `self`'s
    /// contents.
    ///
    /// For example, Ruby's strings contain an additional terminating null byte
    /// hidden from Ruby, but allowing for easy c string interop. This method
    /// will adjust the length of that terminating char depending on the
    /// encoding.
    ///
    /// Returns `Err` if `self` is frozen or the encoding can not be loaded.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, encoding::EncodingCapable};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     assert!(s.enc_get() == ruby.utf8_encindex());
    ///     s.enc_associate(ruby.usascii_encindex())?;
    ///     assert!(s.enc_get() == ruby.usascii_encindex());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    fn enc_associate<T>(self, enc: T) -> Result<(), Error>
    where
        T: Into<Index>,
    {
        protect(|| {
            Value::new(unsafe { rb_enc_associate_index(self.as_rb_value(), enc.into().to_int()) })
        })?;
        Ok(())
    }
}

/// Returns the common encoding between `v1` and `v2`, or `None`.
///
/// Returns `None` if there is no common compatible encoding.
///
/// See also [`check`].
///
/// # Examples
///
/// ```
/// use magnus::{Error, Ruby, encoding, prelude::*};
///
/// fn example(ruby: &Ruby) -> Result<(), Error> {
///     let a = ruby.str_new("a");
///     let b = ruby.str_new("b");
///
///     assert!(a.enc_get() == ruby.utf8_encindex());
///     b.enc_set(ruby.usascii_encindex())?;
///
///     assert_eq!(encoding::compatible(a, b).unwrap().name(), "UTF-8");
///
///     Ok(())
/// }
/// # Ruby::init(example).unwrap()
/// ```
pub fn compatible<T, U>(v1: T, v2: U) -> Option<RbEncoding>
where
    T: EncodingCapable,
    U: EncodingCapable,
{
    RbEncoding::new(unsafe { rb_enc_compatible(v1.as_rb_value(), v2.as_rb_value()) })
}

/// Returns the common encoding between `v1` and `v2`, or `Err`.
///
/// Returns `Err` if there is no common compatible encoding.
///
/// See also [`compatible`].
///
/// # Examples
///
/// ```
/// use magnus::{Error, Ruby, encoding, prelude::*};
///
/// fn example(ruby: &Ruby) -> Result<(), Error> {
///     let a = ruby.str_new("a");
///     let b = ruby.str_new("b");
///
///     assert!(a.enc_get() == ruby.utf8_encindex());
///     b.enc_set(ruby.usascii_encindex())?;
///
///     assert_eq!(encoding::check(a, b)?.name(), "UTF-8");
///
///     Ok(())
/// }
/// # Ruby::init(example).unwrap()
/// ```
pub fn check<T, U>(v1: T, v2: U) -> Result<RbEncoding, Error>
where
    T: EncodingCapable,
    U: EncodingCapable,
{
    let mut ptr = ptr::null_mut();
    protect(|| unsafe {
        ptr = rb_enc_check(v1.as_rb_value(), v2.as_rb_value());
        Ruby::get_with(v1).qnil()
    })?;
    Ok(RbEncoding::new(ptr).unwrap())
}

/// Copies the encoding from `src` to `dst`.
///
/// This does not re-encode `dst.`
///
/// Similar to [`EncodingCapable::enc_associate`], except takes the encoding of
/// `src` rather than an encoding object or index.
///
/// # Examples
///
/// ```
/// use magnus::{Error, Ruby, encoding, prelude::*};
///
/// fn example(ruby: &Ruby) -> Result<(), Error> {
///     let a = ruby.str_new("a");
///     assert!(a.enc_get() == ruby.utf8_encindex());
///     let b = ruby.str_new("b");
///     assert!(b.enc_get() == ruby.utf8_encindex());
///
///     a.enc_set(ruby.usascii_encindex())?;
///     encoding::copy(b, a)?;
///
///     assert!(b.enc_get() == ruby.usascii_encindex());
///
///     Ok(())
/// }
/// # Ruby::init(example).unwrap()
/// ```
pub fn copy<T, U>(dst: T, src: U) -> Result<(), Error>
where
    T: EncodingCapable,
    U: EncodingCapable,
{
    protect(|| unsafe {
        rb_enc_copy(dst.as_rb_value(), src.as_rb_value());
        Ruby::get_with(dst).qnil()
    })?;
    Ok(())
}

/// Policy for invalid byte sequences in the source encoding.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Invalid {
    /// Stop and report [`ConvertStatus::InvalidByteSequence`] / raise an error
    /// (default).
    #[default]
    Raise,
    /// Replace invalid byte sequences with the converter's replacement string
    /// (`ECONV_INVALID_REPLACE`).
    Replace,
}

/// Policy for characters that are valid in the source encoding but undefined
/// in the destination encoding.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Undef {
    /// Stop and report [`ConvertStatus::UndefinedConversion`] / raise an error
    /// (default).
    #[default]
    Raise,
    /// Replace undefined characters with the converter's replacement string
    /// (`ECONV_UNDEF_REPLACE`).
    Replace,
    /// Replace undefined characters with XML hexadecimal character references
    /// (`ECONV_UNDEF_HEX_CHARREF`). Valid for XML conversions.
    HexCharref,
}

/// Newline conversion decorator for [`ConverterOpts`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Newline {
    /// Disable newline conversion on all platforms (`0`).
    #[default]
    None,
    /// Platform-default newline conversion (`ECONV_DEFAULT_NEWLINE_DECORATOR`):
    /// no conversion on Unix, `LF` to `CRLF` conversion on Windows.
    Default,
    /// Convert `CRLF` and `CR` to `LF` (`ECONV_UNIVERSAL_NEWLINE_DECORATOR`).
    Universal,
    /// Convert `LF` to `CRLF` (`ECONV_CRLF_NEWLINE_DECORATOR`).
    CrLf,
    /// Convert `LF` to `CR` (`ECONV_CR_NEWLINE_DECORATOR`).
    Cr,
    /// Convert `CRLF` and `CR` to `LF` when writing
    /// (`ECONV_LF_NEWLINE_DECORATOR`).
    Lf,
}

/// XML escaping decorator for [`ConverterOpts`].
///
/// Note that unlike Ruby's `xml: :text` / `xml: :attr` hash options (which
/// also implicitly enable `ECONV_UNDEF_HEX_CHARREF`), setting [`Xml`] via
/// [`ConverterOpts::xml`] only configures the XML decorator flags and leaves
/// [`Undef`] untouched. Chain [`.undef(Undef::HexCharref)`](ConverterOpts::undef)
/// to escape undefined characters as XML hexadecimal character references
/// (e.g., `&#xE9;`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Xml {
    /// No XML escaping (default).
    #[default]
    None,
    /// Escape as XML character data (`ECONV_XML_TEXT_DECORATOR`).
    ///
    /// Pair with [`Undef::HexCharref`] to match Ruby's `xml: :text` behavior
    /// for characters undefined in the destination encoding.
    Text,
    /// Escape and quote as an XML attribute value
    /// (`ECONV_XML_ATTR_CONTENT_DECORATOR | ECONV_XML_ATTR_QUOTE_DECORATOR`).
    ///
    /// Pair with [`Undef::HexCharref`] to match Ruby's `xml: :attr` behavior
    /// for characters undefined in the destination encoding.
    Attr,
    /// Escape as XML attribute content without surrounding quotes
    /// (`ECONV_XML_ATTR_CONTENT_DECORATOR`).
    AttrContent,
}

/// Configuration flags for opening an [`RbConverter`].
///
/// Use the builder methods to select error handling and decorators.
///
/// # Examples
///
/// ```
/// use magnus::encoding::{ConverterOpts, Invalid, Newline, Undef};
///
/// let opts = ConverterOpts::new()
///     .invalid(Invalid::Replace)
///     .undef(Undef::Replace)
///     .newline(Newline::Universal);
///
/// assert!(opts.is_invalid_replace());
/// assert!(opts.is_undef_replace());
/// assert!(opts.is_universal_newline());
/// ```
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct ConverterOpts(c_int);

impl ConverterOpts {
    const XML_MASK: c_int = (ruby_econv_flag_type::RUBY_ECONV_XML_TEXT_DECORATOR as c_int)
        | (ruby_econv_flag_type::RUBY_ECONV_XML_ATTR_CONTENT_DECORATOR as c_int)
        | (ruby_econv_flag_type::RUBY_ECONV_XML_ATTR_QUOTE_DECORATOR as c_int);

    /// Create a new `ConverterOpts` with no flags set.
    pub const fn new() -> Self {
        Self(0)
    }

    /// Create a `ConverterOpts` from raw Ruby `ECONV_*` flag bits.
    pub const fn from_bits(bits: i32) -> Self {
        Self(bits)
    }

    /// Returns the raw Ruby `ECONV_*` flag bits.
    pub const fn bits(self) -> i32 {
        self.0
    }

    /// Set the policy for invalid byte sequences in the source encoding.
    pub const fn invalid(self, policy: Invalid) -> Self {
        let cleared = self.0 & !(ruby_econv_flag_type::RUBY_ECONV_INVALID_MASK as c_int);
        let flag = match policy {
            Invalid::Raise => 0,
            Invalid::Replace => ruby_econv_flag_type::RUBY_ECONV_INVALID_REPLACE as c_int,
        };
        Self(cleared | flag)
    }

    /// Set the policy for characters undefined in the destination encoding.
    pub const fn undef(self, policy: Undef) -> Self {
        let cleared = self.0 & !(ruby_econv_flag_type::RUBY_ECONV_UNDEF_MASK as c_int);
        let flag = match policy {
            Undef::Raise => 0,
            Undef::Replace => ruby_econv_flag_type::RUBY_ECONV_UNDEF_REPLACE as c_int,
            Undef::HexCharref => ruby_econv_flag_type::RUBY_ECONV_UNDEF_HEX_CHARREF as c_int,
        };
        Self(cleared | flag)
    }

    /// Set the newline conversion decorator.
    pub const fn newline(self, decorator: Newline) -> Self {
        let cleared = self.0 & !(ruby_econv_flag_type::RUBY_ECONV_NEWLINE_DECORATOR_MASK as c_int);
        let flag = match decorator {
            Newline::None => 0,
            Newline::Default => ruby_econv_flag_type::RUBY_ECONV_DEFAULT_NEWLINE_DECORATOR as c_int,
            Newline::Universal => {
                ruby_econv_flag_type::RUBY_ECONV_UNIVERSAL_NEWLINE_DECORATOR as c_int
            }
            Newline::CrLf => ruby_econv_flag_type::RUBY_ECONV_CRLF_NEWLINE_DECORATOR as c_int,
            Newline::Cr => ruby_econv_flag_type::RUBY_ECONV_CR_NEWLINE_DECORATOR as c_int,
            Newline::Lf => ruby_econv_flag_type::RUBY_ECONV_LF_NEWLINE_DECORATOR as c_int,
        };
        Self(cleared | flag)
    }

    /// Set the XML escaping decorator.
    ///
    /// Unlike Ruby's `xml: :text` / `xml: :attr` hash options, this only sets
    /// the XML decorator bits and does not modify [`Undef`]. Chain
    /// [`.undef(Undef::HexCharref)`](Self::undef) to also escape undefined
    /// characters as hexadecimal character references.
    pub const fn xml(self, decorator: Xml) -> Self {
        let cleared = self.0 & !Self::XML_MASK;
        let flag = match decorator {
            Xml::None => 0,
            Xml::Text => ruby_econv_flag_type::RUBY_ECONV_XML_TEXT_DECORATOR as c_int,
            Xml::Attr => {
                (ruby_econv_flag_type::RUBY_ECONV_XML_ATTR_CONTENT_DECORATOR as c_int)
                    | (ruby_econv_flag_type::RUBY_ECONV_XML_ATTR_QUOTE_DECORATOR as c_int)
            }
            Xml::AttrContent => {
                ruby_econv_flag_type::RUBY_ECONV_XML_ATTR_CONTENT_DECORATOR as c_int
            }
        };
        Self(cleared | flag)
    }

    /// Returns `true` if `ECONV_INVALID_REPLACE` is set.
    pub const fn is_invalid_replace(self) -> bool {
        (self.0 & (ruby_econv_flag_type::RUBY_ECONV_INVALID_MASK as c_int))
            == (ruby_econv_flag_type::RUBY_ECONV_INVALID_REPLACE as c_int)
    }

    /// Returns `true` if `ECONV_UNDEF_REPLACE` is set.
    pub const fn is_undef_replace(self) -> bool {
        (self.0 & (ruby_econv_flag_type::RUBY_ECONV_UNDEF_MASK as c_int))
            == (ruby_econv_flag_type::RUBY_ECONV_UNDEF_REPLACE as c_int)
    }

    /// Returns `true` if `ECONV_UNDEF_HEX_CHARREF` is set.
    pub const fn is_undef_hex_charref(self) -> bool {
        (self.0 & (ruby_econv_flag_type::RUBY_ECONV_UNDEF_MASK as c_int))
            == (ruby_econv_flag_type::RUBY_ECONV_UNDEF_HEX_CHARREF as c_int)
    }

    /// Returns `true` if `ECONV_UNIVERSAL_NEWLINE_DECORATOR` is set.
    pub const fn is_universal_newline(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_UNIVERSAL_NEWLINE_DECORATOR as c_int) != 0
    }

    /// Returns `true` if `ECONV_CRLF_NEWLINE_DECORATOR` is set.
    pub const fn is_crlf_newline(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_CRLF_NEWLINE_DECORATOR as c_int) != 0
    }

    /// Returns `true` if `ECONV_CR_NEWLINE_DECORATOR` is set.
    pub const fn is_cr_newline(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_CR_NEWLINE_DECORATOR as c_int) != 0
    }

    /// Returns `true` if `ECONV_LF_NEWLINE_DECORATOR` is set.
    pub const fn is_lf_newline(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_LF_NEWLINE_DECORATOR as c_int) != 0
    }

    /// Returns `true` if `ECONV_XML_TEXT_DECORATOR` is set.
    pub const fn is_xml_text(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_XML_TEXT_DECORATOR as c_int) != 0
    }

    /// Returns `true` if `ECONV_XML_ATTR_CONTENT_DECORATOR` is set.
    pub const fn is_xml_attr_content(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_XML_ATTR_CONTENT_DECORATOR as c_int) != 0
    }

    /// Returns `true` if `ECONV_XML_ATTR_QUOTE_DECORATOR` is set.
    pub const fn is_xml_attr_quote(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_XML_ATTR_QUOTE_DECORATOR as c_int) != 0
    }
}

impl From<ConverterOpts> for i32 {
    fn from(val: ConverterOpts) -> i32 {
        val.bits()
    }
}

impl From<i32> for ConverterOpts {
    fn from(val: i32) -> Self {
        Self::from_bits(val)
    }
}

/// Per-call options for [`RbConverter::convert`] and [`RbConverter::append`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct ConvertOpts(c_int);

impl ConvertOpts {
    /// Create empty conversion options (end-of-input, full conversion).
    pub const fn new() -> Self {
        Self(0)
    }

    /// Create `ConvertOpts` from raw Ruby `ECONV_*` flag bits.
    pub const fn from_bits(bits: i32) -> Self {
        Self(bits)
    }

    /// Returns the raw Ruby `ECONV_*` flag bits.
    pub const fn bits(self) -> i32 {
        self.0
    }

    /// Indicate that the source buffer may be part of a larger input stream
    /// (`ECONV_PARTIAL_INPUT`).
    ///
    /// The converter buffers an incomplete trailing multi-byte sequence until
    /// the next call. [`RbConverter::convert`] returns
    /// [`ConvertStatus::SourceBufferEmpty`] instead of
    /// [`ConvertStatus::IncompleteInput`].
    pub const fn partial_input(self) -> Self {
        Self(self.0 | ruby_econv_flag_type::RUBY_ECONV_PARTIAL_INPUT as c_int)
    }

    /// Stop converting after some output is complete, even before all input
    /// is consumed (`ECONV_AFTER_OUTPUT`).
    ///
    /// [`RbConverter::append`] rejects this option with `ArgumentError`.
    pub const fn after_output(self) -> Self {
        Self(self.0 | ruby_econv_flag_type::RUBY_ECONV_AFTER_OUTPUT as c_int)
    }

    /// Returns `true` if `ECONV_PARTIAL_INPUT` is set.
    pub const fn is_partial_input(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_PARTIAL_INPUT as c_int) != 0
    }

    /// Returns `true` if `ECONV_AFTER_OUTPUT` is set.
    pub const fn is_after_output(self) -> bool {
        self.0 & (ruby_econv_flag_type::RUBY_ECONV_AFTER_OUTPUT as c_int) != 0
    }
}

impl From<ConvertOpts> for i32 {
    fn from(val: ConvertOpts) -> i32 {
        val.bits()
    }
}

/// Status returned by [`RbConverter::convert`], corresponding to Ruby's
/// `rb_econv_result_t`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConvertStatus {
    /// Conversion stopped on an invalid byte sequence in the source encoding.
    InvalidByteSequence,
    /// Conversion stopped on a character not representable in the destination
    /// encoding.
    UndefinedConversion,
    /// The destination buffer filled up before conversion completed.
    DestinationBufferFull,
    /// All input in the source buffer was consumed (only when
    /// [`ConvertOpts::partial_input`] is set).
    SourceBufferEmpty,
    /// Conversion finished completely.
    Finished,
    /// Conversion stopped after producing output (only when
    /// [`ConvertOpts::after_output`] is set).
    AfterOutput,
    /// Input ended mid-character (only when [`ConvertOpts::partial_input`] is
    /// not set).
    IncompleteInput,
}

impl From<rb_econv_result_t> for ConvertStatus {
    fn from(res: rb_econv_result_t) -> Self {
        match res {
            rb_econv_result_t::econv_invalid_byte_sequence => Self::InvalidByteSequence,
            rb_econv_result_t::econv_undefined_conversion => Self::UndefinedConversion,
            rb_econv_result_t::econv_destination_buffer_full => Self::DestinationBufferFull,
            rb_econv_result_t::econv_source_buffer_empty => Self::SourceBufferEmpty,
            rb_econv_result_t::econv_finished => Self::Finished,
            rb_econv_result_t::econv_after_output => Self::AfterOutput,
            rb_econv_result_t::econv_incomplete_input => Self::IncompleteInput,
        }
    }
}

/// Result of a single [`RbConverter::convert`] call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConvertOutput {
    /// Why conversion stopped.
    pub status: ConvertStatus,
    /// Number of bytes consumed from `src`.
    pub read: usize,
    /// Number of bytes written into `dst`.
    pub written: usize,
}

/// # `RbConverter`
///
/// Functions to create and query Ruby's encoding converter (`rb_econv_t`).
///
/// See also the [`RbConverter`] type.
impl Ruby {
    fn econv_open_inner(
        &self,
        src: &'static CStr,
        dst: &'static CStr,
        ecflags: c_int,
        ecopts: Option<RHash>,
    ) -> Result<RbConverter, Error> {
        let mut ptr = ptr::null_mut();
        protect(|| unsafe {
            ptr = match ecopts {
                Some(hash) => {
                    rb_econv_open_opts(src.as_ptr(), dst.as_ptr(), ecflags, hash.as_rb_value())
                }
                None => rb_econv_open(src.as_ptr(), dst.as_ptr(), ecflags),
            };
            self.qnil()
        })?;
        match NonNull::new(ptr) {
            Some(ptr) => Ok(RbConverter { ptr }),
            None => {
                let exc = protect(|| unsafe {
                    Value::new(rb_econv_open_exc(src.as_ptr(), dst.as_ptr(), ecflags))
                })?;
                Err(Exception::from_value(exc)
                    .expect("rb_econv_open_exc did not return an Exception")
                    .into())
            }
        }
    }

    /// Open a new encoding converter from `src_enc` to `dst_enc` with `opts`.
    ///
    /// Use [`Ruby::find_encindex`] to resolve encoding names and aliases.
    /// For decorators without transcoding, use [`Ruby::econv_open_decorator`].
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{ConvertOpts, ConvertStatus, ConverterOpts},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let utf16 = ruby.find_encindex("UTF-16BE")?;
    ///     let mut ec = ruby.econv_open(ruby.utf8_encoding(), utf16, ConverterOpts::new())?;
    ///     let mut dst = [0u8; 16];
    ///     let out = ec.convert(b"pi", &mut dst, ConvertOpts::new())?;
    ///     assert_eq!(out.status, ConvertStatus::Finished);
    ///     assert_eq!(out.read, 2);
    ///     assert_eq!(&dst[..out.written], b"\x00p\x00i");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn econv_open<S, D>(
        &self,
        src_enc: S,
        dst_enc: D,
        opts: ConverterOpts,
    ) -> Result<RbConverter, Error>
    where
        S: Into<RbEncoding>,
        D: Into<RbEncoding>,
    {
        self.econv_open_opts(src_enc, dst_enc, opts, None)
    }

    /// Open a converter that applies decorators without transcoding.
    ///
    /// With [`ConverterOpts::new()`], the converter copies bytes unchanged.
    /// Add named decorators with [`RbConverter::decorate_at_first`] or
    /// [`RbConverter::decorate_at_last`] before conversion starts.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{ConvertOpts, ConvertStatus, ConverterOpts, Xml},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let mut ec = ruby.econv_open_decorator(ConverterOpts::new().xml(Xml::Text))?;
    ///     let mut dst = [0u8; 16];
    ///     let out = ec.convert(b"<&", &mut dst, ConvertOpts::new())?;
    ///     assert_eq!(out.status, ConvertStatus::Finished);
    ///     assert_eq!(&dst[..out.written], b"&lt;&amp;");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn econv_open_decorator(&self, opts: ConverterOpts) -> Result<RbConverter, Error> {
        self.econv_open_inner(c"", c"", opts.bits(), None)
    }

    /// Open a converter with [`ConverterOpts`] and an optional Ruby options hash.
    ///
    /// Pass a raw hash, the hash returned by [`Ruby::econv_prepare_options`],
    /// or `IoEncoding::options` when using the `io` feature. Ruby validates
    /// the hash before opening the converter, including the `:replace` string.
    ///
    /// Ruby preserves `:fallback` during option preparation, but the streaming
    /// converter ignores it. To supply a fallback, handle
    /// [`ConvertStatus::UndefinedConversion`] with [`RbConverter::insert_output`].
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, KwArgs, Ruby,
    ///     encoding::{ConvertOpts, ConvertStatus, ConverterOpts, Undef},
    ///     kwargs,
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let KwArgs(hash) = kwargs!(ruby, "replace" => "?");
    ///     let opts = ConverterOpts::new().undef(Undef::Replace);
    ///     let mut ec =
    ///         ruby.econv_open_opts(ruby.utf8_encoding(), ruby.usascii_encoding(), opts, Some(hash))?;
    ///     let mut dst = [0u8; 16];
    ///     let out = ec.convert("a🦀b".as_bytes(), &mut dst, ConvertOpts::new())?;
    ///     assert_eq!(out.status, ConvertStatus::Finished);
    ///     assert_eq!(&dst[..out.written], b"a?b");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn econv_open_opts<S, D>(
        &self,
        src_enc: S,
        dst_enc: D,
        opts: ConverterOpts,
        ecopts: Option<RHash>,
    ) -> Result<RbConverter, Error>
    where
        S: Into<RbEncoding>,
        D: Into<RbEncoding>,
    {
        let src = src_enc.into().name_cstr();
        let dst = dst_enc.into().name_cstr();
        let (opts, prepared) = match ecopts {
            Some(hash) => self.econv_prepare_options(hash, opts)?,
            None => (opts, None),
        };
        self.econv_open_inner(src, dst, opts.bits(), prepared)
    }

    /// Parse a Ruby encoding options hash into [`ConverterOpts`] and a
    /// normalized options hash suitable for [`Ruby::econv_open_opts`].
    ///
    /// Wraps Ruby's `rb_econv_prepare_options`. Pass [`ConverterOpts::new()`]
    /// for `opts` to match `rb_econv_prepare_opts`.
    pub fn econv_prepare_options(
        &self,
        opthash: RHash,
        opts: ConverterOpts,
    ) -> Result<(ConverterOpts, Option<RHash>), Error> {
        let mut ecopts: VALUE = self.qnil().as_rb_value();
        let mut ecflags: c_int = 0;
        protect(|| unsafe {
            ecflags = rb_econv_prepare_options(opthash.as_rb_value(), &mut ecopts, opts.bits());
            self.qnil()
        })?;
        Ok((
            ConverterOpts::from_bits(ecflags),
            RHash::from_value(Value::new(ecopts)),
        ))
    }

    /// Returns `true` if Ruby has a conversion path from `from_enc` to
    /// `to_enc`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert!(ruby.econv_has_convpath(ruby.utf8_encoding(), ruby.usascii_encoding())?);
    ///     assert!(!ruby.econv_has_convpath(ruby.utf8_encoding(), ruby.utf8_encoding())?);
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn econv_has_convpath<S, D>(&self, from_enc: S, to_enc: D) -> Result<bool, Error>
    where
        S: Into<RbEncoding>,
        D: Into<RbEncoding>,
    {
        let from = from_enc.into().name_cstr();
        let to = to_enc.into().name_cstr();
        let mut res = 0;
        protect(|| unsafe {
            res = rb_econv_has_convpath_p(from.as_ptr(), to.as_ptr());
            self.qnil()
        })?;
        Ok(res != 0)
    }

    /// Returns the corresponding ASCII-compatible encoding for `enc`, or
    /// `None` if `enc` is already ASCII-compatible or has no such encoding.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let utf16 = ruby.find_encindex("UTF-16BE")?;
    ///     let compat = ruby.econv_asciicompat_encoding(utf16)?.unwrap();
    ///     assert_eq!(compat.name(), "UTF-8");
    ///     assert!(
    ///         ruby.econv_asciicompat_encoding(ruby.utf8_encoding())?
    ///             .is_none()
    ///     );
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn econv_asciicompat_encoding<E>(&self, enc: E) -> Result<Option<RbEncoding>, Error>
    where
        E: Into<RbEncoding>,
    {
        let name = enc.into().name_cstr();
        let mut ptr = ptr::null_mut();
        protect(|| unsafe {
            let result_name = rb_econv_asciicompat_encoding(name.as_ptr());
            if !result_name.is_null() {
                ptr = rb_enc_find(result_name);
            }
            self.qnil()
        })?;
        Ok(RbEncoding::new(ptr))
    }
}

/// Ruby's internal stateful encoding converter (`rb_econv_t`).
///
/// `RbConverter` owns the `rb_econv_t` returned by [`Ruby::econv_open`],
/// [`Ruby::econv_open_opts`], or [`Ruby::econv_open_decorator`] and frees it
/// with `rb_econv_close` when dropped.
///
/// A converter processes one stream. Once [`RbConverter::convert`] returns
/// [`ConvertStatus::Finished`] or [`RbConverter::append`] succeeds on final
/// input, converters with transcoders or decorators consume no further input.
/// An empty decorator pipeline continues to copy bytes through and returns
/// [`ConvertStatus::Finished`] on each `convert` call with default options.
///
/// # Design Notes
///
/// Unlike [`Encoding`] and [`RbEncoding`] (where `rb_encoding` structs are
/// VM-immortal singletons and Ruby exports `rb_enc_from_encoding` /
/// `rb_find_encoding`), Ruby does **not** expose `rb_cEncodingConverter`, its
/// internal `econv_data_type`, or any public C API to convert between an
/// `Encoding::Converter` Ruby [`Value`] and `rb_econv_t`. Because `rb_econv_t`
/// is also a mutable, single-owner heap allocation (freed either by Ruby's GC
/// inside `Encoding::Converter` or by `rb_econv_close`), there is no reliable
/// way to convert between `RbConverter` and a Ruby `Encoding::Converter`
/// `Value` wrapper.
///
/// See [`Ruby`](Ruby#rbconverter) for methods to create an `RbConverter`.
pub struct RbConverter {
    ptr: NonNull<rb_econv_t>,
}

impl RbConverter {
    fn ruby(&self) -> Ruby {
        // self can only be created on a Ruby thread, and can't be
        // sent/referenced across threads, so we must be on a Ruby thread, so
        // this is safe
        unsafe { Ruby::get_unchecked() }
    }

    /// Convert bytes from `src` into `dst`.
    ///
    /// Pass [`ConvertOpts::new().partial_input()`](ConvertOpts::partial_input)
    /// while streaming chunks, and [`ConvertOpts::new()`] on the final chunk
    /// (or with an empty `src`) to flush remaining state.
    ///
    /// Returns the conversion status and byte counts in [`ConvertOutput`].
    /// Invalid input and undefined conversions are reported through
    /// [`ConvertStatus`]. If Ruby raises an exception, this returns [`Err`].
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{ConvertOpts, ConvertStatus, ConverterOpts},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let utf16 = ruby.find_encindex("UTF-16BE")?;
    ///     let mut ec = ruby.econv_open(ruby.utf8_encoding(), utf16, ConverterOpts::new())?;
    ///     let mut src: &[u8] = "hi".as_bytes();
    ///     let mut out_bytes = Vec::new();
    ///     let mut buf = [0u8; 2];
    ///
    ///     loop {
    ///         let res = ec.convert(src, &mut buf, ConvertOpts::new())?;
    ///         src = &src[res.read..];
    ///         out_bytes.extend_from_slice(&buf[..res.written]);
    ///         match res.status {
    ///             ConvertStatus::DestinationBufferFull => continue,
    ///             ConvertStatus::Finished => break,
    ///             other => panic!("unexpected status: {:?}", other),
    ///         }
    ///     }
    ///
    ///     assert_eq!(out_bytes, b"\x00h\x00i");
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn convert(
        &mut self,
        src: &[u8],
        dst: &mut [u8],
        opts: ConvertOpts,
    ) -> Result<ConvertOutput, Error> {
        let (src_start, mut src_ptr, src_end) = if src.is_empty() {
            (ptr::null(), ptr::null(), ptr::null())
        } else {
            let Range { start, end } = src.as_ptr_range();
            (start, start, end)
        };
        let (dst_start, mut dst_ptr, dst_end) = if dst.is_empty() {
            (ptr::null_mut(), ptr::null_mut(), ptr::null_mut())
        } else {
            let Range { start, end } = dst.as_mut_ptr_range();
            (start, start, end)
        };

        let src_ptr_arg = if src.is_empty() {
            ptr::null_mut()
        } else {
            &mut src_ptr as *mut *const c_uchar
        };
        let dst_ptr_arg = if dst.is_empty() {
            ptr::null_mut()
        } else {
            &mut dst_ptr as *mut *mut c_uchar
        };

        // CRuby may allocate buffers and look up encodings during replacement.
        let ruby = self.ruby();
        let mut res = rb_econv_result_t::econv_finished;
        protect(|| unsafe {
            res = rb_econv_convert(
                self.ptr.as_ptr(),
                src_ptr_arg,
                src_end,
                dst_ptr_arg,
                dst_end,
                opts.bits(),
            );
            ruby.qnil()
        })?;

        let read = if src.is_empty() {
            0
        } else {
            (src_ptr as usize) - (src_start as usize)
        };
        let written = if dst.is_empty() {
            0
        } else {
            (dst_ptr as usize) - (dst_start as usize)
        };

        Ok(ConvertOutput {
            status: res.into(),
            read,
            written,
        })
    }

    /// Convert `bytes`, append the result to `dst`, and return `dst`.
    ///
    /// Pass [`ConvertOpts::new().partial_input()`](ConvertOpts::partial_input)
    /// for intermediate chunks and [`ConvertOpts::new()`] for the final chunk
    /// or with `&[]` to flush buffered state.
    ///
    /// Ruby grows `dst` as needed and preserves its encoding label. Use
    /// [`EncodingCapable::enc_associate`] to set the destination encoding.
    ///
    /// A frozen `dst` raises `FrozenError`. This method returns Ruby exceptions
    /// as [`Error`] values. If conversion fails, bytes converted before the
    /// error may already have been appended to `dst`.
    ///
    /// Returns `ArgumentError` for [`ConvertOpts::after_output`] because
    /// `rb_econv_append` does not report how many bytes it consumed. Use
    /// [`convert`](Self::convert) for bounded output, `after_output`, or
    /// manual error recovery.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{
    ///     Error, Ruby,
    ///     encoding::{ConvertOpts, ConverterOpts, Xml},
    /// };
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let mut ec = ruby.econv_open_decorator(ConverterOpts::new().xml(Xml::Attr))?;
    ///     let dst = ruby.str_new("title=");
    ///     ec.append(b"Tea & ", dst, ConvertOpts::new().partial_input())?;
    ///     ec.append(b"Coffee", dst, ConvertOpts::new())?;
    ///     assert_eq!(dst.to_string()?, r#"title="Tea &amp; Coffee""#);
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn append(
        &mut self,
        bytes: &[u8],
        dst: RString,
        opts: ConvertOpts,
    ) -> Result<RString, Error> {
        let ruby = self.ruby();
        if opts.is_after_output() {
            return Err(Error::new(
                ruby.exception_arg_error(),
                "after_output option is not supported by append",
            ));
        }
        let bytesize = rb_len_t::try_from(bytes.len())
            .map_err(|_| Error::new(ruby.exception_arg_error(), "input slice too large"))?;
        let bytesrc = if bytes.is_empty() {
            ptr::null()
        } else {
            bytes.as_ptr().cast::<c_char>()
        };
        protect(|| unsafe {
            RString::from_rb_value_unchecked(rb_econv_append(
                self.ptr.as_ptr(),
                bytesrc,
                bytesize,
                dst.as_rb_value(),
                opts.bits(),
            ))
        })
    }

    /// Check whether the last [`convert`](Self::convert) call stopped on an
    /// error, returning that Ruby exception as an [`Error`].
    ///
    /// Returns `Ok(())` if the converter is not in an error state.
    pub fn check_error(&self) -> Result<(), Error> {
        let ruby = self.ruby();
        protect(|| unsafe {
            rb_econv_check_error(self.ptr.as_ptr());
            ruby.qnil()
        })?;
        Ok(())
    }

    /// Build a Ruby [`Exception`] describing the error that the last
    /// [`convert`](Self::convert) call stopped on, or `Ok(None)` if there is
    /// no error.
    pub fn make_exception(&self) -> Result<Option<Exception>, Error> {
        let val = protect(|| unsafe { Value::new(rb_econv_make_exception(self.ptr.as_ptr())) })?;
        Ok(Exception::from_value(val))
    }

    /// Returns the encoding name for [`insert_output`](Self::insert_output).
    /// Decorator-only converters have no insertion encoding and return `None`.
    pub fn encoding_to_insert_output(&self) -> Option<&str> {
        let ptr = unsafe { rb_econv_encoding_to_insert_output(self.ptr.as_ptr()) };
        if ptr.is_null() {
            None
        } else {
            let name = unsafe { CStr::from_ptr(ptr) }.to_str().unwrap();
            (!name.is_empty()).then_some(name)
        }
    }

    /// Insert `bytes` (encoded in `enc`) into the converter's output buffer.
    ///
    /// Typically used to inject a custom replacement or escape sequence after
    /// [`convert`](Self::convert) stops on [`ConvertStatus::InvalidByteSequence`]
    /// or [`ConvertStatus::UndefinedConversion`].
    ///
    /// A decorator-only converter has no insertion encoding. It accepts an
    /// empty slice without starting conversion and returns an `ArgumentError`
    /// for non-empty input.
    pub fn insert_output<E>(&mut self, bytes: &[u8], enc: E) -> Result<(), Error>
    where
        E: Into<RbEncoding>,
    {
        let ruby = self.ruby();
        if self.encoding_to_insert_output().is_none() {
            // CRuby marks the converter as started even for an empty insert.
            if bytes.is_empty() {
                return Ok(());
            }
            // Passing CRuby's "" sentinel as the source would bypass
            // transcoding and silently ignore the caller's encoding.
            return Err(Error::new(
                ruby.exception_arg_error(),
                "cannot insert output into a decorator-only converter",
            ));
        }
        let enc_name = enc.into().name_cstr();
        let mut ret = 0;
        protect(|| unsafe {
            ret = rb_econv_insert_output(
                self.ptr.as_ptr(),
                bytes.as_ptr(),
                bytes.len() as _,
                enc_name.as_ptr(),
            );
            ruby.qnil()
        })?;
        if ret == -1 {
            return Err(Error::new(
                ruby.exception_arg_error(),
                "failed to insert output into converter",
            ));
        }
        Ok(())
    }

    /// Returns the number of read-ahead bytes currently buffered in the
    /// converter that can be retrieved with [`putback`](Self::putback).
    pub fn putbackable(&self) -> usize {
        let n = unsafe { rb_econv_putbackable(self.ptr.as_ptr()) };
        usize::try_from(n).unwrap_or(0)
    }

    /// Copy up to `buf.len()` buffered read-ahead bytes out of the converter
    /// into `buf`, returning the number of bytes actually copied.
    ///
    /// The number of bytes copied is clamped to `self.putbackable().min(buf.len())`.
    pub fn putback(&mut self, buf: &mut [u8]) -> usize {
        let n = self.putbackable().min(buf.len()).min(c_int::MAX as usize);
        if n > 0 {
            unsafe { rb_econv_putback(self.ptr.as_ptr(), buf.as_mut_ptr(), n as c_int) };
        }
        n
    }

    /// Set the replacement string used when [`Invalid::Replace`] or
    /// [`Undef::Replace`] is enabled.
    pub fn set_replacement<E>(&mut self, bytes: &[u8], enc: E) -> Result<(), Error>
    where
        E: Into<RbEncoding>,
    {
        let ruby = self.ruby();
        let enc_name = enc.into().name_cstr();
        let mut ret = 0;
        protect(|| unsafe {
            ret = rb_econv_set_replacement(
                self.ptr.as_ptr(),
                bytes.as_ptr(),
                bytes.len() as _,
                enc_name.as_ptr(),
            );
            ruby.qnil()
        })?;
        if ret == -1 {
            return Err(Error::new(
                ruby.exception_encoding_error(),
                "failed to set replacement string",
            ));
        }
        Ok(())
    }

    fn decorate(
        &mut self,
        decorator: &str,
        func: unsafe extern "C" fn(*mut rb_econv_t, *const c_char) -> c_int,
        position: &str,
    ) -> Result<(), Error> {
        let ruby = self.ruby();
        let name = CString::new(decorator)
            .map_err(|e| Error::new(ruby.exception_arg_error(), e.to_string()))?;
        let mut ret = 0;
        protect(|| unsafe {
            ret = func(self.ptr.as_ptr(), name.as_ptr());
            ruby.qnil()
        })?;
        if ret == -1 {
            return Err(Error::new(
                ruby.exception_arg_error(),
                format!("failed to add decorator at {position}: {decorator}"),
            ));
        }
        Ok(())
    }

    /// Attach a decorator (such as `"universal_newline"`) at the beginning of
    /// the conversion pipeline.
    pub fn decorate_at_first(&mut self, decorator: &str) -> Result<(), Error> {
        self.decorate(decorator, rb_econv_decorate_at_first, "first")
    }

    /// Attach a decorator (such as `"crlf_newline"` or `"xml_text_escape"`) at
    /// the end of the conversion pipeline.
    pub fn decorate_at_last(&mut self, decorator: &str) -> Result<(), Error> {
        self.decorate(decorator, rb_econv_decorate_at_last, "last")
    }

    /// Disable newline decorators that were enabled via [`ConverterOpts`]
    /// (equivalent to switching an IO stream to binary mode).
    ///
    /// Removing a newline decorator can discard its buffered output. If
    /// [`convert`](Self::convert) returned [`ConvertStatus::DestinationBufferFull`],
    /// drain the pending output before calling `binmode`.
    ///
    /// CRuby's `rb_econv_binmode` inspects the converter's open-time newline
    /// flag bit to select the decorator name and removes every matching
    /// instance from the pipeline (including matching ones attached manually
    /// with [`decorate_at_first`](Self::decorate_at_first) or
    /// [`decorate_at_last`](Self::decorate_at_last)). If no newline flag was
    /// set at open time, manually attached newline decorators remain active.
    pub fn binmode(&mut self) {
        unsafe { rb_econv_binmode(self.ptr.as_ptr()) };
    }

    /// Explicitly close and free this converter.
    ///
    /// This is also called automatically when `self` is dropped.
    pub fn close(self) {
        drop(self);
    }
}

impl fmt::Debug for RbConverter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RbConverter").finish_non_exhaustive()
    }
}

impl Drop for RbConverter {
    fn drop(&mut self) {
        unsafe { rb_econv_close(self.ptr.as_ptr()) };
    }
}
