//! Types for working with Ruby’s String class.

use std::{
    borrow::Cow,
    cmp::Ordering,
    ffi::{CStr, CString, c_char},
    fmt, io,
    path::{Path, PathBuf},
    slice, str,
};
#[cfg(feature = "encoding")]
use std::{iter::Iterator, mem::transmute, ptr};

use rb_sys::{
    self, RSTRING_LEN, RSTRING_PTR, VALUE, rb_enc_interned_str, rb_str_buf_append, rb_str_buf_new,
    rb_str_capacity, rb_str_cat, rb_str_cmp, rb_str_comparable, rb_str_drop_bytes, rb_str_dump,
    rb_str_ellipsize, rb_str_modify_expand, rb_str_new, rb_str_new_cstr, rb_str_new_frozen,
    rb_str_new_shared, rb_str_new_static, rb_str_offset, rb_str_plus, rb_str_replace, rb_str_scrub,
    rb_str_shared_replace, rb_str_split, rb_str_strlen, rb_str_times, rb_str_to_interned_str,
    rb_str_to_str, rb_str_update, rb_utf8_encoding, rb_utf8_str_new, rb_utf8_str_new_static,
    ruby_rstring_flags, ruby_value_type,
};
#[cfg(feature = "encoding")]
use rb_sys::{
    rb_econv_prepare_opts, rb_enc_str_coderange, rb_enc_str_new, rb_enc_str_new_static,
    rb_str_conv_enc, rb_str_encode, ruby_coderange_type,
};

use crate::{
    Ruby,
    error::{Error, protect},
    into_value::{IntoValue, IntoValueFromNative},
    object::Object,
    r_array::RArray,
    rb_len_t,
    try_convert::TryConvert,
    value::{
        NonZeroValue, ReprValue, Value,
        private::{self, ReprValue as _},
    },
};
#[cfg(feature = "encoding")]
use crate::{
    encoding::{Coderange, EncodingCapable, RbEncoding},
    r_hash::RHash,
};

/// # `RString`
///
/// Functions that can be used to create Ruby `String`s.
///
/// See also the [`RString`] type.
impl Ruby {
    /// Create a new Ruby string from the Rust string `s`.
    ///
    /// The encoding of the Ruby string will be UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.str_new("example");
    ///     rb_assert!(ruby, r#"val == "example""#, val);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn str_new(&self, s: &str) -> RString {
        let len = s.len();
        let ptr = s.as_ptr();
        unsafe {
            RString::from_rb_value_unchecked(rb_utf8_str_new(ptr as *const c_char, len as rb_len_t))
        }
    }

    /// Create a new Ruby string from the static C string `s`.
    ///
    /// The encoding of the Ruby string will be ASCII-8BIT (aka BINARY).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.str_new_static(c"example");
    ///     rb_assert!(ruby, r#"val == "example""#, val);
    ///     rb_assert!(ruby, r#"val.encoding == Encoding::ASCII_8BIT"#, val);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn str_new_static(&self, s: &'static CStr) -> RString {
        let len = s.count_bytes();
        let ptr = s.as_ptr();
        unsafe {
            RString::from_rb_value_unchecked(rb_str_new_static(
                ptr as *const c_char,
                len as rb_len_t,
            ))
        }
    }

    /// Create a new Ruby string from the static C string `s`.
    ///
    /// The encoding of the Ruby string will be UTF-8.
    /// This method does not check the string is valid UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.utf8_str_new_static(c"example");
    ///     rb_assert!(ruby, r#"val == "example""#, val);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn utf8_str_new_static(&self, s: &'static CStr) -> RString {
        let len = s.count_bytes();
        let ptr = s.as_ptr();
        unsafe {
            RString::from_rb_value_unchecked(rb_utf8_str_new_static(
                ptr as *const c_char,
                len as rb_len_t,
            ))
        }
    }

    /// Create a new Ruby string from the static C string `s`.
    ///
    /// The encoding of the Ruby string will be the one specified.
    /// This method does not check the string is valid for the given encoding.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.enc_str_new_static(c"example", ruby.usascii_encoding());
    ///     rb_assert!(ruby, r#"val == "example""#, val);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn enc_str_new_static<E>(&self, s: &'static CStr, enc: E) -> RString
    where
        E: Into<RbEncoding>,
    {
        let len = s.count_bytes();
        let ptr = s.as_ptr();
        unsafe {
            RString::from_rb_value_unchecked(rb_enc_str_new_static(
                ptr as *const c_char,
                len as rb_len_t,
                enc.into().as_ptr(),
            ))
        }
    }

    /// Create a new frozen interned Ruby string.
    ///
    /// Finds or creates an interned string. Interned strings with the same
    /// value will use the same backing memory.
    ///
    /// The encoding of the Ruby string will be UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.interned_str("example");
    ///     assert!(val.is_interned());
    ///     rb_assert!(ruby, r#"val == "example""#, val);
    ///     rb_assert!(ruby, r#"val.encoding == Encoding::UTF_8"#, val);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn interned_str(&self, s: &str) -> RString {
        let len = s.len();
        let ptr = s.as_ptr();
        unsafe {
            RString::from_rb_value_unchecked(rb_enc_interned_str(
                ptr as *const c_char,
                len as rb_len_t,
                rb_utf8_encoding(),
            ))
        }
    }

    /// Create a new frozen interned Ruby string.
    ///
    /// Finds or creates an interned string. Interned strings with the same
    /// value will use the same backing memory.
    ///
    /// The encoding of the Ruby string will be the one specified.
    /// This method does not check the string is valid for the given encoding.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.enc_interned_str("example", ruby.usascii_encoding());
    ///     assert!(val.is_interned());
    ///     rb_assert!(ruby, r#"val == "example""#, val);
    ///     rb_assert!(ruby, r#"val.encoding == Encoding::US_ASCII"#, val);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn enc_interned_str<T, E>(&self, s: T, enc: E) -> RString
    where
        T: AsRef<[u8]>,
        E: Into<RbEncoding>,
    {
        let s = s.as_ref();
        let len = s.len();
        let ptr = s.as_ptr();
        unsafe {
            RString::from_rb_value_unchecked(rb_enc_interned_str(
                ptr as *const c_char,
                len as rb_len_t,
                enc.into().as_ptr(),
            ))
        }
    }

    /// Create a new Ruby string with capacity `n`.
    ///
    /// The encoding will be set to ASCII-8BIT (aka BINARY). See also
    /// [`str_with_capacity`](Ruby::str_with_capacity).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let buf = ruby.str_buf_new(4096);
    ///     buf.cat(&[13, 14, 10, 13, 11, 14, 14, 15]);
    ///     rb_assert!(ruby, r#"buf == "\r\x0E\n\r\v\x0E\x0E\x0F""#, buf);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn str_buf_new(&self, n: usize) -> RString {
        unsafe { RString::from_rb_value_unchecked(rb_str_buf_new(n as rb_len_t)) }
    }

    /// Create a new Ruby string with capacity `n`.
    ///
    /// The encoding will be set to UTF-8. See also
    /// [`str_buf_new`](Ruby::str_buf_new).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_with_capacity(9);
    ///     s.cat("foo");
    ///     s.cat("bar");
    ///     s.cat("baz");
    ///     rb_assert!(ruby, r#"s == "foobarbaz""#, s);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn str_with_capacity(&self, n: usize) -> RString {
        let s = self.str_buf_new(n);
        s.enc_associate(self.utf8_encindex()).unwrap();
        s
    }

    /// Create a new Ruby string from the Rust slice `s`.
    ///
    /// The encoding of the Ruby string will be set to ASCII-8BIT (aka BINARY).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let buf = ruby.str_from_slice(&[13, 14, 10, 13, 11, 14, 14, 15]);
    ///     rb_assert!(ruby, r#"buf == "\r\x0E\n\r\v\x0E\x0E\x0F""#, buf);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn str_from_slice(&self, s: &[u8]) -> RString {
        let len = s.len();
        let ptr = s.as_ptr();
        unsafe {
            RString::from_rb_value_unchecked(rb_str_new(ptr as *const c_char, len as rb_len_t))
        }
    }

    /// Create a new Ruby string from the Rust C string `s`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.str_from_c_str(c"example");
    ///     rb_assert!(ruby, r#"val == "example""#, val);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn str_from_c_str(&self, s: &CStr) -> RString {
        let ptr = s.as_ptr();
        unsafe { RString::from_rb_value_unchecked(rb_str_new_cstr(ptr as *const c_char)) }
    }

    /// Create a new Ruby string from the value `s` with the encoding `enc`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.enc_str_new("example", ruby.usascii_encoding());
    ///     rb_assert!(ruby, r#"val == "example""#, val);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let val = ruby.enc_str_new([255, 128, 128], ruby.ascii8bit_encoding());
    ///     rb_assert!(
    ///         ruby,
    ///         r#"val == "\xFF\x80\x80".force_encoding("BINARY")"#,
    ///         val
    ///     );
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn enc_str_new<T, E>(&self, s: T, enc: E) -> RString
    where
        T: AsRef<[u8]>,
        E: Into<RbEncoding>,
    {
        let s = s.as_ref();
        let len = s.len();
        let ptr = s.as_ptr();
        unsafe {
            RString::from_rb_value_unchecked(rb_enc_str_new(
                ptr as *const c_char,
                len as rb_len_t,
                enc.into().as_ptr(),
            ))
        }
    }

    /// Create a new Ruby string from the Rust char `c`.
    ///
    /// The encoding of the Ruby string will be UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let c = ruby.str_from_char('a');
    ///     rb_assert!(ruby, r#"c == "a""#, c);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let c = ruby.str_from_char('🦀');
    ///     rb_assert!(ruby, r#"c == "🦀""#, c);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn str_from_char(&self, c: char) -> RString {
        let mut buf = [0; 4];
        self.str_new(c.encode_utf8(&mut buf[..]))
    }

    /// Create a new Ruby string containing the codepoint `code` in the
    /// encoding `enc`.
    ///
    /// The encoding of the Ruby string will be the passed encoding `enc`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let c = ruby.chr(97, ruby.usascii_encoding())?;
    ///     rb_assert!(ruby, r#"c == "a""#, c);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let c = ruby.chr(129408, ruby.utf8_encoding())?;
    ///     rb_assert!(ruby, r#"c == "🦀""#, c);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn chr<T>(&self, code: u32, enc: T) -> Result<RString, Error>
    where
        T: Into<RbEncoding>,
    {
        enc.into().chr(code)
    }
}

/// A Value pointer to a RString struct, Ruby's internal representation of
/// strings.
///
/// See the [`ReprValue`] and [`Object`] traits for additional methods
/// available on this type. See [`Ruby`](Ruby#rstring) for methods to create an
/// `RString`.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct RString(NonZeroValue);

impl RString {
    /// Return `Some(RString)` if `val` is a `RString`, `None` otherwise.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{RString, eval};
    /// # let _cleanup = unsafe { magnus::embed::init() };
    ///
    /// assert!(RString::from_value(eval(r#""example""#).unwrap()).is_some());
    /// assert!(RString::from_value(eval(":example").unwrap()).is_none());
    /// ```
    #[inline]
    pub fn from_value(val: Value) -> Option<Self> {
        unsafe {
            (val.rb_type() == ruby_value_type::RUBY_T_STRING)
                .then(|| Self(NonZeroValue::new_unchecked(val)))
        }
    }

    pub(crate) fn ref_from_value(val: &Value) -> Option<&Self> {
        unsafe {
            (val.rb_type() == ruby_value_type::RUBY_T_STRING)
                .then(|| &*(val as *const _ as *const RString))
        }
    }

    #[inline]
    pub(crate) unsafe fn from_rb_value_unchecked(val: VALUE) -> Self {
        unsafe { Self(NonZeroValue::new_unchecked(Value::new(val))) }
    }

    /// Create a new Ruby string that shares the same backing data as `s`.
    ///
    /// Both string objects will point at the same underlying data until one is
    /// modified, and only then will the data be duplicated. This operation is
    /// cheep, and useful for cases where you may need to modify a string, but
    /// don't want to mutate a value passed to your function.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     let dup = RString::new_shared(s);
    ///     rb_assert!(ruby, "s == dup", s, dup);
    ///     // mutating one doesn't mutate both
    ///     dup.cat("foo");
    ///     rb_assert!(ruby, "s != dup", s, dup);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn new_shared(s: Self) -> Self {
        unsafe { Self::from_rb_value_unchecked(rb_str_new_shared(s.as_rb_value())) }
    }

    /// Create a new Ruby string that is a frozen copy of `s`.
    ///
    /// This can be used to get a copy of a string that is guaranteed not to be
    /// modified while you are referencing it.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let orig = ruby.str_new("example");
    ///     let frozen = RString::new_frozen(orig);
    ///     rb_assert!(ruby, r#"frozen == "example""#, frozen);
    ///     // mutating original doesn't impact the frozen copy
    ///     orig.cat("foo");
    ///     rb_assert!(ruby, r#"frozen == "example""#, frozen);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn new_frozen(s: Self) -> Self {
        unsafe { Self::from_rb_value_unchecked(rb_str_new_frozen(s.as_rb_value())) }
    }

    /// Return `self` as a slice of bytes.
    ///
    /// # Safety
    ///
    /// This is directly viewing memory owned and managed by Ruby. Ruby may
    /// modify or free the memory backing the returned slice, the caller must
    /// ensure this does not happen.
    ///
    /// Ruby must not be allowed to garbage collect or modify `self` while a
    /// reference to the slice is held.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     // safe as we don't give Ruby the chance to mess with the string while
    ///     // we hold a reference to the slice.
    ///     unsafe { assert_eq!(s.as_slice(), [101, 120, 97, 109, 112, 108, 101]) };
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub unsafe fn as_slice(&self) -> &[u8] {
        unsafe { self.as_slice_unconstrained() }
    }

    unsafe fn as_slice_unconstrained<'a>(self) -> &'a [u8] {
        unsafe {
            debug_assert_value!(self);
            slice::from_raw_parts(
                RSTRING_PTR(self.as_rb_value()) as *const u8,
                RSTRING_LEN(self.as_rb_value()) as _,
            )
        }
    }

    /// Return an iterator over `self`'s codepoints.
    ///
    /// # Safety
    ///
    /// The returned iterator references memory owned and managed by Ruby. Ruby
    /// may modify or free that memory, the caller must ensure this does not
    /// happen at any time while still holding a reference to the iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 café");
    ///
    ///     let codepoints = unsafe {
    ///         // ensure string isn't mutated during iteration by creating a
    ///         // frozen copy and iterating over that
    ///         let f = RString::new_frozen(s);
    ///         f.codepoints().collect::<Result<Vec<_>, Error>>()?
    ///     };
    ///
    ///     assert_eq!(codepoints, [129408, 32, 99, 97, 102, 233]);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub unsafe fn codepoints(&self) -> Codepoints<'_> {
        unsafe {
            Codepoints {
                slice: self.as_slice(),
                encoding: self.enc_get().into(),
            }
        }
    }

    /// Return an iterator over `self`'s chars as slices of bytes.
    ///
    /// # Safety
    ///
    /// The returned iterator references memory owned and managed by Ruby. Ruby
    /// may modify or free that memory, the caller must ensure this does not
    /// happen at any time while still holding a reference to the iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 café");
    ///
    ///     // ensure string isn't mutated during iteration by creating a frozen
    ///     // copy and iterating over that
    ///     let f = RString::new_frozen(s);
    ///     let codepoints = unsafe { f.char_bytes().collect::<Vec<_>>() };
    ///
    ///     assert_eq!(
    ///         codepoints,
    ///         [
    ///             &[240, 159, 166, 128][..],
    ///             &[32],
    ///             &[99],
    ///             &[97],
    ///             &[102],
    ///             &[195, 169]
    ///         ]
    ///     );
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub unsafe fn char_bytes(&self) -> CharBytes<'_> {
        unsafe {
            CharBytes {
                slice: self.as_slice(),
                encoding: self.enc_get().into(),
            }
        }
    }

    /// Converts a character offset to a byte offset.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🌊🦀🏝️");
    ///     assert_eq!(s.offset(1), 4);
    ///     assert_eq!(s.offset(2), 8);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn offset(self, pos: usize) -> usize {
        unsafe { rb_str_offset(self.as_rb_value(), pos as rb_len_t) as usize }
    }

    /// Returns true if the encoding for this string is UTF-8 or US-ASCII,
    /// false otherwise.
    ///
    /// The encoding on a Ruby String is just a label, it provides no guarantee
    /// that the String really is valid UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, eval};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s: RString = eval!(ruby, r#""café""#)?;
    ///     assert!(s.is_utf8_compatible_encoding());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, eval};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s: RString = eval!(ruby, r#""café".encode("ISO-8859-1")"#)?;
    ///     assert!(!s.is_utf8_compatible_encoding());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn is_utf8_compatible_encoding(self) -> bool {
        let handle = Ruby::get_with(self);
        let encindex = self.enc_get();
        // us-ascii is a 100% compatible subset of utf8
        encindex == handle.utf8_encindex() || encindex == handle.usascii_encindex()
    }

    /// Returns a new string by re-encoding `self` from its current encoding to
    /// the given `enc`. Ruby may return the original string if conversion
    /// fails. Use [`encode`](Self::encode) to get an error in that case, or
    /// [`encode_with_options`](Self::encode_with_options) to specify how to
    /// handle invalid or unrepresentable characters.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, eval};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s: RString = eval!(ruby, r#""café".encode("ISO-8859-1")"#)?;
    ///     // safe as we don't give Ruby the chance to mess with the string while
    ///     // we hold a reference to the slice.
    ///     unsafe { assert_eq!(s.as_slice(), &[99, 97, 102, 233]) };
    ///     let e = s.conv_enc(ruby.utf8_encoding())?;
    ///     unsafe { assert_eq!(e.as_slice(), &[99, 97, 102, 195, 169]) };
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn conv_enc<T>(self, enc: T) -> Result<Self, Error>
    where
        T: Into<RbEncoding>,
    {
        protect(|| unsafe {
            Self::from_rb_value_unchecked(rb_str_conv_enc(
                self.as_rb_value(),
                ptr::null_mut(),
                enc.into().as_ptr(),
            ))
        })
    }

    /// Returns a new string converted from its current encoding to `enc`.
    ///
    /// Returns an error if the conversion fails.
    ///
    /// See [`encode_with_options`](RString::encode_with_options) to pass
    /// Ruby's `String#encode` options such as replacement, fallback, newline,
    /// and XML decorators.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("café");
    ///     let latin1 = ruby.find_encoding("ISO-8859-1").unwrap();
    ///     let encoded = s.encode(latin1)?;
    ///     assert_eq!(encoded.len(), 4);
    ///     assert_eq!(s.to_string()?, "café");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn encode<T>(self, enc: T) -> Result<Self, Error>
    where
        T: Into<RbEncoding>,
    {
        let ruby = Ruby::get_with(self);
        let enc = ruby.into_value(enc.into());
        protect(|| unsafe {
            Self::from_rb_value_unchecked(rb_str_encode(
                self.as_rb_value(),
                enc.as_rb_value(),
                0,
                ruby.qnil().as_rb_value(),
            ))
        })
    }

    /// Returns a new string converted from its current encoding to `enc` with
    /// Ruby encoding `options`.
    ///
    /// `options` accepts the symbol-keyed keyword arguments to Ruby's
    /// [`String#encode`](https://docs.ruby-lang.org/en/master/String.html#method-i-encode):
    ///
    /// * `:invalid` — `:replace` to replace invalid byte sequences instead of
    ///   raising.
    /// * `:undef` — `:replace` to replace characters undefined in `enc` instead
    ///   of raising.
    /// * `:replace` — replacement string used for invalid or undefined
    ///   characters.
    /// * `:fallback` — `Hash`, `Proc`, `Method`, or object responding to `[]`
    ///   for undefined characters.
    /// * `:xml` — `:text` or `:attr` to escape XML text or attribute values.
    /// * `:newline` — `:universal`, `:crlf`, `:cr`, or `:lf` to convert
    ///   newlines.
    /// * `:universal_newline` — when `true`, converts:
    ///   * `\r\n` to `\n`
    ///   * `\r` to `\n`
    /// * `:crlf_newline` — when `true`, converts:
    ///   * `\n` to `\r\n`
    /// * `:cr_newline` — when `true`, converts:
    ///   * `\n` to `\r`
    /// * `:lf_newline` — when `true`, converts:
    ///   * `\r\n` to `\n`
    ///   * `\r` to `\n`
    ///
    /// Ruby applies newline and XML decorators even when the source and
    /// destination encodings match.
    ///
    /// Ruby's `rb_econv_prepare_opts` parses `options`, matching
    /// `String#encode`: Ruby validates some options during preparation, can
    /// raise during conversion (for example, on conflicting newline flags or an
    /// invalid `:fallback` when needed), and ignores unknown keys (including
    /// string keys).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, kwargs};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("café");
    ///     let options = kwargs!(ruby, "undef" => ruby.to_symbol("replace"), "replace" => "e").0;
    ///     let ascii = s.encode_with_options(ruby.usascii_encoding(), options)?;
    ///     assert_eq!(ascii.to_string()?, "cafe");
    ///     assert_eq!(s.to_string()?, "café");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// ```
    /// use magnus::{Error, Ruby, value::LazyId};
    ///
    /// static UNIVERSAL_NEWLINE: LazyId = LazyId::new("universal_newline");
    /// static XML: LazyId = LazyId::new("xml");
    /// static TEXT: LazyId = LazyId::new("text");
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("a\r\nb\r");
    ///     let options = ruby.hash_from_iter([(*UNIVERSAL_NEWLINE, true)]);
    ///     let normalized = s.encode_with_options(ruby.utf8_encoding(), options)?;
    ///     assert_eq!(normalized.to_string()?, "a\nb\n");
    ///
    ///     let xml = ruby.str_new("a < b & c");
    ///     let xml_options = ruby.hash_from_iter([(*XML, *TEXT)]);
    ///     let escaped = xml.encode_with_options(ruby.utf8_encoding(), xml_options)?;
    ///     assert_eq!(escaped.to_string()?, "a &lt; b &amp; c");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn encode_with_options<T>(self, enc: T, options: RHash) -> Result<Self, Error>
    where
        T: Into<RbEncoding>,
    {
        let ruby = Ruby::get_with(self);
        let enc = ruby.into_value(enc.into());
        protect(|| unsafe {
            // Ruby splits the keywords into flags (including decorators) and
            // a separate hash for replacement and fallback values.
            let mut ecopts = ruby.qnil().as_rb_value();
            let flags = rb_econv_prepare_opts(options.as_rb_value(), &mut ecopts);
            Self::from_rb_value_unchecked(rb_str_encode(
                self.as_rb_value(),
                enc.as_rb_value(),
                flags,
                ecopts,
            ))
        })
    }

    /// Returns a string omitting 'broken' parts of the string according to its
    /// encoding.
    ///
    /// If `replacement` is `Some(RString)` and 'broken' portion will be
    /// replaced with that string. When `replacement` is `None` an encoding
    /// specific default will be used.
    ///
    /// If `self` is not 'broken' and no replacement was made, returns
    /// `Ok(None)`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     // 156 is invalid for utf-8
    ///     let s = ruby.enc_str_new([156, 57, 57], ruby.utf8_encoding());
    ///     assert_eq!(s.scrub(None)?.unwrap().to_string()?, "�99");
    ///     assert_eq!(
    ///         s.scrub(Some(ruby.str_new("?")))?.unwrap().to_string()?,
    ///         "?99"
    ///     );
    ///     assert_eq!(s.scrub(Some(ruby.str_new("")))?.unwrap().to_string()?, "99");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn scrub(self, replacement: Option<Self>) -> Result<Option<Self>, Error> {
        let val = protect(|| unsafe {
            Value::new(rb_str_scrub(
                self.as_rb_value(),
                replacement
                    .map(|r| r.as_rb_value())
                    .unwrap_or_else(|| Ruby::get_with(self).qnil().as_rb_value()),
            ))
        })?;
        if val.is_nil() {
            Ok(None)
        } else {
            unsafe { Ok(Some(Self(NonZeroValue::new_unchecked(val)))) }
        }
    }

    /// Returns the cached coderange value that describes how `self` relates to
    /// its encoding.
    ///
    /// See also [`enc_coderange_scan`](RString::enc_coderange_scan).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, encoding::Coderange, prelude::*};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     // Coderange is unknown on creation.
    ///     let s = ruby.str_new("test");
    ///     assert_eq!(s.enc_coderange(), Coderange::Unknown);
    ///
    ///     // Methods that operate on the string using the encoding will set the
    ///     // coderange as a side effect.
    ///     let _: usize = s.funcall("length", ())?;
    ///     assert_eq!(s.enc_coderange(), Coderange::SevenBit);
    ///
    ///     // Operations with two strings with known code ranges will set it
    ///     // appropriately.
    ///     let t = ruby.str_new("🦀");
    ///     let _: usize = t.funcall("length", ())?;
    ///     assert_eq!(t.enc_coderange(), Coderange::Valid);
    ///     s.buf_append(t)?;
    ///     assert_eq!(s.enc_coderange(), Coderange::Valid);
    ///
    ///     // Operations that modify the string with an unknown coderange will
    ///     // set the coderange back to unknown.
    ///     s.cat([128]);
    ///     assert_eq!(s.enc_coderange(), Coderange::Unknown);
    ///
    ///     // Which may leave the string with a broken encoding.
    ///     let _: usize = s.funcall("length", ())?;
    ///     assert_eq!(s.enc_coderange(), Coderange::Broken);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn enc_coderange(self) -> Coderange {
        unsafe {
            transmute(
                (self.r_basic_unchecked().as_ref().flags
                    & ruby_coderange_type::RUBY_ENC_CODERANGE_MASK as VALUE) as u32,
            )
        }
    }

    /// Scans `self` to establish its coderange.
    ///
    /// If the coderange is already known, simply returns the known value.
    /// See also [`enc_coderange`](RString::enc_coderange).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, encoding::Coderange};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("test");
    ///     assert_eq!(s.enc_coderange_scan(), Coderange::SevenBit);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn enc_coderange_scan(self) -> Coderange {
        unsafe { transmute(rb_enc_str_coderange(self.as_rb_value()) as u32) }
    }

    /// Clear `self`'s cached coderange, setting it to `Unknown`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, encoding::Coderange, prelude::*};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀");
    ///     // trigger setting coderange
    ///     let _: usize = s.funcall("length", ())?;
    ///     assert_eq!(s.enc_coderange(), Coderange::Valid);
    ///
    ///     s.enc_coderange_clear();
    ///     assert_eq!(s.enc_coderange(), Coderange::Unknown);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn enc_coderange_clear(self) {
        unsafe {
            self.r_basic_unchecked().as_mut().flags &=
                !(ruby_coderange_type::RUBY_ENC_CODERANGE_MASK as VALUE)
        }
    }

    /// Sets `self`'s cached coderange.
    ///
    /// Rather than using the method it is recommended to set the coderange to
    /// `Unknown` with [`enc_coderange_clear`](RString::enc_coderange_clear)
    /// and let Ruby determine the coderange lazily when needed.
    ///
    /// # Safety
    ///
    /// This must be set correctly. `SevenBit` if all codepoints are within
    /// 0..=127, `Valid` if the string is valid for its encoding, or `Broken`
    /// if it is not. `Unknown` can be set safely with
    /// [`enc_coderange_clear`](RString::enc_coderange_clear).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, encoding::Coderange, prelude::*};
    ///
    /// fn crabbify(ruby: &Ruby, s: RString) -> Result<(), Error> {
    ///     if s.enc_get() != ruby.utf8_encindex() {
    ///         return Err(Error::new(
    ///             ruby.exception_encoding_error(),
    ///             "expected utf-8",
    ///         ));
    ///     }
    ///     let original = s.enc_coderange();
    ///     // ::cat() will clear the coderange
    ///     s.cat("🦀");
    ///     // we added a multibyte char, so if we started with `SevenBit` it
    ///     // should be upgraded to `Valid`, and if it was `Valid` it is still
    ///     // `Valid`.
    ///     if original == Coderange::SevenBit || original == Coderange::Valid {
    ///         unsafe {
    ///             s.enc_coderange_set(Coderange::Valid);
    ///         }
    ///     }
    ///     Ok(())
    /// }
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("test");
    ///     // trigger setting coderange
    ///     let _: usize = s.funcall("length", ())?;
    ///
    ///     crabbify(ruby, s)?;
    ///     assert_eq!(s.enc_coderange(), Coderange::Valid);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub unsafe fn enc_coderange_set(self, cr: Coderange) {
        unsafe {
            self.enc_coderange_clear();
            self.r_basic_unchecked().as_mut().flags |= cr as VALUE;
        }
    }

    /// Returns a Rust `&str` reference to the value of `self`.
    ///
    /// Returns `None` if `self`'s encoding is not UTF-8 (or US-ASCII), or if
    /// the string is not valid UTF-8.
    ///
    /// # Safety
    ///
    /// This is directly viewing memory owned and managed by Ruby. Ruby may
    /// modify or free the memory backing the returned str, the caller must
    /// ensure this does not happen.
    ///
    /// Ruby must not be allowed to garbage collect or modify `self` while a
    /// reference to the str is held.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     // safe as we don't give Ruby the chance to mess with the string while
    ///     // we hold a reference to the slice.
    ///     unsafe { assert_eq!(s.test_as_str().unwrap(), "example") };
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub unsafe fn test_as_str(&self) -> Option<&str> {
        unsafe { self.test_as_str_unconstrained() }
    }

    /// Returns a Rust `&str` reference to the value of `self`.
    ///
    /// Errors if `self`'s encoding is not UTF-8 (or US-ASCII), or if the
    /// string is not valid UTF-8.
    ///
    /// # Safety
    ///
    /// This is directly viewing memory owned and managed by Ruby. Ruby may
    /// modify or free the memory backing the returned str, the caller must
    /// ensure this does not happen.
    ///
    /// Ruby must not be allowed to garbage collect or modify `self` while a
    /// reference to the str is held.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     // safe as we don't give Ruby the chance to mess with the string while
    ///     // we hold a reference to the slice.
    ///     unsafe { assert_eq!(s.as_str()?, "example") };
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub unsafe fn as_str(&self) -> Result<&str, Error> {
        unsafe { self.as_str_unconstrained() }
    }

    #[cfg(not(feature = "encoding"))]
    pub(crate) unsafe fn as_str(&self) -> Result<&str, Error> {
        unsafe { self.as_str_unconstrained() }
    }

    #[cfg(feature = "encoding")]
    unsafe fn test_as_str_unconstrained<'a>(self) -> Option<&'a str> {
        unsafe {
            let handle = Ruby::get_with(self);
            let enc = self.enc_get();
            let cr = self.enc_coderange_scan();
            ((self.is_utf8_compatible_encoding()
                && (cr == Coderange::SevenBit || cr == Coderange::Valid))
                || (enc == handle.ascii8bit_encindex() && cr == Coderange::SevenBit))
                .then(|| str::from_utf8_unchecked(self.as_slice_unconstrained()))
        }
    }

    #[cfg(feature = "encoding")]
    unsafe fn as_str_unconstrained<'a>(self) -> Result<&'a str, Error> {
        unsafe {
            self.test_as_str_unconstrained().ok_or_else(|| {
                let msg: Cow<'static, str> = if !self.is_utf8_compatible_encoding() {
                    format!(
                        "expected utf-8, got {}",
                        RbEncoding::from(self.enc_get()).name()
                    )
                    .into()
                } else {
                    "invalid byte sequence in UTF-8".into()
                };
                Error::new(Ruby::get_with(self).exception_encoding_error(), msg)
            })
        }
    }

    #[cfg(not(feature = "encoding"))]
    unsafe fn as_str_unconstrained<'a>(self) -> Result<&'a str, Error> {
        unsafe {
            str::from_utf8(self.as_slice_unconstrained()).map_err(|e| {
                Error::new(
                    Ruby::get_with(self).exception_encoding_error(),
                    format!("{}", e),
                )
            })
        }
    }

    /// Returns `self` as a Rust string, ignoring the Ruby encoding and
    /// dropping any non-UTF-8 characters. If `self` is valid UTF-8 this will
    /// return a `&str` reference.
    ///
    /// # Safety
    ///
    /// This may return a direct view of memory owned and managed by Ruby. Ruby
    /// may modify or free the memory backing the returned str, the caller must
    /// ensure this does not happen.
    ///
    /// Ruby must not be allowed to garbage collect or modify `self` while a
    /// reference to the str is held.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     // safe as we don't give Ruby the chance to mess with the string while
    ///     // we hold a reference to the slice.
    ///     unsafe { assert_eq!(s.to_string_lossy(), "example") };
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[allow(clippy::wrong_self_convention)]
    pub unsafe fn to_string_lossy(&self) -> Cow<'_, str> {
        unsafe { String::from_utf8_lossy(self.as_slice()) }
    }

    /// Returns `self` as an owned Rust `String`. The Ruby string will be
    /// re-encoded as UTF-8 if required. Errors if the string can not be
    /// encoded as UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     assert_eq!(s.to_string()?, "example");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn to_string(self) -> Result<String, Error> {
        let handle = Ruby::get_with(self);
        unsafe {
            if let Some(str) = self.test_as_str() {
                Ok(str.to_owned())
            } else {
                Ok(self.conv_enc(handle.utf8_encoding())?.as_str()?.to_owned())
            }
        }
    }

    #[cfg(not(feature = "encoding"))]
    pub(crate) fn to_string(self) -> Result<String, Error> {
        unsafe { Ok(self.as_str_unconstrained()?.to_owned()) }
    }

    /// Returns `self` as an owned Rust `CString`. Errors if the string contains
    /// a nul byte.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::CString;
    ///
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     assert_eq!(s.to_c_string()?, CString::new("example").unwrap());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn to_c_string(self) -> Result<CString, Error> {
        let handle = Ruby::get_with(self);
        CString::new(unsafe { self.as_slice() })
            .map_err(|e| Error::new(handle.exception_encoding_error(), format!("{}", e)))
    }

    /// Returns `self` as an owned Rust `Bytes`.
    ///
    /// # Examples
    ///
    /// ```
    /// use bytes::Bytes;
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("example");
    ///     assert_eq!(s.to_bytes(), Bytes::from("example"));
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg_attr(docsrs, doc(cfg(feature = "bytes")))]
    #[cfg(feature = "bytes")]
    pub fn to_bytes(self) -> bytes::Bytes {
        let vec = unsafe { self.as_slice().to_vec() };
        vec.into()
    }

    /// Converts `self` to a [`char`]. Errors if the string is more than one
    /// character or can not be encoded as UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("a");
    ///     assert_eq!(s.to_char()?, 'a');
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    #[cfg(feature = "encoding")]
    #[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
    pub fn to_char(self) -> Result<char, Error> {
        let handle = Ruby::get_with(self);
        let utf8 = if self.is_utf8_compatible_encoding() {
            self
        } else {
            self.conv_enc(handle.utf8_encoding())?
        };
        unsafe {
            str::from_utf8(utf8.as_slice())
                .map_err(|e| Error::new(handle.exception_encoding_error(), format!("{}", e)))?
                .parse()
                .map_err(|e| {
                    Error::new(
                        handle.exception_type_error(),
                        format!("could not convert string to char, {}", e),
                    )
                })
        }
    }

    /// Returns a quoted version of the `self`.
    ///
    /// This can be thought of as the opposite of `eval`. A string returned
    /// from `dump` can be safely passed to `eval` and will result in a string
    /// with the exact same contents as the original.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 café");
    ///     assert_eq!(s.dump()?.to_string()?, r#""\u{1F980} caf\u00E9""#);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn dump(self) -> Result<Self, Error> {
        protect(|| unsafe { RString::from_rb_value_unchecked(rb_str_dump(self.as_rb_value())) })
    }

    /// Returns whether `self` is a frozen interned string. Interned strings
    /// are usually string literals with the in files with the
    /// `# frozen_string_literal: true` 'magic comment'.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, eval};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s: RString = eval!(
    ///         ruby,
    ///         r#"
    ///             ## frozen_string_literal: true
    ///
    ///             "example"
    ///         "#
    ///     )?;
    ///     assert!(s.is_interned());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, eval};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s: RString = eval!(ruby, r#""example""#)?;
    ///     assert!(!s.is_interned());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn is_interned(self) -> bool {
        unsafe {
            self.r_basic_unchecked().as_ref().flags & ruby_rstring_flags::RSTRING_FSTR as VALUE != 0
        }
    }

    /// Interns `self`, returning an interned string.
    ///
    /// Finds or creates an interned string, modifying `self` so that its
    /// parent is the returned string.
    ///
    /// Interned strings with the same value will use the same backing memory.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let example = ruby.str_new("example");
    ///     let interned = example.to_interned_str();
    ///     rb_assert!("interned == example", interned, example);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn to_interned_str(self) -> RString {
        unsafe { RString::from_rb_value_unchecked(rb_str_to_interned_str(self.as_rb_value())) }
    }

    /// Mutate `self`, adding `other` to the end. Errors if `self` and
    /// `other`'s encodings are not compatible.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let a = ruby.str_new("foo");
    ///     let b = ruby.str_new("bar");
    ///     a.buf_append(b)?;
    ///     assert_eq!(a.to_string()?, "foobar");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn buf_append(self, other: Self) -> Result<(), Error> {
        protect(|| unsafe {
            Value::new(rb_str_buf_append(self.as_rb_value(), other.as_rb_value()))
        })?;
        Ok(())
    }

    /// Mutate `self`, adding `buf` to the end.
    ///
    /// Note: This ignores `self`'s encoding, and may result in `self`
    /// containing invalid bytes for its encoding. It's assumed this will more
    /// often be used with ASCII-8BIT (aka BINARY) encoded strings. See
    /// [`Ruby::str_buf_new`] and [`Ruby::str_from_slice`].
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let buf = ruby.str_buf_new(4096);
    ///     buf.cat(&[102, 111, 111]);
    ///     buf.cat("bar");
    ///     assert_eq!(buf.to_string()?, "foobar");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn cat<T: AsRef<[u8]>>(self, buf: T) {
        let buf = buf.as_ref();
        let len = buf.len();
        let ptr = buf.as_ptr();
        unsafe {
            rb_str_cat(self.as_rb_value(), ptr as *const c_char, len as rb_len_t);
        }
    }

    /// Replace the contents and encoding of `self` with those of `other`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let a = ruby.str_new("foo");
    ///     let b = ruby.str_new("bar");
    ///     a.replace(b)?;
    ///     assert_eq!(a.to_string()?, "bar");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn replace(self, other: Self) -> Result<(), Error> {
        protect(|| {
            unsafe { rb_str_replace(self.as_rb_value(), other.as_rb_value()) };
            Ruby::get_with(self).qnil()
        })?;
        Ok(())
    }

    /// Modify `self` to share the same backing data as `other`.
    ///
    /// Both string objects will point at the same underlying data until one is
    /// modified, and only then will the data be duplicated.
    ///
    /// See also [`replace`](RString::replace) and
    /// [`new_shared`](RString::new_shared).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let a = ruby.str_new("foo");
    ///     let b = ruby.str_new("bar");
    ///     a.shared_replace(b)?;
    ///     assert_eq!(a.to_string()?, "bar");
    ///     // mutating one doesn't mutate both
    ///     b.cat("foo");
    ///     assert_eq!(a.to_string()?, "bar");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn shared_replace(self, other: Self) -> Result<(), Error> {
        protect(|| {
            unsafe { rb_str_shared_replace(self.as_rb_value(), other.as_rb_value()) };
            Ruby::get_with(self).qnil()
        })?;
        Ok(())
    }

    /// Replace a portion of `self` with `other`.
    ///
    /// `beg` is the offset of the portion of `self` to replace. Negative
    /// values offset from the end of the string.
    /// `len` is the length of the portion of `self` to replace. It does not
    /// need to match the length of `other`, `self` will be expanded or
    /// contracted as needed to accommodate `other`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("foo");
    ///     s.update(-1, 1, ruby.str_new("x"))?;
    ///     assert_eq!(s.to_string()?, "fox");
    ///
    ///     let s = ruby.str_new("splat");
    ///     s.update(0, 3, ruby.str_new("b"))?;
    ///     assert_eq!(s.to_string()?, "bat");
    ///
    ///     let s = ruby.str_new("corncob");
    ///     s.update(1, 5, ruby.str_new("ra"))?;
    ///     assert_eq!(s.to_string()?, "crab");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn update(self, beg: isize, len: usize, other: Self) -> Result<(), Error> {
        protect(|| {
            unsafe {
                rb_str_update(
                    self.as_rb_value(),
                    beg as rb_len_t,
                    len as rb_len_t,
                    other.as_rb_value(),
                )
            };
            Ruby::get_with(self).qnil()
        })?;
        Ok(())
    }

    /// Create a new string by appending `other` to `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let a = ruby.str_new("foo");
    ///     let b = ruby.str_new("bar");
    ///     assert_eq!(a.plus(b)?.to_string()?, "foobar");
    ///     assert_eq!(a.to_string()?, "foo");
    ///     assert_eq!(b.to_string()?, "bar");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn plus(self, other: Self) -> Result<Self, Error> {
        protect(|| unsafe {
            Self::from_rb_value_unchecked(rb_str_plus(self.as_rb_value(), other.as_rb_value()))
        })
    }

    /// Create a new string by repeating `self` `num` times.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.str_new("foo").times(3).to_string()?, "foofoofoo");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn times(self, num: usize) -> Self {
        let num = Ruby::get_with(self).into_value(num);
        unsafe {
            Self::from_rb_value_unchecked(rb_str_times(self.as_rb_value(), num.as_rb_value()))
        }
    }

    /// Shrink `self` by `len` bytes.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("foobar");
    ///     s.drop_bytes(3)?;
    ///     assert_eq!(s.to_string()?, "bar");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn drop_bytes(self, len: usize) -> Result<(), Error> {
        protect(|| {
            unsafe { rb_str_drop_bytes(self.as_rb_value(), len as rb_len_t) };
            Ruby::get_with(self).qnil()
        })?;
        Ok(())
    }

    /// Returns the number of bytes in `self`.
    ///
    /// See also [`length`](RString::length).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 Hello, Ferris");
    ///     assert_eq!(s.len(), 18);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn len(self) -> usize {
        debug_assert_value!(self);
        unsafe { RSTRING_LEN(self.as_rb_value()) as usize }
    }

    /// Returns the number of characters in `self`.
    ///
    /// See also [`len`](RString::len).
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("🦀 Hello, Ferris");
    ///     assert_eq!(s.length(), 15);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn length(self) -> usize {
        unsafe { rb_str_strlen(self.as_rb_value()) as usize }
    }

    /// Returns the capacity of `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_with_capacity(9);
    ///     s.cat("foo");
    ///     assert_eq!(3, s.len());
    ///     assert!(s.capacity() >= 9);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn capacity(self) -> usize {
        unsafe { rb_str_capacity(self.as_rb_value()) as usize }
    }

    /// Expands the capacity of `self`.
    ///
    /// Returns `Err` if `self` is frozen.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("foo");
    ///     s.modify_expand(128)?;
    ///     assert_eq!(3, s.len());
    ///     assert!(s.capacity() >= 128);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn modify_expand(self, capa: usize) -> Result<(), Error> {
        protect(|| {
            unsafe {
                rb_str_modify_expand(self.as_rb_value(), capa as rb_len_t);
            }
            Ruby::get_with(self).qnil()
        })?;
        Ok(())
    }

    /// Return whether self contains any characters or not.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("");
    ///     assert!(s.is_empty());
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// Compares `self` with `other` to establish an ordering.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::cmp::Ordering;
    ///
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let a = ruby.str_new("a");
    ///     let b = ruby.str_new("b");
    ///     assert_eq!(Ordering::Less, a.cmp(b));
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    ///
    /// Note that `std::cmp::Ordering` can be cast to `i{8,16,32,64,size}` to
    /// get the Ruby standard `-1`/`0`/`+1` for comparison results.
    ///
    /// ```
    /// assert_eq!(std::cmp::Ordering::Less as i64, -1);
    /// assert_eq!(std::cmp::Ordering::Equal as i64, 0);
    /// assert_eq!(std::cmp::Ordering::Greater as i64, 1);
    /// ```
    #[allow(clippy::should_implement_trait)]
    pub fn cmp(self, other: Self) -> Ordering {
        unsafe { rb_str_cmp(self.as_rb_value(), other.as_rb_value()) }.cmp(&0)
    }

    /// Returns whether there is a total order of strings in the encodings of
    /// `self` and `other`.
    ///
    /// If this function returns `true` for `self` and `other` then the
    /// ordering returned from [`cmp`](RString::cmp) for those strings is
    /// 'correct'. If `false`, while stable, the ordering may not follow
    /// established rules.
    pub fn comparable(self, other: Self) -> bool {
        unsafe { rb_str_comparable(self.as_rb_value(), other.as_rb_value()) != 0 }
    }

    /// Shorten `self` to `len`, adding "...".
    ///
    /// If `self` is shorter than `len` the returned value will be `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new("foobarbaz");
    ///     assert_eq!(s.ellipsize(6).to_string()?, "foo...");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn ellipsize(self, len: usize) -> Self {
        unsafe {
            RString::from_rb_value_unchecked(rb_str_ellipsize(self.as_rb_value(), len as rb_len_t))
        }
    }

    /// Split `self` around the given delimiter.
    ///
    /// If `delim` is an empty string then `self` is split into characters.
    /// If `delim` is solely whitespace then `self` is split around whitespace,
    /// with leading, trailing, and runs of contiguous whitespace ignored.
    /// Otherwise, `self` is split around `delim`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, prelude::*};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let s = ruby.str_new(" foo  bar  baz ");
    ///     assert_eq!(
    ///         Vec::<String>::try_convert(s.split("").as_value())?,
    ///         vec![
    ///             " ", "f", "o", "o", " ", " ", "b", "a", "r", " ", " ", "b", "a", "z", " "
    ///         ]
    ///     );
    ///     assert_eq!(
    ///         Vec::<String>::try_convert(s.split(" ").as_value())?,
    ///         vec!["foo", "bar", "baz"]
    ///     );
    ///     assert_eq!(
    ///         Vec::<String>::try_convert(s.split(" bar ").as_value())?,
    ///         vec![" foo ", " baz "]
    ///     );
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn split(self, delim: &str) -> RArray {
        let delim = CString::new(delim).unwrap();
        unsafe { RArray::from_rb_value_unchecked(rb_str_split(self.as_rb_value(), delim.as_ptr())) }
    }
}

impl fmt::Display for RString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", unsafe { self.to_s_infallible() })
    }
}

impl fmt::Debug for RString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.inspect())
    }
}

#[cfg(feature = "encoding")]
#[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
impl EncodingCapable for RString {}

impl io::Write for RString {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let len = buf.len();
        self.cat(buf);
        Ok(len)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Conversions from Rust types into [`RString`].
pub trait IntoRString: Sized {
    /// Convert `self` into [`RString`].
    fn into_r_string_with(self, handle: &Ruby) -> RString;
}

impl IntoRString for RString {
    fn into_r_string_with(self, _: &Ruby) -> RString {
        self
    }
}

impl IntoRString for &str {
    fn into_r_string_with(self, handle: &Ruby) -> RString {
        handle.str_new(self)
    }
}

impl IntoRString for String {
    fn into_r_string_with(self, handle: &Ruby) -> RString {
        handle.str_new(&self)
    }
}

impl IntoRString for &CStr {
    fn into_r_string_with(self, handle: &Ruby) -> RString {
        handle.str_from_c_str(self)
    }
}

impl IntoRString for CString {
    fn into_r_string_with(self, handle: &Ruby) -> RString {
        handle.str_from_c_str(&self)
    }
}

#[cfg(unix)]
impl IntoRString for &Path {
    fn into_r_string_with(self, handle: &Ruby) -> RString {
        use std::os::unix::ffi::OsStrExt;
        handle.str_from_slice(self.as_os_str().as_bytes())
    }
}

#[cfg(windows)]
impl IntoRString for &Path {
    fn into_r_string_with(self, handle: &Ruby) -> RString {
        use std::os::windows::ffi::OsStrExt;
        if let Some(utf16) = handle.find_encoding("UTF-16LE") {
            let bytes: Vec<u8> = self
                .as_os_str()
                .encode_wide()
                .flat_map(|c| c.to_le_bytes())
                .collect();
            handle.enc_str_new(bytes, utf16)
        } else {
            handle.str_new(self.to_string_lossy().as_ref())
        }
    }
}

#[cfg(not(any(unix, windows)))]
impl IntoRString for &Path {
    fn into_r_string_with(self, handle: &Ruby) -> RString {
        handle.str_new(self.to_string_lossy().as_ref())
    }
}

impl IntoRString for PathBuf {
    fn into_r_string_with(self, handle: &Ruby) -> RString {
        self.as_path().into_r_string_with(handle)
    }
}

impl IntoValue for RString {
    #[inline]
    fn into_value_with(self, _: &Ruby) -> Value {
        self.0.get()
    }
}

impl IntoValue for &str {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        handle.str_new(self).into_value_with(handle)
    }
}

unsafe impl IntoValueFromNative for &str {}

#[cfg(feature = "bytes")]
impl IntoValue for bytes::Bytes {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        handle.str_from_slice(self.as_ref()).into_value_with(handle)
    }
}

impl IntoValue for String {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        handle.str_new(self.as_str()).into_value_with(handle)
    }
}

unsafe impl IntoValueFromNative for String {}

impl IntoValue for &CStr {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        handle.str_from_c_str(self).into_value_with(handle)
    }
}

unsafe impl IntoValueFromNative for &CStr {}

impl IntoValue for CString {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        handle
            .str_from_c_str(self.as_c_str())
            .into_value_with(handle)
    }
}

unsafe impl IntoValueFromNative for CString {}

impl IntoValue for char {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        handle.str_from_char(self).into_value_with(handle)
    }
}

unsafe impl IntoValueFromNative for char {}

impl IntoValue for &Path {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        self.into_r_string_with(handle).into_value_with(handle)
    }
}

unsafe impl IntoValueFromNative for &Path {}

impl IntoValue for PathBuf {
    #[inline]
    fn into_value_with(self, handle: &Ruby) -> Value {
        self.as_path()
            .into_r_string_with(handle)
            .into_value_with(handle)
    }
}

unsafe impl IntoValueFromNative for PathBuf {}

impl Object for RString {}

unsafe impl private::ReprValue for RString {}

impl ReprValue for RString {}

impl TryConvert for RString {
    fn try_convert(val: Value) -> Result<Self, Error> {
        match Self::from_value(val) {
            Some(i) => Ok(i),
            None => protect(|| {
                debug_assert_value!(val);
                unsafe { Self::from_rb_value_unchecked(rb_str_to_str(val.as_rb_value())) }
            }),
        }
    }
}

#[cfg(feature = "encoding")]
#[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
/// An iterator over a Ruby string's codepoints.
pub struct Codepoints<'a> {
    slice: &'a [u8],
    encoding: RbEncoding,
}

#[cfg(feature = "encoding")]
#[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
impl Iterator for Codepoints<'_> {
    type Item = Result<u32, Error>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            return None;
        }
        match self.encoding.codepoint_len(self.slice) {
            Ok((codepoint, len)) => {
                self.slice = &self.slice[len..];
                Some(Ok(codepoint))
            }
            Err(e) => {
                self.slice = &self.slice[self.slice.len()..];
                Some(Err(e))
            }
        }
    }
}

#[cfg(feature = "encoding")]
#[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
/// An iterator over a Ruby string's chars as slices of bytes.
pub struct CharBytes<'a> {
    slice: &'a [u8],
    encoding: RbEncoding,
}

#[cfg(feature = "encoding")]
#[cfg_attr(docsrs, doc(cfg(feature = "encoding")))]
impl<'a> Iterator for CharBytes<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            return None;
        }
        let len = self.encoding.mbclen(self.slice);
        let bytes = &self.slice[..len];
        self.slice = &self.slice[len..];
        Some(bytes)
    }
}
