use std::{
    fmt,
    ops::{Deref, DerefMut},
};

use rb_sys::{VALUE, rb_gc_register_address, rb_gc_unregister_address};

use crate::{
    Ruby,
    into_value::{IntoValue, IntoValueFromNative},
    value::{ReprValue, Value, private::ReprValue as _},
};

/// Protects a Ruby Value from the garbage collector.
///
/// See also [`Ruby::gc_register_mark_object`] for a value that should be
/// permanently excluded from garbage collection.
pub struct BoxValue<T>(Box<T>);

impl<T> BoxValue<T>
where
    T: ReprValue,
{
    /// Create a new `BoxValue`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, RString, Ruby, Value, eval, value::BoxValue};
    ///
    /// # #[inline(never)]
    /// fn box_value(ruby: &Ruby) -> BoxValue<RString> {
    ///     BoxValue::new(ruby.str_new("foo"))
    /// }
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    /// #   // get the Value in a different stack frame and copy it to a BoxValue
    /// #   // test is invalid if this is done in this function.
    ///     let boxed = box_value(ruby);
    ///
    /// #   // make some garbage
    /// #   ruby.eval::<Value>(r#"1024.times.map {|i| "test#{i}"}"#)?;
    ///     // run garbage collector
    ///     ruby.gc_start();
    ///
    /// #   // try and use value
    ///     // boxed is still usable
    ///     let result: String = eval!(ruby, r#"foo + "bar""#, foo = boxed)?;
    ///
    ///     assert_eq!(result, "foobar");
    ///
    /// #   // didn't segfault? we passed!
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn new(val: T) -> Self {
        let mut boxed = Box::new(val);
        unsafe { rb_gc_register_address(boxed.as_mut() as *mut _ as *mut VALUE) };
        Self(boxed)
    }
}

impl<T> Drop for BoxValue<T> {
    fn drop(&mut self) {
        unsafe {
            rb_gc_unregister_address(self.0.as_mut() as *mut _ as *mut VALUE);
        }
    }
}

impl<T> AsRef<T> for BoxValue<T> {
    #[inline]
    fn as_ref(&self) -> &T {
        &self.0
    }
}

impl<T> AsMut<T> for BoxValue<T> {
    #[inline]
    fn as_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

impl<T> Deref for BoxValue<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T> DerefMut for BoxValue<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<T> fmt::Display for BoxValue<T>
where
    T: ReprValue,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        unsafe { write!(f, "{}", self.as_value().to_s_infallible()) }
    }
}

impl<T> fmt::Debug for BoxValue<T>
where
    T: ReprValue,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.as_value().inspect())
    }
}

impl<T> IntoValue for BoxValue<T>
where
    T: ReprValue,
{
    #[inline]
    fn into_value_with(self, _: &Ruby) -> Value {
        self.as_value()
    }
}

unsafe impl<T> IntoValueFromNative for BoxValue<T> where T: ReprValue {}
