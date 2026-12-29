//! Types and functions for working with globals.

use std::{
    ffi::{CString, c_int, c_void},
    mem::transmute,
    ptr::null_mut,
};

use ::rb_sys::{
    ID, VALUE, rb_alias_variable, rb_call_super_kw, rb_current_receiver, rb_define_class,
    rb_define_global_const, rb_define_global_function, rb_define_hooked_variable, rb_define_module,
    rb_define_variable, rb_errinfo, rb_eval_string_protect, rb_f_global_variables, rb_gv_get,
    rb_gv_set, rb_require_string, rb_set_errinfo,
};

use crate::{
    Ruby,
    class::{Class, RClass},
    error::{self, Error, protect},
    exception::{Exception, ExceptionClass},
    into_value::{self, ArgList, IntoValue},
    method::{InitReturn, Method, ReturnValue, VirtualVariable},
    module::RModule,
    r_array::RArray,
    r_string::IntoRString,
    try_convert::TryConvert,
    value::{IntoId, ReprValue, Value, private::ReprValue as _},
};

/// Evaluate a literal string of Ruby code with the given local variables.
///
/// Any type that implements [`IntoValue`] can be passed to Ruby.
///
/// See also the [`eval`](fn@crate::eval) function.
///
/// # Panics
///
/// Panics if called from a non-Ruby thread.
///
/// # Examples
///
/// ```
/// # let _cleanup = unsafe { magnus::embed::init() };
/// let result: i64 = magnus::eval!("a + b", a = 1, b = 2).unwrap();
/// assert_eq!(result, 3)
/// ```
/// ```
/// # let _cleanup = unsafe { magnus::embed::init() };
/// let a = 1;
/// let b = 2;
/// let result: i64 = magnus::eval!("a + b", a, b).unwrap();
/// assert_eq!(result, 3);
/// ```
#[macro_export]
macro_rules! eval {
    ($str:literal) => {{
        $crate::eval!($crate::Ruby::get().unwrap(), $str)
    }};
    ($str:literal, $($bindings:tt)*) => {{
        $crate::eval!($crate::Ruby::get().unwrap(), $str, $($bindings)*)
    }};
    ($ruby:expr_2021, $str:literal) => {{
        use $crate::{r_string::IntoRString, value::ReprValue};
        $ruby
            .eval::<$crate::Value>("binding")
            .unwrap()
            .funcall("eval", ($str.into_r_string_with(&$ruby),))
    }};
    ($ruby:expr_2021, $str:literal, $($bindings:tt)*) => {{
        use $crate::{r_string::IntoRString, value::ReprValue};
        let binding = $ruby.eval::<$crate::Value>("binding").unwrap();
        $crate::bind!(binding, $($bindings)*);
        binding.funcall("eval", ($str.into_r_string_with(&$ruby),))
    }};
}

#[doc(hidden)]
#[macro_export]
macro_rules! bind {
    ($binding:ident,) => {};
    ($binding:ident, $k:ident = $v:expr_2021) => {{
        use $crate::symbol::IntoSymbol;
        let _: $crate::Value = $binding.funcall(
            "local_variable_set",
            (stringify!($k).into_symbol_with(&$crate::Ruby::get_with($binding)), $v),
        )
        .unwrap();
    }};
    ($binding:ident, $k:ident) => {{
        use $crate::symbol::IntoSymbol;
        let _: $crate::Value = $binding.funcall(
            "local_variable_set",
            (stringify!($k).into_symbol_with(&$crate::Ruby::get_with($binding)), $k),
        )
        .unwrap();
    }};
    ($binding:ident, $k:ident = $v:expr_2021, $($rest:tt)*) => {{
        use $crate::symbol::IntoSymbol;
        let _: $crate::Value = $binding.funcall(
            "local_variable_set",
            (stringify!($k).into_symbol_with(&$crate::Ruby::get_with($binding)), $v),
        )
        .unwrap();
        $crate::bind!($binding, $($rest)*);
    }};
    ($binding:ident, $k:ident, $($rest:tt)*) => {{
        use $crate::symbol::IntoSymbol;
        let _: $crate::Value = $binding.funcall(
            "local_variable_set",
            (stringify!($k).into_symbol_with(&$crate::Ruby::get_with($binding)), $k),
        )
        .unwrap();
        $crate::bind!($binding, $($rest)*);
    }};
}

/// Asserts a Ruby expression evaluates to a truthy value.
///
/// This macro uses the Ruby
/// [`power_assert`](https://github.com/ruby/power_assert) gem that is part of
/// the Ruby standard library to generate detailed failure messages.
///
/// ``` should_panic
/// # let _cleanup = unsafe { magnus::embed::init() };
/// magnus::rb_assert!("1 + 2 == 4");
/// ```
///
/// Outputs:
///
/// ``` plain
/// thread 'main' panicked at '
/// 1 + 2 == 4
///   |   |
///   |   false
///   3', src/lib.rs:5:1
/// ```
///
/// # Panics
///
/// Panics if called from a non-Ruby thread.
///
/// # Examples
///
/// ```
/// # let _cleanup = unsafe { magnus::embed::init() };
/// magnus::rb_assert!("1 + 2 == 3");
/// ```
///
/// Passing [`Ruby`] to avoid the Ruby thread check:
///
/// ```
/// # let _cleanup = unsafe { magnus::embed::init() };
/// let ruby = magnus::Ruby::get().unwrap();
/// magnus::rb_assert!(ruby, "1 + 2 == 3");
/// ```
///
/// Making local variables accessible to Ruby:
///
/// ```
/// # let _cleanup = unsafe { magnus::embed::init() };
/// let a = 1;
/// let b = 2;
/// magnus::rb_assert!("a + b == 3", a, b);
/// ```
///
/// Directly setting local variables:
///
/// ```
/// # let _cleanup = unsafe { magnus::embed::init() };
/// magnus::rb_assert!("a + b == 3", a = 1, b = 2);
/// ```
#[macro_export]
macro_rules! rb_assert {
    ($expr:literal) => {{
        $crate::rb_assert!($crate::Ruby::get().unwrap(), $expr)
    }};
    ($expr:literal, $($bindings:tt)*) => {{
        $crate::rb_assert!($crate::Ruby::get().unwrap(), $expr, $($bindings)*)
    }};
    ($ruby:expr_2021, $expr:literal) => {{
        $crate::rb_assert!($ruby, $expr,)
    }};
    ($ruby:expr_2021, $expr:literal, $($bindings:tt)*) => {{
        let msg: Option<String> = $crate::eval!($ruby, r#"
            require "power_assert"
            PowerAssert.start(__assert_exp__, source_binding: binding) do |pa|
              "\n#{pa.message}" unless pa.yield
            end
        "#, __assert_exp__ = $expr, $($bindings)*).unwrap();
        if let Some(msg) = msg {
            panic!("{}", msg)
        };
    }};
}

/// The operation being performed on a virtual global variable.
///
/// See [`Ruby::define_virtual_variable`].
pub enum VariableOp<T> {
    /// A request to get the value of the variable.
    Get(),
    /// The operation is setting the value of the variable.
    Set(T),
}

/// # Globals
///
/// Functions for defining global variables, constants, etc, as well as
/// accessing current Ruby execution status such as calling the current `super`
/// method.
impl Ruby {
    /// Define a class in the root scope.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_class("Example", ruby.class_object())?;
    ///     rb_assert!(ruby, "Example.is_a?(Class)");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn define_class(&self, name: &str, superclass: RClass) -> Result<RClass, Error> {
        debug_assert_value!(superclass);
        let name = CString::new(name).unwrap();
        let superclass = superclass.as_rb_value();
        protect(|| unsafe {
            RClass::from_rb_value_unchecked(rb_define_class(name.as_ptr(), superclass))
        })
    }

    /// Define a module in the root scope.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_module("Example")?;
    ///     rb_assert!(ruby, "Example.is_a?(Module)");
    ///     rb_assert!(ruby, "!Example.is_a?(Class)");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn define_module(&self, name: &str) -> Result<RModule, Error> {
        let name = CString::new(name).unwrap();
        protect(|| unsafe { RModule::from_rb_value_unchecked(rb_define_module(name.as_ptr())) })
    }

    /// Define an exception class in the root scope.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_error("ExampleError", ruby.exception_standard_error())?;
    ///     rb_assert!(ruby, "ExampleError.is_a?(Class)");
    ///     rb_assert!(ruby, "ExampleError < Exception");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn define_error(
        &self,
        name: &str,
        superclass: ExceptionClass,
    ) -> Result<ExceptionClass, Error> {
        self.define_class(name, superclass.as_r_class())
            .map(|c| unsafe { ExceptionClass::from_value_unchecked(c.as_value()) })
    }

    /// Get the value for the global variable `name`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, Value};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let _: Value = ruby.eval(r#"$example = "test""#)?;
    ///
    ///     let s: String = ruby.gv_get("$example")?;
    ///     assert_eq!(s, "test");
    ///
    ///     // the $ in the name is not required
    ///     let s: String = ruby.gv_get("example")?;
    ///     assert_eq!(s, "test");
    ///
    ///     let x: Option<String> = ruby.gv_get("$nonexistant")?;
    ///     assert!(x.is_none());
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn gv_get<T>(&self, name: &str) -> Result<T, Error>
    where
        T: TryConvert,
    {
        let name = CString::new(name).unwrap();
        protect(|| unsafe { Value::new(rb_gv_get(name.as_ptr())) })
            .and_then(TryConvert::try_convert)
    }

    /// Set the value for the global variable `name`.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.gv_set("$example", "test")?;
    ///     rb_assert!(r#"$example == "test""#);
    ///
    ///     // the $ in the name is not required
    ///     ruby.gv_set("example", "test2")?;
    ///     rb_assert!(r#"$example == "test2""#);
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn gv_set<T>(&self, name: &str, value: T) -> Result<(), Error>
    where
        T: IntoValue,
    {
        let name = CString::new(name).unwrap();
        let value = self.into_value(value);
        protect(|| {
            unsafe {
                rb_gv_set(name.as_ptr(), value.as_rb_value());
            }
            self.qnil()
        })?;
        Ok(())
    }

    /// Return a list of names of global variables.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let global_variables = ruby.global_variables()?;
    ///     assert!(global_variables.includes(ruby.to_symbol("$0")));
    ///     assert!(global_variables.includes(ruby.to_symbol("$stdin")));
    ///     assert!(global_variables.includes(ruby.to_symbol("$stdout")));
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn global_variables(&self) -> Result<RArray, Error> {
        protect(|| unsafe { RArray::from_rb_value_unchecked(rb_f_global_variables()) })
    }

    /// Define a global variable.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, prelude::*, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let v = ruby.define_variable("example", 42)?;
    ///     rb_assert!(ruby, "$example == 42");
    ///
    ///     // safe as long as another thread isn't modifying v
    ///     unsafe {
    ///         *v = ruby.str_new("answer").as_value();
    ///     }
    ///     rb_assert!(ruby, r#"$example == "answer""#);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn define_variable<T>(&self, name: &str, initial: T) -> Result<*mut Value, Error>
    where
        T: IntoValue,
    {
        let initial = self.into_value(initial);
        debug_assert_value!(initial);
        let name = CString::new(name).unwrap();
        let ptr = Box::into_raw(Box::new(initial));
        protect(|| {
            unsafe {
                rb_define_variable(name.as_ptr(), ptr as *mut VALUE);
            }
            self.qnil()
        })?;
        Ok(ptr)
    }

    /// Define a global variable backed by a function.
    ///
    /// # Examples
    /// With a closure:
    /// ```
    /// use magnus::{Error, Ruby, Value, eval, global::VariableOp, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let mut value = 0;
    ///     ruby.define_virtual_variable("example", |_: &Ruby, op: VariableOp<i32>| match op {
    ///         VariableOp::Get() => {
    ///             let tmp = value;
    ///             value += 1;
    ///             Some(tmp)
    ///         }
    ///         VariableOp::Set(new_val) => {
    ///             value = new_val;
    ///             None
    ///         }
    ///     })?;
    ///
    ///     rb_assert!(ruby, "$example == 0");
    ///     rb_assert!(ruby, "$example == 1");
    ///     let _: Value = eval("$example = 10")?;
    ///     rb_assert!(ruby, "$example == 10");
    ///     rb_assert!(ruby, "$example == 11");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    /// With a struct:
    /// ```
    /// use magnus::{Error, Ruby, Value, eval, method::VirtualVariable, rb_assert};
    ///
    /// struct Var {
    ///     value: i64,
    /// }
    ///
    /// impl VirtualVariable<i64, i64, ()> for Var {
    ///     fn get(&mut self, _: &Ruby) -> i64 {
    ///         let tmp = self.value;
    ///         self.value += 1;
    ///         tmp
    ///     }
    ///
    ///     fn set(&mut self, _: &Ruby, val: i64) {
    ///         self.value = val
    ///     }
    /// }
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_virtual_variable("example", Var { value: 0 })?;
    ///
    ///     rb_assert!(ruby, "$example == 0");
    ///     rb_assert!(ruby, "$example == 1");
    ///     let _: Value = eval("$example = 10")?;
    ///     rb_assert!(ruby, "$example == 10");
    ///     rb_assert!(ruby, "$example == 11");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    /// Storing a Ruby value:
    /// ```
    /// use magnus::{
    ///     Error, RString, Ruby, Value, method::VirtualVariable, prelude::*, rb_assert, value::Opaque,
    /// };
    ///
    /// struct Var {
    ///     value: Opaque<RString>,
    /// }
    ///
    /// impl VirtualVariable<Value, Result<RString, Error>, Result<(), Error>> for Var {
    ///     fn get(&mut self, ruby: &Ruby) -> Result<RString, Error> {
    ///         let tmp = ruby.get_inner(self.value);
    ///         self.value = tmp.funcall::<_, _, RString>("succ", ())?.into();
    ///         Ok(tmp)
    ///     }
    ///
    ///     fn set(&mut self, ruby: &Ruby, _: Value) -> Result<(), Error> {
    ///         Err(Error::new(
    ///             ruby.exception_name_error(),
    ///             "read-only variable",
    ///         ))
    ///     }
    ///
    ///     fn register_address(&self, ruby: &Ruby) {
    ///         // register `value` as containing a Ruby value to make sure
    ///         // it's visible to the GC
    ///         ruby.gc_register_address(&self.value)
    ///     }
    /// }
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_virtual_variable(
    ///         "example",
    ///         Var {
    ///             value: ruby.str_new("a").into(),
    ///         },
    ///     )?;
    ///
    ///     rb_assert!(ruby, r#"$example == "a""#);
    ///     rb_assert!(ruby, r#"$example == "b""#);
    ///     rb_assert!(ruby, r#"$example == "c""#);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn define_virtual_variable<H, GR, SV, SR>(&self, name: &str, hook: H) -> Result<(), Error>
    where
        H: VirtualVariable<SV, GR, SR> + Send,
        GR: ReturnValue,
        SV: TryConvert,
        SR: InitReturn,
    {
        unsafe extern "C" fn static_getter<H, GR, SV, SR>(_: ID, data: *mut VALUE) -> VALUE
        where
            H: VirtualVariable<SV, GR, SR>,
            GR: ReturnValue,
            SV: TryConvert,
            SR: InitReturn,
        {
            let hook = data as *mut H;
            unsafe {
                (*hook)
                    .call_handle_error(&Ruby::get_unchecked(), VariableOp::Get())
                    .as_rb_value()
            }
        }

        unsafe extern "C" fn static_setter<H, GR, SV, SR>(val: VALUE, _: ID, data: *mut VALUE)
        where
            H: VirtualVariable<SV, GR, SR>,
            GR: ReturnValue,
            SV: TryConvert,
            SR: InitReturn,
        {
            let hook = data as *mut H;
            unsafe {
                (*hook).call_handle_error(&Ruby::get_unchecked(), VariableOp::Set(Value::new(val)));
            }
        }

        let name = CString::new(name).unwrap();
        let boxed = Box::new(hook);
        let ptr = if std::mem::size_of::<H>() == 0 {
            // If hook doesn't close over any variables then it can be
            // optimised away to a zero-sized type. Unfortunately Ruby doesn't
            // like pointers to a zero-sized type (I think it tries to mark
            // the value at the pointer as a potential object, so does a read,
            // but the pointer is not to valid memory), so we give it null
            // instead (Ruby does a null check).
            // When hook is zero-sized later reads of this pointer will be
            // optimised away, so we never read null.
            null_mut::<VALUE>()
        } else {
            boxed.register_address(self);
            Box::into_raw(boxed) as *mut VALUE
        };
        protect(|| unsafe {
            rb_define_hooked_variable(
                name.as_ptr(),
                ptr,
                Some(static_getter::<H, GR, SV, SR>),
                Some(static_setter::<H, GR, SV, SR>),
            );
            self.qnil()
        })?;
        Ok(())
    }

    /// Alias the global variable `src` as `dst`.
    ///
    /// Unlike [`define_variable`](Ruby::define_variable), the preceding `$`
    /// of the global variable's name is required, otherwise the alias will not
    /// be accessible from Ruby.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_variable("example", 42)?;
    ///     ruby.alias_variable("$answer", "$example")?;
    ///     rb_assert!(ruby, "$answer == 42");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn alias_variable<T, U>(&self, dst: T, src: U) -> Result<(), Error>
    where
        T: IntoId,
        U: IntoId,
    {
        let dst = dst.into_id_with(self);
        let src = src.into_id_with(self);
        protect(|| {
            unsafe { rb_alias_variable(dst.as_rb_id(), src.as_rb_id()) };
            self.qnil()
        })?;
        Ok(())
    }

    /// Define a global constant.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_global_const("EXAMPLE", 42)?;
    ///     rb_assert!(ruby, "EXAMPLE == 42");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn define_global_const<T>(&self, name: &str, value: T) -> Result<(), Error>
    where
        T: IntoValue,
    {
        let value = self.into_value(value);
        let name = CString::new(name).unwrap();
        protect(|| {
            unsafe {
                rb_define_global_const(name.as_ptr(), value.as_rb_value());
            }
            self.qnil()
        })?;
        Ok(())
    }

    /// Define a method in the root scope.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, function, rb_assert};
    ///
    /// fn greet(subject: String) -> String {
    ///     format!("Hello, {}!", subject)
    /// }
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_global_function("greet", function!(greet, 1))?;
    ///     rb_assert!(ruby, r#"greet("world") == "Hello, world!""#);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn define_global_function<M>(&self, name: &str, func: M) -> Result<(), Error>
    where
        M: Method,
    {
        let name = CString::new(name).unwrap();
        protect(|| unsafe {
            rb_define_global_function(
                name.as_ptr(),
                transmute::<*mut c_void, Option<unsafe extern "C" fn() -> VALUE>>(func.as_ptr()),
                M::arity().into(),
            );
            self.qnil()
        })?;
        Ok(())
    }

    /// Return the Ruby `self` of the current method context.
    ///
    /// Returns `Err` if called outside a method context or the conversion
    /// fails.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, Value, method, prelude::*, rb_assert};
    ///
    /// fn test(ruby: &Ruby, rb_self: Value) -> Result<bool, Error> {
    ///     rb_self.equal(ruby.current_receiver::<Value>()?)
    /// }
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     ruby.define_global_function("test", method!(test, 0))?;
    ///
    ///     rb_assert!(ruby, "test");
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn current_receiver<T>(&self) -> Result<T, Error>
    where
        T: TryConvert,
    {
        protect(|| unsafe { Value::new(rb_current_receiver()) }).and_then(TryConvert::try_convert)
    }

    /// Call the super method of the current method context.
    ///
    /// Returns `Ok(T)` if the super method exists and returns without error,
    /// and the return value converts to a `T`, or returns `Err` if there is no
    /// super method, the super method raises or the conversion fails.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby, function, prelude::*, rb_assert};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     let a = ruby.eval(
    ///         r#"
    ///           class A
    ///             def test
    ///               "Hello from A"
    ///             end
    ///           end
    ///           A
    ///         "#,
    ///     )?;
    ///
    ///     let b = ruby.define_class("B", a)?;
    ///     fn test(ruby: &Ruby) -> Result<String, Error> {
    ///         let s: String = ruby.call_super(())?;
    ///         Ok(format!("{}, and hello from B", s))
    ///     }
    ///     b.define_method("test", function!(test, 0))?;
    ///
    ///     rb_assert!(ruby, r#"B.new.test == "Hello from A, and hello from B""#);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn call_super<A, T>(&self, args: A) -> Result<T, Error>
    where
        A: ArgList,
        T: TryConvert,
    {
        unsafe {
            let kw_splat = into_value::kw_splat(&args);
            let args = args.into_arg_list_with(self);
            let slice = args.as_ref();
            protect(|| {
                Value::new(rb_call_super_kw(
                    slice.len() as c_int,
                    slice.as_ptr() as *const VALUE,
                    kw_splat as c_int,
                ))
            })
            .and_then(TryConvert::try_convert)
        }
    }

    /// Finds and loads the given feature if not already loaded.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert!(ruby.require("net/http")?);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn require<T>(&self, feature: T) -> Result<bool, Error>
    where
        T: IntoRString,
    {
        let feature = feature.into_r_string_with(self);
        protect(|| unsafe { Value::new(rb_require_string(feature.as_rb_value())) })
            .and_then(TryConvert::try_convert)
    }

    /// Evaluate a string of Ruby code, converting the result to a `T`.
    ///
    /// Ruby will use the 'ASCII-8BIT' (aka binary) encoding for any Ruby
    /// string literals in the passed string of Ruby code. See the
    /// [`eval`](macro@crate::eval) macro for an alternative that supports
    /// utf-8.
    ///
    /// Errors if `s` contains a null byte, the conversion fails, or on an
    /// uncaught Ruby exception.
    ///
    /// # Examples
    ///
    /// ```
    /// use magnus::{Error, Ruby};
    ///
    /// fn example(ruby: &Ruby) -> Result<(), Error> {
    ///     assert_eq!(ruby.eval::<i64>("1 + 2")?, 3);
    ///
    ///     Ok(())
    /// }
    /// # Ruby::init(example).unwrap()
    /// ```
    pub fn eval<T>(&self, s: &str) -> Result<T, Error>
    where
        T: TryConvert,
    {
        // see the comment in `error::protect`: catching the exception must
        // restore `$!` to the exception Ruby was already handling, not clear it
        let prev_errinfo = unsafe { rb_errinfo() };
        let mut state = 0;
        // safe ffi to Ruby, captures raised errors (+ brake, throw, etc) as state
        let result = unsafe {
            let s = CString::new(s)
                .map_err(|e| Error::new(self.exception_script_error(), e.to_string()))?;
            rb_eval_string_protect(s.as_c_str().as_ptr(), &mut state as *mut _)
        };

        match state {
            // Tag::None
            0 => T::try_convert(Value::new(result)),
            // Tag::Raise
            6 => unsafe {
                let ex = Exception::from_rb_value_unchecked(rb_errinfo());
                rb_set_errinfo(prev_errinfo);
                Err(ex.into())
            },
            other => Err(Error::from_tag(unsafe {
                transmute::<i32, error::Tag>(other)
            })),
        }
    }
}

/// Evaluate a string of Ruby code, converting the result to a `T`.
///
/// Ruby will use the 'ASCII-8BIT' (aka binary) encoding for any Ruby string
/// literals in the passed string of Ruby code. See the
/// [`eval`](macro@crate::eval) macro for an alternative that supports utf-8.
///
/// Errors if `s` contains a null byte, the conversion fails, or on an uncaught
/// Ruby exception.
///
/// # Panics
///
/// Panics if called from a non-Ruby thread. See [`Ruby::eval`] for the
/// non-panicking version.
///
/// # Examples
///
/// ```
/// # let _cleanup = unsafe { magnus::embed::init() };
/// assert_eq!(magnus::eval::<i64>("1 + 2").unwrap(), 3);
/// ```
#[inline]
pub fn eval<T>(s: &str) -> Result<T, Error>
where
    T: TryConvert,
{
    get_ruby!().eval(s)
}
