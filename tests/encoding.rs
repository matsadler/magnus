use magnus::{
    Error, Ruby, TryConvert, Value,
    encoding::{Encoding, Index, RbEncoding},
};

#[test]
fn encoding_predicates_and_lookups() {
    Ruby::init(|ruby| -> Result<(), Error> {
        for (name, dummy, ascii_compatible) in [
            ("ISO-2022-JP", true, false),
            ("UTF-16", true, false),
            ("UTF-16BE", false, false),
            ("UTF-32LE", false, false),
            ("UTF-8", false, true),
            ("US-ASCII", false, true),
            ("ASCII-8BIT", false, true),
            ("ISO-8859-1", false, true),
            ("Shift_JIS", false, true),
        ] {
            let enc = ruby.find_encoding_value(name)?.unwrap();
            assert_eq!(enc.is_dummy(), dummy, "{name}");
            assert_eq!(enc.is_ascii_compatible(), ascii_compatible, "{name}");
        }

        let utf8 = Encoding::from(ruby.utf8_encoding());
        assert!(Index::try_convert(ruby.into_value(utf8))? == ruby.utf8_encindex());
        assert_eq!(ruby.find_encoding_value(utf8)?.unwrap().name(), "UTF-8");
        let object: Value = ruby.eval("Object.new.tap { |o| def o.to_str = 'BINARY' }")?;
        assert_eq!(
            ruby.find_encoding_value(object)?.unwrap().name(),
            "ASCII-8BIT"
        );
        assert_eq!(RbEncoding::try_convert(object)?.name(), "ASCII-8BIT");
        assert!(Index::from(Encoding::try_convert(object)?) == ruby.ascii8bit_encindex());
        assert!(Index::try_convert(object)? == ruby.ascii8bit_encindex());

        let nil = ruby.into_value(ruby.qnil());
        assert!(Option::<RbEncoding>::try_convert(nil)?.is_none());
        for err in [
            ruby.find_encoding_value(nil).err().unwrap(),
            Index::try_convert(nil).err().unwrap(),
        ] {
            assert!(err.is_kind_of(ruby.exception_type_error()), "{err}");
        }
        let wide: Value = ruby.eval("'UTF-8'.encode('UTF-16BE')")?;
        for (name, diagnostic) in [
            (wide, "invalid encoding name (non ASCII)"),
            (
                ruby.into_value("UTF-8\0"),
                "invalid encoding name (NUL byte)",
            ),
        ] {
            for err in [
                ruby.find_encoding_value(name).err().unwrap(),
                Index::try_convert(name).err().unwrap(),
            ] {
                assert!(err.is_kind_of(ruby.exception_arg_error()), "{err}");
                assert!(err.to_string().contains(diagnostic), "{err}");
            }
        }

        assert!(ruby.find_encoding("UTF-8\0").is_none());
        let err = ruby.find_encindex("UTF-8\0").err().unwrap();
        assert!(err.is_kind_of(ruby.exception_arg_error()), "{err}");
        assert_eq!(
            err.to_string(),
            "ArgumentError: invalid encoding name (NUL byte)"
        );

        let unknown = "no-such-encoding";
        let name = ruby.into_value(unknown);
        for err in [
            Encoding::try_convert(name).unwrap_err(),
            RbEncoding::try_convert(name).err().unwrap(),
            Index::try_convert(name).err().unwrap(),
            Option::<RbEncoding>::try_convert(name).err().unwrap(),
        ] {
            assert!(err.is_kind_of(ruby.exception_arg_error()), "{err}");
        }
        assert_eq!(ruby.find_encoding(unknown).unwrap().name(), "ASCII-8BIT");
        let err = ruby.find_encindex(unknown).err().unwrap();
        assert!(err.is_kind_of(ruby.exception_arg_error()), "{err}");
        assert_eq!(
            err.to_string(),
            format!("ArgumentError: unknown encoding name - {unknown}")
        );
        check_index_coercion(ruby)?;
        check_internal_encoding(ruby)
    })
    .unwrap();
}

fn check_index_coercion(ruby: &Ruby) -> Result<(), Error> {
    let value = ruby.eval(
        r#"
        Object.new.tap do |obj|
          def obj.to_str
            raise "called twice" if @called
            @called = true
            "no-such-encoding"
          end
        end
        "#,
    )?;
    let err = Index::try_convert(value).err().unwrap();
    assert!(err.is_kind_of(ruby.exception_arg_error()), "{err}");

    let value = ruby.eval("Object.new.tap { |obj| def obj.to_str = 42 }")?;
    let err = Index::try_convert(value).err().unwrap();
    assert!(err.is_kind_of(ruby.exception_type_error()), "{err}");

    let value = ruby.eval("Object.new.tap { |obj| def obj.to_str = raise 'coercion failed' }")?;
    let err = Index::try_convert(value).err().unwrap();
    assert!(err.is_kind_of(ruby.exception_runtime_error()), "{err}");
    assert!(err.to_string().contains("coercion failed"), "{err}");
    Ok(())
}

fn check_internal_encoding(ruby: &Ruby) -> Result<(), Error> {
    ruby.eval::<Value>("Encoding.default_internal = nil")?;
    let name = ruby.into_value("internal");
    assert!(ruby.find_encoding("internal").is_none());
    assert!(ruby.find_encoding_value(name)?.is_none());
    for err in [
        ruby.find_encindex("internal").err().unwrap(),
        Index::try_convert(name).err().unwrap(),
        RbEncoding::try_convert(name).err().unwrap(),
        Encoding::try_convert(name).unwrap_err(),
    ] {
        assert!(err.is_kind_of(ruby.exception_arg_error()), "{err}");
        assert_eq!(
            err.to_string(),
            "ArgumentError: encoding is not specified - internal"
        );
    }

    ruby.eval::<Value>("Encoding.default_internal = Encoding::UTF_8")?;
    let expected: Encoding = ruby.eval("Encoding.find('internal')")?;
    for index in [ruby.find_encindex("internal")?, Index::try_convert(name)?] {
        assert!(index == Index::from(expected));
        assert_eq!(RbEncoding::from(index).name(), "UTF-8");
    }
    assert_eq!(ruby.find_encoding_value(name)?.unwrap().name(), "UTF-8");
    ruby.eval::<Value>("Encoding.default_internal = nil")?;
    Ok(())
}
