use magnus::{
    Error, Fixnum, Module, Ruby, Value,
    encoding::{Encoding, Index, RbEncoding},
    io::*,
};

#[test]
fn test_io_all() {
    magnus::Ruby::init(|ruby| {
        test_mode_parsers(ruby)?;
        test_encoding_options(ruby)?;
        test_encoding_accessors(ruby)?;
        test_io_extract_modeenc(ruby)
    })
    .unwrap();
}

fn test_mode_parsers(ruby: &Ruby) -> Result<(), Error> {
    let write = FMode::WRITE | FMode::CREATE | FMode::TRUNCATE;
    let append = FMode::WRITE | FMode::CREATE | FMode::APPEND;
    for (mode, bits) in [
        ("r", FMode::READ),
        ("rb", FMode::READ | FMode::BINARY_MODE),
        ("wb", write | FMode::BINARY_MODE),
        ("rt", FMode::READ | FMode::TEXT_MODE),
        ("wx", write | FMode::EXCLUSIVE),
        ("a+", append | FMode::READ),
        ("r:BOM|UTF-8", FMode::READ | FMode::BOM_ENCODING),
    ] {
        assert_eq!(ruby.io_modestr_fmode(mode)?.bits(), bits, "{mode}");
    }

    for (mode, bits) in [
        ("r", FMode::READ),
        ("w", write),
        ("wx", write | FMode::EXCLUSIVE),
        ("a", append),
        ("r+", FMode::READ_WRITE),
        ("r:BOM|UTF-8", FMode::READ),
    ] {
        let flags = ruby.io_modestr_oflags(mode)?;
        assert_eq!(flags.fmode().bits(), bits, "{mode}");
    }
    #[cfg(unix)]
    assert_eq!(ruby.io_modestr_oflags("r")?.bits(), 0);
    for mode in ["invalid", "r\0b"] {
        for err in [
            ruby.io_modestr_fmode(mode).unwrap_err(),
            ruby.io_modestr_oflags(mode).unwrap_err(),
        ] {
            assert!(err.is_kind_of(ruby.exception_arg_error()), "{err}");
        }
    }
    Ok(())
}

fn test_encoding_options(ruby: &Ruby) -> Result<(), Error> {
    let mode = ruby.io_modestr_fmode("rb")?;
    for options in [
        "{}",
        "{invalid: :replace}",
        "{encoding: nil}",
        "{external_encoding: nil}",
    ] {
        let result = ruby.io_extract_encoding_option(ruby.eval(options)?, mode)?;
        assert!(result.is_none(), "{options}");
    }

    let reset = ruby.eval("{internal_encoding: nil}")?;
    let result = ruby.io_extract_encoding_option(reset, mode)?.unwrap();
    assert_eq!(result.mode, mode);
    assert!(result.external_encoding.is_none());
    assert!(result.internal_encoding.is_none());

    for (options, external, internal, bom) in [
        ("{encoding: 'UTF-8'}", "UTF-8", None, false),
        ("{encoding: 'UTF-8:UTF-8'}", "UTF-8", None, false),
        ("{encoding: 'ISO-8859-1:-'}", "ISO-8859-1", None, false),
        (
            "{external_encoding: 'ISO-8859-1', internal_encoding: 'UTF-8'}",
            "ISO-8859-1",
            Some("UTF-8"),
            false,
        ),
        ("{encoding: 'BOM|UTF-8'}", "UTF-8", None, true),
        (
            "{encoding: 'BOM|UTF-8:UTF-8'}",
            "UTF-8",
            Some("UTF-8"),
            true,
        ),
    ] {
        let result = ruby
            .io_extract_encoding_option(ruby.eval(options)?, mode)?
            .unwrap();
        let bits = mode.bits() | if bom { FMode::BOM_ENCODING } else { 0 };
        assert_eq!(result.mode.bits(), bits, "{options}");
        assert_eq!(
            result.external_encoding.unwrap().name(),
            external,
            "{options}"
        );
        assert_eq!(
            result.internal_encoding.as_ref().map(RbEncoding::name),
            internal,
            "{options}"
        );
    }

    for key in ["external_encoding", "internal_encoding"] {
        let unknown = ruby.eval(&format!("{{{key}: 'no-such-encoding'}}"))?;
        let err = ruby
            .io_extract_encoding_option(unknown, mode)
            .err()
            .unwrap();
        assert!(err.is_kind_of(ruby.exception_arg_error()), "{err}");
        assert!(
            err.to_string()
                .contains("unknown encoding name - no-such-encoding")
        );
    }

    // CRuby warns and gives the separate keyword precedence.
    ruby.eval::<Value>(
        r#"
        $VERBOSE = false
        def Warning.warn(message, **)
          $last_warning = message
        end
        "#,
    )?;
    let unknown = ruby.eval("{encoding: 'no-such-encoding'}")?;
    let result = ruby.io_extract_encoding_option(unknown, mode)?.unwrap();
    assert!(result.external_encoding.is_none());
    assert!(result.internal_encoding.is_none());
    let warning: String = ruby.eval("$last_warning")?;
    assert!(
        warning.contains("Unsupported encoding no-such-encoding ignored"),
        "{warning}"
    );

    for name in ["UTF-8", "US-ASCII"] {
        ruby.eval::<Value>("$last_warning = nil")?;
        let conflict = ruby.eval(&format!(
            "{{encoding: 'UTF-8', external_encoding: '{name}'}}"
        ))?;
        let result = ruby.io_extract_encoding_option(conflict, mode)?.unwrap();
        assert_eq!(result.external_encoding.unwrap().name(), name);
        assert!(result.internal_encoding.is_none());
        let warning: String = ruby.eval("$last_warning")?;
        assert!(warning.contains("Ignoring encoding parameter"), "{warning}");
    }
    ruby.eval::<Value>("class << Warning; remove_method :warn; end")?;

    ruby.eval::<Value>("Encoding.default_internal = Encoding::UTF_8")?;
    let options = ruby.eval("{encoding: 'ISO-8859-1'}")?;
    let result = ruby.io_extract_encoding_option(options, mode)?.unwrap();
    assert_eq!(result.external_encoding.unwrap().name(), "ISO-8859-1");
    assert_eq!(result.internal_encoding.unwrap().name(), "UTF-8");
    let reset = ruby.eval("{external_encoding: 'ISO-8859-1', internal_encoding: nil}")?;
    let result = ruby.io_extract_encoding_option(reset, mode)?.unwrap();
    assert_eq!(result.external_encoding.unwrap().name(), "ISO-8859-1");
    assert!(result.internal_encoding.is_none());
    ruby.eval::<Value>("Encoding.default_internal = nil")?;
    Ok(())
}

fn test_encoding_accessors(ruby: &Ruby) -> Result<(), Error> {
    // Supply CRuby's raw fields directly so the tests exercise only the getters.
    let utf8 = Some(Encoding::from(ruby.utf8_encoding()));
    let binary = Some(Encoding::from(ruby.ascii8bit_encoding()));
    let latin1 = Some(Encoding::from(
        ruby.find_encoding_value("ISO-8859-1")?.unwrap(),
    ));
    let default = Some(ruby.enc_default_external());
    for (mode, external, internal, expected_ext, expected_int) in [
        ("r", None, None, default, None),
        ("w", None, None, None, None),
        ("r+", None, None, None, None),
        ("rb", None, binary, binary, None),
        ("wb", None, binary, binary, None),
        ("r:UTF-8", None, utf8, utf8, None),
        ("r:ISO-8859-1:UTF-8", latin1, utf8, latin1, utf8),
        ("r:BOM|UTF-8:UTF-8", utf8, utf8, utf8, utf8),
        ("r", latin1, None, latin1, default),
    ] {
        let encoding = IoEncoding {
            external,
            internal,
            flags: 0,
            options: None,
        };
        let ext = encoding.external_encoding(ruby, ruby.io_modestr_fmode(mode)?);
        let int = encoding.internal_encoding(ruby);
        assert!(
            ext.map(Index::from) == expected_ext.map(Index::from),
            "{mode}: {ext:?}"
        );
        assert!(
            int.map(Index::from) == expected_int.map(Index::from),
            "{mode}: {int:?}"
        );
        assert_eq!(encoding.is_transcoding(), expected_int.is_some(), "{mode}");
    }
    Ok(())
}

fn test_io_extract_modeenc(ruby: &Ruby) -> Result<(), Error> {
    let mut mode = ruby.into_value("a");
    let mut permission = ruby.into_value(ruby.qnil());
    let kwargs = ruby.hash_new();
    kwargs.aset(ruby.to_symbol("encoding"), "GBK:UTF-8")?;
    let (flags, mode, encoding) = ruby.io_extract_modeenc(&mut mode, &mut permission, &kwargs)?;

    let append = ruby
        .class_file()
        .const_get_from::<_, Fixnum>("APPEND")?
        .to_i32()?;
    assert!(flags.contains(append));
    assert!(mode.contains(FMode::APPEND));
    assert!(mode.contains(FMode::WRITE));
    assert!(mode.contains(FMode::CREATE));
    assert!(Index::from(encoding.internal.unwrap()) == ruby.utf8_encindex());
    assert!(Index::from(encoding.external.unwrap()) == ruby.find_encindex("GBK")?);
    Ok(())
}
