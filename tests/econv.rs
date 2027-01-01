use magnus::{
    Error, ExceptionClass, KwArgs, Ruby,
    encoding::{
        ConvertOpts, ConvertStatus, ConverterOpts, Encoding, EncodingCapable, Index, Invalid,
        Newline, Undef, Xml,
    },
    kwargs,
    rb_sys::AsRawValue,
    value::ReprValue,
};

#[test]
fn test_econv_all() {
    Ruby::init(|ruby| {
        test_opts_builders();
        test_resolved_encodings(ruby)?;
        test_decorator_only(ruby)?;
        test_decorator_insert_output(ruby)?;
        test_open_errors(ruby)?;
        test_streaming_and_small_buffers(ruby)?;
        test_after_output_and_empty_buffers(ruby)?;
        test_append(ruby)?;
        test_append_streaming(ruby)?;
        test_append_xml(ruby)?;
        test_append_errors(ruby)?;
        test_append_rejects_after_output(ruby)?;
        test_error_inspection_and_insert_output(ruby)?;
        test_putback(ruby)?;
        test_decorators_replacement_and_binmode(ruby)?;
        test_prepare_options_and_open_opts(ruby)?;
        test_streaming_fallback(ruby)?;
        test_static_queries(ruby)?;
        Ok(())
    })
    .unwrap();
}

fn test_opts_builders() {
    let opts = ConverterOpts::new()
        .invalid(Invalid::Replace)
        .undef(Undef::Replace)
        .newline(Newline::CrLf)
        .newline(Newline::Universal)
        .xml(Xml::Attr);

    assert!(opts.is_invalid_replace());
    assert!(opts.is_undef_replace());
    assert!(!opts.is_undef_hex_charref());
    assert!(opts.is_universal_newline());
    assert!(!opts.is_crlf_newline());
    assert!(opts.is_xml_attr_content());
    assert!(opts.is_xml_attr_quote());
    assert!(!opts.is_xml_text());

    let cleared = opts
        .invalid(Invalid::Raise)
        .undef(Undef::HexCharref)
        .newline(Newline::None)
        .xml(Xml::Text);
    assert!(!cleared.is_invalid_replace());
    assert!(cleared.is_undef_hex_charref());
    assert!(!cleared.is_universal_newline());
    assert!(!cleared.is_crlf_newline());
    assert!(cleared.is_xml_text());
    assert!(!cleared.is_xml_attr_content());

    let roundtrip = ConverterOpts::from_bits(opts.bits());
    assert_eq!(roundtrip, opts);
    assert_eq!(i32::from(opts), opts.bits());

    let copts = ConvertOpts::new().partial_input().after_output();
    assert!(copts.is_partial_input());
    assert!(copts.is_after_output());
    assert_eq!(ConvertOpts::from_bits(copts.bits()), copts);
}

fn test_resolved_encodings(ruby: &Ruby) -> Result<(), Error> {
    let utf8_enc: Encoding = ruby.utf8_encoding().into();
    let utf8_idx: Index = ruby.utf8_encindex();
    let utf16 = ruby.find_encindex("UTF-16BE")?;

    for mut ec in [
        ruby.econv_open(ruby.utf8_encoding(), utf16, ConverterOpts::new())?,
        ruby.econv_open(utf8_enc, utf16, ConverterOpts::new())?,
        ruby.econv_open(
            utf8_idx,
            ruby.find_encindex("UCS-2BE")?,
            ConverterOpts::new(),
        )?,
    ] {
        let mut dst = [0u8; 8];
        let out = ec.convert(b"ab", &mut dst, ConvertOpts::new())?;
        assert_eq!(out.status, ConvertStatus::Finished);
        assert_eq!(out.read, 2);
        assert_eq!(&dst[..out.written], b"\x00a\x00b");
    }

    Ok(())
}

fn test_decorator_only(ruby: &Ruby) -> Result<(), Error> {
    let mut named = ruby.econv_open_decorator(ConverterOpts::new())?;
    named.decorate_at_last("xml_text_escape")?;
    let mut dst = [0u8; 32];
    for mut ec in [
        ruby.econv_open_decorator(ConverterOpts::new().xml(Xml::Text))?,
        named,
    ] {
        let out = ec.convert("é<&".as_bytes(), &mut dst, ConvertOpts::new())?;
        assert_eq!(out.status, ConvertStatus::Finished);
        assert_eq!(&dst[..out.written], "é&lt;&amp;".as_bytes());
    }

    let mut dec = ruby.econv_open_decorator(ConverterOpts::new().newline(Newline::Universal))?;
    let out = dec.convert(b"a\r\nb\rc", &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"a\nb\nc");

    Ok(())
}

fn test_decorator_insert_output(ruby: &Ruby) -> Result<(), Error> {
    for opts in [ConverterOpts::new(), ConverterOpts::new().xml(Xml::Text)] {
        let mut ec = ruby.econv_open_decorator(opts)?;
        assert_eq!(ec.encoding_to_insert_output(), None);
        ec.insert_output(b"", ruby.utf8_encoding())?;
        let err = ec
            .insert_output(b"hello", ruby.utf8_encoding())
            .unwrap_err();
        assert!(err.is_kind_of(ruby.exception_arg_error()));
        assert!(err.to_string().contains("decorator-only"));

        // Neither insert should start conversion or prevent adding decorators.
        ec.decorate_at_last("universal_newline")?;
        let mut dst = [0u8; 8];
        let out = ec.convert(b"a\r\nb", &mut dst, ConvertOpts::new())?;
        assert_eq!(out.status, ConvertStatus::Finished);
        assert_eq!(&dst[..out.written], b"a\nb");
    }
    Ok(())
}

fn test_open_errors(ruby: &Ruby) -> Result<(), Error> {
    // CRuby has no transcoder between identical encodings.
    let err = ruby
        .econv_open(
            ruby.utf8_encoding(),
            ruby.utf8_encoding(),
            ConverterOpts::new(),
        )
        .unwrap_err();
    assert!(err.is_kind_of(ruby.exception_encoding_error()));

    let mut dec = ruby.econv_open_decorator(ConverterOpts::new())?;
    let nul_err = dec.decorate_at_last("xml\0_text_escape").unwrap_err();
    assert!(nul_err.is_kind_of(ruby.exception_arg_error()));

    // Arbitrary frozen hash with non-String :replace must return TypeError
    // rather than violating CRuby's internal RSTRING_PTR assumption.
    let KwArgs(bad_frozen) = kwargs!(ruby, "replace" => 123);
    bad_frozen.freeze();
    let bad_err = ruby
        .econv_open_opts(
            ruby.utf8_encoding(),
            ruby.usascii_encoding(),
            ConverterOpts::new(),
            Some(bad_frozen),
        )
        .unwrap_err();
    assert!(bad_err.is_kind_of(ruby.exception_type_error()));

    // Unfrozen hash with valid :replace is normalized safely.
    let KwArgs(unfrozen) = kwargs!(ruby, "replace" => "?");
    let mut ec = ruby.econv_open_opts(
        ruby.utf8_encoding(),
        ruby.usascii_encoding(),
        ConverterOpts::new(),
        Some(unfrozen),
    )?;
    let mut dst = [0u8; 16];
    let out = ec.convert("a🦀b".as_bytes(), &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"a?b");

    Ok(())
}

fn test_streaming_and_small_buffers(ruby: &Ruby) -> Result<(), Error> {
    let mut ec = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.find_encindex("UTF-16BE")?,
        ConverterOpts::new(),
    )?;
    let crab = "🦀".as_bytes(); // 4 bytes in UTF-8
    let mut dst = [0u8; 16];
    let mut acc = Vec::new();

    // Feed first 2 bytes with partial_input: converter buffers incomplete char.
    let out1 = ec.convert(&crab[..2], &mut dst, ConvertOpts::new().partial_input())?;
    assert_eq!(out1.status, ConvertStatus::SourceBufferEmpty);
    assert_eq!(out1.read, 2);
    assert_eq!(out1.written, 0);

    // Feed remaining 2 bytes with small 2-byte output buffer (UTF-16BE surrogate pair = 4 bytes).
    let mut rem = &crab[2..];
    let mut tiny = [0u8; 2];
    loop {
        let out = ec.convert(rem, &mut tiny, ConvertOpts::new())?;
        rem = &rem[out.read..];
        acc.extend_from_slice(&tiny[..out.written]);
        match out.status {
            ConvertStatus::DestinationBufferFull => continue,
            ConvertStatus::Finished => break,
            other => panic!("unexpected status: {other:?}"),
        }
    }
    assert_eq!(acc, [0xD8, 0x3E, 0xDD, 0x80]);

    // Once Finished, a converter with transcoders stays finished and consumes nothing.
    let after = ec.convert(b"more", &mut dst, ConvertOpts::new())?;
    assert_eq!(after.status, ConvertStatus::Finished);
    assert_eq!(after.read, 0);
    assert_eq!(after.written, 0);

    ec.close();

    // An empty decorator pipeline passes through subsequent inputs.
    let mut noop = ruby.econv_open_decorator(ConverterOpts::new())?;
    for input in [b"abc", b"def"] {
        let out = noop.convert(input, &mut dst, ConvertOpts::new())?;
        assert_eq!(out.status, ConvertStatus::Finished);
        assert_eq!(&dst[..out.written], input);
    }

    Ok(())
}

fn test_after_output_and_empty_buffers(ruby: &Ruby) -> Result<(), Error> {
    let mut ec = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.find_encindex("UTF-16BE")?,
        ConverterOpts::new(),
    )?;
    let mut dst = [0u8; 16];

    let out = ec.convert(
        b"ab",
        &mut dst,
        ConvertOpts::new().partial_input().after_output(),
    )?;
    assert!(matches!(
        out.status,
        ConvertStatus::AfterOutput | ConvertStatus::SourceBufferEmpty
    ));
    assert!(out.written > 0);

    // Empty destination buffer triggers DestinationBufferFull when input remains.
    let mut ec2 = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.find_encindex("UTF-16BE")?,
        ConverterOpts::new(),
    )?;
    let out_empty = ec2.convert(b"a", &mut [], ConvertOpts::new())?;
    assert_eq!(out_empty.status, ConvertStatus::DestinationBufferFull);
    assert_eq!(out_empty.written, 0);

    Ok(())
}

fn test_append(ruby: &Ruby) -> Result<(), Error> {
    let mut ec = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.find_encindex("UTF-16BE")?,
        ConverterOpts::new(),
    )?;
    let dst = ruby.str_from_slice(b"prefix");
    let result = ec.append("é".as_bytes(), dst, ConvertOpts::new())?;
    assert_eq!(result.as_raw(), dst.as_raw());
    assert_eq!(dst.to_bytes().as_ref(), b"prefix\x00\xE9");
    assert!(dst.enc_get() == ruby.ascii8bit_encindex());
    Ok(())
}

fn test_append_streaming(ruby: &Ruby) -> Result<(), Error> {
    let mut ec = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.find_encindex("UTF-32BE")?,
        ConverterOpts::new(),
    )?;
    let dst = ruby.str_new("");
    let partial = ConvertOpts::new().partial_input();
    let crab = "🦀".as_bytes();
    ec.append(&crab[..2], dst, partial)?;
    assert!(dst.is_empty());
    ec.append(&crab[2..], dst, partial)?;
    assert_eq!(dst.to_bytes().as_ref(), b"\x00\x01\xF9\x80");

    // Force growth beyond the initial capacity of the Ruby string.
    ec.append(&[b'a'; 256], dst, partial)?;
    ec.append(&[], dst, ConvertOpts::new())?;
    let mut expected = b"\x00\x01\xF9\x80".to_vec();
    expected.extend(b"\x00\x00\x00a".repeat(256));
    assert_eq!(dst.to_bytes(), expected);
    Ok(())
}

fn test_append_xml(ruby: &Ruby) -> Result<(), Error> {
    let partial = ConvertOpts::new().partial_input();
    for (mode, first, second, flushed) in [
        (Xml::Text, "&lt;", "&lt;&amp;", "&lt;&amp;"),
        (Xml::Attr, "\"&lt;", "\"&lt;&amp;", "\"&lt;&amp;\""),
    ] {
        let mut ec = ruby.econv_open_decorator(ConverterOpts::new().xml(mode))?;
        let dst = ruby.str_new("");
        ec.append(b"<", dst, partial)?;
        assert_eq!(dst.to_string()?, first);
        ec.append(b"&", dst, partial)?;
        assert_eq!(dst.to_string()?, second);
        ec.append(&[], dst, ConvertOpts::new())?;
        assert_eq!(dst.to_string()?, flushed);
    }
    Ok(())
}

fn test_append_errors(ruby: &Ruby) -> Result<(), Error> {
    let open = || {
        ruby.econv_open(
            ruby.utf8_encoding(),
            ruby.usascii_encoding(),
            ConverterOpts::new(),
        )
    };
    let frozen = ruby.str_new("prefix");
    frozen.freeze();
    let err = open()?
        .append(b"a", frozen, ConvertOpts::new())
        .unwrap_err();
    assert!(err.is_kind_of(ruby.exception_frozen_error()));

    let invalid: ExceptionClass = ruby.eval("Encoding::InvalidByteSequenceError")?;
    let undefined: ExceptionClass = ruby.eval("Encoding::UndefinedConversionError")?;
    for (input, class) in [
        (b"a\xFFb".as_slice(), invalid),
        ("aéb".as_bytes(), undefined),
    ] {
        let dst = ruby.str_new("prefix");
        let err = open()?.append(input, dst, ConvertOpts::new()).unwrap_err();
        assert!(err.is_kind_of(class));
        // Conversion errors do not roll back bytes already appended.
        assert_eq!(dst.to_string()?, "prefixa");
    }

    let mut ec = open()?;
    let dst = ruby.str_new("");
    ec.append(b"\xC3", dst, ConvertOpts::new().partial_input())?;
    let err = ec.append(&[], dst, ConvertOpts::new()).unwrap_err();
    assert!(err.is_kind_of(invalid));
    assert!(dst.is_empty());
    Ok(())
}

fn test_append_rejects_after_output(ruby: &Ruby) -> Result<(), Error> {
    let mut ec = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.find_encindex("UTF-16BE")?,
        ConverterOpts::new(),
    )?;
    let dst = ruby.str_new("prefix");
    ec.append(b"\xC3", dst, ConvertOpts::new().partial_input())?;
    let err = ec
        .append(b"\xA9x", dst, ConvertOpts::new().after_output())
        .unwrap_err();
    assert!(err.is_kind_of(ruby.exception_arg_error()));
    assert_eq!(dst.to_string()?, "prefix");

    // The buffered lead byte is still available when we retry.
    ec.append(b"\xA9x", dst, ConvertOpts::new())?;
    assert_eq!(dst.to_bytes().as_ref(), b"prefix\x00\xE9\x00x");
    Ok(())
}

fn test_error_inspection_and_insert_output(ruby: &Ruby) -> Result<(), Error> {
    // 1. Undefined conversion + manual recovery via insert_output.
    let ascii = ruby.find_encindex("ASCII")?;
    let mut ec = ruby.econv_open(ruby.utf8_encoding(), ascii, ConverterOpts::new())?;

    assert!(ec.check_error().is_ok());
    assert!(ec.make_exception()?.is_none());

    let mut src = "aé b".as_bytes();
    let mut result = Vec::new();
    let mut buf = [0u8; 16];

    loop {
        let out = ec.convert(src, &mut buf, ConvertOpts::new())?;
        src = &src[out.read..];
        result.extend_from_slice(&buf[..out.written]);
        match out.status {
            ConvertStatus::UndefinedConversion => {
                assert!(ec.check_error().is_err());
                let exc = ec.make_exception()?.expect("expected exception");
                assert!(exc.is_kind_of(ruby.exception_encoding_error()));
                let msg = exc.to_string();
                assert!(
                    msg.contains("UTF-8") && msg.contains("US-ASCII"),
                    "unexpected exception message: {msg}"
                );
                let ins_enc = ec.encoding_to_insert_output().expect("expected encoding");
                assert!(!ins_enc.is_empty());
                ec.insert_output(b"[?]", ascii)?;
            }
            ConvertStatus::Finished => break,
            other => panic!("unexpected status: {other:?}"),
        }
    }
    assert_eq!(result, b"a[?] b");

    // 2. Incomplete input when partial_input is NOT set.
    let mut ec_inc = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.find_encindex("UTF-16BE")?,
        ConverterOpts::new(),
    )?;
    let out = ec_inc.convert(&[0xC3], &mut buf, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::IncompleteInput);
    assert!(ec_inc.check_error().is_err());

    Ok(())
}

fn test_putback(ruby: &Ruby) -> Result<(), Error> {
    // EUC-JP lead byte 0xA4 followed by ASCII 'a' (0x61): invalid sequence,
    // and 'a' is buffered as read-ahead and can be put back.
    let mut ec = ruby.econv_open(
        ruby.find_encindex("EUC-JP")?,
        ruby.utf8_encoding(),
        ConverterOpts::new(),
    )?;
    let mut dst = [0u8; 16];
    let out = ec.convert(b"\xA4a", &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::InvalidByteSequence);
    assert_eq!(ec.putbackable(), 1);

    let mut back = [0u8; 4];
    let n = ec.putback(&mut back);
    assert_eq!(n, 1);
    assert_eq!(&back[..n], b"a");
    assert_eq!(ec.putbackable(), 0);

    Ok(())
}

fn test_decorators_replacement_and_binmode(ruby: &Ruby) -> Result<(), Error> {
    let mut ec = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.usascii_encoding(),
        ConverterOpts::new().undef(Undef::Replace),
    )?;
    ec.set_replacement(b"!", ruby.find_encindex("ASCII")?)?;
    let mut dst = [0u8; 16];
    let out = ec.convert("a🦀b".as_bytes(), &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"a!b");

    // XML text + hex charref.
    let mut ec_xml = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.usascii_encoding(),
        ConverterOpts::new().xml(Xml::Text).undef(Undef::HexCharref),
    )?;
    let mut dst = [0u8; 32];
    let out = ec_xml.convert("a<&é".as_bytes(), &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"a&lt;&amp;&#xE9;");

    // decorate_at_first / decorate_at_last.
    let mut ec_dec = ruby.econv_open(
        ruby.utf8_encoding(),
        ruby.usascii_encoding(),
        ConverterOpts::new(),
    )?;
    ec_dec.decorate_at_first("universal_newline")?;
    ec_dec.decorate_at_last("crlf_newline")?;
    let out = ec_dec.convert(b"a\rb\nc", &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"a\r\nb\r\nc");

    // binmode removes manually added decorators only when they match the
    // newline mode selected at open time.
    for (mode, expected) in [
        (Newline::Universal, b"a\r\nb".as_slice()),
        (Newline::None, b"a\nb".as_slice()),
    ] {
        let opts = ConverterOpts::new().newline(mode);
        let mut ec = ruby.econv_open(ruby.utf8_encoding(), ruby.usascii_encoding(), opts)?;
        ec.decorate_at_first("universal_newline")?;
        ec.binmode();
        let out = ec.convert(b"a\r\nb", &mut dst, ConvertOpts::new())?;
        assert_eq!(out.status, ConvertStatus::Finished);
        assert_eq!(&dst[..out.written], expected, "{mode:?}");
    }

    Ok(())
}

fn test_prepare_options_and_open_opts(ruby: &Ruby) -> Result<(), Error> {
    let replace = ruby.to_symbol("replace");
    let KwArgs(hash) = kwargs!(
        ruby,
        "invalid" => replace,
        "undef" => replace,
        "replace" => "*"
    );

    let (opts, ecopts) = ruby.econv_prepare_options(hash, ConverterOpts::new())?;
    assert!(opts.is_invalid_replace());
    assert!(opts.is_undef_replace());
    assert!(ecopts.is_some());

    let mut ec =
        ruby.econv_open_opts(ruby.utf8_encoding(), ruby.usascii_encoding(), opts, ecopts)?;
    let mut dst = [0u8; 16];
    let out = ec.convert(b"x\xFFy", &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"x*y");

    // Without a custom replacement, CRuby only needs the flags.
    let KwArgs(hash) = kwargs!(ruby, "invalid" => replace);
    let (opts, ecopts) = ruby.econv_prepare_options(hash, ConverterOpts::new())?;
    assert!(ecopts.is_none());
    let mut ec = ruby.econv_open(ruby.utf8_encoding(), ruby.usascii_encoding(), opts)?;
    let out = ec.convert(b"x\xFFy", &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"x?y");

    Ok(())
}

fn test_streaming_fallback(ruby: &Ruby) -> Result<(), Error> {
    let fallback = ruby.hash_from_iter([("🦀", "?")]);
    let KwArgs(hash) = kwargs!(ruby, "fallback" => fallback);
    let (opts, prepared) = ruby.econv_prepare_options(hash, ConverterOpts::new())?;
    assert!(prepared.is_some());

    let mut ec = ruby.econv_open_opts(
        ruby.utf8_encoding(),
        ruby.usascii_encoding(),
        opts,
        prepared,
    )?;
    let mut dst = [0u8; 8];
    let out = ec.convert("🦀".as_bytes(), &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::UndefinedConversion);
    assert_eq!(out.written, 0);
    Ok(())
}

fn test_static_queries(ruby: &Ruby) -> Result<(), Error> {
    let utf16 = ruby.find_encindex("UCS-2BE")?;
    assert!(ruby.econv_has_convpath(ruby.utf8_encoding(), utf16)?);
    assert!(ruby.econv_has_convpath(ruby.utf8_encoding(), ruby.find_encindex("ASCII")?)?);
    assert!(!ruby.econv_has_convpath(ruby.utf8_encoding(), ruby.utf8_encoding())?);

    let compat = ruby.econv_asciicompat_encoding(utf16)?.unwrap();
    assert_eq!(compat.name(), "UTF-8");
    assert!(
        ruby.econv_asciicompat_encoding(ruby.utf8_encoding())?
            .is_none()
    );

    Ok(())
}
