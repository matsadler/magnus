use magnus::{
    Error, KwArgs, RClass, RHash, RString, Ruby, encoding::Encoding, error::ErrorType, prelude::*,
};

#[test]
fn test_encode_all() {
    Ruby::init(|ruby| {
        test_encode(ruby)?;
        test_encode_with_options(ruby)?;
        Ok(())
    })
    .unwrap();
}

fn exception_class(err: &Error) -> RClass {
    match err.error_type() {
        ErrorType::Exception(exc) => exc.class(),
        other => panic!("expected Ruby exception, got {other:?}"),
    }
}

fn assert_same_exception_class(
    actual: &Error,
    expected: &Error,
    context: &str,
) -> Result<(), Error> {
    let actual_class = exception_class(actual);
    let expected_class = exception_class(expected);
    assert!(
        actual_class.eql(expected_class)?,
        "{context}: expected {}, got {}",
        expected_class.inspect(),
        actual_class.inspect(),
    );
    Ok(())
}

fn test_encode(ruby: &Ruby) -> Result<(), Error> {
    let s = ruby.str_new("café");
    let copy = s.encode(ruby.utf8_encoding())?;
    assert!(!s.funcall::<_, _, bool>("equal?", (copy,))?);
    let latin1 = Encoding::from(ruby.find_encoding("ISO-8859-1").unwrap());
    let encoded = s.encode(latin1)?;
    assert!(encoded.enc_get() == latin1.into());
    assert_eq!(encoded.to_bytes().as_ref(), b"caf\xe9");
    assert_eq!(encoded.encode(ruby.utf8_encindex())?.to_string()?, "café");
    assert_eq!(s.to_string()?, "café");

    let expected_err = s
        .funcall::<_, _, RString>("encode", (ruby.usascii_encoding(),))
        .unwrap_err();
    let actual_err = s.encode(ruby.usascii_encoding()).unwrap_err();
    assert_same_exception_class(&actual_err, &expected_err, "encode café to US-ASCII")?;
    Ok(())
}

fn test_encode_with_options(ruby: &Ruby) -> Result<(), Error> {
    let s = ruby.str_new("café");
    let empty_copy = s.encode_with_options(ruby.utf8_encoding(), ruby.hash_new())?;
    assert_eq!(empty_copy.to_string()?, "café");
    assert!(!s.funcall::<_, _, bool>("equal?", (empty_copy,))?);

    let utf8 = Encoding::from(ruby.utf8_encoding());
    let ascii = Encoding::from(ruby.usascii_encoding());
    for (enc, keywords) in [
        (utf8, "{invalid: :unknown}"),
        (utf8, "{undef: :unknown}"),
        (utf8, "{xml: :unknown}"),
        (utf8, "{newline: :unknown}"),
        (utf8, "{replace: 123}"),
        (utf8, r#"{replace: "\xff".force_encoding("UTF-8")}"#),
        (utf8, "{universal_newline: true, crlf_newline: true}"),
        (ascii, "{fallback: 42}"),
    ] {
        let bad_options: RHash = ruby.eval(keywords)?;
        let expected_err = s
            .funcall::<_, _, RString>("encode", (enc, KwArgs(bad_options)))
            .unwrap_err();
        let actual_err = s.encode_with_options(enc, bad_options).unwrap_err();
        assert_same_exception_class(&actual_err, &expected_err, keywords)?;
    }

    let invalid = ruby.enc_str_new(b"a\xffb", ruby.utf8_encoding());
    let options = ruby.eval("{invalid: :replace, replace: '?'}")?;
    let repaired = invalid.encode_with_options(ruby.utf8_encoding(), options)?;
    assert_eq!(repaired.to_string()?, "a?b");

    let input = ruby.str_new("é & \"\r\nline\nend\r");
    let utf16 = Encoding::from(ruby.find_encoding("UTF-16").unwrap());
    for (enc, keywords) in [
        (utf16, "{newline: :crlf}"),
        (utf8, "{universal_newline: true}"),
        (utf8, "{cr_newline: true}"),
        (utf8, "{crlf_newline: true}"),
        (utf8, "{newline: :lf}"),
        (utf8, "{newline: :crlf, xml: :attr}"),
        (ascii, "{xml: :text}"),
        (
            ascii,
            "{undef: :replace, replace: 'e', newline: :universal}",
        ),
        (ascii, r#"{fallback: {"\u00e9" => 'e'}}"#),
    ] {
        let options: RHash = ruby.eval(keywords)?;
        options.freeze();
        let expected: RString = input.funcall("encode", (enc, KwArgs(options)))?;
        let actual = input.encode_with_options(enc, options)?;
        assert_eq!(actual.to_bytes(), expected.to_bytes(), "{keywords}");
        assert!(actual.enc_get() == expected.enc_get(), "{keywords}");
    }
    Ok(())
}
