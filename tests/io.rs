use magnus::{
    Error, Fixnum, IntoValue, KwArgs, Module, Ruby, TryConvert,
    encoding::{ConvertOpts, ConvertStatus, Index, Newline},
    io::*,
    kwargs,
    value::ReprValue,
};

#[test]
fn test_io_all() {
    magnus::Ruby::init(|ruby| {
        test_io_extract_modeenc_extracts_open_flags(ruby)?;
        test_io_extract_modeenc_extracts_fmode_flags(ruby)?;
        test_io_extract_modeenc_extracts_io_encoding(ruby)?;
        test_io_encoding_flags_with_converter(ruby)?;
        Ok(())
    })
    .unwrap();
}

fn run_io_extract_modeenc(
    ruby: &Ruby,
    mode: &str,
) -> Result<(OpenFlags, FMode, IoEncoding), Error> {
    let mut mode = ruby.str_new(mode).into_value_with(ruby);
    let mut permission = ruby.qnil().into_value_with(ruby);
    let kwargs = ruby.hash_new();
    let _ = kwargs.aset(ruby.to_symbol("encoding"), "GBK:UTF-8"); // follows "extern:intern". read more on `IO::new`
    ruby.io_extract_modeenc(&mut mode, &mut permission, &kwargs)
}

fn test_io_extract_modeenc_extracts_open_flags(ruby: &Ruby) -> Result<(), Error> {
    let (open_flags, _, _) = run_io_extract_modeenc(ruby, "a")?;

    let file_class = ruby.class_file();
    let append_flag = file_class.const_get_from::<_, Fixnum>("APPEND")?.to_i32()?;

    assert!(open_flags.contains(append_flag));
    Ok(())
}

fn test_io_extract_modeenc_extracts_fmode_flags(ruby: &Ruby) -> Result<(), Error> {
    let (_, fmode_flags, _) = run_io_extract_modeenc(ruby, "a")?;

    assert!(fmode_flags.contains(FMode::APPEND));
    assert!(fmode_flags.contains(FMode::READ_WRITE));
    assert!(fmode_flags.contains(FMode::CREATE));

    Ok(())
}

fn test_io_extract_modeenc_extracts_io_encoding(ruby: &Ruby) -> Result<(), Error> {
    let (_, _, io_encoding) = run_io_extract_modeenc(ruby, "a")?;

    assert!(io_encoding.internal.is_some());
    assert!(io_encoding.external.is_some());

    let internal_index = Index::from(io_encoding.internal.unwrap());
    let external_index = Index::from(io_encoding.external.unwrap());
    let utf_8 = ruby.utf8_encindex();
    let gbk = Index::try_convert(ruby.str_new("GBK").as_value())?;

    assert!(internal_index == utf_8, "Internal encoding is not UTF-8");
    assert!(external_index == gbk, "External encoding is not GBK");

    Ok(())
}

fn test_io_encoding_flags_with_converter(ruby: &Ruby) -> Result<(), Error> {
    let mut mode = ruby.into_value("r+");
    let mut permission = ruby.qnil().as_value();
    let KwArgs(kwargs) = kwargs!(
        ruby,
        "encoding" => "UTF-8:US-ASCII",
        "universal_newline" => true,
        "crlf_newline" => true,
        "undef" => ruby.to_symbol("replace"),
        "replace" => "?"
    );

    let (_, _, io_encoding) = ruby.io_extract_modeenc(&mut mode, &mut permission, &kwargs)?;
    let opts = io_encoding.converter_opts();
    assert_eq!(opts.bits(), io_encoding.flags);
    assert!(opts.is_universal_newline());
    assert!(opts.is_crlf_newline());
    assert!(opts.is_undef_replace());

    let external = io_encoding.external.unwrap();
    let internal = io_encoding.internal.unwrap();
    let err = ruby
        .econv_open_opts(external, internal, opts, io_encoding.options)
        .unwrap_err();
    assert!(err.is_kind_of(ruby.exception_encoding_error()));

    let mut reader = ruby.econv_open_opts(
        external,
        internal,
        opts.newline(Newline::Universal),
        io_encoding.options,
    )?;
    let mut dst = [0u8; 32];
    let out = reader.convert("hi\r\n🦀".as_bytes(), &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"hi\n?");

    let mut writer = ruby.econv_open_opts(
        internal,
        external,
        opts.newline(Newline::CrLf),
        io_encoding.options,
    )?;
    let out = writer.convert(b"hi\n", &mut dst, ConvertOpts::new())?;
    assert_eq!(out.status, ConvertStatus::Finished);
    assert_eq!(&dst[..out.written], b"hi\r\n");

    Ok(())
}
