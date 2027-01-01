use magnus::{
    Error, Fixnum, IntoValue, Module, RHash, Ruby, TryConvert, encoding::Index, io::*,
    value::ReprValue,
};

#[test]
fn test_io_all() {
    magnus::Ruby::init(|ruby| {
        test_io_extract_modeenc_extracts_open_flags(ruby)?;
        test_io_extract_modeenc_extracts_fmode_flags(ruby)?;
        test_io_extract_modeenc_extracts_io_encoding(ruby)?;
        Ok(())
    })
    .unwrap();
}

fn run_io_extract_modeenc(
    ruby: &Ruby,
    mode: &str,
    kwargs: RHash,
) -> Result<(OpenFlags, FMode, IoEncoding), Error> {
    let mut mode = ruby.str_new(mode).into_value_with(ruby);
    let mut permission = ruby.qnil().into_value_with(ruby);
    ruby.io_extract_modeenc(&mut mode, &mut permission, &kwargs)
}

fn test_io_extract_modeenc_extracts_open_flags(ruby: &Ruby) -> Result<(), Error> {
    let (open_flags, _, _) = run_io_extract_modeenc(ruby, "a", ruby.hash_new())?;

    let file_class = ruby.class_file();
    let append_flag = file_class.const_get_from::<_, Fixnum>("APPEND")?.to_i32()?;

    assert!(open_flags.contains(append_flag));
    Ok(())
}

fn test_io_extract_modeenc_extracts_fmode_flags(ruby: &Ruby) -> Result<(), Error> {
    let mode = |s| run_io_extract_modeenc(ruby, s, ruby.hash_new()).map(|(_, mode, _)| mode);

    let append = mode("a")?;
    assert!(append.is_append());
    assert!(append.is_writable());
    assert!(append.is_create());
    assert!(!append.is_readable());
    assert!(!append.is_read_write());

    let update = mode("r+")?;
    assert!(update.is_readable());
    assert!(update.is_writable());
    assert!(update.is_read_write());

    let binary = mode("wb")?;
    assert!(binary.is_binary_mode());
    assert!(binary.is_truncate());
    assert!(mode("rt")?.is_text_mode());
    assert!(mode("wx")?.is_exclusive());

    let bom = mode("rb:BOM|UTF-8")?;
    assert!(bom.is_bom_encoding());
    // FMODE_EXTERNAL refers to descriptor ownership, even with an explicit encoding.
    assert!(!bom.is_external_encoding());

    Ok(())
}

fn test_io_extract_modeenc_extracts_io_encoding(ruby: &Ruby) -> Result<(), Error> {
    let kwargs = ruby.hash_new();
    kwargs.aset(ruby.to_symbol("encoding"), "GBK:UTF-8")?;
    let (_, _, io_encoding) = run_io_extract_modeenc(ruby, "a", kwargs)?;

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

#[test]
#[allow(deprecated)]
fn fmode_builders_match_legacy_flags() {
    fn check(flag: u32, set: fn(FMode, bool) -> FMode, is_set: fn(FMode) -> bool) {
        let empty = FMode::empty();
        assert!(!is_set(empty));
        let mode = set(empty, true);
        assert_eq!(mode.bits(), flag);
        assert!(is_set(mode));

        // Exercise the other flags and unknown high bits in both directions.
        let cleared = set(FMode::from_bits(u32::MAX), false);
        assert_eq!(cleared.bits(), !flag);
        assert!(!is_set(cleared));
        assert_eq!(set(cleared, true).bits(), u32::MAX);
    }

    check(FMode::READ, FMode::readable, FMode::is_readable);
    check(FMode::WRITE, FMode::writable, FMode::is_writable);
    check(FMode::READ_WRITE, FMode::read_write, FMode::is_read_write);
    check(
        FMode::BINARY_MODE,
        FMode::binary_mode,
        FMode::is_binary_mode,
    );
    check(FMode::TEXT_MODE, FMode::text_mode, FMode::is_text_mode);
    check(FMode::SYNC, FMode::sync, FMode::is_sync);
    check(FMode::TTY, FMode::tty, FMode::is_tty);
    check(FMode::DUPLEX, FMode::duplex, FMode::is_duplex);
    check(FMode::APPEND, FMode::append, FMode::is_append);
    check(FMode::CREATE, FMode::create, FMode::is_create);
    check(FMode::EXCLUSIVE, FMode::exclusive, FMode::is_exclusive);
    check(FMode::TRUNCATE, FMode::truncate, FMode::is_truncate);
    check(
        FMode::EXTERNAL_ENCODING,
        FMode::external_encoding,
        FMode::is_external_encoding,
    );
    check(
        FMode::BOM_ENCODING,
        FMode::bom_encoding,
        FMode::is_bom_encoding,
    );
}

#[test]
fn fmode_read_write_requires_both_flags() {
    const BOTH: FMode = FMode::empty().read_write(true);
    assert!(BOTH.is_readable());
    assert!(BOTH.is_writable());
    assert!(BOTH.is_read_write());

    let read_only = BOTH.writable(false);
    assert!(read_only.is_readable());
    assert!(!read_only.is_read_write());
    assert_eq!(BOTH.read_write(false), FMode::empty());
}

#[test]
fn fmode_raw_bits_round_trip() {
    assert_eq!(FMode::empty().bits(), 0);
    assert_eq!(FMode::default(), FMode::empty());

    const RAW: u32 = (1 << 31) | rb_sys::FMODE_SYNC;
    const MODE: FMode = FMode::from_bits(RAW);
    let bits: fn(&FMode) -> u32 = FMode::bits;
    assert_eq!(bits(&MODE), RAW);
    assert_eq!(FMode::from(RAW), MODE);
    assert_eq!(u32::from(MODE), RAW);
}

#[test]
#[allow(deprecated)]
fn fmode_legacy_api_matches_any_bit() {
    const MODE: FMode = FMode::new(FMode::READ);
    assert!(MODE.is_readable());
    assert!(MODE.contains(FMode::READ_WRITE));
    assert!(!MODE.is_read_write());

    let updated = MODE.writable(true).binary_mode(true);
    assert!(updated.contains(FMode::READ));
    assert!(updated.contains(FMode::BINARY_MODE));
    assert!(updated.is_read_write());
}
