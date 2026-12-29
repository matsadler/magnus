#![cfg(feature = "jiff-zoned")]

use jiff::{
    Timestamp, ZonedDateTime,
    tz::{Offset, TimeZone},
};
use magnus::{
    Error, Ruby, TryConvert, function, rb_assert,
    time::{set_from_jiff_zone, set_to_jiff_zone},
    value::ReprValue,
};

#[test]
fn zoned_conversions() {
    Ruby::init(|ruby| {
        let instant = Timestamp::new(1_654_013_280, 123_456_789).unwrap();
        let new_york = TimeZone::get("America/New_York").unwrap();
        let fixed = |seconds| TimeZone::fixed(Offset::from_seconds(seconds).unwrap());
        let check_offset = |timestamp, zone, seconds| -> Result<(), Error> {
            let time = ruby.into_value(ZonedDateTime::new(timestamp, zone));
            rb_assert!(ruby, "time.utc? == (seconds == 0)", time, seconds);
            rb_assert!(ruby, "time.utc_offset == seconds", time, seconds);
            let result = ZonedDateTime::try_convert(time)?;
            assert_eq!(result.timestamp(), timestamp);
            assert_eq!(result.time_zone(), &fixed(seconds));
            Ok(())
        };

        // Without a converter, use the offset at the instant, including DST.
        check_offset(Timestamp::UNIX_EPOCH, new_york.clone(), -18_000)?;
        check_offset(instant, new_york.clone(), -14_400)?;

        let local = ruby.eval("Time.at(0).tap { |time| def time.zone = 'PST' }")?;
        let time = ruby.eval(
            "module Tokyo
               def self.identifier = 'Asia/Tokyo'
               def self.utc_to_local(time) = time + 32400
               def self.local_to_utc(time) = time - 32400
             end
             Time.at(1654013280, 123456789, :nsec, in: Tokyo)",
        )?;
        for value in [local, time] {
            let error = ZonedDateTime::try_convert(value).unwrap_err();
            assert!(error.is_kind_of(ruby.exception_type_error()));
        }

        set_to_jiff_zone(|zone| {
            let name: String = zone.funcall("identifier", ())?;
            Ok(TimeZone::get(&name).unwrap())
        })
        .unwrap();
        assert!(set_to_jiff_zone(|_| Ok(TimeZone::UTC)).is_err());
        let error = ZonedDateTime::try_convert(local).unwrap_err();
        assert!(error.is_kind_of(ruby.exception_no_method_error()));
        let tokyo = ZonedDateTime::try_convert(time)?;
        assert_eq!(tokyo.time_zone().iana_name(), Some("Asia/Tokyo"));
        rb_assert!(ruby, "tokyo.zone.nil? && tokyo.utc_offset == 32400", tokyo);

        set_from_jiff_zone(|ruby, zone| match zone.iana_name() {
            Some("Asia/Tokyo") => ruby.eval("Tokyo"),
            _ => Err(Error::new(ruby.exception_arg_error(), "unsupported zone")),
        })
        .unwrap();
        assert!(set_from_jiff_zone(|ruby, _| Ok(ruby.qnil().as_value())).is_err());
        ruby.define_global_function("jiff_identity", function!(|time: ZonedDateTime| time, 1))?;
        rb_assert!(
            ruby,
            "result = jiff_identity(time); result == time && result.zone == Tokyo && \
             result.utc_offset == 32400",
            time
        );

        // Callback failure and an invalid Ruby offset both fall back to UTC.
        check_offset(instant, new_york, 0)?;
        check_offset(instant, TimeZone::fixed(Offset::MAX), 0)?;
        for seconds in [0, -86_399, 19_800, 86_399] {
            check_offset(instant, fixed(seconds), seconds)?;
        }
        Ok(())
    })
    .unwrap();
}
