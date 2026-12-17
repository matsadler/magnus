use std::{fmt, sync::OnceLock};

use jiff::{Timestamp, ZonedDateTime, tz::TimeZone};

use super::{Offset, jiff_timespec};
use crate::{
    Error, IntoValue, Ruby, TryConvert, Value,
    error::IntoError,
    value::{LazyId, ReprValue},
};

type ToJiffZone = fn(Value) -> Result<TimeZone, Error>;
type FromJiffZone = fn(&Ruby, TimeZone) -> Result<Value, Error>;

static TO_JIFF_ZONE: OnceLock<ToJiffZone> = OnceLock::new();
static FROM_JIFF_ZONE: OnceLock<FromJiffZone> = OnceLock::new();

/// Returned when [`set_to_jiff_zone`] has already been called.
#[derive(Debug)]
pub struct SetToZoneError;

impl fmt::Display for SetToZoneError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Ruby to Jiff timezone converter already set")
    }
}

impl std::error::Error for SetToZoneError {}

/// Returned when [`set_from_jiff_zone`] has already been called.
#[derive(Debug)]
pub struct SetFromZoneError;

impl fmt::Display for SetFromZoneError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Jiff to Ruby timezone converter already set")
    }
}

impl std::error::Error for SetFromZoneError {}

/// Sets the converter from `Time#zone` objects and abbreviations to Jiff timezones.
/// Each linked copy of Magnus accepts one converter. Without it, only UTC
/// and fixed offsets convert successfully. Other zones raise `TypeError`.
pub fn set_to_jiff_zone(convert: ToJiffZone) -> Result<(), SetToZoneError> {
    TO_JIFF_ZONE.set(convert).map_err(|_| SetToZoneError)
}

/// Sets the converter from Jiff timezones to `Time#getlocal` arguments.
/// Each linked copy of Magnus accepts one converter. UTC and fixed offsets
/// bypass it. Other zones default to the offset at the converted instant.
pub fn set_from_jiff_zone(convert: FromJiffZone) -> Result<(), SetFromZoneError> {
    FROM_JIFF_ZONE.set(convert).map_err(|_| SetFromZoneError)
}

#[cfg_attr(docsrs, doc(cfg(feature = "jiff-zoned")))]
impl TryConvert for ZonedDateTime {
    fn try_convert(value: Value) -> Result<Self, Error> {
        static UTC: LazyId = LazyId::new("utc?");
        static ZONE: LazyId = LazyId::new("zone");
        static UTC_OFFSET: LazyId = LazyId::new("utc_offset");

        let timestamp = Timestamp::try_convert(value)?;
        let ruby = Ruby::get_with(value);
        let timezone = if value.funcall(*UTC, ())? {
            TimeZone::UTC
        } else if let Some(zone) = value.funcall(*ZONE, ())? {
            let convert = TO_JIFF_ZONE.get().ok_or_else(|| {
                Error::new(
                    ruby.exception_type_error(),
                    "no Ruby to Jiff timezone converter set",
                )
            })?;
            convert(zone)?
        } else {
            let seconds = value.funcall(*UTC_OFFSET, ())?;
            let offset = jiff::tz::Offset::from_seconds(seconds)
                .map_err(|err| Error::new(ruby.exception_range_error(), err.to_string()))?;
            TimeZone::fixed(offset)
        };
        Ok(Self::new(timestamp, timezone))
    }
}

#[cfg_attr(docsrs, doc(cfg(feature = "jiff-zoned")))]
impl IntoValue for ZonedDateTime {
    fn into_value_with(self, ruby: &Ruby) -> Value {
        static GETLOCAL: LazyId = LazyId::new("getlocal");

        let timestamp = self.timestamp();
        let zone = self.time_zone();
        if zone == &TimeZone::UTC {
            return ruby.into_value(timestamp);
        }
        let offset = self.offset();
        let result = if zone == &TimeZone::fixed(offset) {
            Offset::from_secs(offset.seconds())
                .map_err(|err| err.into_error(ruby))
                .and_then(|offset| ruby.time_timespec_new(jiff_timespec(timestamp), offset))
        } else {
            let argument = match FROM_JIFF_ZONE.get() {
                Some(convert) => convert(ruby, zone.clone()),
                None => Ok(ruby.into_value(offset.to_string())),
            };
            argument.and_then(|zone| ruby.into_value(timestamp).funcall(*GETLOCAL, (zone,)))
        };
        match result {
            Ok(time) => time.as_value(),
            Err(err) => {
                let message = format!("could not convert Jiff timezone ({err}), using UTC");
                let _ = ruby.warning(&message.replace('\0', "\\0"));
                ruby.into_value(timestamp)
            }
        }
    }
}
