//! Removal of the inline metadata from the JSON of a report, to compare it
//! with the report on the same items of a properties file.

use serde_json::Value;

/// Removes every `inline` field of `value`, at any depth.
pub fn strip(value: &mut Value) {
    match value {
        Value::Object(map) => {
            map.remove("inline");
            map.values_mut().for_each(strip);
        }
        Value::Array(items) => items.iter_mut().for_each(strip),
        _ => {}
    }
}
