// Local: Generic structural drop glue for the Rust 1.100.1 comparison.
#![forbid(unsafe_code)]

#[path = "discard_pair.rs"]
mod pair;
pub use pair::discard_pair;

pub fn discard_array<T>(_value: [T; 3]) {}
pub fn discard_option<T>(_value: Option<T>) {}
pub fn discard_result<T>(_value: Result<T, T>) {}

// Neither caller has a Drop terminator of its own.
pub fn relay_pair<T>(value: (T, T)) {
    discard_pair(value);
}

pub fn relay_again<T>(value: (T, T)) {
    relay_pair(value);
}
