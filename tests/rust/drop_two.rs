// Local: Same two generic drops under unwind and abort panic strategies.
#![forbid(unsafe_code)]
pub fn drop_two<T>(_a: T, _b: T) {}
