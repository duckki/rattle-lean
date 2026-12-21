// Local: Rust MIR comparison fixture for tools/check_rust_mir.py.
#![forbid(unsafe_code)]

// The destructor of T may have effects even though the body is empty.
pub fn discard<T>(_value: T) {}
