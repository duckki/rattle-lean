// Local: Rust MIR comparison fixture for tools/check_rust_mir.py.
#![forbid(unsafe_code)]

// The tuple's drop glue must call each field's destructor in order.
pub fn discard_pair<T>(_value: (T, T)) {}
