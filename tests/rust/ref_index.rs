// Local: Dynamic selection must account for both Rust input references.
#![forbid(unsafe_code)]

pub fn ref_index(values: [&bool; 2], i: usize) -> &bool {
    values[i]
}
