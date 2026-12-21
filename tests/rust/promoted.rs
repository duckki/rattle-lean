// Local: Safe Rust can return a reference with no input lifetimes.
#![forbid(unsafe_code)]

pub fn static_ref() -> &'static bool {
    &true
}

pub fn read() -> bool {
    *static_ref()
}
