// Local: Returning a new exclusive allocation requires no incoming lifetime.
#![forbid(unsafe_code)]

pub fn leak() -> &'static mut u8 {
    Box::leak(Box::new(0))
}
