// Local: Named result lifetimes of nested borrows on Rust 1.100.1.
#![forbid(unsafe_code)]

pub fn shorten<'a: 'r, 'b: 'a, 'r>(x: &'a mut &'b mut u32) -> &'r mut u32 {
    &mut **x
}

pub fn project<'a: 'r, 'b: 'a, 'r>(x: &'a mut &'b mut (u32, u32)) -> &'r mut u32 {
    &mut (**x).1
}

pub fn shared<'a, 'b: 'a>(x: &'a mut &'b u32) -> &'b u32 {
    *x
}
