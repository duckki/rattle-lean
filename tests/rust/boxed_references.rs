// Local: Named result lifetimes for a borrowed Box containing a mutable reference.
#![forbid(unsafe_code)]

pub fn borrow_field<'a: 'r, 'b: 'a, 'r>(x: &'a mut Box<(&'b mut u32, u32)>) -> &'r mut &'b mut u32 {
    &mut x.0
}
