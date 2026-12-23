// Local: Keep both reference-cell exchanges behind explicit call boundaries.
#![forbid(unsafe_code)]

#[inline(never)]
fn replace_impl<'a>(slot: &mut &'a mut u32, incoming: &'a mut u32) -> &'a mut u32 {
    std::mem::replace(slot, incoming)
}

#[inline(never)]
fn swap_impl<'a>(left: &mut &'a mut u32, right: &mut &'a mut u32) {
    std::mem::swap(left, right)
}

pub fn replace_call<'a>(slot: &mut &'a mut u32, incoming: &'a mut u32) -> &'a mut u32 {
    replace_impl(slot, incoming)
}

pub fn swap_call<'a>(left: &mut &'a mut u32, right: &mut &'a mut u32) {
    swap_impl(left, right)
}
