// Local: RefCell tail temporary comparison from the Borrow Calculus evaluation,
// lifetimes/refcell-in-tail-expr.rs in the rustc UI corpus. Compile under both editions.
#![forbid(unsafe_code)]

pub fn set_through_guard() {
    let cell = std::cell::RefCell::new(0_u8);

    if let Ok(mut guard) = cell.try_borrow_mut() {
        *guard = 1;
    }
}
