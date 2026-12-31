// Local: Exercise the same RefCell guard contracts with a wider payload.

#![forbid(unsafe_code)]

pub fn set_word_through_guard() {
    let cell = std::cell::RefCell::new(0_u16);

    if let Ok(mut guard) = cell.try_borrow_mut() {
        *guard = 1;
    }
}
