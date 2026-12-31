// Local: Exercise the RefCell reader count with two shared guards.
#![forbid(unsafe_code)]

pub fn two_readers_then_writer() -> bool {
    let cell = std::cell::RefCell::new(0_u8);
    {
        let _first = cell.borrow();
        {
            let _second = cell.borrow();
            if let Ok(_writer) = cell.try_borrow_mut() {
                return false;
            }
        }
        if let Ok(_writer) = cell.try_borrow_mut() {
            return false;
        }
    }
    if let Ok(_writer) = cell.try_borrow_mut() {
        true
    } else {
        false
    }
}
