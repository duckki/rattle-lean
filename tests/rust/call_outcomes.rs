// Local: Borrowed results, diverging calls, cleanup and destructor effects.
#![forbid(unsafe_code)]

#[inline(never)]
pub fn choose(value: &u8, keep: bool) -> Option<&u8> {
    if keep {
        Some(value)
    } else {
        None
    }
}

pub fn forward(value: &u8, keep: bool) -> Option<&u8> {
    choose(value, keep)
}

#[inline(never)]
pub fn stop(value: &u8) -> ! {
    if *value == 0 {
        panic!("stop");
    }
    loop {}
}

pub fn terminal(value: &u8) -> ! {
    stop(value)
}

pub struct Publish<'cell, 'value> {
    cell: &'cell mut &'value u8,
    value: &'value u8,
}

impl Drop for Publish<'_, '_> {
    fn drop(&mut self) {
        *self.cell = self.value;
    }
}

pub fn publish_on_drop<'value>(cell: &mut &'value u8, value: &'value u8) {
    let _publish = Publish { cell, value };
}

#[inline(never)]
pub fn publish_then_check<'value>(cell: &mut &'value u8, value: &'value u8, fail: bool) {
    *cell = value;
    if fail {
        panic!("published");
    }
}

struct Cleanup(bool);

impl Drop for Cleanup {
    #[inline(never)]
    fn drop(&mut self) {
        self.0 = false;
    }
}

pub fn with_cleanup<'value>(cell: &mut &'value u8, value: &'value u8, fail: bool) {
    let _cleanup = Cleanup(fail);
    publish_then_check(cell, value, fail);
}

pub fn publish_forward<'value>(cell: &mut &'value u8, value: &'value u8, fail: bool) {
    publish_then_check(cell, value, fail);
}
