// Local: Different destructor effects on return and unwinding in Rust 1.100.1.
#![forbid(unsafe_code)]

pub struct PublishOutcome<'cell, 'value> {
    cell: &'cell mut &'value u8,
    completed: &'value u8,
    panicked: &'value u8,
    fail: bool,
}

impl Drop for PublishOutcome<'_, '_> {
    fn drop(&mut self) {
        if self.fail {
            *self.cell = self.panicked;
            panic!("published before unwinding");
        }
        *self.cell = self.completed;
    }
}

pub fn publish_outcome<'value>(
    cell: &mut &'value u8,
    completed: &'value u8,
    panicked: &'value u8,
    fail: bool,
) {
    let _publish = PublishOutcome {
        cell,
        completed,
        panicked,
        fail,
    };
}

pub struct Mark(u8);

impl Drop for Mark {
    #[inline(never)]
    fn drop(&mut self) {
        self.0 = 0;
    }
}

pub struct Pair(pub Mark, pub Mark);

pub fn drop_pair(_pair: Pair) {}

#[test]
fn published_value_depends_on_exit() {
    let mut cell = &0;
    publish_outcome(&mut cell, &1, &2, false);
    assert_eq!(*cell, 1);

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        publish_outcome(&mut cell, &1, &2, true);
    }));
    assert!(result.is_err());
    assert_eq!(*cell, 2);
}
