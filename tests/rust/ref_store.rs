// Local: Store a reference through a mutable input on every loop iteration.
#![forbid(unsafe_code)]

pub fn ref_store<'a>(
    slot: &mut &'a bool,
    again: bool,
    #[cfg(not(short))] value: &'a bool,
    #[cfg(short)] value: &bool,
) -> &'a bool {
    while again {
        *slot = value;
    }
    *slot
}
