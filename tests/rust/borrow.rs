// Local: Rust MIR comparison fixture for tools/check_rust_mir.py.
// Both variants have the same expression. Using x twice requires Copy.
#[cfg(not(double_move))]
pub fn pair<T: Copy>(x: T) -> (T, T) {
    (x, x)
}

#[cfg(double_move)]
pub fn pair<T>(x: T) -> (T, T) {
    (x, x)
}

pub fn reborrow(x: &mut u8) {
    let a = &mut *x;
    #[cfg(not(overlap))]
    {
        *a = 1;
    }
    let b = &mut *x;
    #[cfg(overlap)]
    {
        *a = 1;
    }
    *b = 2;
}

// The binding is immutable. Its referent has two disjoint mutable places.
pub fn split(pair: &mut (u8, u8)) -> (&mut u8, &mut u8) {
    #[cfg(not(same_field))]
    {
        (&mut pair.0, &mut pair.1)
    }
    #[cfg(same_field)]
    {
        (&mut pair.0, &mut pair.0)
    }
}

pub fn swap_fields<T>(pair: (T, T)) -> (T, T) {
    #[cfg(not(moved_field))]
    {
        (pair.1, pair.0)
    }
    #[cfg(moved_field)]
    {
        (pair.1, pair.1)
    }
}

// An implicit mutable reborrow permits reading the next argument.
// An explicit &mut starts the exclusive loan immediately.
#[cfg(reservation)]
pub fn replace(x: &mut u8) -> u8 {
    #[cfg(not(explicit))]
    {
        std::mem::replace(x, *x)
    }
    #[cfg(explicit)]
    {
        std::mem::replace(&mut *x, *x)
    }
}

#[cfg(immutable)]
pub fn immutable(pair: (u8, u8)) {
    let _r = &mut pair.0;
}

// These two branches test the same value. The borrow checker still sees
// a path from the assignment to the use of shared.
#[cfg(conditional)]
pub fn conditional(mut x: u8, c: bool) -> u8 {
    let shared = &x;
    if c {
        x = 0;
    }
    if c {
        x
    } else {
        *shared
    }
}

// Replacing a reference leaves the loan of its old referent intact.
pub fn rebind<'a>(mut x: &'a mut u8, y: &'a mut u8) -> (&'a mut u8, &'a mut u8) {
    let loan = &mut *x;
    #[cfg(not(same_referent))]
    {
        x = y;
    }
    (loan, &mut *x)
}

// Both arms initialize the same immutable binding before the join.
pub fn choose<T: Copy>(c: bool, a: T, b: T) -> T {
    let answer;
    if c {
        answer = a;
    } else {
        #[cfg(not(missing_init))]
        {
            answer = b;
        }
    }
    #[cfg(double_init)]
    {
        answer = b;
    }
    answer
}

// At the join x can refer to either of the first two fields.
pub fn select(pair: &mut (u8, u8, u8), c: bool) -> (&mut u8, &mut u8) {
    let x;
    if c {
        x = &mut pair.0;
    } else {
        x = &mut pair.1;
    }
    #[cfg(not(join_conflict))]
    {
        (x, &mut pair.2)
    }
    #[cfg(join_conflict)]
    {
        (x, &mut pair.0)
    }
}

pub fn read_bool(x: &bool) -> bool {
    *x
}

// Keep both the child and the parent read in the emitted MIR.
pub fn borrow_read(x: &mut bool) -> bool {
    let child = &*x;
    let _first = *child;
    *x
}

pub fn as_shared(x: &mut bool) -> &bool {
    &*x
}

pub fn store_read(x: &mut bool) -> bool {
    *x = true;
    *x
}

pub fn field_write(x: &mut (bool, bool)) -> bool {
    x.1 = true;
    x.0
}

pub fn last_child(x: &mut bool) -> bool {
    let child = &*x;
    #[cfg(late_child)]
    {
        *x = true;
        *child
    }
    #[cfg(not(late_child))]
    {
        let old = *child;
        *x = true;
        old
    }
}

pub fn local(x: bool) -> bool {
    let r = &x;
    *r
}

// The loan of field 1 has to outlive the reborrow through y.
pub fn nested_field(x: &mut (bool, bool)) -> bool {
    let y = &mut x.1;
    let z = &*y;
    #[cfg(late_nested)]
    {
        x.1 = true;
        *z
    }
    #[cfg(not(late_nested))]
    {
        let old = *z;
        x.1 = true;
        old
    }
}

pub fn branch_child(x: &mut bool, c: bool) -> bool {
    let child = &*x;
    if c {
        *child
    } else {
        *x = true;
        #[cfg(late_branch)]
        {
            *child
        }
        #[cfg(not(late_branch))]
        {
            false
        }
    }
}

#[cfg(escape_stack)]
pub fn escape_stack<'a>(x: bool) -> &'a bool {
    &x
}

pub fn two_locals(x: bool, y: bool) -> bool {
    let a = &x;
    let b = &y;
    let _first = *a;
    *b
}

pub fn repeat_if(c: bool) -> bool {
    while c {}
    c
}

pub fn echo(x: bool) -> bool {
    x
}

pub fn forward(x: bool) -> bool {
    echo(x)
}

pub fn return_field(x: &mut (bool, bool)) -> &bool {
    let y = &mut x.1;
    &*y
}

pub fn echo_ref(x: &bool) -> &bool {
    x
}

pub fn forward_ref(x: &bool) -> &bool {
    echo_ref(x)
}

pub fn read_twice(x: &&bool) -> bool {
    **x
}

pub fn peel<'a>(x: &&'a bool) -> &'a bool {
    *x
}

pub fn ref_array<'a>(x: &'a bool, y: &'a bool) -> [&'a bool; 2] {
    [x, y]
}

pub fn wrap_ref(x: &bool) -> Option<&bool> {
    Some(x)
}

pub fn no_ref<'a>() -> Option<&'a bool> {
    None
}

pub fn ok_ref<'a>(x: &'a bool) -> Result<&'a bool, &'a bool> {
    Ok(x)
}

#[cfg(outer_shared)]
pub fn outer_shared(x: &&mut bool) {
    **x = true;
}
