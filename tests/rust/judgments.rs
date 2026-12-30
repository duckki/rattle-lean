// Local: Regenerate small imported MIRs for the judgment tactics.
pub fn id(x: i32) -> i32 {
    x
}
pub fn constant() -> u32 {
    22
}
pub fn load(x: &i32) -> i32 {
    *x
}
pub fn generic<T>(x: T) -> T {
    x
}
pub fn pick(test: bool, x: i32, y: i32) -> i32 {
    if test {
        x
    } else {
        y
    }
}
pub fn second(_x: &bool, y: &bool) -> bool {
    *y
}
pub fn get_mut(x: &mut i32) -> i32 {
    *x
}

#[cfg(reuse)]
pub fn reuse<T>(x: T) -> (T, T) {
    (x, x)
}

#[cfg(uninitialized)]
pub fn uninitialized() -> i32 {
    let x: i32;
    x
}

#[cfg(reassign)]
pub fn reassign() -> i32 {
    let x: i32;
    x = 1;
    x = 2;
    x
}

pub fn call_id(x: i32) -> i32 {
    id(x)
}

pub trait Family {
    type Item;
}

pub fn associated<T: Family>(x: T::Item) -> T::Item {
    x
}

pub fn sized<const N: usize>(x: &[u8; N]) -> &[u8; N] {
    x
}

pub fn less(x: i32, y: i32) -> bool {
    x < y
}
pub fn narrow(x: i32) -> u8 {
    x as u8
}
