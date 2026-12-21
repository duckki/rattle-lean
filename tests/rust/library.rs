// Local: Auditable bodies for the library calls used by client.rs.
// The replacements for swap, replace and unwrap_or require Copy.
#![forbid(unsafe_code)]
pub fn replace_value<T: Copy>(p: &mut T, value: T) -> T {
    let old = *p;
    *p = value;
    old
}
pub fn swap_values<T: Copy>(x: &mut T, y: &mut T) {
    let tmp = *x;
    *x = *y;
    *y = tmp;
}
pub fn unwrap_value<T: Copy>(x: Option<T>, fallback: T) -> T {
    match x {
        Some(y) => y,
        None => fallback,
    }
}
pub fn minimum(a: u8, b: u8) -> u8 {
    if a <= b {
        a
    } else {
        b
    }
}
pub fn checked(x: u8, y: u8) -> Option<u8> {
    let (n, overflow) = x.overflowing_add(y);
    if overflow {
        None
    } else {
        Some(n)
    }
}
pub fn drop_value<T>(_x: T) {}
