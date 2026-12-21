// Local: Rust 1.100.1 repeated arrays, indexed patterns and generic drop substitutions.
#![forbid(unsafe_code)]
pub fn fill<T: Copy>(x: T) -> [T; 3] {
    [x; 3]
}
pub fn select<T: Copy>(values: [T; 3]) -> T {
    let [_, middle, _] = values;
    middle
}
pub fn fill_select(x: u8) -> u8 {
    select(fill(x))
}
pub fn last(values: &[u8]) -> u8 {
    match values {
        [.., last] => *last,
        _ => 0,
    }
}
pub fn discard<T>(_v: T) {}
pub fn concrete(x: u8) {
    discard(x)
}
pub fn again(x: &bool) -> [&bool; 2] {
    [x; 2]
}
pub fn first(values: [&bool; 2]) -> &bool {
    let [first, _] = values;
    first
}
pub fn loop_forever() -> ! {
    loop {}
}

pub fn end(x: u8) -> u8 {
    last(&[x; 3])
}
pub fn empty() -> u8 {
    let a: [u8; 0] = [];
    last(&a)
}
pub fn discard_pair<T>(a: T, b: T) {
    discard((a, b))
}
pub fn relay_forever() -> ! {
    loop_forever()
}
