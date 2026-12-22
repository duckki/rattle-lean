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

pub fn middle<T>(a: [T; 5]) -> [T; 3] {
    let [_, middle @ .., _] = a;
    middle
}
pub fn middle_copy(a: [u8; 5]) -> [u8; 3] {
    let [_, middle @ .., _] = a;
    middle
}
pub fn rearrange(x: u8) -> u8 {
    let a = middle_copy([1, 2, x, 4, 5]);
    a[1]
}

pub fn splat<T: Copy, const N: usize>(x: T) -> [T; N] {
    [x; N]
}
pub fn width<const N: usize>() -> usize {
    N
}
pub fn take_last<const N: usize>(x: u8) -> u8 {
    let a = splat::<u8, N>(x);
    if N == 0 {
        return last(&a);
    }
    a[width::<N>() - 1]
}
pub fn specialize(x: u8) -> u8 {
    take_last::<0>(x) + take_last::<4>(x)
}
pub fn drop_array<T, const N: usize>(_xs: [T; N]) {}

fn dimensions<T, const N: usize>(a: &[T; N]) -> usize {
    let s: &[T] = a;
    std::mem::size_of::<T>()
        + std::mem::align_of::<T>()
        + std::mem::size_of_val(s)
        + std::mem::align_of_val(s)
        + std::mem::size_of_val(a)
}

pub fn measured(n: u8) -> u8 {
    let xs = [u16::from(n); 3];
    let units = [(); 4];
    (dimensions(&xs) + dimensions(&units)) as u8 ^ n
}
