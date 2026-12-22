// Local: Inherited closure substitutions and scalar const arguments in runtime MIR.
pub fn combine<T>(x: T, y: T) -> (T, T) {
    let capture = move |z| (x, z);
    capture(y)
}

pub fn run(a: u8, b: u8) -> u8 {
    let (x, y) = combine(a, b);
    x ^ y
}

pub fn fixed<const N: u8>() -> u8 {
    N
}

pub fn pack<const C: char, const S: i16, const B: bool>() -> u32 {
    if B {
        C as u32
    } else {
        S as u32
    }
}

pub fn scalar() -> (u8, u32, u32) {
    (
        fixed::<255>(),
        pack::<'λ', { -7 }, true>(),
        pack::<'λ', { -7 }, false>(),
    )
}

pub fn indirect<T>(x: T) -> T {
    let identity: fn(T) -> T = |v| v;
    identity(x)
}

pub fn call_pointer(x: u8) -> u8 {
    indirect(x)
}

pub fn wide<const N: u128, const S: i128>() -> (u128, i128) {
    (N, S)
}

pub fn forward<const S: i128, const N: u128>() -> (u128, i128) {
    wide::<N, S>()
}

pub fn wide_call() -> (u128, i128) {
    forward::<{ i128::MIN + 5 }, { u128::MAX - 2 }>()
}

#[test]
fn native_results() {
    assert_eq!(run(41, 3), 42);
    assert_eq!(call_pointer(41), 41);
    assert_eq!(scalar(), (255, 955, 4294967289));
    assert_eq!(wide_call(), (u128::MAX - 2, i128::MIN + 5));
}
