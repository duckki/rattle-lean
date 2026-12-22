// Local: Rust 1.100.1 call and assertion cleanups, including a transitive unwind.
#![forbid(unsafe_code)]

pub fn quotient(x: u8) -> u8 {
    42 / x
}

pub fn relay(x: u8) -> u8 {
    quotient(x)
}

pub fn cleanup<T>(_value: T, x: u8) -> u8 {
    relay(x)
}

pub fn checked<T>(_value: T, x: u8) -> u8 {
    42 / x
}

pub fn drop_two<T>(_a: T, _b: T) {}

pub fn fail() -> ! {
    panic!()
}

pub fn conditional<T>(_value: T, condition: bool) -> bool {
    if condition {
        fail()
    } else {
        condition
    }
}

pub fn positive(x: u8) -> u8 {
    assert!(x != 0);
    x
}

pub fn indirect<T>(_guard: T, x: u8) -> u8 {
    let f: fn(u8) -> u8 = quotient;
    f(x)
}

pub fn via_closure<T>(_guard: T, x: u8) -> u8 {
    let f: fn(u8) -> u8 = |n| 42 / n;
    f(x)
}

pub fn consume<T>(_x: T) {}

pub fn via_generic<T>(x: T) {
    let f: fn(T) = consume::<T>;
    f(x)
}
