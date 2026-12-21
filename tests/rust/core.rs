// Local: Rust MIR comparison fixture for tools/check_rust_mir.py.
pub fn identity<T>(x: T) -> T {
    x
}

pub fn use_identity(x: u8) -> u8 {
    identity(x)
}

pub fn twice<T: Copy + std::ops::Add<Output = T>>(x: T) -> T {
    x + x
}

pub fn add(x: u8, y: u8) -> u8 {
    x + y
}

pub fn increment(x: &mut u8) {
    *x += 1;
}

pub fn via_call(mut x: u8) -> u8 {
    increment(&mut x);
    x
}

pub fn factorial(mut n: u32) -> u32 {
    let mut result = 1;
    while n > 0 {
        result *= n;
        n -= 1;
    }
    result
}

pub fn select(xs: [u8; 3], i: usize) -> u8 {
    xs[i]
}

pub fn get(xs: &[u8], i: usize) -> u8 {
    xs[i]
}

pub fn bump(xs: &mut [u8]) {
    xs[1] += 1;
}

pub fn slice_call(x: u8) -> u8 {
    let mut xs = [10, x];
    bump(&mut xs);
    get(&xs, 1)
}

pub fn maybe<T: Copy>(x: T, keep: bool) -> Option<T> {
    if keep {
        Some(x)
    } else {
        None
    }
}

pub fn option_value(x: u8) -> u8 {
    match maybe(x, x < 128) {
        Some(n) => n,
        None => 17,
    }
}

pub fn quotient(x: u8, y: u8) -> Result<u8, u16> {
    if y == 0 {
        Err(777)
    } else {
        Ok(x / y)
    }
}

pub fn result_value(x: u8, y: u8) -> u16 {
    match quotient(x, y) {
        Ok(n) => n as u16,
        Err(e) => e,
    }
}

pub fn choose(first: bool, pair: &mut (u8, u8)) -> &mut u8 {
    if first {
        &mut pair.0
    } else {
        &mut pair.1
    }
}

pub fn last_use(x: u8) -> u8 {
    let mut pair = (x, 7);
    let r = choose(x < 128, &mut pair);
    *r += 1;
    pair.0 = pair.0 / 2;
    pair.0 + pair.1
}

pub fn negate(x: i8) -> u8 {
    -x as u8
}

pub fn divide_signed(x: i8, y: i8) -> u8 {
    (x / y) as u8
}

pub fn shift(x: u8, n: u8) -> u8 {
    x << n
}

pub fn score(bias: u8) -> u16 {
    let add = move |i: u8| u16::from(i) + u16::from(bias);
    let mut sum = 0u16;
    for i in 0..(bias % 16) {
        sum += add(i);
    }
    sum
}

pub fn accumulate(mut x: u8, y: u8) -> u8 {
    let mut add = |z: u8| {
        x += z;
        x
    };
    add(y);
    add(3)
}

pub fn range_sum(start: i8, end: i8) -> u8 {
    let mut sum = 0i8;
    for i in start..end {
        sum += i;
    }
    sum as u8
}

pub fn nested(x: u8) -> u8 {
    let pair = ((1u8, x), 2u8);
    pair.0.1
}
