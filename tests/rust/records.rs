// Local: Rust nominal data with generic fields, payloads and custom discriminants.
#![forbid(unsafe_code)]

pub struct Duo<T> {
    pub left: T,
    pub right: T,
}

pub fn pair<T>(x: T, y: T) -> Duo<T> {
    Duo { left: x, right: y }
}
pub fn swap(p: Duo<bool>) -> Duo<bool> {
    Duo {
        right: p.left,
        left: p.right,
    }
}
pub fn left(p: &Duo<bool>) -> bool {
    p.left
}
pub fn through(x: bool, y: bool) -> bool {
    left(&swap(pair(x, y)))
}
pub enum Choice<T> {
    Empty,
    One(T),
    Two(T, T),
}
pub fn make(x: u8, y: u8) -> Choice<u8> {
    if x == 0 {
        Choice::Empty
    } else if y == 0 {
        Choice::One(x)
    } else {
        Choice::Two(x, y)
    }
}
pub fn pick(c: Choice<u8>) -> u8 {
    match c {
        Choice::Empty => 0,
        Choice::One(x) => x,
        Choice::Two(_, y) => y,
    }
}
pub fn round_trip(x: u8, y: u8) -> u8 {
    pick(make(x, y))
}
pub struct Point {
    pub x: u8,
    pub y: u8,
}
pub fn component(x: u8, y: u8) -> u8 {
    let p = Point { y, x };
    p.x
}

#[repr(i8)]
pub enum Code {
    Low = -6,
    Middle,
    High = 42,
}
pub fn code(x: u8) -> u8 {
    let v = match x {
        0 => Code::Low,
        1 => Code::Middle,
        _ => Code::High,
    };
    v as u8
}
#[repr(u16)]
pub enum Message {
    Idle = 7,
    Send(u8) = 513,
}
pub fn message(x: u8) -> u8 {
    let m = if x == 0 {
        Message::Idle
    } else {
        Message::Send(x)
    };
    match m {
        Message::Idle => 99,
        Message::Send(byte) => byte,
    }
}

// Static storage, nested variants and an independent promoted borrow.
static ORIGIN: Point = Point { x: 7, y: 12 };
static LOOKUP: [Option<(u8, u8)>; 2] = [None, Some((42, 4))];
static FALLBACK: Choice<u8> = Choice::Two(9, 15);

pub fn table(x: u8) -> u8 {
    let p = &Duo {
        left: 11_u8,
        right: 3_u8,
    };
    let q = match LOOKUP[(x & 1) as usize] {
        Some((a, b)) => a ^ b,
        None => match FALLBACK {
            Choice::Two(a, b) => a ^ b,
            _ => 0,
        },
    };
    ORIGIN.x ^ ORIGIN.y ^ p.left ^ q
}

static ALIAS: &Point = &ORIGIN;
static LINKS: (&Point, &Point) = (&ORIGIN, &ORIGIN);
pub fn aliases(x: u8) -> u8 {
    let p = ALIAS as *const Point;
    let q = LINKS.1 as *const Point;
    if p == q {
        x ^ LINKS.0.x
    } else {
        0
    }
}
