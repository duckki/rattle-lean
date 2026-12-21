// Local: Rust nominal data with generic fields and ordinary tag order.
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
