// Local: Drop side effects, recursive ownership and compiler layout checks.
#![forbid(unsafe_code)]
struct Guard<'a> {
    counter: &'a mut u8,
    x: u8,
}
impl Drop for Guard<'_> {
    fn drop(&mut self) {
        *self.counter += self.x;
    }
}
pub fn observe(x: u8) -> u8 {
    let mut n = 1;
    {
        let _g = Guard { counter: &mut n, x };
    }
    n
}
pub enum Chain {
    End,
    Link(u8, Box<Chain>),
}
pub fn push(x: u8, tail: Chain) -> Chain {
    Chain::Link(x, Box::new(tail))
}
pub fn len(head: &Chain) -> u8 {
    match head {
        Chain::End => 0,
        Chain::Link(_, next) => 1 + len(next),
    }
}
pub fn test(x: u8) -> u8 {
    len(&push(x, push(3, Chain::End)))
}

pub fn boxed_guard(x: u8) -> u8 {
    let mut n = 2;
    {
        let _box = Box::new(Guard { counter: &mut n, x });
    }
    n
}

pub fn keep(x: &mut u8) -> Box<&mut u8> {
    Box::new(x)
}

pub fn read_back(mut x: u8) -> u8 {
    **keep(&mut x)
}

pub fn consume<T>(x: T) {
    let _owner = Box::new(x);
}

pub fn generic(x: u8) -> u8 {
    let mut n = 3;
    consume(Guard { counter: &mut n, x });
    n
}

pub fn once(x: u8) -> u8 {
    let b = Box::new(x);
    let take = move |inc: u8| {
        let n = b;
        *n + inc
    };
    take(1)
}
