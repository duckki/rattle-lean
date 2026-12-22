// Local: A recursive owner followed by a mutable reference in the same variant.
#![forbid(unsafe_code)]
pub enum Chain<'a> {
    Nil,
    Cons(Box<Chain<'a>>, &'a mut u8),
}

pub fn relay(t: Chain<'_>) -> Chain<'_> {
    t
}
