// Local: Borrow one field through a recursive Box on Rust 1.100.1.
#![forbid(unsafe_code)]

pub enum Chain<'b> {
    Leaf(&'b mut u8),
    Next(Box<Chain<'b>>),
}

pub fn pick<'a: 'r, 'b: 'a, 'r>(boxed: &'a mut Box<Chain<'b>>) -> Option<&'r mut &'b mut u8> {
    let node: &'r mut Chain<'b> = &mut **boxed;
    match node {
        Chain::Leaf(reference) => Some(reference),
        Chain::Next(_) => None,
    }
}

pub fn pick_from<'a: 'r, 'b: 'a, 'r>(
    first: &'a mut Box<Chain<'b>>,
    second: &'a mut Box<Chain<'b>>,
    choose_first: bool,
) -> Option<&'r mut &'b mut u8> {
    let boxed = if choose_first { first } else { second };
    let node: &'r mut Chain<'b> = &mut **boxed;
    match node {
        Chain::Leaf(reference) => Some(reference),
        Chain::Next(_) => None,
    }
}

#[inline(never)]
pub fn relay<T>(value: T) -> T {
    value
}

pub fn pick_after_call<'a: 'r, 'b: 'a, 'r>(
    boxed: &'a mut Box<Chain<'b>>,
) -> Option<&'r mut &'b mut u8> {
    let local = relay::<&'a mut Box<Chain<'b>>>(boxed);
    let node: &'r mut Chain<'b> = &mut **local;
    match node {
        Chain::Leaf(reference) => Some(reference),
        Chain::Next(_) => None,
    }
}
