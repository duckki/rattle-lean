// Local: Polymorphic forward iterator operations omitted by rustc 1.100.1.
// Compile to ordinary MIR, keeping iterator state and cleanup in Rust.
#![forbid(unsafe_code)]

pub struct Zip<I, J> {
    left: I,
    right: J,
}

pub fn rattle_zip<I, C: IntoIterator>(left: I, other: C) -> Zip<I, C::IntoIter> {
    Zip {
        left,
        right: other.into_iter(),
    }
}

pub fn rattle_zip_next<I: Iterator, J: Iterator>(
    state: &mut Zip<I, J>,
) -> Option<(I::Item, J::Item)> {
    let a = state.left.next()?;
    let b = state.right.next()?;
    Some((a, b))
}

pub struct Chain<I, J> {
    left: Option<I>,
    right: J,
}

pub fn rattle_chain<I, C: IntoIterator>(left: I, other: C) -> Chain<I, C::IntoIter> {
    Chain {
        left: Some(left),
        right: other.into_iter(),
    }
}

pub fn rattle_chain_next<I: Iterator, J: Iterator<Item = I::Item>>(
    state: &mut Chain<I, J>,
) -> Option<I::Item> {
    if let Some(left) = &mut state.left {
        if let Some(x) = left.next() {
            return Some(x);
        }
        state.left = None;
    }
    state.right.next()
}

pub struct Enumerate<I> {
    iter: I,
    index: usize,
}

pub fn rattle_enumerate<I>(iter: I) -> Enumerate<I> {
    Enumerate { iter, index: 0 }
}

pub fn rattle_enumerate_next<I: Iterator>(state: &mut Enumerate<I>) -> Option<(usize, I::Item)> {
    let item = state.iter.next()?;
    let index = state.index;
    state.index += 1;
    Some((index, item))
}

pub struct Take<I> {
    iter: I,
    remaining: usize,
}

pub fn rattle_take<I>(iter: I, remaining: usize) -> Take<I> {
    Take { iter, remaining }
}

pub fn rattle_take_next<I: Iterator>(state: &mut Take<I>) -> Option<I::Item> {
    if state.remaining == 0 {
        return None;
    }
    state.remaining -= 1;
    state.iter.next()
}

pub struct Skip<I> {
    iter: I,
    remaining: usize,
}

pub fn rattle_skip<I>(iter: I, remaining: usize) -> Skip<I> {
    Skip { iter, remaining }
}

pub fn rattle_skip_next<I: Iterator>(state: &mut Skip<I>) -> Option<I::Item> {
    let remaining = state.remaining;
    state.remaining = 0;
    rattle_nth(&mut state.iter, remaining)
}

// FlatMap shares this cursor with Flatten. Its outer iterator is the
// ordinary Map pair of the input iterator and its FnMut callback.
pub struct RattleFlatten<I, J> {
    outer: Option<I>,
    inner: Option<J>,
}

pub fn rattle_flatten<I, J>(iter: I) -> RattleFlatten<I, J> {
    RattleFlatten {
        outer: Some(iter),
        inner: None,
    }
}

pub fn rattle_flat_map<I, F, J>(iter: I, callback: F) -> RattleFlatten<(I, F), J> {
    rattle_flatten((iter, callback))
}

pub fn rattle_flatten_next<I, C, J>(state: &mut RattleFlatten<I, J>) -> Option<J::Item>
where
    I: Iterator<Item = C>,
    C: IntoIterator<IntoIter = J, Item = J::Item>,
    J: Iterator,
{
    loop {
        if let Some(inner) = &mut state.inner {
            if let Some(value) = inner.next() {
                return Some(value);
            }
            state.inner = None;
        }
        if let Some(outer) = &mut state.outer {
            if let Some(collection) = outer.next() {
                state.inner = Some(collection.into_iter());
                continue;
            }
            state.outer = None;
        }
        return None;
    }
}

pub fn rattle_nth<I: Iterator>(iter: &mut I, mut n: usize) -> Option<I::Item> {
    while n != 0 {
        iter.next()?;
        n -= 1;
    }
    iter.next()
}

pub fn rattle_count<I: Iterator>(mut iter: I) -> usize {
    let mut count = 0;
    while let Some(_) = iter.next() {
        count += 1;
    }
    count
}

pub fn rattle_last<I: Iterator>(mut iter: I) -> Option<I::Item> {
    let mut last = None;
    while let Some(x) = iter.next() {
        last = Some(x);
    }
    last
}
