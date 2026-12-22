// Local: Runtime bodies whose compiler types or external calls need an open interface.
#![forbid(unsafe_code)]

pub struct Node<'a> {
    pub next: Option<&'a Node<'a>>,
}

pub fn walk(mut n: &Node) -> usize {
    let mut count = 1;
    while let Some(next) = n.next {
        count += 1;
        n = next;
    }
    count
}

pub fn apply<T, F: FnOnce(T) -> T>(f: F, x: T) -> T {
    f(x)
}

pub fn pair<T>(x: T, y: T) -> (T, T) {
    let capture = move |z| (x, z);
    capture(y)
}

pub fn fixed<const N: u8>() -> u8 {
    N
}

pub fn format_values(xs: &[i32]) -> String {
    format!(
        "{:?}",
        xs.iter()
            .peekable()
            .scan(0, |n, x| {
                *n += x;
                Some(*n)
            })
            .collect::<Vec<_>>()
    )
}

pub trait View {
    type Part<const N: usize>;
    fn project<const N: usize>(&self) -> Self::Part<N>;
}

pub fn project<T: View>(x: &T) -> T::Part<4> {
    x.project::<4>()
}

pub async fn run<T: Clone>(x: T) -> T {
    let copy = async || x.clone();
    copy().await
}

pub struct RawNode(pub *const RawNode);
pub fn raw(n: RawNode) -> *const RawNode {
    n.0
}

static SHARED: u8 = 9;

pub fn first() -> &'static u8 {
    &SHARED
}

pub fn second() -> &'static u8 {
    &SHARED
}

pub fn count_pair() -> usize {
    let last = Node { next: None };
    let first = Node { next: Some(&last) };
    walk(&first)
}

// The borrow proof gets the upstream declaration and a reference-flow
// contract. Its body is deliberately absent from the downstream document.
#[cfg(with_upstream)]
pub fn forward(x: &mut u8) -> &mut u8 {
    upstream::indirect(x)
}

pub fn move_pair<'a, 'b>(x: (&'a mut u8, &'b mut u8)) -> (&'a mut u8, &'b mut u8) {
    x
}

pub struct Wrapper<T>(pub T);

pub fn pass<T>(x: T) -> T {
    x
}

pub fn nested<T>(x: Wrapper<Wrapper<T>>) -> Wrapper<Wrapper<T>> {
    x
}

pub fn endpoints<T>(x: std::ops::Range<T>) -> std::ops::Range<T> {
    x
}

pub fn array<T, const N: usize>(x: [T; N]) -> [T; N] {
    x
}

pub trait Bucket {
    type Entry;
}

pub fn entries<A: Bucket, B: Bucket>(x: (A::Entry, B::Entry)) -> (A::Entry, B::Entry) {
    x
}

pub fn buffer<T>(x: Vec<T>) -> Vec<T> {
    x
}

pub fn storage<T>(x: std::mem::MaybeUninit<T>) -> std::mem::MaybeUninit<T> {
    x
}

pub fn object(x: Box<dyn std::fmt::Debug + '_>) -> Box<dyn std::fmt::Debug + '_> {
    x
}

pub fn nested_buffer(x: Vec<Vec<&mut u8>>) -> Vec<Vec<&mut u8>> {
    x
}

pub fn slice_buffer(x: Box<[&mut u8]>) -> Box<[&mut u8]> {
    x
}

// Unfolding every distinct instantiation of this field would never finish.
pub struct Grow<T>(pub T, pub *const Grow<(T,)>);
pub fn grow<T>(x: Grow<T>) -> Grow<T> {
    x
}
