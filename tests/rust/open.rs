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

pub fn through_pointer<'a>(f: for<'b> fn(&'b bool) -> &'b bool, x: &'a bool) -> &'a bool {
    f(x)
}

pub fn constant_bytes() -> &'static [u8] {
    b"immutable"
}

pub fn constant_text() -> &'static str {
    "immutable"
}

pub fn repeat_units<const N: usize>() -> [(); N] {
    [(); N]
}

pub fn repeat_borrows<const N: usize>(value: &u8) -> [&u8; N] {
    [value; N]
}

pub enum RecursiveOwner<'a> {
    Leaf(bool),
    Branch(Box<RecursiveOwner<'a>>),
    Ref(&'a bool),
}

pub fn forward_owner(value: RecursiveOwner<'_>) -> RecursiveOwner<'_> {
    value
}

pub mod call_projection {
    #[inline(never)]
    fn identity<T>(value: T) -> T {
        value
    }

    pub fn forward(value: &bool) -> &bool {
        identity(value)
    }

    #[inline(never)]
    fn store<'a>(slot: &mut &'a bool, incoming: &'a bool) {
        *slot = incoming;
    }

    pub fn call_store<'a>(slot: &mut &'a bool, incoming: &'a bool) {
        store(slot, incoming);
    }

    pub trait Observe {
        fn observe(&self) -> bool {
            true
        }
    }

    pub fn dispatch(value: &dyn Observe) -> bool {
        value.observe()
    }

    pub fn library_swap<'a>(left: &mut &'a bool, right: &mut &'a bool) {
        std::mem::swap(left, right);
    }

    pub fn drop_tuple(value: &mut bool) {
        std::mem::drop((value,));
    }

    pub struct Guard<'a>(&'a mut bool);

    impl Drop for Guard<'_> {
        fn drop(&mut self) {
            *self.0 = true;
        }
    }

    pub fn drop_guard(flag: &mut bool) {
        std::mem::drop(Guard(flag));
    }

    pub fn allocate(value: &bool) -> Box<&bool> {
        Box::new(value)
    }

    pub fn box_view(value: &Box<bool>) -> &bool {
        std::ops::Deref::deref(value)
    }

    pub struct Counter(pub usize);

    impl Counter {
        #[inline(never)]
        fn with_reservation(&mut self, value: usize) -> usize {
            value
        }
    }

    pub fn reserve(mut value: Counter) -> usize {
        value.with_reservation(value.0)
    }

    pub fn reserve_after_call(mut value: Counter) -> usize {
        value.with_reservation(identity(value.0))
    }

    #[inline(never)]
    fn pack(x: &bool) -> Result<(&bool, usize), &bool> {
        Ok((x, 1))
    }

    pub fn call_pack(x: &bool) -> Result<(&bool, usize), &bool> {
        pack(x)
    }

    pub fn promoted() -> &'static u32 {
        &123
    }

    pub fn share<T>(x: &T) -> (&T, &T) {
        (x, x)
    }

    pub fn erase(x: &u32) -> &dyn std::fmt::Debug {
        x
    }

    pub fn middle(xs: [&bool; 4]) -> [&bool; 2] {
        let [_, mid @ .., _] = xs;
        mid
    }

    pub fn as_slice<'a, T>(xs: &'a [&'a T; 2]) -> &'a [&'a T] {
        xs
    }

    pub async fn captured(x: &bool) -> bool {
        *x
    }

    pub union Words {
        pub a: u32,
        pub b: u32,
    }

    pub fn word(x: u32) -> Words {
        Words { a: x }
    }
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

// A shared constant can contain an absent reference-valued variant.
pub fn promoted_none<T>() -> &'static Option<T> {
    &None
}

pub fn promoted_empty() -> &'static mut [u8; 0] {
    &mut []
}

pub fn two_copies<T: Copy>(x: T) -> (T, T) {
    (x, x)
}

pub fn erase_box(x: &bool) -> Box<dyn std::fmt::Debug + '_> {
    Box::new(x)
}
