// Local: Associated type projections, iterator dispatch and dropping generic items.
#![forbid(unsafe_code)]

struct Single<A> {
    item: Option<A>,
}
impl<A> Iterator for Single<A> {
    type Item = A;
    fn next(&mut self) -> Option<A> {
        std::mem::replace(&mut self.item, None)
    }
}
struct Countdown {
    n: u8,
}
impl Iterator for Countdown {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        if self.n == 0 {
            return None;
        }
        self.n -= 1;
        Some(self.n)
    }
}

fn head<I: Iterator>(mut iter: I) -> Option<I::Item> {
    iter.next()
}
fn relay<I: Iterator>(iter: I) -> Option<I::Item> {
    head(iter)
}
fn drain<I: Iterator>(iter: I) -> u8 {
    let mut count = 0;
    for _value in iter {
        count += 1;
    }
    count
}
pub fn direct(n: u8) -> u8 {
    let mut value = n;
    for x in (Countdown { n: n % 5 }) {
        value += x;
    }
    value
}
pub fn forwarded(n: u8) -> u8 {
    let mut sum = 0;
    if let Some(x) = relay(Countdown { n }) {
        sum = x;
    }
    if let Some(x) = relay(Single { item: Some(n) }) {
        sum ^= x;
    }
    sum
}
struct Cost<'a> {
    counter: &'a mut u8,
    price: u8,
}
impl Drop for Cost<'_> {
    fn drop(&mut self) {
        *self.counter += self.price;
    }
}
pub fn drained(n: u8) -> u8 {
    let mut counter = 1;
    let value = Cost {
        counter: &mut counter,
        price: n,
    };
    let len = drain(Single { item: Some(value) });
    counter ^ len ^ drain(Countdown { n: n % 4 })
}

trait Split {
    type Left;
    type Right;
    fn split(self) -> (Self::Left, Self::Right);
}
struct Pair<A, B> {
    a: A,
    b: B,
}
impl<A, B> Split for Pair<A, B> {
    type Left = B;
    type Right = A;
    fn split(self) -> (B, A) {
        (self.b, self.a)
    }
}

fn left<P: Split>(p: P) -> P::Left {
    let (a, b) = p.split();
    drop(b);
    a
}
pub fn split_cost(n: u8) -> u8 {
    let mut count = 3;
    let v = left(Pair {
        a: Cost {
            counter: &mut count,
            price: n,
        },
        b: n,
    });
    count ^ v
}

// The Iterator witness belongs to an associated type of the collection.
struct Bag<A> {
    value: A,
}
impl<A> IntoIterator for Bag<A> {
    type Item = A;
    type IntoIter = Single<A>;
    fn into_iter(self) -> Single<A> {
        Single {
            item: Some(self.value),
        }
    }
}
fn collect_count<C: IntoIterator>(collection: C) -> u8 {
    let mut n = 0;
    for _item in collection {
        n += 1;
    }
    n
}
fn collect_head<C: IntoIterator>(collection: C) -> Option<C::Item> {
    head(collection.into_iter())
}
pub fn collection(n: u8) -> u8 {
    let mut count = 2;
    let a = collect_count(Bag {
        value: Cost {
            counter: &mut count,
            price: n,
        },
    });
    let b = match collect_head(Bag { value: n }) {
        Some(x) => x,
        None => 0,
    };
    count ^ a ^ b
}

fn read_dyn(iter: &mut dyn Iterator<Item = u8>) -> u8 {
    match iter.next() {
        Some(n) => n,
        None => 0,
    }
}
fn erase<I: Iterator<Item = u8>>(i: &mut I) -> u8 {
    read_dyn(i)
}
pub fn dynamic(n: u8) -> u8 {
    let mut c = Countdown { n };
    let mut s = Single { item: Some(n) };
    let d: &mut dyn Iterator<Item = u8> = if n < 128 { &mut c } else { &mut s };
    let a = read_dyn(d);
    let b = read_dyn(d);
    a ^ b ^ erase(&mut c)
}

fn take_ends<T, const N: usize>(xs: [T; N]) -> (Option<T>, Option<T>) {
    let mut it = xs.into_iter();
    (it.next(), it.next_back())
}
pub fn array_ends(n: u8) -> u8 {
    let mut a = 1;
    let mut b = 2;
    let mut c = 3;
    {
        let _pair = take_ends([
            Cost {
                counter: &mut a,
                price: 4,
            },
            Cost {
                counter: &mut b,
                price: n,
            },
            Cost {
                counter: &mut c,
                price: 9,
            },
        ]);
    }
    a ^ b ^ c
}
pub fn array_empty(n: u8) -> u8 {
    let mut total = n;
    let (x, y) = take_ends::<u8, 0>([]);
    if let Some(v) = x {
        total += v;
    }
    if let Some(v) = y {
        total += v;
    }
    let (x, y) = take_ends([n]);
    if let Some(v) = x {
        total ^= v;
    }
    if let Some(v) = y {
        total += v;
    }
    for _ in [(); 3] {
        total += 1;
    }
    total
}
pub fn array_break(n: u8) -> u8 {
    let mut total = 0;
    for x in [n, 3, 5] {
        total += x;
        if x == 3 {
            break;
        }
    }
    total
}

pub fn builtin(n: u8) -> u8 {
    let mut a = [n, 1];
    let x = drain(a.iter()) + drain(a.iter_mut()) + drain(a.into_iter()) + drain(0..n % 5);
    let y = collect_count(a) + collect_count(&a) + collect_count(&mut a) + collect_count(0..n % 3);
    let mut range = 0..n;
    x + y + erase(&mut range)
}
fn from_slice(s: &mut [u8]) -> u8 {
    let a = collect_count(&*s);
    let b = collect_count(s);
    a + b
}
pub fn array_generic(n: u8) -> u8 {
    let mut count = 1;
    let a = collect_count([Cost {
        counter: &mut count,
        price: n,
    }]);
    let mut xs = [1, 2, 3];
    a ^ count ^ from_slice(&mut xs)
}

fn counted<I: Iterator>(i: I) -> u8 {
    collect_count(i)
}
pub fn blanket(n: u8) -> u8 {
    let mut count = 2;
    let a = counted(Single {
        item: Some(Cost {
            counter: &mut count,
            price: n,
        }),
    });
    let b = collect_count(Countdown { n: n % 5 });
    a ^ b ^ count
}

// The last mapping would overflow for n = 255 if evaluated eagerly.
pub fn lazy(n: u8) -> u8 {
    let mut hits = 0;
    let mut sum = 0;
    for v in (0..7u8).filter(|x| *x % 2 == 0).map(|x| {
        hits += 1;
        if x == 6 {
            n + 1
        } else {
            x + n % 5
        }
    }) {
        sum += v;
        if sum > 1 {
            break;
        }
    }
    sum ^ hits
}

pub fn select_map(n: u8) -> u8 {
    let xs = [n, 4, 7];
    let mut it = xs
        .iter()
        .filter_map(|a| if *a < 6 { Some(*a) } else { None });
    let mut sum = 0;
    if let Some(x) = it.next() {
        sum += x;
    }
    if let Some(x) = it.next() {
        sum += x;
    }
    if let Some(x) = it.next() {
        sum += x;
    }
    sum
}

pub fn filtered_cost(n: u8) -> u8 {
    let mut a = 0;
    let mut b = 0;
    let mut c = 0;
    let values = [
        Cost {
            counter: &mut a,
            price: 1,
        },
        Cost {
            counter: &mut b,
            price: 2,
        },
        Cost {
            counter: &mut c,
            price: 4,
        },
    ];
    let mut seen = 0;
    for x in values.into_iter().filter(|v| v.price + n > 1) {
        seen = x.price;
        break;
    }
    a + b + c + seen
}

pub fn mapped_bound(n: u8) -> u8 {
    let countdown = Countdown { n: n % 5 };
    let result = head(countdown.map(|x| u16::from(x) + 2));
    match result {
        Some(v) => v as u8,
        None => 0,
    }
}

pub trait BorrowValue {
    type Value<'a>
    where
        Self: 'a;
    fn value<'a>(&'a mut self) -> Self::Value<'a>;
}
pub struct Cell<T> {
    item: T,
}
impl<T> BorrowValue for Cell<T> {
    type Value<'a>
        = &'a mut T
    where
        T: 'a;
    fn value<'a>(&'a mut self) -> Self::Value<'a> {
        &mut self.item
    }
}
pub fn forward<'a, B: BorrowValue>(x: &'a mut B) -> B::Value<'a> {
    x.value()
}
pub fn bump(n: u8) -> u8 {
    let mut cell = Cell { item: n };
    *forward(&mut cell) += 1;
    cell.item
}

pub fn zipped(n: u8) -> u8 {
    let mut s = 0;
    for (i, (x, y)) in (0..n).zip([3, 5, 9]).skip(1).take(3).enumerate() {
        s += i as u8 + x + y;
    }
    s
}

pub fn chained(n: u8) -> u8 {
    let i = (0..n % 4).chain([4, 7]);
    i.count() as u8
}

pub fn flat(n: u8) -> u8 {
    let mut s = 0;
    let mut f = (0..n % 3).flat_map(|v| [v, v + 1]);
    if let Some(v) = f.nth(2) {
        s += v;
    }
    for t in [[1u8, n], [2, 4]].into_iter().flatten() {
        s += t;
    }
    match f.last() {
        Some(v) => s + v,
        None => s,
    }
}

// The cursor skips an empty range, then stops partway through the third.
// Advancing the outer iterator again would run the n + 1 branch.
pub fn flat_ranges(n: u8) -> u8 {
    let mut calls = 0;
    let mut sum = 0;
    for x in (0..4u8)
        .flat_map(|v| {
            calls += 1;
            let end = if v == 3 { n + 1 } else { 2 * v };
            v..end
        })
        .take(2)
    {
        sum += x;
    }
    sum + calls + n % 3
}

pub fn zip_cost(n: u8) -> u8 {
    let mut a = 0;
    let mut b = 0;
    let mut c = 0;
    let costs = [
        Cost {
            counter: &mut a,
            price: 1,
        },
        Cost {
            counter: &mut b,
            price: 2,
        },
        Cost {
            counter: &mut c,
            price: 4,
        },
    ];
    let mut seen = 0;
    for (cost, i) in costs.into_iter().zip(0..n % 4) {
        seen += cost.price + i;
    }
    a + b + c + seen
}

pub fn flat_cost(n: u8) -> u8 {
    let mut a = 0;
    let mut b = 0;
    let mut c = 0;
    let mut d = 0;
    let costs = [
        [
            Cost {
                counter: &mut a,
                price: n % 5,
            },
            Cost {
                counter: &mut b,
                price: 2,
            },
        ],
        [
            Cost {
                counter: &mut c,
                price: 4,
            },
            Cost {
                counter: &mut d,
                price: 8,
            },
        ],
    ];
    let mut seen = 0;
    if let Some(x) = head(costs.into_iter().flatten()) {
        seen = x.price;
    }
    a + b + c + d + seen
}
