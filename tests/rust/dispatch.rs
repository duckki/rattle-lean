// Local: Method dictionaries, generic destructors and panic propagation.
#![forbid(unsafe_code)]
pub trait Price {
    fn price(&self) -> u8;
    fn change(&mut self, inc: u8);
}
pub struct Sale {
    x: u8,
}
impl Price for Sale {
    fn price(&self) -> u8 {
        self.x
    }
    fn change(&mut self, inc: u8) {
        self.x += inc;
    }
}
pub struct Double {
    n: u8,
}
impl Price for Double {
    fn price(&self) -> u8 {
        self.n * 2
    }
    fn change(&mut self, inc: u8) {
        self.n += inc;
    }
}
pub fn bump<T: Price>(s: &mut T) -> u8 {
    s.change(2);
    s.price()
}
pub fn forward<U: Price>(s: &mut U) -> u8 {
    bump(s)
}
pub fn bill(n: u8) -> u8 {
    let mut s = Sale { x: n };
    s.change(3);
    forward(&mut s)
}
pub fn discounted(n: u8) -> u8 {
    forward(&mut Double { n })
}

struct Watch<'a, T: Price> {
    counter: &'a mut u8,
    value: T,
}
impl<T: Price> Drop for Watch<'_, T> {
    fn drop(&mut self) {
        *self.counter += self.value.price();
    }
}

pub fn consume<T: Price>(x: T, count: &mut u8) {
    let _g = Watch {
        counter: count,
        value: x,
    };
}
pub fn observe(x: u8) -> u8 {
    let mut n = 3;
    consume(Double { n: x }, &mut n);
    n
}
pub fn cleanup(x: u8) -> u8 {
    let mut n = 1;
    let _g = Watch {
        counter: &mut n,
        value: Sale { x: 10 },
    };
    forward(&mut Double { n: x })
}

struct Wrapper<T> {
    item: T,
    fee: u8,
}
impl<T: Price> Price for Wrapper<T> {
    fn price(&self) -> u8 {
        self.item.price() + self.fee
    }
    fn change(&mut self, inc: u8) {
        self.item.change(inc);
    }
}
fn wrapper_bill<T: Price>(s: &mut Wrapper<T>) -> u8 {
    s.change(1);
    forward(s)
}
impl<T> Wrapper<T> {
    fn new(item: T, fee: u8) -> Self {
        Self { item, fee }
    }
    fn with_fee<U>(&self, value: U) -> (U, u8) {
        (value, self.fee)
    }
}
pub fn wrapped(x: u8) -> u8 {
    let mut s = Wrapper::new(Wrapper::new(Double { n: x }, 1), 2);
    let total = wrapper_bill(&mut s);
    let (total, fee) = s.with_fee(total);
    total - fee
}

trait Charge {
    fn fee(&self) -> u8;
    fn finish(self) -> u8;
}
impl<T> Charge for Wrapper<T> {
    fn fee(&self) -> u8 {
        self.fee
    }
    fn finish(self) -> u8 {
        self.fee
    }
}
fn spend<T: Charge>(s: T) -> u8 {
    s.fee() + s.finish()
}
pub fn charged(x: u8) -> u8 {
    let mut n = 2;
    let guard = Watch {
        counter: &mut n,
        value: Sale { x },
    };
    let paid = spend(Wrapper {
        item: guard,
        fee: 1,
    });
    n + paid
}

pub fn dyn_bump(s: &mut dyn Price) -> u8 {
    s.change(2);
    s.price()
}
pub fn dyn_bill(n: u8, double: bool) -> u8 {
    let mut a = Sale { x: n };
    let mut b = Double { n };
    let d: &mut dyn Price = if double { &mut b } else { &mut a };
    let mut counter = 0;
    let _g = Watch {
        counter: &mut counter,
        value: Sale { x: 1 },
    };
    dyn_bump(d)
}
pub fn dyn_read(s: &dyn Price) -> u8 {
    s.price()
}
pub fn dyn_forward<T: Price>(s: &T) -> u8 {
    dyn_read(s)
}
pub fn dyn_wrapped(n: u8) -> u8 {
    dyn_forward(&Wrapper {
        item: Double { n },
        fee: 1,
    })
}
pub fn owned_bill(n: u8, double: bool) -> u8 {
    let mut d: Box<dyn Price> = if double {
        Box::new(Double { n })
    } else {
        Box::new(Sale { x: n })
    };
    d.change(2);
    d.price()
}
struct Track<'a> {
    counter: &'a mut u8,
    n: u8,
}
impl Drop for Track<'_> {
    fn drop(&mut self) {
        *self.counter += self.n;
    }
}
impl Price for Track<'_> {
    fn change(&mut self, inc: u8) {
        self.n += inc;
    }
    fn price(&self) -> u8 {
        self.n
    }
}
fn own<'a, T: Price + 'a>(x: T) -> Box<dyn Price + 'a> {
    Box::new(x)
}
pub fn owned_drop(n: u8) -> u8 {
    let mut x = 1;
    {
        let d: Box<dyn Price + '_> = own(Track { counter: &mut x, n });
        let _ = d.price();
        drop(d);
    }
    x
}

trait Redeem {
    fn redeem(self: Box<Self>) -> u8;
}
impl Redeem for Track<'_> {
    fn redeem(self: Box<Self>) -> u8 {
        self.n + 1
    }
}
// A successful call consumes the allocation before the counter is read.
pub fn redeem_once(n: u8) -> u8 {
    let mut count = 0;
    let item: Box<dyn Redeem + '_> = Box::new(Track {
        counter: &mut count,
        n,
    });
    let result = item.redeem();
    result ^ count
}

// Receiver and method substitutions have independent bounds and drops.
trait Quote {
    fn quote<U: Price, const N: usize>(self, other: U) -> u8;
    fn keep<U>(&self, x: U) -> U;
}
impl<T: Price> Quote for Wrapper<T> {
    fn quote<U: Price, const N: usize>(self, other: U) -> u8 {
        self.item.price() + other.price() + N as u8
    }
    fn keep<U>(&self, x: U) -> U {
        x
    }
}
fn via_quote<T: Quote, U: Price, const N: usize>(s: T, x: U) -> u8 {
    let v = s.keep(x);
    s.quote::<U, N>(v)
}
pub fn quoted(n: u8) -> u8 {
    let mut a = 5;
    let mut b = 0;
    let w = Wrapper {
        item: Track {
            counter: &mut a,
            n: 3,
        },
        fee: 1,
    };
    let x = Track { counter: &mut b, n };
    let value = via_quote::<_, _, 2>(w, x);
    value ^ a ^ b
}
pub fn quoted_direct(n: u8) -> u8 {
    let w = Wrapper {
        item: Sale { x: 7 },
        fee: 3,
    };
    let v = w.keep(n);
    w.quote::<_, 4>(Double { n: v })
}

trait Summary {
    fn summary(&self) -> u8;
}
impl<A: Price> Summary for A {
    fn summary(&self) -> u8 {
        self.price() + 1
    }
}
fn summarize<S: Summary>(s: &S) -> u8 {
    s.summary()
}
fn from_price<P: Price>(s: &P) -> u8 {
    summarize(s) ^ s.summary().wrapping_add(3)
}
pub fn blanket(n: u8) -> u8 {
    let s = Sale { x: n };
    let d: &dyn Summary = &s;
    from_price(&s) + d.summary()
}

trait Code {
    fn code(&self) -> u8;
}
impl Code for Wrapper<Sale> {
    fn code(&self) -> u8 {
        self.item.x
    }
}
impl Code for Wrapper<Double> {
    fn code(&self) -> u8 {
        self.item.n + self.fee
    }
}
impl<V: Price> Code for Wrapper<Wrapper<V>> {
    fn code(&self) -> u8 {
        self.item.item.price() + self.fee
    }
}
fn read_code<C: Code>(s: &C) -> u8 {
    s.code()
}
pub fn specialized(n: u8) -> u8 {
    let sale = Wrapper {
        item: Sale { x: n },
        fee: 1,
    };
    let other = Wrapper {
        item: Double { n },
        fee: 5,
    };
    let d: &dyn Code = &other;
    let a = read_code(&sale);
    let b = d.code();
    let nested = Wrapper {
        item: sale,
        fee: 10,
    };
    a ^ b ^ read_code(&nested)
}

pub fn dyn_layout(n: u8, large: bool) -> u8 {
    let mut counter = 0;
    let result = {
        let a = Sale { x: n };
        let b = Track {
            counter: &mut counter,
            n,
        };
        let d: &dyn Price = if large { &b } else { &a };
        (std::mem::size_of_val(d) * 4 + std::mem::align_of_val(d)) as u8
    };
    counter ^ result
}
