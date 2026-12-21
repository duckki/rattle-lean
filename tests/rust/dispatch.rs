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
