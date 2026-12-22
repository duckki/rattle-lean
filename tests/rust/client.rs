// Local: Compare calls to the standard library with ordinary MIR definitions.
#![forbid(unsafe_code)]
pub fn compute(x: u8, y: u8) -> u8 {
    let mut a = x;
    let mut b = y;
    std::mem::swap(&mut a, &mut b);
    let old = std::mem::replace(&mut b, 3);
    a.checked_add(b).unwrap_or(old.min(100))
}
pub fn discard(x: u8) {
    drop((Box::new(x), x));
}

struct Ticket<'a> {
    count: &'a mut u8,
    cost: u8,
}
impl Drop for Ticket<'_> {
    fn drop(&mut self) {
        *self.count += self.cost;
    }
}
mod service {
    pub fn choose<T>(value: Option<T>, fallback: T) -> T {
        value.unwrap_or(fallback)
    }
}
pub fn consume(n: u8) -> u8 {
    let mut a = 1;
    let mut b = 2;
    let amount;
    {
        let first = Ticket {
            count: &mut a,
            cost: n,
        };
        let fallback = Ticket {
            count: &mut b,
            cost: 3,
        };
        let mut slot = if n < 128 { Some(first) } else { None };
        let chosen = service::choose(slot.take(), fallback);
        amount = chosen.cost;
    }
    a ^ b ^ amount
}
pub fn read(n: u8) -> u8 {
    let item = if n == 0 { None } else { Some(n) };
    *item.as_ref().unwrap()
}
pub fn recover(n: u8) -> u8 {
    let mut count = 1;
    let x;
    {
        let r = if n < 128 {
            Ok(n)
        } else {
            Err(Ticket {
                count: &mut count,
                cost: n,
            })
        };
        x = r.unwrap_or(8);
    }
    let r: Result<u8, u16> = if n == 0 { Err(2) } else { Ok(x) };
    r.ok().unwrap_or(7) ^ count
}

mod defaults {
    pub fn choose<T>(r: Result<T, u16>, fallback: T) -> T {
        r.unwrap_or(fallback)
    }
}
pub fn defaulted(n: u8) -> u8 {
    defaults::choose(if n == 0 { Err(2) } else { Ok(n) }, 9)
}
