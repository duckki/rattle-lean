// Local: Raw addresses, boxed scalars, scalar library calls and function items.
pub fn raw(x: &bool) -> *const bool {
    x as *const bool
}
pub fn flip(x: &mut bool) -> bool {
    let ptr = x as *mut bool;
    // SAFETY: ptr is aligned and live with exclusive access to the argument.
    unsafe {
        *ptr = !*ptr;
        *ptr
    }
}
pub fn through(b: bool) -> bool {
    let mut x = b;
    flip(&mut x);
    // SAFETY: raw returns the address of x, which outlives this read.
    unsafe { *raw(&x) }
}
pub fn round_trip(b: bool) -> bool {
    let addr = raw(&b) as usize;
    let ptr = addr as *const bool;
    // SAFETY: the original immutable allocation is still live.
    unsafe { *ptr }
}
pub fn boxed(x: u8) -> u8 {
    let b = Box::new(x);
    *b
}
pub fn allocated(x: u32) -> u32 {
    let mut b = Box::new(x);
    *b += 1;
    *b
}
pub fn dispose(x: u16) {
    drop(Box::new(x))
}
pub fn plus(x: u8) -> u8 {
    x.wrapping_add(1)
}
pub fn minus(x: u8) -> u8 {
    x.wrapping_sub(1)
}
pub fn choice(b: bool, x: u8) -> u8 {
    let f: fn(u8) -> u8 = if b { plus } else { minus };
    f(x)
}
pub fn saturate(x: u8) -> u8 {
    x.saturating_mul(3)
}
pub fn ones(x: u64) -> u32 {
    x.count_ones()
}
pub fn reverse(x: u8) -> u8 {
    x.reverse_bits()
}

pub fn float(x: u8) -> u8 {
    let y = (x as f32 - 1.25) * 2.0;
    let z = (y as f64 / 3.0 + 1e-4) % 19.5;
    (-z).abs().round_ties_even() as u8
}

pub fn limits(x: u8) -> u8 {
    if x == 44 {
        return (1e-45f32).to_bits() as u8;
    }
    let a = match x {
        0 => -0.0f32,
        1 => f32::NAN,
        2 => f32::INFINITY,
        3 => f32::MIN,
        _ => x as f32,
    };
    let b = f32::from_bits(a.to_bits());
    if b.is_nan() || !b.is_finite() {
        (b as f64) as u8
    } else if b == 0.0 {
        (b.to_bits() >> 31) as u8
    } else {
        b as u8
    }
}

pub fn character(x: u8) -> u8 {
    let c = match x {
        0 => 'λ',
        1 => '🍏',
        _ => x as char,
    };
    match c {
        '🍏' => 2,
        ',' => 5,
        _ => c as u8,
    }
}

fn middle(values: &[u8]) -> u8 {
    match values {
        [_, inner @ .., _] => match inner {
            [x, ..] => *x,
            [] => 23,
        },
        _ => 47,
    }
}

pub fn ranges(x: u8) -> u8 {
    let mut a = [0, 1, 2, 3, 4];
    let [_, mid @ .., _] = &mut a;
    mid[0] = x;
    match x {
        0 => middle(&[x]),
        1 => middle(&[x, x]),
        _ => middle(&a),
    }
}

pub fn addresses(x: u8) -> u8 {
    let a = [x as u32, 2, 3, 4];
    let p = a.as_ptr();
    let q = p.wrapping_sub(2).wrapping_offset(4);
    let r = q.cast::<u8>().wrapping_byte_add(x as usize);
    if r.with_addr(p.addr()).is_null() {
        0
    } else {
        r.addr().wrapping_sub(p.addr()) as u8
    }
}

fn hello() -> &'static str {
    "Crème 🍏"
}

pub fn text(x: u8) -> u8 {
    let s = if x == 44 { "" } else { hello() };
    if s.len() == 0 {
        return 0;
    }
    s.as_bytes()[x as usize % s.len()]
}

pub fn constants(x: u8) -> u8 {
    let n = x as usize;
    let table: &[u16] = &[257, 258, 259];
    let repeated = &[131u8; 4];
    let bytes = b"\x01\x02\x03";
    table[n % 3] as u8 + repeated[n % 4] + bytes[n % 3]
}

// The second copy overlaps by one element. Loading the destination before
// writing the full source or counting bytes in place of u16s changes the result.
pub fn bulk(x: u8) -> u8 {
    let a = [x as u16, 513, 4];
    let mut b = [0u16; 3];
    // SAFETY: all accesses stay in the initialized arrays. The first copy
    // uses separate arrays and the second permits overlapping regions.
    unsafe {
        let p = b.as_mut_ptr();
        std::ptr::copy_nonoverlapping(a.as_ptr(), p, 2);
        std::ptr::copy(p, p.add(1), 2);
        std::ptr::write_bytes(p, 2, 1);
        let old = p.add(1).read();
        p.add(1).write(old ^ b[0]);
    }
    ((b[2] >> 8) ^ b[1]) as u8
}

pub fn exchange(x: u8) -> u8 {
    let mut a = 5;
    let mut b = x;
    std::mem::swap(&mut a, &mut b);
    let old = std::mem::replace(&mut a, b);
    old ^ a
}

fn optional(x: Option<&u8>) -> Option<&u8> {
    Some(x?)
}

fn fallible(x: Result<u8, u8>) -> Result<u8, u16> {
    Ok(x? + 1)
}

pub fn question(x: u8) -> u8 {
    let arg = if x == 0 { None } else { Some(&x) };
    let value = match optional(arg) {
        None => return 46,
        Some(v) => *v,
    };
    let result = if value < 10 { Err(value) } else { Ok(value) };
    match fallible(result) {
        Ok(v) => v,
        Err(e) => e as u8,
    }
}
