// Local: Slice borrowing and polymorphic Option and Result method comparisons.
#![forbid(unsafe_code)]

pub fn split(n: u8) -> u8 {
    let mut xs = [1u8, n, 3, 4];
    let (left, right) = xs.split_at_mut(n as usize % 6);
    if let Some(x) = left.first_mut() {
        *x ^= n;
    }
    if let Some(x) = right.last_mut() {
        *x += 1;
    }
    let (a, b) = xs.split_at(2);
    *a.first().unwrap() ^ *b.last().unwrap()
}

pub fn lookup(n: u8) -> u8 {
    let mut xs = [n, 5, 3, 4];
    if let Some(x) = xs.get_mut(n as usize % 5) {
        *x ^= 2;
    }
    match xs.get(n as usize) {
        Some(v) => *v,
        None => 0,
    }
}

pub fn sections(n: u8) -> u8 {
    let mut xs = [n, 7, 2, 9];
    let mut ys = [0u8; 2];
    ys.copy_from_slice(&xs[1..3]);
    xs[0..2].copy_from_slice(&ys);
    let end = n as usize % 6;
    match xs.get(1..end) {
        Some(s) => s.len() as u8 + xs[0],
        None => 0,
    }
}

pub fn optional(n: u8) -> u8 {
    let mut v = if n < 3 { Some(n) } else { None };
    let a = v.take().unwrap_or(4);
    let z: Result<u8, u8> = v.ok_or(2);
    a + z.err().unwrap()
}

pub fn checked_ranges(n: u8) -> u8 {
    let mut xs = [n, 2, 4, 8];
    let s: &mut [u8] = &mut xs;
    if let Some(parts) = s.get_mut(1..n as usize) {
        if let Some(x) = parts.first_mut() {
            *x ^= 1;
        }
    }
    let old = s[1..3][0];
    s[1..3][1] = old;
    s[2] + s[3]
}

pub fn copy_length(n: u8) -> u8 {
    let mut xs = [n, 4];
    let ys = [n, 2, 3];
    xs.copy_from_slice(&ys[0..n as usize]);
    xs[0] ^ xs[1]
}

pub fn borrowed(n: u8) -> u8 {
    let mut v = if n < 4 { Some(n) } else { None };
    if let Some(x) = v.as_mut() {
        *x += 1;
    }
    let old = v.replace(n);
    let extra = if old.is_some() && !v.is_none() {
        *old.as_ref().unwrap()
    } else {
        0
    };
    let mut result = old.ok_or(n);
    match result.as_mut() {
        Ok(x) => *x ^= 2,
        Err(y) => *y ^= 4,
    }
    if result.is_ok() {
        let x = result.as_ref().ok().unwrap();
        *x + extra
    } else if result.is_err() {
        result.unwrap_or(extra)
    } else {
        0
    }
}

pub fn drop_fallback(n: u8) -> u8 {
    let x = if n < 5 { Some(Box::new(n)) } else { None };
    let y = x.ok_or(Box::new(3));
    let value = y.ok().unwrap_or(Box::new(7));
    *value
}

pub fn empty(n: u8) -> u8 {
    let mut a = [n, 4, 5];
    let (l, r) = a.split_at_mut(0);
    if l.first().is_some() || l.last_mut().is_some() {
        return 1;
    }
    *r.get(n as usize).unwrap()
}
