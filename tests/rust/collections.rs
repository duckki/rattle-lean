// Local: Rust 1.100.1 collection operations with non-inlined standard library calls.
#![forbid(unsafe_code)]
pub fn mutate(n: u8) -> u8 {
    let mut v = Vec::new();
    v.push(n);
    v.push(3u8);
    v.push(7);
    v[1] += 1;
    let data = v.as_mut_ptr();
    if v.as_ptr() != data as *const u8 {
        return 0;
    }
    let mut t = v.len() as u8;
    for item in &v {
        t = t.wrapping_add(*item);
    }
    if let Some(x) = v.pop() {
        t ^= x;
    }
    if !v.is_empty() {
        t ^= v[0];
    }
    v.clear();
    t ^ (v.capacity() as u8) ^ (v.len() as u8)
}

pub fn edit(n: u8) -> u8 {
    let mut v = Vec::with_capacity(1);
    v.push(n);
    v.push(7);
    v.insert(1, 9);
    v.insert(3, 5);
    let x = v.remove(0);
    let y = v.swap_remove(1);
    v.reserve(12);
    v.truncate(2);
    for z in v.iter_mut() {
        *z ^= n;
    }
    v.shrink_to_fit();
    x.wrapping_add(y) ^ v[0] ^ v[1] ^ v.capacity() as u8
}

pub fn append(n: u8) -> u8 {
    let mut v = Vec::from([n, 4]);
    let mut w = vec![n; 3];
    v.reserve_exact(3);
    v.append(&mut w);
    let mut total = (v.capacity() + w.len()) as u8;
    for x in &mut v {
        *x = x.wrapping_add(1);
        total ^= *x;
    }
    total ^ v.as_slice()[1]
}

pub fn checked(n: u8) -> u8 {
    let v = Vec::from([n, 2, 8]);
    v[n as usize]
}

pub fn units(n: u8) -> u8 {
    let mut v = Vec::new();
    v.push(());
    v.push(());
    v.pop();
    (v.len() as u8) ^ (v.capacity() as u8) ^ n
}

pub fn overflow(n: u8) -> u8 {
    let mut v = Vec::<u16>::new();
    if n == 0 {
        v.reserve(usize::MAX);
    }
    v.push(2);
    v.capacity() as u8
}

struct Charge<'a> {
    count: &'a mut u8,
    cost: u8,
}
impl Drop for Charge<'_> {
    fn drop(&mut self) {
        *self.count += self.cost;
    }
}

fn retire<T>(a: T, b: T, c: T) -> T {
    let mut v = Vec::with_capacity(1);
    v.push(a);
    v.push(b);
    v.insert(0, c);
    let out = v.remove(1);
    v.truncate(1);
    out
}

pub fn charges(n: u8) -> u8 {
    let mut a = 0;
    let mut b = n;
    let mut c = 2;
    let x = retire(
        Charge {
            count: &mut a,
            cost: 1,
        },
        Charge {
            count: &mut b,
            cost: 2,
        },
        Charge {
            count: &mut c,
            cost: 3,
        },
    );
    drop(x);
    a ^ b ^ c
}

pub fn nested(n: u8) -> u8 {
    let mut rows = Vec::new();
    rows.push(Vec::from([n, 7]));
    rows.push(Vec::from([n, 11]));
    rows[1][0] ^= rows[0][1];
    rows[1][0]
}

pub fn literal(n: u8) -> u8 {
    let mut v = vec![n, 2, 3];
    let cap = v.capacity();
    v.push(n);
    v.remove(1) ^ v[0].wrapping_add(v[2]) ^ (cap as u8) ^ v.capacity() as u8
}

pub fn literal_drop(n: u8) -> u8 {
    let mut a = 0;
    let mut b = 1;
    let mut v = vec![
        Charge {
            count: &mut a,
            cost: n,
        },
        Charge {
            count: &mut b,
            cost: 9,
        },
    ];
    let first = v.remove(0);
    drop(v);
    drop(first);
    a ^ b
}

fn length<C: IntoIterator>(v: C) -> u8 {
    let mut count = 0;
    for _ in v {
        count += 1;
    }
    count
}

pub fn through_bounds(n: u8) -> u8 {
    let mut v = vec![n, 7];
    let a = length(&v);
    v.push(3);
    let b = length(&mut v);
    a * 10 + b + length(v)
}

pub fn both_ends(n: u8) -> u8 {
    let mut a = 0;
    let mut b = 1;
    let mut c = 2;
    let mut it = vec![
        Charge {
            count: &mut a,
            cost: 1,
        },
        Charge {
            count: &mut b,
            cost: n,
        },
        Charge {
            count: &mut c,
            cost: 3,
        },
    ]
    .into_iter();
    let back = it.next_back();
    let front = it.next();
    let length = it.len();
    let remaining = it.as_slice()[0].cost;
    drop(it);
    drop(front);
    drop(back);
    a ^ b ^ c ^ length as u8 ^ remaining
}

pub fn collected(n: u8) -> u8 {
    let v: Vec<u8> = (0..(n % 6)).map(|x| x + 1).collect();
    let mut sum = 0;
    for x in v {
        sum += x;
    }
    sum
}

pub fn recollect(n: u8) -> u8 {
    let input = vec![n, 1, 3];
    let v: Vec<u16> = input.into_iter().map(|x| u16::from(x) + 2).collect();
    (v[0] ^ v[2]) as u8
}

pub fn empty_arrays(n: u8) -> u8 {
    let _a = std::mem::MaybeUninit::<[u8; 0]>::new([]);
    let _b = std::mem::ManuallyDrop::<[u8; 0]>::new([]);
    let mut c = std::mem::MaybeUninit::<[u8; 0]>::uninit();
    c.write([]);
    let mut v = Vec::<u8>::from([]);
    v.push(n);
    let z = Vec::<()>::from([(), ()]);
    let empty: [u8; 0] = [];
    let len = (0..n).zip(empty).count() + z.len();
    v[0] ^ len as u8
}
