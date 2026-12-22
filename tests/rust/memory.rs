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

pub fn wide(x: u8) -> u8 {
    let mut buf = [3, x, 5];
    let narrow = &raw mut buf;
    let raw: *mut [u8] = narrow;
    let data = raw as *mut u8;
    let pair = std::ptr::slice_from_raw_parts_mut(data, raw.len());
    // SAFETY: both pointers describe buf, and its second element is live.
    unsafe {
        (&mut *pair)[1] = x.wrapping_add(pair.len() as u8);
        *data.add(1)
    }
}

fn first_byte(buf: &[u8]) -> u8 {
    let raw = buf as *const [u8];
    if raw.len() == 0 {
        return 0;
    }
    // SAFETY: the nonempty slice provides a readable first byte.
    unsafe { *(raw as *const u8) }
}

pub fn raw_parts(x: u8) -> u8 {
    let data = 0usize as *const u8;
    let empty = std::ptr::slice_from_raw_parts(data, 0);
    if empty.is_null() && empty.len() == 0 {
        first_byte(&[x])
    } else {
        13
    }
}

unsafe fn increment(x: u8) -> u8 {
    x.wrapping_add(1)
}

pub fn callable(x: u8) -> u8 {
    let f: unsafe fn(u8) -> u8 = increment;
    let ptr = f as *const ();
    if ptr.is_null() {
        return 9;
    }
    // SAFETY: increment accepts every u8.
    unsafe { f(x) }
}

pub fn ordering(x: u8) -> u8 {
    match x.cmp(&44) {
        std::cmp::Ordering::Less => 13,
        std::cmp::Ordering::Equal => 14,
        std::cmp::Ordering::Greater => 15,
    }
}

pub fn callback(x: u8) -> u8 {
    let f: fn(u8) -> u8 = if x < 3 { |v| 42 / v } else { |v| v + 1 };
    f(x)
}

static OFFSET: u8 = 19;
static TABLE: [u8; 3] = [1, 3, 7];
fn table() -> &'static [u8; 3] {
    &TABLE
}
pub fn lookup(x: u8) -> u8 {
    let a = table();
    if &raw const *a == &raw const TABLE {
        a[x as usize] + OFFSET
    } else {
        0
    }
}

static mut CELL: u8 = 23;
// SAFETY: the comparison driver is the sole caller and runs on one thread.
unsafe fn replace_cell(x: u8) {
    unsafe {
        CELL = x;
    }
}
pub unsafe fn read_cell(x: u8) -> u8 {
    unsafe {
        replace_cell(x);
        let y = CELL;
        replace_cell(23);
        y
    }
}

// IterMut visits all three slots. Consuming both ends of Iter must not
// duplicate the last item or advance the front on an empty iterator.
pub fn iterator(x: u8) -> u8 {
    let mut a = [x, 2, 3];
    for n in &mut a {
        *n += 1;
    }
    let mut i = a.iter();
    let mut r = match i.next_back() {
        Some(n) => *n,
        None => 0,
    };
    for k in i {
        r += *k;
    }
    r
}

pub fn empty_items(x: u8) -> u8 {
    let mut n = x;
    for _ in &[(), (), ()] {
        n += 1;
    }
    for _ in &[0_u8; 0] {
        n += 1;
    }
    n
}

pub fn byte_order(x: u8) -> u8 {
    let a = u32::from_le_bytes([x, 2, 3, 4]);
    let b = a.to_be_bytes();
    let c = i16::from_be_bytes([x, 23]);
    let d = c.to_le_bytes();
    let e = u32::from_be(a).to_ne_bytes();
    b[3].wrapping_add(d[0]) ^ e[0] ^ (u32::from_ne_bytes(b) as u8) ^ d[1].reverse_bits()
}
pub fn float_bytes(x: u8) -> u8 {
    let a = f32::from_be_bytes([0x3f, 0x80, 0, x]);
    let b = a.to_le_bytes();
    let c = f64::from_le_bytes([x, 1, 2, 3, 4, 5, 6, 7]);
    let d = c.to_be_bytes();
    b[0].wrapping_add(d[7]) ^ b[3] ^ d[0]
}
pub fn layout_bytes(x: u8) -> u8 {
    let a = [u16::from(x); 3];
    let s: &[u16] = &a;
    (std::mem::size_of_val(s)
        + std::mem::align_of_val(s)
        + std::mem::size_of::<[u32; 3]>()
        + std::mem::align_of::<u64>()
        + std::mem::size_of_val("hello")) as u8
}

pub fn mapped_bytes(x: u8) -> u8 {
    let bytes = [x, 3, 7];
    let mut sum = 0;
    for b in bytes.iter().map(|b| b.reverse_bits()) {
        sum ^= b;
    }
    sum
}

pub fn unaligned(n: u8) -> u8 {
    let mut buf = [0u32; 3];
    let data = buf.as_mut_ptr().cast::<u8>();
    // SAFETY: both unaligned ranges are inside buf. All bytes start
    // initialized, and every resulting bit pattern is valid for u32.
    unsafe {
        let p = data.add(1).cast::<u32>();
        p.write_unaligned(u32::from_le_bytes([n, 42, 3, 4]));
        let r = std::ptr::read_unaligned(p as *const u32);
        let q = data.add(3).cast::<u16>();
        std::ptr::write_unaligned(q, u16::from_be_bytes([n, 17]));
        let v = q.read_unaligned();
        (r as u8).wrapping_add((v >> 8) as u8) ^ buf[1] as u8
    }
}

pub fn distance(n: u8) -> u8 {
    let data = [0u32; 6];
    let keep = Box::new(n);
    let p = data.as_ptr();
    // SAFETY: both pointers stay in data and q is at or after p.
    // All differences fit in isize and count whole elements or bytes.
    unsafe {
        let q = p.add((*keep % 6) as usize);
        let d = q.offset_from_unsigned(p);
        let e = p.offset_from(q);
        let f = q.byte_offset_from_unsigned(p.cast::<u8>());
        let g = p.byte_offset_from(q);
        (d as u8) ^ (e as u8).wrapping_mul(2) ^ (f as u8).wrapping_add(g as u8 / 2)
    }
}

pub fn wide_shift(n: u8) -> u8 {
    let data = [n, 2, 3, 4];
    let p = std::ptr::slice_from_raw_parts(data.as_ptr(), 3);
    let q = p.wrapping_byte_add(1);
    let r = p.with_addr(q.addr());
    // SAFETY: the shifted pointers still address three live bytes.
    unsafe { *(r as *const u8) + q.len() as u8 + r.len() as u8 }
}

pub fn zero_distance(n: u8) -> u8 {
    let a = [(); 1];
    let p = a.as_ptr();
    // Keep an allocation live across the panic so rustc emits a cleanup edge.
    let keep = Box::new(n);
    // SAFETY: the addresses are equal. Element distance panics for a
    // zero-sized type. Byte distance is defined and returns zero.
    unsafe {
        if n == 0 {
            p.offset_from(p) as u8
        } else {
            *keep ^ (p.byte_offset_from(p) as u8)
        }
    }
}

pub fn raw_view(n: u8) -> u8 {
    let mut data = [n, 7, 9];
    let p = data.as_mut_ptr();
    // SAFETY: both views stay in the live array and the mutable view
    // ends before the shared one. The contents are no longer used after drop.
    unsafe {
        let middle = std::slice::from_raw_parts_mut(p.add(1), 2);
        middle[1] ^= n;
        let result = std::slice::from_raw_parts(p, 3)[2];
        let mut owners = [Box::new(n), Box::new(n), Box::new(n)];
        let replacement = [Box::new(n), Box::new(result), Box::new(n)];
        // Destroy each box once. Replace the entire array without
        // reading or dropping the old contents before leaving the scope.
        let first = owners.as_mut_ptr();
        std::ptr::drop_in_place(first);
        std::ptr::drop_in_place(std::ptr::slice_from_raw_parts_mut(first.add(1), 2));
        std::ptr::write(&raw mut owners, replacement);
        *owners[1]
    }
}

pub fn init_stack(n: u8) -> u8 {
    let mut x = std::mem::MaybeUninit::<u8>::uninit();
    x.write(n);
    // SAFETY: write initialized the byte. The raw access and references
    // do not overlap, and reading a u8 leaves a valid copy.
    unsafe {
        *x.as_mut_ptr() += 1;
        let a = *x.assume_init_ref();
        *x.assume_init_mut() ^= n;
        let b = x.assume_init_read();
        a ^ b.wrapping_add(x.assume_init())
    }
}

pub fn init_heap(n: u8) -> u8 {
    let mut b = Box::<u8>::new_uninit();
    b.write(n);
    // SAFETY: the payload is initialized and exactly one Box is
    // reconstructed from the pointer returned by into_raw.
    unsafe {
        let p = Box::into_raw(b.assume_init());
        *Box::from_raw(p)
    }
}

pub fn manual(n: u8) -> u8 {
    let mut owner = std::mem::ManuallyDrop::new(Box::new(n));
    // SAFETY: the old owner is never read after take. The initialized
    // box is read by reference and destroyed exactly once in its new slot.
    unsafe {
        let mut slot = std::mem::MaybeUninit::new(std::mem::ManuallyDrop::take(&mut owner));
        let byte = **slot.assume_init_ref();
        slot.assume_init_drop();
        byte
    }
}
