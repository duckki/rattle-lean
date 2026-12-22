// Local: Rust 1.100.1 owned UTF-8 strings built on the linked Vec model.
include!("vec.rs");

pub struct String {
    bytes: Vec<u8>,
}

pub fn rattle_string_new() -> String {
    String {
        bytes: rattle_vec_new(),
    }
}

pub fn rattle_string_with_capacity(n: usize) -> String {
    String {
        bytes: rattle_vec_with_capacity(n),
    }
}

pub fn rattle_string_len(s: &String) -> usize {
    s.bytes.len
}
pub fn rattle_string_is_empty(s: &String) -> bool {
    s.bytes.len == 0
}
pub fn rattle_string_capacity(s: &String) -> usize {
    s.bytes.cap
}

pub fn rattle_string_reserve(s: &mut String, n: usize) {
    rattle_vec_reserve(&mut s.bytes, n)
}

pub fn rattle_string_reserve_exact(s: &mut String, n: usize) {
    rattle_vec_reserve_exact(&mut s.bytes, n)
}

pub fn rattle_string_clear(s: &mut String) {
    rattle_vec_clear(&mut s.bytes);
}

pub fn rattle_string_as_bytes(s: &String) -> &[u8] {
    rattle_vec_as_slice(&s.bytes)
}

pub fn rattle_string_into_bytes(s: String) -> Vec<u8> {
    s.bytes
}

pub fn rattle_string_as_str(s: &String) -> &str {
    let raw = ptr::slice_from_raw_parts(s.bytes.data, s.bytes.len);
    // SAFETY: all public operations maintain UTF-8 in the live prefix.
    unsafe { &*(raw as *const str) }
}

pub fn rattle_string_full(s: &String, _: std::ops::RangeFull) -> &str {
    rattle_string_as_str(s)
}

fn rattle_string_boundary(s: &String, at: usize) -> bool {
    at == s.bytes.len || (at < s.bytes.len && (*rattle_vec_index(&s.bytes, at) & 0xc0) != 0x80)
}

pub fn rattle_string_range(s: &String, range: std::ops::Range<usize>) -> &str {
    if range.start > range.end
        || !rattle_string_boundary(s, range.start)
        || !rattle_string_boundary(s, range.end)
    {
        panic!("invalid string range");
    }
    // SAFETY: the range lies in the live prefix and spans whole scalars.
    unsafe {
        let start = s.bytes.data.add(range.start);
        let raw = ptr::slice_from_raw_parts(start, range.end - range.start);
        &*(raw as *const str)
    }
}

pub fn rattle_string_truncate(s: &mut String, len: usize) {
    if len >= s.bytes.len {
        return;
    }
    if !rattle_string_boundary(s, len) {
        panic!("invalid string boundary");
    }
    rattle_vec_truncate(&mut s.bytes, len);
}

pub fn rattle_string_push_str(s: &mut String, text: &str) {
    let n = text.len();
    let v = &mut s.bytes;
    rattle_vec_reserve(v, n);
    // SAFETY: text cannot alias the mutable buffer. The suffix fits
    // after reserve and appending complete UTF-8 preserves validity.
    unsafe {
        ptr::copy_nonoverlapping(text.as_bytes().as_ptr(), v.data.add(v.len), n);
    }
    v.len += n;
}

pub fn rattle_string_from(text: &str) -> String {
    let mut s = rattle_string_with_capacity(text.len());
    rattle_string_push_str(&mut s, text);
    s
}

pub fn rattle_string_clone(s: &String) -> String {
    rattle_string_from(rattle_string_as_str(s))
}

pub fn rattle_string_add(mut s: String, text: &str) -> String {
    rattle_string_push_str(&mut s, text);
    s
}

pub fn rattle_string_push(s: &mut String, ch: char) {
    let v = &mut s.bytes;
    let n = ch as u32;
    if n < 0x80 {
        rattle_vec_push(v, n as u8);
        return;
    }
    // Reserve the complete scalar before writing its leading byte.
    if n < 0x800 {
        rattle_vec_reserve(v, 2);
        rattle_vec_push(v, 0xc0 | (n >> 6) as u8);
    } else {
        if n < 0x10000 {
            rattle_vec_reserve(v, 3);
            rattle_vec_push(v, 0xe0 | (n >> 12) as u8);
        } else {
            rattle_vec_reserve(v, 4);
            rattle_vec_push(v, 0xf0 | (n >> 18) as u8);
            rattle_vec_push(v, 0x80 | ((n >> 12) as u8 & 0x3f));
        }
        rattle_vec_push(v, 0x80 | ((n >> 6) as u8 & 0x3f));
    }
    rattle_vec_push(v, 0x80 | (n as u8 & 0x3f));
}

pub fn rattle_string_pop(s: &mut String) -> Option<char> {
    let len = s.bytes.len;
    if len == 0 {
        return None;
    }
    let mut start = len - 1;
    while !rattle_string_boundary(s, start) {
        start -= 1;
    }
    let first = *rattle_vec_index(&s.bytes, start);
    let mut n = if first < 0x80 {
        first
    } else if first < 0xe0 {
        first & 0x1f
    } else if first < 0xf0 {
        first & 0x0f
    } else {
        first & 0x07
    } as u32;
    let mut i = start + 1;
    while i < len {
        n = (n << 6) | ((*rattle_vec_index(&s.bytes, i) & 0x3f) as u32);
        i += 1;
    }
    s.bytes.len = start;
    // SAFETY: the decoded suffix was one complete scalar in valid UTF-8.
    Some(unsafe { char::from_u32_unchecked(n) })
}
