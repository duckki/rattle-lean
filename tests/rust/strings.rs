// Local: Non-inlined Rust 1.100.1 UTF-8 string operations.
#![forbid(unsafe_code)]

pub fn build(n: u8) -> u8 {
    let mut s = String::from("Hé");
    s.push(char::from(n));
    s.push_str("!");
    let b = s.as_bytes();
    (s.len() as u8) ^ b[3] ^ b[s.len() - 2].wrapping_add(3)
}

pub fn unicode(n: u8) -> u8 {
    let mut s = String::new();
    let ch = match n {
        0 => 'a',
        1 => 'ç',
        2 => '界',
        3 => '🦀',
        128 => '\u{10ffff}',
        _ => n as char,
    };
    s.push(ch);
    let bytes = s.as_bytes();
    let n = bytes.len();
    let tag = bytes[0] ^ bytes[n - 1] ^ n as u8;
    if let Some(tail) = s.pop() {
        tag ^ (tail as u32 >> 8) as u8 ^ tail as u8 ^ s.len() as u8
    } else {
        0
    }
}

pub fn boundaries(n: u8) -> u8 {
    let s = "abélève".to_string();
    let end = n as usize;
    let text = &s[1..end];
    text.len() as u8
}

pub fn truncate(n: u8) -> u8 {
    let mut s = "a🦀x".to_owned();
    s.truncate(n as usize);
    s.len() as u8
}

pub fn clone_add(n: u8) -> u8 {
    let mut s = String::with_capacity(1);
    s.push(char::from(n));
    let mut t = s.clone() + "ab";
    t += s.as_str();
    s.clear();
    if s.is_empty() {
        t.as_str().len() as u8 ^ t.as_bytes()[0]
    } else {
        0
    }
}

pub fn bytes(n: u8) -> u8 {
    let mut s = String::new();
    s.reserve_exact(1);
    s.push(char::from(n));
    let mut bytes = s.into_bytes();
    bytes.push(8);
    bytes[0] ^ (bytes.len() as u8)
}

pub fn empty(n: u8) -> u8 {
    let mut s = String::default();
    if let Some(c) = s.pop() {
        return c as u8;
    }
    s.push_str("abc");
    let extra = (n % 17) as usize;
    s.reserve(extra);
    if s.capacity() < s.len() + extra {
        return 0;
    }
    let text = &s[..];
    text.len() as u8 ^ n
}
