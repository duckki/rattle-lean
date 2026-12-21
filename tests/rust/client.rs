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
