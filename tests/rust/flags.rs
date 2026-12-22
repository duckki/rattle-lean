// Local: A conditional move elaborates to a guarded drop in runtime MIR.
#![forbid(unsafe_code)]

pub fn maybe(x: Box<u8>, b: bool) -> Option<Box<u8>> {
    if b { Some(x) } else { None }
}
