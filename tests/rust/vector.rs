// Local: Read a borrowed vector through the standard library inlined by rustc.
#![forbid(unsafe_code)]
pub fn inspect(input: &Vec<u8>, index: usize) -> u8 {
    if input.is_empty() {
        input.capacity() as u8
    } else {
        input[index] ^ (input.len() as u8)
    }
}
