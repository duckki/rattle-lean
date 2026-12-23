// Local: MIR inputs for reference origins, stack products and control flow.
pub fn echo_ref(x: &bool) -> &bool {
    x
}

// The caller needs the returned reference in the next basic block.
pub fn read_echo(x: &bool) -> bool {
    *echo_ref(x)
}

// Keep two different roots in one local, then recover the second one.
pub fn packed(x: &bool, y: &bool) -> bool {
    let p = (x, y);
    *p.1
}

// Both reference footprints arrive in the same parameter holder.
pub fn unpacked(p: (&bool, &bool)) -> bool {
    *p.1
}

// rustc emits a Boolean SwitchInt, then joins both arms at the return.
pub fn choose(test: bool, other: bool) -> bool {
    if test {
        true
    } else {
        other
    }
}

// Read and write after a dynamic bounds check.
pub fn read(xs: &[bool], i: usize) -> bool {
    xs[i]
}

pub fn write(xs: &mut [bool], i: usize) {
    xs[i] = true;
}

// Redirect a counter and transfer the old reference to the caller.
pub fn replace_counter<'a>(slot: &mut &'a mut u32, next: &'a mut u32) -> &'a mut u32 {
    std::mem::replace(slot, next)
}
