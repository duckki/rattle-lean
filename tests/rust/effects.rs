// Local: Single-threaded call effects and reborrow contracts on Rust 1.100.1.
#![forbid(unsafe_code)]

pub fn panel(pair: &mut (u32, bool)) -> (&mut u32, &bool) {
    controls(pair)
}

fn controls(pair: &mut (u32, bool)) -> (&mut u32, &bool) {
    (&mut pair.0, &pair.1)
}

pub fn refresh<'s, 'a>(slot: &'s mut &'a mut u32, new: &'a mut u32) -> &'s mut u32 {
    reset(slot, new)
}

fn reset<'s, 'a>(slot: &'s mut &'a mut u32, new: &'a mut u32) -> &'s mut u32 {
    *slot = new;
    &mut **slot
}

pub fn reconnect<'s, 'a>(slot: &'s mut &'a mut u32, new: &'a mut u32) -> &'s mut &'a mut u32 {
    connect(slot, new)
}

fn connect<'s, 'a>(slot: &'s mut &'a mut u32, new: &'a mut u32) -> &'s mut &'a mut u32 {
    *slot = new;
    slot
}

pub fn wire<'a>(red: &mut &'a mut u32, blue: &mut &'a mut u32, pair: &'a mut (u32, u32)) {
    attach(red, blue, pair)
}

fn attach<'a>(red: &mut &'a mut u32, blue: &mut &'a mut u32, pair: &'a mut (u32, u32)) {
    *red = &mut pair.0;
    *blue = &mut pair.1;
}

pub fn dispatch<'a>(last: &mut &'a u32, a: &'a u32, b: &'a u32, flag: bool) -> &'a u32 {
    select(last, a, b, flag)
}

fn select<'a>(last: &mut &'a u32, a: &'a u32, b: &'a u32, flag: bool) -> &'a u32 {
    if flag {
        *last = a;
        b
    } else {
        *last = b;
        a
    }
}

pub fn revisit<'a>(slot: &mut &'a mut u32, spare: &'a mut u32) -> &'a mut u32 {
    let old = exchange(slot, spare);
    exchange(slot, old)
}

fn exchange<'a>(slot: &mut &'a mut u32, new: &'a mut u32) -> &'a mut u32 {
    std::mem::replace(slot, new)
}
