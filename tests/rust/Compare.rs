// Local: Rust MIR comparison fixture for tools/check_rust_mir.py.
#[path = "core.rs"]
mod sample;

use std::panic::{catch_unwind, UnwindSafe};

fn observe(f: impl FnOnce() -> u32 + UnwindSafe) -> String {
    catch_unwind(f).map_or("null".to_owned(), |v| v.to_string())
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut values = Vec::new();
    for x in [0u8, 1, 21, 127, 128, 254, 255] {
        values.push(observe(|| sample::identity(x).into()));
        values.push(observe(|| sample::use_identity(x).into()));
        values.push(observe(|| sample::twice(x).into()));
        values.push(observe(|| sample::via_call(x).into()));
        values.push(observe(|| sample::add(x, 3).into()));
        values.push(observe(|| sample::slice_call(x).into()));
        values.push(observe(|| sample::option_value(x).into()));
        values.push(observe(|| sample::result_value(255, x).into()));
        values.push(observe(|| sample::last_use(x).into()));
        values.push(observe(|| sample::accumulate(x, 2).into()));
        values.push(observe(|| sample::nested(x).into()));
    }
    for x in [i8::MIN, -7, 0, 7, i8::MAX] {
        values.push(observe(|| sample::negate(x).into()));
        values.push(observe(|| sample::shift(3, x as u8).into()));
        for y in [-1, 0, 2] {
            values.push(observe(|| sample::divide_signed(x, y).into()));
        }
    }
    for n in [0, 1, 2, 5, 12, 13] {
        values.push(observe(|| sample::factorial(n)));
    }
    for i in 0..5 {
        values.push(observe(|| sample::select([7, 11, 13], i).into()));
    }
    for (start, end) in [(-3, 2), (4, 4), (7, 1), (-128, -126), (125, 127)] {
        values.push(observe(|| sample::range_sum(start, end).into()));
    }
    for x in 0u8..=255 {
        values.push(observe(|| sample::score(x).into()));
    }
    println!("[{}]", values.join(","));
}
