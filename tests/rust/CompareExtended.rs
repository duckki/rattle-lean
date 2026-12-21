// Local: Native observations for linked calls, ownership and manual polling.
mod client;
mod dispatch;
#[allow(dead_code)]
mod memory;
#[allow(dead_code)]
mod owned;
mod suspend;
mod tree;
use std::panic::{catch_unwind, UnwindSafe};
use std::task::{Context, Waker};

fn observe(f: impl FnOnce() -> u8 + UnwindSafe) -> String {
    catch_unwind(f).map_or("null".into(), |n| n.to_string())
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    client::discard(5);
    let client =
        [(7, 3), (7, 252), (7, 253), (108, 255)].map(|(x, y)| observe(|| client::compute(x, y)));
    let owned = [
        observe(|| owned::observe(7)),
        observe(|| owned::observe(255)),
        observe(|| owned::boxed_guard(9)),
        observe(|| owned::boxed_guard(254)),
        observe(|| owned::test(10)),
        observe(|| owned::generic(4)),
        observe(|| owned::generic(253)),
        observe(|| owned::read_back(61)),
        observe(|| owned::once(2)),
        observe(|| owned::once(255)),
    ];
    let mut dispatch = Vec::new();
    for f in [
        dispatch::bill,
        dispatch::discounted,
        dispatch::observe,
        dispatch::cleanup,
        dispatch::wrapped,
        dispatch::charged,
    ] {
        for x in [0, 7, 125, 126, 128, 255] {
            dispatch.push(observe(|| f(x)));
        }
    }
    let mut memory = Vec::new();
    for f in [
        memory::float,
        memory::limits,
        memory::character,
        memory::ranges,
        memory::addresses,
        memory::text,
        memory::constants,
        memory::bulk,
        memory::exchange,
        memory::question,
    ] {
        for x in [0, 1, 2, 3, 44, 127, 255] {
            memory.push(observe(|| f(x)));
        }
    }
    let tree = [0, 7, 254, 255].map(|x| observe(|| tree::run(x)));
    let suspend = [
        (17, false),
        (17, true),
        (254, true),
        (255, false),
        (255, true),
    ]
    .map(|(x, twice)| {
        observe(|| suspend::drive(x, &mut Context::from_waker(Waker::noop()), twice))
    });
    println!(
        r#"{{"client":[{}],"owned":[{}],"suspend":[{}],"dispatch":[{}],"tree":[{}],"memory":[{}]}}"#,
        client.join(","),
        owned.join(","),
        suspend.join(","),
        dispatch.join(","),
        tree.join(","),
        memory.join(",")
    );
}
