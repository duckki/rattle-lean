// Local: Native observations for linked calls, ownership and manual polling.
mod client;
mod collections;
mod dispatch;
mod iterators;
#[allow(dead_code)]
mod memory;
#[allow(dead_code)]
mod owned;
#[allow(dead_code)]
mod patterns;
#[allow(dead_code)]
mod records;
mod strings;
mod suspend;
mod tree;
mod vector;
mod views;
use std::panic::{catch_unwind, UnwindSafe};
use std::task::{Context, Waker};

fn observe(f: impl FnOnce() -> u8 + UnwindSafe) -> String {
    catch_unwind(f).map_or("null".into(), |n| n.to_string())
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    client::discard(5);
    let mut client = [(7, 3), (7, 252), (7, 253), (108, 255)]
        .map(|(x, y)| observe(|| client::compute(x, y)))
        .to_vec();
    for f in [
        client::consume,
        client::read,
        client::recover,
        client::defaulted,
    ] {
        for n in [0, 7, 125, 126, 128, 255] {
            client.push(observe(|| f(n)));
        }
    }
    let mut vector = Vec::new();
    for len in 0..=2 {
        let mut input = Vec::with_capacity(2);
        input.extend_from_slice(&[23, 252][..len]);
        for i in 0..=2 {
            vector.push(observe(|| vector::inspect(&input, i)));
        }
    }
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
        observe(|| owned::boxed_slice(9)),
        observe(|| owned::boxed_slice(255)),
        observe(|| owned::slice_guards(8)),
        observe(|| owned::slice_guards(255)),
        observe(|| owned::slice_zst(44)),
        observe(|| owned::explicit_drop(4)),
        observe(|| owned::explicit_drop(254)),
    ];
    let mut iterators = Vec::new();
    for f in [
        iterators::direct,
        iterators::forwarded,
        iterators::drained,
        iterators::split_cost,
        iterators::collection,
        iterators::dynamic,
        iterators::array_ends,
        iterators::array_empty,
        iterators::array_break,
        iterators::builtin,
        iterators::array_generic,
        iterators::blanket,
        iterators::lazy,
        iterators::select_map,
        iterators::filtered_cost,
        iterators::mapped_bound,
        iterators::bump,
        iterators::zipped,
        iterators::chained,
        iterators::flat,
        iterators::flat_ranges,
        iterators::zip_cost,
        iterators::flat_cost,
    ] {
        for x in [0, 1, 3, 7, 129, 254, 255] {
            iterators.push(observe(|| f(x)));
        }
    }
    let mut dispatch = Vec::new();
    for f in [
        dispatch::bill,
        dispatch::discounted,
        dispatch::observe,
        dispatch::cleanup,
        dispatch::wrapped,
        dispatch::charged,
        dispatch::dyn_wrapped,
        dispatch::owned_drop,
        dispatch::redeem_once,
        dispatch::quoted,
        dispatch::quoted_direct,
        dispatch::blanket,
        dispatch::specialized,
    ] {
        for x in [0, 7, 125, 126, 128, 255] {
            dispatch.push(observe(|| f(x)));
        }
    }
    for f in [
        dispatch::dyn_bill,
        dispatch::owned_bill,
        dispatch::dyn_layout,
    ] {
        for double in [false, true] {
            for x in [0, 7, 125, 126, 128, 255] {
                dispatch.push(observe(|| f(x, double)));
            }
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
        memory::wide,
        memory::raw_parts,
        memory::callable,
        memory::ordering,
        memory::callback,
        memory::lookup,
        memory::iterator,
        memory::empty_items,
        memory::byte_order,
        memory::float_bytes,
        memory::layout_bytes,
        memory::mapped_bytes,
        memory::unaligned,
        memory::distance,
        memory::wide_shift,
        memory::zero_distance,
        memory::raw_view,
        memory::init_stack,
        memory::init_heap,
        memory::manual,
        // SAFETY: this driver accesses the private cell on a single thread.
        |x| unsafe { memory::read_cell(x) },
    ] {
        for x in [0, 1, 2, 3, 44, 127, 255] {
            memory.push(observe(|| f(x)));
        }
    }
    let mut patterns = Vec::new();
    for f in [patterns::specialize, patterns::measured] {
        for x in [0, 1, 7, 128, 255] {
            patterns.push(observe(|| f(x)));
        }
    }
    let mut records = Vec::new();
    for f in [
        records::code,
        records::message,
        records::table,
        records::aliases,
    ] {
        for x in [0, 1, 2, 255] {
            records.push(observe(|| f(x)));
        }
    }
    let tree = [0, 7, 254, 255].map(|x| observe(|| tree::run(x)));
    let mut suspend = [
        (17, false),
        (17, true),
        (254, true),
        (255, false),
        (255, true),
    ]
    .map(|(x, twice)| observe(|| suspend::drive(x, &mut Context::from_waker(Waker::noop()), twice)))
    .to_vec();
    for (x, times) in [
        (17, 1),
        (17, 2),
        (17, 3),
        (254, 3),
        (248, 1),
        (248, 2),
        (248, 3),
        (255, 1),
        (255, 2),
    ] {
        suspend.push(observe(|| {
            suspend::poll_three(x, &mut Context::from_waker(Waker::noop()), times)
        }));
    }
    for f in [suspend::cancel_guard, suspend::cancel_capture] {
        for x in [7, 255] {
            for bit in [false, true] {
                suspend.push(observe(|| {
                    f(x, &mut Context::from_waker(Waker::noop()), bit)
                }));
            }
        }
    }
    let mut collections = Vec::new();
    for f in [
        collections::mutate,
        collections::edit,
        collections::append,
        collections::checked,
        collections::units,
        collections::overflow,
        collections::charges,
        collections::nested,
        collections::literal,
        collections::literal_drop,
        collections::through_bounds,
        collections::both_ends,
        collections::collected,
        collections::recollect,
        collections::empty_arrays,
    ] {
        for n in [0, 1, 2, 3, 128, 254, 255] {
            collections.push(observe(|| f(n)));
        }
    }
    let mut views = Vec::new();
    for f in [
        views::split,
        views::lookup,
        views::sections,
        views::optional,
        views::checked_ranges,
        views::copy_length,
        views::borrowed,
        views::drop_fallback,
        views::empty,
    ] {
        for n in [0, 1, 2, 3, 4, 5, 6, 7, 127, 254, 255] {
            views.push(observe(|| f(n)));
        }
    }
    let mut strings = Vec::new();
    for f in [
        strings::build,
        strings::unicode,
        strings::boundaries,
        strings::truncate,
        strings::clone_add,
        strings::bytes,
        strings::empty,
    ] {
        for n in [0, 1, 2, 3, 4, 5, 6, 127, 128, 255] {
            strings.push(observe(|| f(n)));
        }
    }
    println!(
        r#"{{"client":[{}],"vector":[{}],"owned":[{}],"suspend":[{}],"dispatch":[{}],"iterators":[{}],"tree":[{}],"memory":[{}],"patterns":[{}],"records":[{}],"collections":[{}],"strings":[{}],"views":[{}]}}"#,
        client.join(","),
        vector.join(","),
        owned.join(","),
        suspend.join(","),
        dispatch.join(","),
        iterators.join(","),
        tree.join(","),
        memory.join(","),
        patterns.join(","),
        records.join(","),
        collections.join(","),
        strings.join(","),
        views.join(",")
    );
}
