// Local: Source permissions, return origins and loop joins on Rust 1.100.1.
#![forbid(unsafe_code)]

pub fn reset(counter: &mut u32) -> u32 {
    *counter = 0;
    *counter
}

pub fn reset_field(state: &mut (u32, bool)) -> u32 {
    state.0 = 0;
    state.0
}

pub fn sample(reading: u32) -> u32 {
    let probe = &reading;
    *probe
}

pub fn take_reading(mut counter: u32) -> (u32, u32) {
    let current = &counter;
    let saved = *current;
    counter = 0;
    (saved, counter)
}

pub fn resample(reading: u32) -> u32 {
    let snapshot = {
        let raw = reading;
        let probe = &raw;
        *probe
    };
    let stable = &snapshot;
    *stable
}

pub fn retry(flag: &mut bool, mut pending: bool) -> &mut bool {
    let mut active = flag;
    while pending {
        let token = active;
        active = token;
        pending = false;
    }
    active
}

pub fn redirect<'a>(dest: &mut &'a mut u32, source: &'a mut u32) -> bool {
    let _previous = std::mem::replace(dest, source);
    true
}

pub fn replace_limit<'a>(dest: &mut &'a u32, limit: &'a u32) -> &'a u32 {
    std::mem::replace(dest, limit)
}

pub fn forward_cursor<'a, 'b>(cursor: &'a mut &'b mut u8) -> &'a mut &'b mut u8 {
    cursor
}

pub type Port<'a, 'b> = (&'a mut u32, &'b bool);

pub fn forward_port<'a, 'b>(port: Port<'a, 'b>) -> Port<'a, 'b> {
    port
}

pub enum Queue<'a> {
    Last(&'a mut u32),
    More(Box<Queue<'a>>),
}

pub fn forward_queue(queue: Queue<'_>) -> Queue<'_> {
    queue
}

// A slice header carries a data pointer and a length. References in
// the elements have their own lifetimes, independent of that header.
pub fn counters<'a, 'b>(slots: &'a mut [&'b mut u32]) -> &'a mut [&'b mut u32] {
    slots
}

pub fn limits<'a, 'b>(slots: &'a [&'b u32]) -> &'a [&'b u32] {
    slots
}

pub fn limit_at<'a>(limits: &[&'a u32], position: usize) -> &'a u32 {
    limits[position]
}

pub fn read_counter(slots: &[&mut u32], position: usize) -> u32 {
    *slots[position]
}

pub fn clear_counter(slots: &mut [&mut u32], position: usize) {
    *slots[position] = 0;
}

pub fn port_slice<'a, 'b, 'c>(ports: &'a mut [Port<'b, 'c>]) -> &'a mut [Port<'b, 'c>] {
    ports
}

pub fn set_slot<'a>(slots: &mut [&'a mut u32], i: usize, incoming: &'a mut u32) {
    slots[i] = incoming;
}

pub fn swap_slot<'a>(slots: &mut [&'a mut u32], i: usize, incoming: &'a mut u32) -> &'a mut u32 {
    std::mem::replace(&mut slots[i], incoming)
}

pub fn set_then_get<'a>(slots: &mut [&'a u32], i: usize, j: usize, incoming: &'a u32) -> &'a u32 {
    slots[i] = incoming;
    slots[j]
}

pub fn clear_ends(values: &mut [u32]) {
    if let [first, .., last] = values {
        *first = 0;
        *last = 0;
    }
}

pub fn changed_index(slots: &mut [&u32], mut i: usize) -> u32 {
    i = i.wrapping_add(1);
    *slots[i]
}

pub fn set_panel<'a>(values: &mut [&'a mut u32; 4], pos: usize, next: &'a mut u32) {
    values[pos] = next;
}

pub fn forward_set<'a>(p: &mut &mut [&'a bool; 4], pos: usize, flag: &'a bool) {
    p[pos] = flag;
}

pub fn leading<'a>(values: &'a mut [&mut u32]) -> &'a mut u32 {
    &mut *values[0]
}

pub fn set_first<'a>(slots: &mut [&'a mut u32], next: &'a mut u32) {
    slots[0] = next;
}

pub fn exchange_handles<'a>(left: &mut &'a mut u32, right: &mut &'a mut u32) {
    std::mem::swap(left, right)
}

pub fn exchange_views<'a>(left: &mut &'a bool, right: &mut &'a bool) {
    std::mem::swap(left, right)
}

pub fn exchange_nested<'a>(left: &mut &mut &'a mut u32, right: &mut &mut &'a mut u32) {
    std::mem::swap(*left, *right)
}

pub fn exchange_read<'b, 'a>(left: &'b mut &'a mut u32, right: &mut &'a mut u32) -> &'b mut u32 {
    std::mem::swap(left, right);
    &mut **left
}

pub fn rotate_ports<'a>(ports: &mut (&'a bool, &'a bool)) {
    *ports = (ports.1, ports.0);
}

pub fn hand_off<'a>(ports: &mut (&'a bool, &'a bool)) {
    rotate_ports(ports);
}

pub fn update_lamp<'a>(bank: &mut [&'a mut bool], pos: usize, lamp: &'a mut bool) -> &'a mut bool {
    std::mem::replace(&mut bank[pos], lamp)
}

pub fn test_lamps<'a>(station: (usize, &mut [&'a mut bool]), spare: &'a mut bool) -> &'a mut bool {
    let previous = update_lamp(station.1, station.0, spare);
    update_lamp(station.1, station.0, previous)
}

pub fn indicator(panel: &mut (u32, u32)) -> &u32 {
    reading(panel)
}

fn reading(panel: &mut (u32, u32)) -> &u32 {
    &panel.1
}
