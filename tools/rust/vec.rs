// Local: Generic library bodies for non-inlined Rust 1.100.1 Vec calls.
// Compiled to MIR only. The translator binds the two storage operations
// below to Rattle page mappings. Every live allocation has at least one byte.
use std::mem::size_of;
use std::ptr;

extern "Rust" {
    fn rattle_map_bytes(bytes: usize) -> *mut u8;
    fn rattle_unmap_bytes(data: *mut u8, bytes: usize);
}

// Exactly the first len elements are initialized. The model owns the whole
// capacity. These fields are private and make no Rust ABI promise.
pub struct Vec<T> {
    data: *mut T,
    len: usize,
    cap: usize,
}

struct RattleVecAllocation {
    data: *mut u8,
    bytes: usize,
}

impl Drop for RattleVecAllocation {
    fn drop(&mut self) {
        // SAFETY: this guard receives the original pointer and mapping size.
        unsafe { rattle_unmap_bytes(self.data, self.bytes) }
    }
}

fn rattle_vec_bytes<T>(cap: usize) -> usize {
    let size = size_of::<T>();
    if size == 0 || cap == 0 {
        return 1;
    }
    if cap > (isize::MAX as usize) / size {
        panic!("capacity overflow");
    }
    cap * size
}

impl<T> Drop for Vec<T> {
    fn drop(&mut self) {
        // Release on the normal and unwinding paths after all live elements.
        let _guard = RattleVecAllocation {
            data: self.data.cast::<u8>(),
            bytes: rattle_vec_bytes::<T>(self.cap),
        };
        rattle_vec_clear(self);
    }
}

pub fn rattle_vec_with_capacity<T>(cap: usize) -> Vec<T> {
    let bytes = rattle_vec_bytes::<T>(cap);
    // SAFETY: the mapping provides aligned storage or aborts. No value of
    // type T is read from it until it has been initialized.
    let data = unsafe { rattle_map_bytes(bytes) }.cast::<T>();
    let cap = if size_of::<T>() == 0 { usize::MAX } else { cap };
    Vec { data, len: 0, cap }
}

pub fn rattle_vec_new<T>() -> Vec<T> {
    rattle_vec_with_capacity(0)
}

pub fn rattle_vec_len<T>(v: &Vec<T>) -> usize {
    v.len
}
pub fn rattle_vec_capacity<T>(v: &Vec<T>) -> usize {
    v.cap
}
pub fn rattle_vec_is_empty<T>(v: &Vec<T>) -> bool {
    v.len == 0
}
pub fn rattle_vec_as_ptr<T>(v: &Vec<T>) -> *const T {
    v.data
}
pub fn rattle_vec_as_mut_ptr<T>(v: &mut Vec<T>) -> *mut T {
    v.data
}

pub fn rattle_vec_as_slice<T>(v: &Vec<T>) -> &[T] {
    // SAFETY: borrow the initialized prefix for the lifetime of v.
    unsafe { std::slice::from_raw_parts(v.data, v.len) }
}

pub fn rattle_vec_as_mut_slice<T>(v: &mut Vec<T>) -> &mut [T] {
    // SAFETY: the borrow of v gives exclusive access to its live prefix.
    unsafe { std::slice::from_raw_parts_mut(v.data, v.len) }
}

pub fn rattle_vec_index<T>(v: &Vec<T>, i: usize) -> &T {
    &rattle_vec_as_slice(v)[i]
}

pub fn rattle_vec_index_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    &mut rattle_vec_as_mut_slice(v)[i]
}

pub fn rattle_vec_iter<T>(v: &Vec<T>) -> std::slice::Iter<'_, T> {
    rattle_vec_as_slice(v).iter()
}

pub fn rattle_vec_iter_mut<T>(v: &mut Vec<T>) -> std::slice::IterMut<'_, T> {
    rattle_vec_as_mut_slice(v).iter_mut()
}

fn rattle_vec_reallocate<T>(v: &mut Vec<T>, cap: usize) {
    let bytes = rattle_vec_bytes::<T>(cap);
    let old = rattle_vec_bytes::<T>(v.cap);
    // SAFETY: cap >= len and both mappings are live and disjoint. Move
    // the initialized prefix, then release the old storage without drop.
    unsafe {
        let data = rattle_map_bytes(bytes).cast::<T>();
        ptr::copy_nonoverlapping(v.data, data, v.len);
        rattle_unmap_bytes(v.data.cast::<u8>(), old);
        v.data = data;
        v.cap = cap;
    }
}

fn rattle_vec_grow<T>(v: &mut Vec<T>, extra: usize, exact: bool) {
    if extra <= v.cap - v.len {
        return;
    }
    if extra > usize::MAX - v.len {
        panic!("capacity overflow");
    }
    let mut cap = v.len + extra;
    let size = size_of::<T>();
    if !exact {
        let min = if size == 1 {
            8
        } else if size <= 1024 {
            4
        } else {
            1
        };
        let doubled = v.cap * 2;
        if cap < doubled {
            cap = doubled;
        }
        if cap < min {
            cap = min;
        }
    }
    rattle_vec_reallocate(v, cap);
}

pub fn rattle_vec_reserve<T>(v: &mut Vec<T>, extra: usize) {
    rattle_vec_grow(v, extra, false)
}
pub fn rattle_vec_reserve_exact<T>(v: &mut Vec<T>, extra: usize) {
    rattle_vec_grow(v, extra, true)
}
pub fn rattle_vec_shrink_to_fit<T>(v: &mut Vec<T>) {
    if size_of::<T>() != 0 && v.len < v.cap {
        let len = v.len;
        rattle_vec_reallocate(v, len);
    }
}

pub fn rattle_vec_push<T>(v: &mut Vec<T>, item: T) {
    rattle_vec_reserve(v, 1);
    // SAFETY: the next slot is now available, and its old contents are dead.
    unsafe { v.data.add(v.len).write(item) }
    v.len += 1;
}

pub fn rattle_vec_pop<T>(v: &mut Vec<T>) -> Option<T> {
    if v.len == 0 {
        return None;
    }
    v.len -= 1;
    // SAFETY: the former last element is initialized and no longer owned by v.
    Some(unsafe { v.data.add(v.len).read() })
}

pub fn rattle_vec_truncate<T>(v: &mut Vec<T>, len: usize) {
    if len >= v.len {
        return;
    }
    let count = v.len - len;
    v.len = len;
    // SAFETY: retire the initialized tail before drop so unwinding never
    // drops it twice. Slice glue runs the remaining drops after a panic.
    unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(v.data.add(len), count)) }
}

pub fn rattle_vec_clear<T>(v: &mut Vec<T>) {
    rattle_vec_truncate(v, 0);
}

pub fn rattle_vec_insert<T>(v: &mut Vec<T>, index: usize, item: T) {
    if index > v.len {
        panic!("index out of bounds");
    }
    rattle_vec_reserve(v, 1);
    // SAFETY: reserve left one spare slot. The shift may overlap.
    unsafe {
        let at = v.data.add(index);
        ptr::copy(at, at.add(1), v.len - index);
        at.write(item);
    }
    v.len += 1;
}

pub fn rattle_vec_remove<T>(v: &mut Vec<T>, index: usize) -> T {
    if index >= v.len {
        panic!("index out of bounds");
    }
    v.len -= 1;
    // SAFETY: move out one live element, closing the hole by a left shift.
    unsafe {
        let at = v.data.add(index);
        let item = at.read();
        ptr::copy(at.add(1), at, v.len - index);
        item
    }
}

pub fn rattle_vec_swap_remove<T>(v: &mut Vec<T>, index: usize) -> T {
    if index >= v.len {
        panic!("index out of bounds");
    }
    v.len -= 1;
    // SAFETY: move the last element only if there is a hole before it.
    unsafe {
        let at = v.data.add(index);
        let item = at.read();
        if index != v.len {
            at.write(v.data.add(v.len).read());
        }
        item
    }
}

pub fn rattle_vec_append<T>(v: &mut Vec<T>, other: &mut Vec<T>) {
    rattle_vec_reserve(v, other.len);
    // SAFETY: distinct owners, and the destination has enough space.
    unsafe {
        ptr::copy_nonoverlapping(other.data, v.data.add(v.len), other.len);
    }
    v.len += other.len;
    other.len = 0;
}

pub fn rattle_vec_from_array<T, const N: usize>(values: [T; N]) -> Vec<T> {
    let mut v = rattle_vec_with_capacity(N);
    for item in values {
        rattle_vec_push(&mut v, item);
    }
    v
}

// Bound only for primitive types with a pure, bitwise Clone.
pub fn rattle_vec_from_elem<T: Copy>(x: T, count: usize) -> Vec<T> {
    let mut v = rattle_vec_with_capacity(count);
    while v.len < count {
        rattle_vec_push(&mut v, x);
    }
    v
}

// The vec![a, b, ...] expansion fills a fresh boxed array first. At
// this call every slot is initialized. Transfer the mapping unchanged.
pub unsafe fn rattle_vec_from_box<T, const N: usize>(
    values: Box<std::mem::MaybeUninit<[T; N]>>,
) -> Vec<T> {
    let data = Box::into_raw(values).cast::<T>();
    let cap = if size_of::<T>() == 0 { usize::MAX } else { N };
    Vec { data, len: N, cap }
}

// A consuming iterator owns the same mapping. Only [start, end) remains
// live. A moved element must never be read or destroyed by this owner.
pub struct RattleVecIter<T> {
    data: *mut T,
    start: usize,
    end: usize,
    cap: usize,
}

pub fn rattle_vec_into_iter<T>(v: Vec<T>) -> RattleVecIter<T> {
    let it = RattleVecIter {
        data: v.data,
        start: 0,
        end: v.len,
        cap: v.cap,
    };
    std::mem::forget(v);
    it
}

pub fn rattle_vec_next<T>(it: &mut RattleVecIter<T>) -> Option<T> {
    if it.start == it.end {
        return None;
    }
    let i = it.start;
    it.start += 1;
    // SAFETY: the old first element is now excluded from the live range.
    Some(unsafe { it.data.add(i).read() })
}

pub fn rattle_vec_next_back<T>(it: &mut RattleVecIter<T>) -> Option<T> {
    if it.start == it.end {
        return None;
    }
    it.end -= 1;
    // SAFETY: the old last element is now excluded from the live range.
    Some(unsafe { it.data.add(it.end).read() })
}

pub fn rattle_vec_iter_len<T>(it: &RattleVecIter<T>) -> usize {
    it.end - it.start
}

pub fn rattle_vec_remaining<T>(it: &RattleVecIter<T>) -> &[T] {
    // SAFETY: this shared borrow covers exactly the live range.
    unsafe { std::slice::from_raw_parts(it.data.add(it.start), it.end - it.start) }
}

impl<T> Drop for RattleVecIter<T> {
    fn drop(&mut self) {
        let _guard = RattleVecAllocation {
            data: self.data.cast::<u8>(),
            bytes: rattle_vec_bytes::<T>(self.cap),
        };
        // SAFETY: destroy only the remaining items before releasing the
        // original allocation, including on the unwind path.
        unsafe {
            let first = self.data.add(self.start);
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(first, self.end - self.start));
        }
    }
}

pub fn rattle_vec_collect<T, I: Iterator<Item = T>>(mut iter: I) -> Vec<T> {
    let mut v = rattle_vec_new();
    while let Some(item) = iter.next() {
        rattle_vec_push(&mut v, item);
    }
    v
}
