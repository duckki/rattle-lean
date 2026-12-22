// Local: Missing Rust 1.100.1 slice, Option and Result operations.
// Safety checks and unwinding are part of the compiled MIR.
use std::ops::Range;
use std::slice::{from_raw_parts, from_raw_parts_mut};
include!("option.rs");

pub fn rattle_option_as_mut<T>(v: &mut Option<T>) -> Option<&mut T> {
    match v {
        Some(x) => Some(x),
        None => None,
    }
}

pub fn rattle_option_ok_or<T, E>(opt: Option<T>, error: E) -> Result<T, E> {
    match opt {
        Some(x) => Ok(x),
        None => Err(error),
    }
}

pub fn rattle_option_replace<T>(v: &mut Option<T>, x: T) -> Option<T> {
    std::mem::replace(v, Some(x))
}

pub fn rattle_option_is_some<T>(v: &Option<T>) -> bool {
    matches!(v, Some(_))
}
pub fn rattle_option_is_none<T>(v: &Option<T>) -> bool {
    matches!(v, None)
}
pub fn rattle_result_is_ok<T, E>(v: &Result<T, E>) -> bool {
    matches!(v, Ok(_))
}
pub fn rattle_result_is_err<T, E>(v: &Result<T, E>) -> bool {
    matches!(v, Err(_))
}

pub fn rattle_result_err<T, E>(v: Result<T, E>) -> Option<E> {
    match v {
        Ok(_) => None,
        Err(e) => Some(e),
    }
}

pub fn rattle_result_as_ref<T, E>(v: &Result<T, E>) -> Result<&T, &E> {
    match v {
        Ok(x) => Ok(x),
        Err(e) => Err(e),
    }
}

pub fn rattle_result_as_mut<T, E>(v: &mut Result<T, E>) -> Result<&mut T, &mut E> {
    match v {
        Ok(x) => Ok(x),
        Err(e) => Err(e),
    }
}

pub fn rattle_get<T>(s: &[T], i: usize) -> Option<&T> {
    if i < s.len() {
        Some(&s[i])
    } else {
        None
    }
}

pub fn rattle_get_mut<T>(s: &mut [T], i: usize) -> Option<&mut T> {
    if i < s.len() {
        Some(&mut s[i])
    } else {
        None
    }
}

pub fn rattle_first<T>(s: &[T]) -> Option<&T> {
    rattle_get(s, 0)
}
pub fn rattle_first_mut<T>(s: &mut [T]) -> Option<&mut T> {
    rattle_get_mut(s, 0)
}
pub fn rattle_last_ref<T>(s: &[T]) -> Option<&T> {
    if s.len() == 0 {
        None
    } else {
        Some(&s[s.len() - 1])
    }
}
pub fn rattle_last_mut<T>(s: &mut [T]) -> Option<&mut T> {
    if s.len() == 0 {
        None
    } else {
        Some(&mut s[s.len() - 1])
    }
}

pub fn rattle_split_at<T>(s: &[T], i: usize) -> (&[T], &[T]) {
    let len = s.len();
    if i > len {
        panic!("split out of bounds");
    }
    let p = s.as_ptr();
    // SAFETY: the two ranges partition the input and preserve its lifetime.
    unsafe { (from_raw_parts(p, i), from_raw_parts(p.add(i), len - i)) }
}

pub fn rattle_split_at_mut<T>(s: &mut [T], i: usize) -> (&mut [T], &mut [T]) {
    let len = s.len();
    if i > len {
        panic!("split out of bounds");
    }
    let p = s.as_mut_ptr();
    // SAFETY: return disjoint initialized regions, using the original
    // exclusive borrow only to obtain the pointer and length.
    unsafe {
        (
            from_raw_parts_mut(p, i),
            from_raw_parts_mut(p.add(i), len - i),
        )
    }
}

pub fn rattle_range<T>(s: &[T], r: Range<usize>) -> &[T] {
    if r.start > r.end || r.end > s.len() {
        panic!("range out of bounds");
    }
    // SAFETY: both endpoints are in bounds, including an empty suffix.
    unsafe { from_raw_parts(s.as_ptr().add(r.start), r.end - r.start) }
}
pub fn rattle_range_mut<T>(s: &mut [T], r: Range<usize>) -> &mut [T] {
    if r.start > r.end || r.end > s.len() {
        panic!("range out of bounds");
    }
    // SAFETY: the returned region is part of the exclusive input borrow.
    unsafe { from_raw_parts_mut(s.as_mut_ptr().add(r.start), r.end - r.start) }
}

pub fn rattle_get_range<T>(s: &[T], r: Range<usize>) -> Option<&[T]> {
    if r.start > r.end || r.end > s.len() {
        None
    } else {
        Some(rattle_range(s, r))
    }
}
pub fn rattle_get_range_mut<T>(s: &mut [T], r: Range<usize>) -> Option<&mut [T]> {
    if r.start > r.end || r.end > s.len() {
        None
    } else {
        Some(rattle_range_mut(s, r))
    }
}
pub fn rattle_array_range<T, const N: usize>(s: &[T; N], r: Range<usize>) -> &[T] {
    rattle_range(s, r)
}
pub fn rattle_array_range_mut<T, const N: usize>(s: &mut [T; N], r: Range<usize>) -> &mut [T] {
    rattle_range_mut(s, r)
}
pub fn rattle_copy_from_slice<T: Copy>(dst: &mut [T], src: &[T]) {
    if dst.len() != src.len() {
        panic!("length mismatch");
    }
    // SAFETY: distinct valid regions of equal length and a Copy element.
    unsafe { std::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len()) }
}
