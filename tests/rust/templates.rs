// Local: Exercise non-default binder order and a normal trait call without Copy.
pub fn replicate<const LEN: usize, A: Copy>(value: A) -> [A; LEN] {
    [value; LEN]
}

pub fn combine<U: core::ops::Add<Output = U>>(left: U, right: U) -> U {
    left.add(right)
}
