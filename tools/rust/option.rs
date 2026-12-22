// Local: Shared Option and Result bodies for automatic and explicit MIR linking.
pub fn unwrap_value<T>(x: Option<T>, fallback: T) -> T {
    match x {
        Some(y) => y,
        None => fallback,
    }
}
pub fn require_value<T>(value: Option<T>) -> T {
    match value {
        Some(x) => x,
        None => panic!("unwrap on None"),
    }
}
pub fn take_value<T>(value: &mut Option<T>) -> Option<T> {
    std::mem::replace(value, None)
}
pub fn option_ref<T>(value: &Option<T>) -> Option<&T> {
    match value {
        Some(x) => Some(x),
        None => None,
    }
}
pub fn result_ok<T, E>(value: Result<T, E>) -> Option<T> {
    match value {
        Ok(x) => Some(x),
        Err(_) => None,
    }
}
pub fn result_default<T, E>(value: Result<T, E>, fallback: T) -> T {
    match value {
        Ok(x) => x,
        Err(_) => fallback,
    }
}
