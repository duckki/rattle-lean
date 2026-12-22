// Local: Capture a real assembly site and explicitly bind a model before execution.
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
pub fn via_asm(mut value: usize) -> usize {
    unsafe {
        std::arch::asm!("/* {0} */", inout(reg) value, options(nomem, nostack, preserves_flags));
    }
    value
}

pub fn model(value: usize) -> usize {
    value
}
