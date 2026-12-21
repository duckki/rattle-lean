// Local: Poll a pinned future that has no suspension points.
#![forbid(unsafe_code)]

use std::{
    future::Future,
    task::{Context, Poll},
};

pub async fn ready(x: u8) -> u8 {
    x + 1
}

pub fn drive(x: u8, cx: &mut Context<'_>, twice: bool) -> u8 {
    let mut future = std::pin::pin!(ready(x));
    if twice {
        let _ = future.as_mut().poll(cx);
    }
    match future.poll(cx) {
        Poll::Ready(n) => n,
        Poll::Pending => 0,
    }
}

pub async fn empty() -> bool {
    true
}

pub fn drive_empty(cx: &mut Context<'_>) -> bool {
    let future = std::pin::pin!(empty());
    match future.poll(cx) {
        Poll::Ready(value) => value,
        Poll::Pending => false,
    }
}
