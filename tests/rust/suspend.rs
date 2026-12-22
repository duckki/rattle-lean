// Local: Poll a pending child twice or cancel it after the first poll.
// The driver polls manually, so the child needs no wakeup service.
#![forbid(unsafe_code)]
use std::{
    future::Future,
    pin::Pin,
    task::{Context, Poll},
};
struct Once {
    ready: bool,
    x: u8,
}
impl Future for Once {
    type Output = u8;
    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u8> {
        let me = self.get_mut();
        if me.ready {
            Poll::Ready(me.x)
        } else {
            me.ready = true;
            Poll::Pending
        }
    }
}
impl Drop for Once {
    fn drop(&mut self) {
        self.x += 1;
    }
}
pub async fn wait(x: u8) -> u8 {
    Once { ready: false, x }.await + 1
}
pub fn drive(x: u8, cx: &mut Context<'_>, twice: bool) -> u8 {
    let mut future = std::pin::pin!(wait(x));
    let first = future.as_mut().poll(cx);
    if twice {
        match future.poll(cx) {
            Poll::Ready(n) => n,
            Poll::Pending => 0,
        }
    } else {
        match first {
            Poll::Ready(n) => n,
            Poll::Pending => 0,
        }
    }
}

// Keep a scalar and a guard across two different suspension points.
pub async fn carry(x: u8) -> u8 {
    let y = x ^ 5;
    let guard = Once {
        ready: true,
        x: x ^ 7,
    };
    let a = Once { ready: false, x }.await;
    let b = Once { ready: false, x: a }.await;
    y ^ b ^ guard.x
}
pub fn poll_three(x: u8, cx: &mut Context<'_>, times: u8) -> u8 {
    let mut future = std::pin::pin!(carry(x));
    let mut next = future.as_mut().poll(cx);
    if times > 1 {
        next = future.as_mut().poll(cx);
    }
    if times > 2 {
        next = future.poll(cx);
    }
    match next {
        Poll::Ready(n) => n,
        Poll::Pending => 0,
    }
}

// An awaited child and an optional guard have independent drop paths.
async fn maybe(x: u8, keep: bool) -> u8 {
    let _guard;
    if keep {
        _guard = Once { ready: true, x };
    }
    Once { ready: false, x: 5 }.await
}
pub fn cancel_guard(x: u8, cx: &mut Context<'_>, keep: bool) -> u8 {
    let mut future = std::pin::pin!(maybe(x, keep));
    match future.as_mut().poll(cx) {
        Poll::Ready(n) => n,
        Poll::Pending => 9,
    }
}

// The unpolled future owns a destructor-bearing argument.
async fn captured(guard: Once) -> u8 {
    let v = Once { ready: false, x: 5 }.await;
    v ^ guard.x
}
pub fn cancel_capture(x: u8, cx: &mut Context<'_>, poll: bool) -> u8 {
    let mut future = std::pin::pin!(captured(Once { ready: true, x }));
    if poll {
        let _ = future.as_mut().poll(cx);
    }
    11
}
