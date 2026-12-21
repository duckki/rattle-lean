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
