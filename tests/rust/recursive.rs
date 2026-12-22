// Local: Whole moves through mutual recursion and two distinct mutable lifetimes.
#![forbid(unsafe_code)]
pub enum A<'a, 'b> {
    End(&'a mut u8),
    Step(Box<B<'a, 'b>>),
}
pub enum B<'a, 'b> {
    End(&'b mut u8),
    Step(Box<A<'a, 'b>>),
}
pub enum PairList<'a, 'b> {
    Nil,
    Cons(Box<PairList<'a, 'b>>, &'a mut u8, &'b mut u8),
}
pub fn pass_a<'a, 'b>(x: A<'a, 'b>) -> A<'a, 'b> {
    x
}
pub fn pass_b<'a, 'b>(x: B<'a, 'b>) -> B<'a, 'b> {
    x
}
pub fn pass_pair<'a, 'b>(x: PairList<'a, 'b>) -> PairList<'a, 'b> {
    x
}
pub fn borrow<'t, 'a, 'b>(x: &'t mut PairList<'a, 'b>) -> &'t mut PairList<'a, 'b> {
    &mut *x
}
