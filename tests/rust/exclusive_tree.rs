// Local: Unbounded independent mutable references in an owned recursive value.
#![forbid(unsafe_code)]

pub enum Tree<'a> {
    Leaf(&'a mut u8),
    Node(Box<Tree<'a>>, Box<Tree<'a>>),
}

pub fn identity(t: Tree<'_>) -> Tree<'_> {
    t
}

#[cfg(with_pack)]
pub fn pack(t: Tree<'_>) -> Box<Tree<'_>> {
    Box::new(t)
}
