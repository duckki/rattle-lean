// Local: Homogeneous shared leaves under a recursive ownership edge.
#![forbid(unsafe_code)]
pub enum Tree<'a> {
    Leaf(&'a u8),
    Node(Box<Tree<'a>>, Box<Tree<'a>>),
}
pub fn pack<'a>(t: Tree<'a>) -> Box<Tree<'a>> {
    Box::new(t)
}
pub fn pair<'a>(x: &'a u8, y: &'a u8) -> Tree<'a> {
    Tree::Node(pack(Tree::Leaf(x)), pack(Tree::Leaf(y)))
}
pub fn sum(t: &Tree<'_>) -> u8 {
    match t {
        Tree::Leaf(x) => **x,
        Tree::Node(left, right) => sum(left) + sum(right),
    }
}
pub fn run(x: u8) -> u8 {
    sum(&pair(&x, &1))
}
