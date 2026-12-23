// Local: Linked-list cursor comparison with Ho, Boisseau and Fromherz, arXiv:2612.35978, §2.
#![forbid(unsafe_code)]

pub enum List {
    Nil,
    Cons(u32, Box<List>),
}

#[cfg(direct_cursor)]
pub fn direct<'a, 'b>(it: &'a mut &'b mut List) -> Option<&'b mut u32> {
    match **it {
        List::Nil => None,
        List::Cons(ref mut head, ref mut tail) => {
            *it = tail;
            Some(head)
        }
    }
}

pub fn next<'b>(it: &mut &'b mut List, placeholder: &'b mut List) -> Option<&'b mut u32> {
    match std::mem::replace(it, placeholder) {
        node @ List::Nil => {
            *it = node;
            None
        }
        List::Cons(head, tail) => {
            *it = tail;
            Some(head)
        }
    }
}
