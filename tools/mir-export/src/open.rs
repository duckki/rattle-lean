// Local: Structural interface to rustc 1.100.1 runtime MIR. Identities
// come from rustc interners. Display strings are for audit only.
use super::*;
use mir::interpret::{AllocId, Scalar};

// A DefId is unique within this compilation, including external crates.
pub fn definition(d: DefId) -> u64 {
    u64::from(d.krate.as_u32()) << 32 | u64::from(d.index.as_u32())
}

pub type Allocations = std::collections::HashMap<AllocId, usize>;

#[derive(Default)]
pub struct Tables<'tcx> {
    consts: Vec<ty::Const<'tcx>>,
    repeats: Vec<(usize, Value)>,
    allocations: Vec<(AllocId, usize)>,
    symbolic: Vec<(mir::Const<'tcx>, usize)>,
    storage: Vec<Value>,
}

impl<'tcx> Tables<'tcx> {
    fn allocation(&mut self, id: AllocId) -> usize {
        if let Some((_, slot)) = self.allocations.iter().find(|(a, _)| *a == id) {
            return *slot;
        }
        self.allocations.push((id, self.storage.len()));
        self.storage.push(Value::Null);
        self.storage.len() - 1
    }
    pub fn constant(&mut self, c: ty::Const<'tcx>) -> usize {
        self.consts.iter().position(|v| *v == c).unwrap_or_else(|| {
            self.consts.push(c);
            self.consts.len() - 1
        })
    }
    // The vendored MirConst has only Val. Give an unevaluated constant
    // an abstract storage slot, distinct from actual rustc allocations.
    // Its contents are an obligation of the open constant primitive.
    fn symbolic(&mut self, c: mir::Const<'tcx>, reference: Value) -> Value {
        let slot = if let Some((_, slot)) = self.symbolic.iter().find(|(v, _)| *v == c) {
            *slot
        } else {
            let i = self.storage.len();
            self.symbolic.push((c, i));
            self.storage.push(reference);
            i
        };
        json!({"Indirect":{"allocation":slot,"offsetBytes":0}})
    }
    pub fn value(&mut self, c: mir::Const<'tcx>) -> Value {
        use mir::ConstValue;
        match c {
            mir::Const::Ty(_, k) => {
                let i = self.constant(k);
                self.symbolic(c, json!({"typeConstant": i}))
            }
            mir::Const::Unevaluated(u, _) => {
                let item = json!({
                    "definition": definition(u.def),
                    "promotion": u.promoted.map(|p| p.as_u32()),
                    "arguments": format!("{:?}", u.args)
                });
                self.symbolic(c, json!({"unevaluated": item}))
            }
            mir::Const::Val(v, _) => match v {
                ConstValue::ZeroSized => json!("ZeroSized"),
                ConstValue::Scalar(Scalar::Int(i)) => {
                    let int = json!({"bits": i.to_bits(i.size()), "sizeBytes": i.size().bytes()});
                    json!({"Scalar": {"value": {"Int": int}}})
                }
                ConstValue::Scalar(Scalar::Ptr(p, _)) => {
                    let (prov, off) = p.prov_and_relative_offset();
                    let target = json!({
                        "allocation": self.allocation(prov.alloc_id()),
                        "offsetBytes": off.bytes(),
                        "immutable": prov.immutable(),
                        "sharedRef": prov.shared_ref()
                    });
                    json!({"Scalar": {"value": {"Ptr": {"pointer": {"Allocation": target}}}}})
                }
                ConstValue::Slice { alloc_id, meta } => {
                    json!({"Slice": {"allocation": self.allocation(alloc_id), "metadata": meta}})
                }
                ConstValue::Indirect { alloc_id, offset } => {
                    json!({"Indirect": {
                        "allocation": self.allocation(alloc_id), "offsetBytes": offset.bytes()
                    }})
                }
            },
        }
    }
}

impl<'tcx> Export<'_, 'tcx> {
    // Normalize array lengths from instantiated fields as well as repeats.
    // Keep generic binders symbolic. A failed query never changes the MIR.
    fn array_length(&self, n: ty::Const<'tcx>) -> ty::Const<'tcx> {
        match n.kind() {
            ty::ConstKind::Value(_) | ty::ConstKind::Param(_) => n,
            _ => self
                .tcx
                .try_normalize_erasing_regions(
                    self.body.typing_env(self.tcx),
                    ty::Unnormalized::new_wip(n),
                )
                .unwrap_or(n),
        }
    }

    pub fn open_repeat(&mut self, n: ty::Const<'tcx>) -> usize {
        let id = self.open.constant(n);
        let length = match self.array_length(n).kind() {
            ty::ConstKind::Param(p) => Some(json!({"param":p.index})),
            ty::ConstKind::Value(v) => v.try_to_target_usize(self.tcx).map(|k| json!({"known":k})),
            _ => None,
        };
        if let Some(length) = length {
            self.open.repeats.push((id, length));
        }
        id
    }

    pub fn open_type(&mut self, t: Ty<'tcx>) -> usize {
        if let Some((_, i)) = self.ids.iter().find(|(ty, _)| *ty == t) {
            return *i;
        }
        let function = if let ty::FnDef(id, _) = *t.kind() {
            Some(json!({"definition":definition(id),"path":self.tcx.def_path_str(id)}))
        } else {
            None
        };
        let index = self.push(json!({"display":format!("{t:?}"),"function":function}));
        self.ids.push((t, index));
        index
    }
    // Binder numbers are rustc's original indices, including any gaps
    // left by regions. Array lengths refer to a const binder in this table.
    fn borrow_shape(&mut self, i: usize, parents: &[Option<usize>]) -> Option<Value> {
        use crate::types::aggregate;
        let (t, slot) = self.ids[i];
        let tcx = self.tcx;
        match *t.kind() {
            ty::Param(p) => Some(json!({"param":{"index":p.index}})),
            // The slot identifies the full projection, including its
            // arguments. The same declaration can occur at several slots.
            ty::Alias(_, alias) => {
                if let ty::Projection { def_id } = alias.kind {
                    self.types[slot]["associated"] = json!(definition(def_id));
                    return None;
                }
                Some(json!("borrowFamily"))
            }
            // A validity pattern (e.g. NonNull's non-null pointer) does
            // not change the base type's borrow paths.
            ty::Pat(base, _) => self.common_shape(base).ok().flatten(),
            ty::Array(element, n) => match self.array_length(n).kind() {
                ty::ConstKind::Value(n) => {
                    let length = n.try_to_target_usize(tcx)?;
                    Some(json!({"array":{"element":self.open_type(element),"length":length}}))
                }
                ty::ConstKind::Param(p) => {
                    let word = self.open_type(tcx.types.usize);
                    let length = self.intern(json!({"display":format!("{n:?}"),"function":null,
                        "shape":{"constParam":{"index":p.index,"type":word}}}));
                    Some(json!({"arrayParam":{"element":self.open_type(element),"length":length}}))
                }
                _ => None,
            },
            // The borrow projection must check the payload before erasing
            // a marker. Vec<T>, for instance, stores its T values indirectly.
            ty::Adt(d, a) if tcx.lang_items().phantom_data() == Some(d.did()) => {
                let hidden = self.open_type(a.type_at(0));
                self.types[slot]["hidden"] = json!(hidden);
                Some(json!("unit"))
            }
            ty::Adt(d, a) if tcx.lang_items().maybe_uninit() == Some(d.did()) => {
                Some(json!({"maybeUninit":{"element":self.open_type(a.type_at(0))}}))
            }
            ty::Adt(d, a) if d.is_box() => {
                if let Some(allocator) = a.types().nth(1) {
                    let hidden = self.open_type(allocator);
                    self.types[slot]["hidden"] = json!(hidden);
                }
                Some(json!({"boxed":{"pointee":self.open_type(a.type_at(0))}}))
            }
            ty::Adt(d, a) if tcx.lang_items().option_type() == Some(d.did()) => Some(aggregate(
                json!("option"),
                vec![self.open_type(a.type_at(0))],
            )),
            ty::Adt(d, a) if tcx.is_diagnostic_item(rustc_span::sym::Result, d.did()) => {
                Some(aggregate(
                    json!("result"),
                    vec![self.open_type(a.type_at(0)), self.open_type(a.type_at(1))],
                ))
            }
            // Substitute the actual arguments into each declared field,
            // including fields in dependencies. No names select a model.
            // Whole-value transfers can preserve an opaque payload. Its
            // internal paths are unavailable to the place projection.
            ty::Dynamic(..) | ty::Coroutine(..) | ty::CoroutineClosure(..) => {
                Some(json!("borrowFamily"))
            }
            ty::Adt(d, _) if d.is_union() || self.expanding(i, parents) => {
                Some(json!("borrowFamily"))
            }
            ty::Adt(d, a) => self.nominal(d, a, &tcx.def_path_str(d.did())).ok(),
            ty::Closure(id, a) => {
                let fields = a.as_closure().upvar_tys();
                Some(aggregate(
                    json!({"closure":{"body":definition(id),"arity":fields.len(),"args":[]}}),
                    fields.iter().map(|t| self.open_type(t)).collect(),
                ))
            }
            _ => self.common_shape(t).ok().flatten(),
        }
    }

    // Interning closes regular recursion. On a repeated declaration bound
    // the size of the arguments by the preceding occurrence. This allows
    // Wrapper<Wrapper<T>> and a change to fixed arguments of equal size,
    // but leaves Grow<(T,T)> below Grow<T> opaque.
    fn expanding(&self, mut i: usize, parents: &[Option<usize>]) -> bool {
        let t = self.ids[i].0;
        let ty::Adt(d, _) = t.kind() else {
            return false;
        };
        while let Some(parent) = parents[i] {
            let ancestor = self.ids[parent].0;
            if matches!(ancestor.kind(), ty::Adt(a, _) if a == d) {
                return t.walk().count() > ancestor.walk().count();
            }
            i = parent;
        }
        false
    }

    pub fn open_item(
        mut self,
        name: &str,
        id: DefId,
        drop_body: bool,
        body: Value,
        ids: &mut Allocations,
    ) -> Value {
        // Extend the table after capturing the body so existing IDs
        // never change. Interning before expansion closes recursive edges.
        let mut next = 0;
        let mut parents = vec![None; self.ids.len()];
        while next < self.ids.len() {
            if let Some(shape) = self.borrow_shape(next, &parents) {
                self.types[self.ids[next].1]["shape"] = shape;
            }
            parents.resize(self.ids.len(), Some(next));
            next += 1;
        }
        // Body-local slots can refer to one allocation shared by several items.
        for (a, slot) in self.open.allocations {
            let next = ids.len();
            self.open.storage[slot] = json!({"allocation":*ids.entry(a).or_insert(next)});
        }
        let constants = self
            .open
            .consts
            .iter()
            .map(|v| format!("{v:?}"))
            .collect::<Vec<_>>();
        let mut item = json!({"name":name,"definition":definition(id),"dropBody":drop_body,
            "types":self.types,"constants":constants,"storage":self.open.storage,
            "spans":self.spans,"scopes":self.body.source_scopes.len(),"body":body});
        if !self.open.repeats.is_empty() {
            let mut lengths = vec![Value::Null; constants.len()];
            for (id, n) in self.open.repeats {
                lengths[id] = n;
            }
            item["repeatLengths"] = json!(lengths);
        }
        item
    }
}
