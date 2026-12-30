// Local: Structural interface to rustc 1.100.1 runtime MIR. Identities
// come from rustc interners. Display strings are for audit only.
use super::*;
use mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::ty::{consts::ConstExt, TypeVisitableExt};
use rustc_span::sym;

// A contract can have a conflict before substitution. Keep the original
// clause indices. The diagnostic strings have no role in dispatch or in
// checking the conflict. Never infer an empty domain from MIR alone.
fn clause_conflict(tcx: TyCtxt<'_>, id: DefId) -> Option<Value> {
    use rustc_trait_selection::traits;
    let clauses = tcx.clauses_of(id).instantiate_identity(tcx);
    let clauses: Vec<_> = clauses
        .clauses
        .into_iter()
        .map(ty::Unnormalized::skip_norm_wip)
        .collect();
    if clauses.is_empty() || clauses.references_error() {
        return None;
    }
    let evidence = |keys: Vec<usize>| {
        let labels: Vec<_> = clauses.iter().map(|c| format!("{c}")).collect();
        json!([labels, keys])
    };
    if let Some(sized) = tcx.lang_items().sized_trait() {
        for (k, c) in clauses.iter().enumerate() {
            let Some(tr) = c.as_trait_clause() else {
                continue;
            };
            let tr = tr.skip_binder();
            if tr.def_id() == sized
                && tr.polarity == ty::ClausePolarity::Positive
                && matches!(
                    tr.self_ty().kind(),
                    ty::Dynamic(..) | ty::Slice(_) | ty::Str | ty::Foreign(_)
                )
            {
                return Some(evidence(vec![k]));
            }
        }
    }
    let keys: Vec<_> = (0..clauses.len())
        .filter(|i| {
            !clauses[*i].has_type_flags(
                ty::TypeFlags::HAS_FREE_LOCAL_NAMES | ty::TypeFlags::HAS_CONST_ALIAS,
            )
        })
        .collect();
    if keys.is_empty() {
        return None;
    }
    let global: Vec<_> = traits::elaborate(tcx, keys.iter().map(|i| clauses[*i])).collect();
    (!global.references_error() && traits::impossible_clauses(tcx, global)).then(|| evidence(keys))
}

// A DefId is unique within this compilation, including external crates.
pub fn definition(d: DefId) -> u64 {
    u64::from(d.krate.as_u32()) << 32 | u64::from(d.index.as_u32())
}

// The signature still distinguishes lifetime parameters that coincide
// after MIR erasure. Only suggest a lender for a single output lifetime
// occurring at the root of exactly one input. This is a contract hint,
// never an assertion that the result points into that argument.
fn return_lender(tcx: TyCtxt<'_>, id: DefId) -> Option<usize> {
    if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
    let mut regions = sig.output().walk().filter_map(|arg| arg.as_region());
    let lifetime = regions.next()?;
    if !matches!(lifetime.kind(), ty::ReBound(..) | ty::ReEarlyParam(_))
        || regions.any(|r| r != lifetime)
    {
        return None;
    }
    let mut candidates = sig
        .inputs()
        .iter()
        .enumerate()
        .filter(|(_, t)| t.walk().any(|arg| arg.as_region() == Some(lifetime)));
    let (i, input) = candidates.next()?;
    (candidates.next().is_none() && matches!(input.kind(), ty::Ref(r, _, _) if *r == lifetime))
        .then_some(i)
}

pub type Allocations = std::collections::HashMap<AllocId, usize>;

#[derive(Default)]
pub struct Tables<'tcx> {
    consts: Vec<ty::Const<'tcx>>,
    repeats: Vec<(usize, Value)>,
    allocations: Vec<(AllocId, usize)>,
    symbolic: Vec<(mir::Const<'tcx>, usize)>,
    storage: Vec<Value>,
    static_refs: Vec<(usize, usize)>,
    static_variants: Vec<Value>,
    static_values: Vec<(usize, usize)>,
    empty_mut_refs: Vec<(usize, usize)>,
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

// Read discriminants from the MIR that constructs a promoted value.
// Keep the tag and field index at each level, independently of layouts
// and niche encodings. Unknown operands supply no discriminant.
fn promoted_variants<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
) -> Vec<(Vec<(u32, usize)>, u32)> {
    use mir::{Operand as O, Rvalue as R, StatementKind as S};
    if body.basic_blocks.len() != 1 {
        return vec![];
    }
    let mut locals = vec![Vec::<(Vec<(u32, usize)>, u32)>::new(); body.local_decls.len()];
    for stmt in &body.basic_blocks[mir::START_BLOCK].statements {
        let S::Assign(pair) = &stmt.kind else {
            if matches!(stmt.kind, S::StorageLive(_) | S::StorageDead(_) | S::Nop) {
                continue;
            }
            return vec![];
        };
        let Some(dest) = pair.0.as_local() else {
            return vec![];
        };
        let get = |o: &O<'_>| match o {
            O::Copy(p) | O::Move(p) if p.projection.is_empty() => {
                locals[p.local.as_usize()].clone()
            }
            _ => vec![],
        };
        locals[dest.as_usize()] = match &pair.1 {
            R::Ref(_, _, p) if dest == mir::RETURN_PLACE && p.projection.is_empty() => {
                locals[p.local.as_usize()].clone()
            }
            R::Use(O::Constant(k), _)
                if matches!(k.const_.ty().kind(),ty::Adt(def,_) if def.is_enum())
                    && !k.const_.ty().has_non_region_param()
                    && !k.const_.ty().has_escaping_bound_vars() =>
            {
                k.const_
                    .eval(tcx, body.typing_env(tcx), k.span)
                    .ok()
                    .and_then(|v| {
                        tcx.try_destructure_mir_constant_for_user_output(v, k.const_.ty())
                    })
                    .and_then(|v| v.variant)
                    .map(|tag| vec![(vec![], tag.as_u32())])
                    .unwrap_or_default()
            }
            R::Use(op, _) => get(op),
            R::Aggregate(kind, fields) => {
                let tag = match **kind {
                    mir::AggregateKind::Adt(_, v, ..) => v.as_u32(),
                    mir::AggregateKind::Tuple => 0,
                    _ => {
                        locals[dest.as_usize()].clear();
                        continue;
                    }
                };
                let mut result = vec![(vec![], tag)];
                for (i, op) in fields.iter().enumerate() {
                    for (mut path, nested) in get(op) {
                        path.insert(0, (tag, i));
                        result.push((path, nested));
                    }
                }
                result
            }
            _ => vec![],
        };
    }
    std::mem::take(&mut locals[0])
}

impl<'tcx> Export<'_, 'tcx> {
    // Keep the symbolic MIR operand. Separately attest a shared reference
    // only after rustc exposes its target allocation. The storage of an
    // indirect constant is not itself evidence about the pointer it holds.
    pub fn open_constant(&mut self, c: mir::Const<'tcx>) -> (usize, Value) {
        use mir::ConstValue;
        let ty = self.open_type(c.ty());
        let value = self.open.value(c);
        // A promoted reference is valid for the program even when
        // evaluating the generic constant requires an instantiation.
        let promotion = || {
            let mir::Const::Unevaluated(u, _) = c else {
                return None;
            };
            let ty::Ref(_, elem, mode) = *c.ty().kind() else {
                return None;
            };
            let slot = self.open.symbolic.iter().find(|(k, _)| *k == c)?.1;
            Some((u.def, u.promoted?, elem, mode, slot))
        };
        if let Some((def, id, elem, mode, slot)) = promotion() {
            if mode.is_not() && !self.open.static_refs.contains(&(slot, ty)) {
                self.open.static_refs.push((slot, ty));
                if def.is_local() {
                    for (path, tag) in promoted_variants(self.tcx, &self.tcx.promoted_mir(def)[id])
                    {
                        self.open
                            .static_variants
                            .push(json!({"slot":slot,"ty":ty,"path":path,"tag":tag}));
                    }
                }
            } else if mode.is_mut()
                && matches!(elem.kind(), ty::Array(_,n) if n.try_to_target_usize(self.tcx)==Some(0))
            {
                self.open.empty_mut_refs.push((slot, ty));
            }
            return (ty, value);
        }
        if !matches!(c.ty().kind(), ty::Ref(_, _, m) if m.is_not()) {
            // A fully evaluated product may contain shared static fields.
            // Its aggregate allocation alone does not attest any field.
            if matches!(c, mir::Const::Unevaluated(..))
                && matches!(c.ty().kind(), ty::Adt(..) | ty::Tuple(..))
                && !c.ty().has_non_region_param()
                && !c.ty().has_escaping_bound_vars()
                && c.eval(
                    self.tcx,
                    self.body.typing_env(self.tcx),
                    rustc_span::DUMMY_SP,
                )
                .is_ok()
            {
                if let Some((_, slot)) = self.open.symbolic.iter().find(|(k, _)| *k == c) {
                    self.open.static_values.push((*slot, ty));
                }
            }
            return (ty, value);
        }
        let resolved = match c {
            // A shared reference used as a const generic is a static
            // input. The type-slot check in Lean still applies.
            mir::Const::Ty(_, k) if matches!(k.kind(), ty::ConstKind::Param(_)) => self
                .open
                .symbolic
                .iter()
                .find(|(k, _)| *k == c)
                .map(|v| v.1),
            mir::Const::Val(ConstValue::Scalar(Scalar::Ptr(p, _)), _) => {
                let id = p.prov_and_relative_offset().0.alloc_id();
                // Direct byte literals retain the separate extent check.
                if let Some(GlobalAlloc::Static(def)) = self.tcx.try_get_global_alloc(id) {
                    let slot = self.open.allocation(id);
                    // A static enum may have a niche discriminant. Ask
                    // rustc for the variant of the actual initializer.
                    let tcx = self.tcx;
                    let offset = p.prov_and_relative_offset().1;
                    let variant = || {
                        let ty::Ref(_, elem, _) = *c.ty().kind() else {
                            return None;
                        };
                        if !def.is_local()
                            || offset.bytes() != 0
                            || tcx.is_mutable_static(def)
                            || !matches!(elem.kind(),ty::Adt(d,_) if d.is_enum())
                            || tcx.erase_and_anonymize_regions(
                                tcx.type_of(def).instantiate_identity().skip_norm_wip(),
                            ) != tcx.erase_and_anonymize_regions(elem)
                            || self.open.static_refs.contains(&(slot, ty))
                        {
                            return None;
                        }
                        let layout = tcx
                            .layout_of(self.body.typing_env(tcx).as_query_input(elem))
                            .ok()?;
                        if layout.is_zst() {
                            return None;
                        }
                        let mem = tcx.eval_static_initializer(def).ok()?;
                        let init = if layout.backend_repr.is_scalar() {
                            let range = mir::interpret::AllocRange {
                                start: offset,
                                size: layout.size,
                            };
                            ConstValue::Scalar(mem.inner().read_scalar(&tcx, range, true).ok()?)
                        } else {
                            ConstValue::Indirect {
                                alloc_id: tcx.reserve_and_set_memory_alloc(mem),
                                offset,
                            }
                        };
                        tcx.try_destructure_mir_constant_for_user_output(init, elem)?
                            .variant
                    };
                    if let Some(tag) = variant() {
                        self.open.static_variants.push(json!({
                            "slot":slot, "ty":ty, "path":[], "tag":tag.as_u32()
                        }));
                    }
                    Some(slot)
                } else {
                    None
                }
            }
            mir::Const::Unevaluated(..) | mir::Const::Ty(..)
                if !c.ty().has_non_region_param() && !c.has_escaping_bound_vars() =>
            {
                let allocation = match c.eval(
                    self.tcx,
                    self.body.typing_env(self.tcx),
                    rustc_span::DUMMY_SP,
                ) {
                    Ok(ConstValue::Scalar(Scalar::Ptr(p, _))) => {
                        Some(p.prov_and_relative_offset().0.alloc_id())
                    }
                    Ok(ConstValue::Slice { alloc_id, .. }) => Some(alloc_id),
                    Ok(ConstValue::Indirect { alloc_id, .. })
                        if matches!(c, mir::Const::Unevaluated(..)) =>
                    {
                        Some(alloc_id)
                    }
                    _ => None,
                };
                allocation
                    .filter(|&id| {
                        matches!(
                            self.tcx.try_get_global_alloc(id),
                            Some(GlobalAlloc::Memory(_) | GlobalAlloc::Static(_))
                        )
                    })
                    .and_then(|_| {
                        self.open
                            .symbolic
                            .iter()
                            .find(|(k, _)| *k == c)
                            .map(|v| v.1)
                    })
            }
            _ => None,
        };
        if let Some(slot) = resolved {
            if !self.open.static_refs.contains(&(slot, ty)) {
                self.open.static_refs.push((slot, ty));
            }
        }
        (ty, value)
    }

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

    // Intern an associated type and its normalized form at the same
    // slot. Whole-family transfers compare these indices, not names.
    fn normalized_type(&self, original: Ty<'tcx>) -> Ty<'tcx> {
        let tcx = self.tcx;
        if original.has_escaping_bound_vars() {
            original
        } else if matches!(original.kind(), ty::Dynamic(..))
            || matches!(original.kind(), ty::Alias(_, alias) if matches!(alias.kind, ty::Projection { .. }))
        {
            tcx.try_normalize_erasing_regions(
                self.body.typing_env(tcx),
                ty::Unnormalized::new_wip(original),
            )
            .ok()
            .filter(|ty| !matches!(ty.kind(), ty::Alias(..) | ty::FnDef(..)))
            .unwrap_or(original)
        } else {
            original
        }
    }
    pub fn open_type(&mut self, t: Ty<'tcx>) -> usize {
        let t = self.normalized_type(t);
        if let Some((_, i)) = self.ids.iter().find(|(ty, _)| *ty == t) {
            return *i;
        }
        let function = if let ty::FnDef(id, args) = *t.kind() {
            let tcx = self.tcx;
            let krate = tcx.crate_name(id.krate);
            let diagnostic = (krate == sym::core || krate == sym::alloc)
                .then(|| tcx.get_diagnostic_name(id))
                .flatten();
            let effect = match diagnostic.as_ref().map(|name| name.as_str()) {
                Some("mem_replace") => Some("replace"),
                Some("mem_swap") => Some("swap"),
                Some("box_new") if krate == sym::alloc => Some("boxNew"),
                Some("mem_forget" | "mem_size_of_val" | "str_len") => Some("noReferenceFlow"),
                Some("mem_drop")
                    if args
                        .bound_vars()
                        .iter()
                        .all(|var| matches!(var, ty::BoundVariableKind::Region(_))) =>
                {
                    tcx.instantiate_bound_regions_with_erased(args)
                        .types()
                        .next()
                        .filter(|ty| !ty.needs_drop(tcx, self.body.typing_env(tcx)))
                        .map(|_| "noReferenceFlow")
                }
                _ if tcx.lang_items().new_unchecked_fn() == Some(id) => Some("pin"),
                _ => {
                    // The standard containers have a single applicable deref impl.
                    // Recognize the trait and Self by compiler identity.
                    let lang = tcx.lang_items();
                    let trait_id = tcx.trait_of_assoc(id);
                    let method = tcx.item_name(id);
                    let deref = trait_id.is_some()
                        && ((trait_id == lang.deref_trait() && method == sym::deref)
                            || (trait_id == lang.deref_mut_trait() && method == sym::deref_mut));
                    if deref
                        && args.skip_binder().types().next().is_some_and(|ty| {
                            matches!(ty.kind(), ty::Adt(d, _) if d.is_box()
                            || tcx.is_diagnostic_item(sym::Vec, d.did())
                            || tcx.is_diagnostic_item(sym::String, d.did()))
                        })
                    {
                        Some("derefView")
                    } else {
                        None
                    }
                }
            };
            // A direct local definition can use its captured body. Resolving a trait
            // instance here would force normalization that open MIR leaves symbolic.
            let local_body = id.is_local()
                && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                && tcx.trait_of_assoc(id).is_none()
                && tcx.intrinsic(id).is_none()
                && tcx.codegen_fn_attrs(id).linkage.is_none();
            let mut result = json!({"definition":definition(id),"path":tcx.def_path_str(id)});
            if let Some(lender) = return_lender(tcx, id) {
                result["returnLender"] = json!(lender);
            }
            if let Some(effect) = effect {
                result["effect"] = json!(effect);
            }
            if local_body {
                result["hasLocalBody"] = json!(true);
            }
            Some(result)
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
        let (original, slot) = self.ids[i];
        let tcx = self.tcx;
        let t = original;
        // Keep the nominal field in the borrow projection. The value
        // lowering also needs the compiler's transparent wrapper identity.
        if matches!(t.kind(), ty::Adt(d, _) if types::library_type(tcx, d.did()) == Some("ManuallyDrop"))
        {
            self.types[slot]["manuallyDrop"] = json!(true);
        }
        if matches!(
            t.kind(),
            ty::Param(_) | ty::Alias(..) | ty::Adt(..) | ty::Closure(..) | ty::CoroutineClosure(..)
        ) && !t.has_escaping_bound_vars()
            && tcx.type_is_copy_modulo_regions(self.body.typing_env(tcx), t)
        {
            self.types[slot]["copyable"] = json!(true);
        }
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
            // Keep the borrow shape of the base type. Value lowering
            // can separately use rustc's non-null pattern on the data address.
            ty::Pat(base, pat) => {
                if matches!(*pat, ty::PatternKind::NotNull) && matches!(base.kind(), ty::RawPtr(..))
                {
                    self.types[slot]["nonNullRaw"] = json!(true);
                }
                self.common_shape(base).ok().flatten()
            }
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
            ty::Adt(d, _) if types::library_type(tcx, d.did()) == Some("Context") => {
                Some(json!("taskContext"))
            }
            ty::Adt(d, a)
                if types::library_type(tcx, d.did()) == Some("NonNull")
                    && matches!(a.type_at(0).kind(), ty::Adt(inner, _) if types::library_type(tcx, inner.did()) == Some("Context")) =>
            {
                Some(json!({"raw":{"kind":"Mut","pointee":self.open_type(a.type_at(0))}}))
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
            ty::Coroutine(id, a) if id.is_local() => {
                Some(self.frame(id, a).unwrap_or_else(|_| json!("borrowFamily")))
            }
            ty::Dynamic(preds, _) => {
                // Keep the origin family opaque in borrow projection. Representation
                // and method lookup use separate compiler evidence.
                if let Some(principal) = preds.principal() {
                    let tr = principal.skip_binder().def_id;
                    let methods = tcx
                        .associated_items(tr)
                        .in_definition_order()
                        .filter(|item| item.is_fn())
                        .count();
                    self.types[slot]["objectInterface"] = json!([definition(tr), methods]);
                } else if let Some(marker) = preds.auto_traits().next() {
                    // Auto-trait-only objects still carry a table. The
                    // complete object type is identified by its slot.
                    self.types[slot]["objectInterface"] = json!([definition(marker), 0]);
                }
                Some(json!("borrowFamily"))
            }
            ty::Coroutine(..) | ty::Foreign(..) => Some(json!("borrowFamily")),
            ty::Adt(..) if self.expanding(i, parents) => Some(json!("borrowFamily")),
            ty::Adt(d, a) if d.is_union() => {
                // A zero-length alignment field can represent padding only
                // when the compiler supplied the concrete size and alignment.
                // Packed and natural unions can have identical member tables.
                if !t.has_param() && !t.has_escaping_bound_vars() {
                    if let Ok(layout) = tcx.layout_of(self.body.typing_env(tcx).as_query_input(t)) {
                        self.types[slot]["unionLayout"] =
                            json!([layout.size.bytes(), layout.align.abi.bytes()]);
                    }
                }
                let fields = d
                    .non_enum_variant()
                    .fields
                    .iter()
                    .map(|field| {
                        self.open_type(
                            tcx.erase_and_anonymize_regions(field.ty(tcx, a).skip_norm_wip()),
                        )
                    })
                    .collect::<Vec<_>>();
                Some(json!({"borrowUnion":{"fields":fields}}))
            }
            ty::Adt(d, a) => self.nominal(d, a, &tcx.def_path_str(d.did())).ok(),
            // An async closure holds its own captures. The future it
            // constructs has a separate coroutine frame and saved locals.
            ty::Closure(id, a) | ty::CoroutineClosure(id, a) => {
                let fields = if matches!(t.kind(), ty::CoroutineClosure(..)) {
                    a.as_coroutine_closure().upvar_tys()
                } else {
                    a.as_closure().upvar_tys()
                };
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
                let (ty, slot) = self.ids[next];
                if shape == "borrowFamily"
                    && !ty.has_escaping_bound_vars()
                    && ty.is_sized(self.tcx, self.body.typing_env(self.tcx))
                {
                    // Opaque loan families can carry values when the
                    // compiler establishes a sized representation.
                    self.types[slot]["sizedFamily"] = json!(true);
                }
                self.types[slot]["shape"] = shape;
            }
            parents.resize(self.ids.len(), Some(next));
            next += 1;
        }
        // Body-local slots can refer to one allocation shared by several items.
        let mut immutable = vec![None; self.open.storage.len()];
        for (a, slot) in self.open.allocations {
            let next = ids.len();
            self.open.storage[slot] = json!({"allocation":*ids.entry(a).or_insert(next)});
            if let Some(GlobalAlloc::Memory(data)) = self.tcx.try_get_global_alloc(a) {
                if data.inner().mutability.is_not() {
                    immutable[slot] = Some(data.inner().size().bytes());
                }
            }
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
        // Query the static environment for declarations without a
        // returning body. A trap under satisfiable clauses needs the
        // same ordinary safety proof as any other instruction.
        if !drop_body
            && matches!(self.tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
            && self
                .body
                .basic_blocks
                .iter()
                .all(|b| matches!(b.terminator().kind, mir::TerminatorKind::Unreachable))
        {
            if let Some(conflict) = clause_conflict(self.tcx, id) {
                item["clauseConflict"] = conflict;
            }
        }
        // Preserve binding permissions independently of the reference type.
        // MIR temporaries and the return place are included in this index space.
        let mutable = self
            .body
            .local_decls
            .iter_enumerated()
            .filter_map(|(i, decl)| decl.mutability.is_mut().then_some(i.as_usize()))
            .collect::<Vec<_>>();
        item["mutableLocals"] = json!(mutable);
        if !self.open.static_refs.is_empty() {
            item["staticRefs"] = json!(self.open.static_refs);
        }
        self.open
            .static_values
            .retain(|&(_, ty)| self.types[ty]["shape"].get("aggregate").is_some());
        if !self.open.static_values.is_empty() {
            item["staticValues"] = json!(self.open.static_values);
        }
        if !self.open.static_variants.is_empty() {
            item["staticVariants"] = json!(self.open.static_variants);
        }
        if !self.open.empty_mut_refs.is_empty() {
            item["emptyMutRefs"] = json!(self.open.empty_mut_refs);
        }
        if immutable.iter().any(Option::is_some) {
            item["immutableBytes"] = json!(immutable);
        }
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
