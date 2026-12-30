// Local: Intern rustc types in dependency order for Rust.MIR.Ty. Thin pointer edges
// are deferred so mutually recursive nominal layouts have finite tables.
use super::*;
use rustc_middle::ty::util::IntTypeExt;
use syntax::tag;

// Resolve a library model once for layouts, iterator adapters and receiver
// methods. For private types without compiler identities use the defining
// module in the pinned sysroot, independent of imports and re-exports.
pub fn library_type(tcx: TyCtxt<'_>, id: DefId) -> Option<&'static str> {
    use rustc_hir::attrs::LangItem;
    use rustc_span::sym;
    if id.is_local() {
        return None;
    }
    if let Some(item) = tcx.lang_items().from_def_id(id) {
        return Some(match item {
            LangItem::OwnedBox => "Box",
            LangItem::ManuallyDrop => "ManuallyDrop",
            LangItem::MaybeUninit => "MaybeUninit",
            LangItem::DynMetadata => "DynMetadata",
            LangItem::Context => "Context",
            LangItem::NonNull => "NonNull",
            LangItem::RangeFull => "RangeFull",
            LangItem::GlobalAlloc => "Global",
            LangItem::PhantomData => "PhantomData",
            LangItem::Option => "Option",
            LangItem::Range => "Range",
            LangItem::OrderingEnum => "Ordering",
            LangItem::FormatArguments => "Arguments",
            LangItem::Poll => "Poll",
            LangItem::Pin => "Pin",
            LangItem::ResumeTy => "ResumeTy",
            LangItem::String => "String",
            _ => return None,
        });
    }
    if tcx.is_diagnostic_item(sym::Result, id) {
        return Some("Result");
    }
    if tcx.is_diagnostic_item(sym::Vec, id) {
        return Some("Vec");
    }
    // Compare crate identities too. Dependencies can be named core or alloc.
    let items = tcx.lang_items();
    let library = if items.option_type().is_some_and(|d| d.krate == id.krate) {
        "core"
    } else if items.owned_box().is_some_and(|d| d.krate == id.krate) {
        "alloc"
    } else {
        return None;
    };
    let path = tcx.def_path(id).to_string_no_crate_verbose();
    Some(match (library, path.as_str()) {
        ("core", "::ptr::unique::Unique") => "Unique",
        ("core", "::ops::control_flow::ControlFlow") => "ControlFlow",
        ("core", "::pin::PinMacroHelper") => "PinMacroHelper",
        ("core", "::num::niche_types::UsizeNoHighBit") => "UsizeNoHighBit",
        ("alloc", "::raw_vec::RawVec") => "RawVec",
        ("alloc", "::raw_vec::RawVecInner") => "RawVecInner",
        ("alloc", "::vec::into_iter::IntoIter") => "VecIntoIter",
        ("core", "::array::iter::IntoIter") => "ArrayIntoIter",
        ("core", "::slice::iter::Iter") => "Iter",
        ("core", "::slice::iter::IterMut") => "IterMut",
        ("core", "::iter::adapters::map::Map") => "Map",
        ("core", "::iter::adapters::filter::Filter") => "Filter",
        ("core", "::iter::adapters::filter_map::FilterMap") => "FilterMap",
        ("core", "::iter::adapters::zip::Zip") => "Zip",
        ("core", "::iter::adapters::enumerate::Enumerate") => "Enumerate",
        ("core", "::iter::adapters::skip::Skip") => "Skip",
        ("core", "::iter::adapters::take::Take") => "Take",
        ("core", "::iter::adapters::chain::Chain") => "Chain",
        ("core", "::iter::adapters::flatten::Flatten") => "Flatten",
        ("core", "::iter::adapters::flatten::FlatMap") => "FlatMap",
        _ => return None,
    })
}

pub fn aggregate(kind: Value, args: Vec<usize>) -> Value {
    json!({"aggregate":{"kind":kind,"args":args}})
}
pub fn record(n: &str, fields: Vec<usize>) -> Value {
    aggregate(json!({"adt":{"name":n,"arities":[fields.len()]}}), fields)
}

impl<'tcx> Export<'_, 'tcx> {
    pub fn push(&mut self, t: Value) -> usize {
        self.types.push(t);
        self.types.len() - 1
    }
    pub fn intern(&mut self, t: Value) -> usize {
        self.types
            .iter()
            .position(|v| v == &t)
            .unwrap_or_else(|| self.push(t))
    }
    pub fn parameter(&self, p: u32) -> Result<usize> {
        self.parameters
            .iter()
            .position(|&x| x == p)
            .ok_or_else(|| format!("unbound parameter {p}"))
    }
    pub fn length(&mut self, c: ty::Const<'tcx>) -> Result<u64> {
        if self.config.structural {
            return Ok(self.open.constant(c) as u64);
        }
        match c.kind() {
            ty::ConstKind::Param(p) => {
                let i = self.parameter(p.index)?;
                self.types
                    .iter()
                    .position(|t| t["constParam"]["index"] == i)
                    .map(|j| j as u64)
                    .ok_or_else(|| format!("unknown const {c:?}"))
            }
            ty::ConstKind::Value(v) => v
                .try_to_target_usize(self.tcx)
                .ok_or_else(|| format!("invalid length {c:?}")),
            _ => Err(format!("unsupported length {c:?}")),
        }
    }
    // Array models take a single usize argument.
    pub fn const_arg(&mut self, c: ty::Const<'tcx>) -> Result<usize> {
        match self.const_args(c)?.as_slice() {
            [i] => Ok(*i),
            _ => Err("expected word-sized array length".into()),
        }
    }

    // The structural document always keeps a single compiler constant.
    // Only the linked ABI splits a wide value, low word first.
    pub fn const_args(&mut self, c: ty::Const<'tcx>) -> Result<Vec<usize>> {
        if self.config.structural {
            return Ok(vec![self.open.constant(c)]);
        }
        if let ty::ConstKind::Param(p) = c.kind() {
            let mut words = vec![self.length(c)? as usize];
            let i = self.parameter(p.index)?;
            if self.binders[i]["kind"] == "wide" {
                let hi = self
                    .types
                    .iter()
                    .position(|t| t["constParam"]["index"] == i + 1)
                    .ok_or("missing high word")?;
                words.push(hi);
            }
            return Ok(words);
        }
        let ty::ConstKind::Value(v) = c.kind() else {
            return Err(format!("unsupported constant {c:?}"));
        };
        let bits = v
            .try_to_bits(self.tcx, self.body.typing_env(self.tcx))
            .ok_or_else(|| format!("expected scalar constant {c:?}"))?;
        let mut words = vec![self.intern(json!({"constArg":{"value":bits as u64}}))];
        if matches!(
            v.ty.kind(),
            ty::Int(ty::IntTy::I128) | ty::Uint(ty::UintTy::U128)
        ) {
            words.push(self.intern(json!({"constArg":{"value":(bits>>64) as u64}})));
        }
        Ok(words)
    }
    // These value types carry the same field and pointee indices in
    // both modes. In open mode ty() only interns the child type.
    pub(super) fn common_shape(&mut self, t: Ty<'tcx>) -> Result<Option<Value>> {
        let tcx = self.tcx;
        Ok(Some(match *t.kind() {
            ty::Bool => json!("bool"),
            ty::Int(_) | ty::Uint(_) => json!({"int":{"kind":t.to_string()}}),
            ty::Char => json!({"int":{"kind":"u32"}}),
            ty::Float(ty::FloatTy::F32) => json!({"float":{"format":"binary32"}}),
            ty::Float(ty::FloatTy::F64) => json!({"float":{"format":"binary64"}}),
            ty::Never => aggregate(json!("never"), vec![]),
            ty::Ref(_, p, k) => json!({"ref":{"kind":tag(k),"pointee":self.ty(p)?}}),
            ty::RawPtr(p, k) => json!({"raw":{"kind":tag(k),"pointee":self.ty(p)?}}),
            ty::Slice(p) => json!({"slice":{"element":self.ty(p)?}}),
            ty::Str => json!({"slice":{"element":self.ty(tcx.types.u8)?}}),
            ty::Tuple(ts) if ts.is_empty() => json!("unit"),
            ty::Tuple(ts) => aggregate(
                json!({"tuple":{"arity":ts.len()}}),
                ts.iter().map(|t| self.ty(t)).collect::<Result<_>>()?,
            ),
            ty::FnPtr(..) => {
                let sig = t.fn_sig(tcx);
                let sig = if self.config.structural {
                    tcx.instantiate_bound_regions_with_erased(sig)
                } else {
                    sig.skip_binder()
                };
                json!({"fnPtr":{"parameters":sig.inputs().iter().map(|t|self.ty(*t)).collect::<Result<Vec<_>>>()?,"result":self.ty(sig.output())?}})
            }
            _ => return Ok(None),
        }))
    }

    pub fn ty(&mut self, t: Ty<'tcx>) -> Result<usize> {
        let tcx = self.tcx;
        if self.config.structural {
            return Ok(self.open_type(t));
        }
        if let ty::Pat(t, _) = *t.kind() {
            return self.ty(t);
        }
        if let Some((_, i)) = self.ids.iter().find(|(ty, _)| *ty == t) {
            return Ok(*i);
        }
        if self.types.len() > 16384 {
            return Err("unbounded layout".into());
        }
        // A reference or raw pointer inside a local nominal type can close
        // a cycle, even through an intervening tuple, enum or array.
        let defer = match *t.kind() {
            ty::Adt(d, a) => d.is_box() && !matches!(a.type_at(0).kind(), ty::Slice(_) | ty::Str),
            ty::Ref(_, p, _) | ty::RawPtr(p, _) => {
                !matches!(p.kind(), ty::Slice(_) | ty::Str | ty::Dynamic(..))
                    && p.walk().any(|arg| matches!(arg.as_type().map(|t| t.kind()), Some(ty::Adt(d,_)) if d.did().is_local()))
                    && self
                        .resolving
                        .iter()
                        .any(|u| matches!(u.kind(), ty::Adt(d,_) if d.did().is_local()))
            }
            _ => false,
        };
        if defer {
            let i = self.push(Value::Null);
            self.ids.push((t, i));
            self.deferred.push((i, t));
            return Ok(i);
        }
        if self.resolving.contains(&t) || self.resolving.len() >= 128 {
            return Err(format!("recursive or excessively nested layout {t:?}"));
        }
        self.resolving.push(t);
        let value = if let Some(shape) = self.common_shape(t)? {
            shape
        } else {
            match *t.kind() {
                ty::Param(p) => json!({"param":{"index":self.parameter(p.index)?}}),
                ty::Array(p, n) => {
                    let k = if matches!(n.kind(), ty::ConstKind::Param(_)) {
                        "arrayParam"
                    } else {
                        "array"
                    };
                    json!({(k):{"element":self.ty(p)?,"length":self.length(n)?}})
                }
                ty::Closure(id, a) => {
                    let fields = a.as_closure().upvar_tys();
                    let args = self.closure_args(id, a)?;
                    aggregate(
                        json!({"closure":{"body":symbol(&name(tcx,id)),"arity":fields.len(),"args":args}}),
                        fields.iter().map(|t| self.ty(t)).collect::<Result<_>>()?,
                    )
                }
                ty::Coroutine(id, a) => self.frame(id, a)?,
                ty::Adt(d, a) => self.adt(d, a)?,
                ty::Dynamic(preds, _) => {
                    let tr = preds
                        .principal()
                        .ok_or("empty trait object")?
                        .skip_binder()
                        .def_id;
                    let spec = self.trait_spec(tr)?;
                    json!({"dynamic":{"trait":spec.id,"methods":spec.methods.len()}})
                }
                ty::Alias(_, alias) => self.projection(alias)?,
                _ => return Err(format!("unsupported type {t:?}")),
            }
        };
        self.resolving.pop();
        // A nested field may have reserved this very pointer while we
        // were computing the layout of the pointee.
        if let Some((_, i)) = self.ids.iter().find(|(ty, _)| *ty == t) {
            return Ok(*i);
        }
        let i = self.push(value);
        self.ids.push((t, i));
        if let ty::Adt(d, args) = *t.kind() {
            if matches!(library_type(tcx, d.did()), Some("Vec" | "VecIntoIter"))
                && !self.config.flags.iter().any(|x| x == "-O")
            {
                let elem = self.ty(args.type_at(0))?;
                self.push(json!({"dropArgs":{"owner":i,"actual":[elem]}}));
            } else if let Some(drop) = d.destructor(tcx) {
                if drop.did.is_local() && args.types().next().is_some() {
                    let actual = self.arguments(drop.did, args)?;
                    self.push(json!({"dropArgs":{"owner":i,"actual":actual}}));
                }
            }
        }
        Ok(i)
    }

    pub(super) fn frame(&mut self, id: DefId, a: Args<'tcx>) -> Result<Value> {
        let tcx = self.tcx;
        let n = name(tcx, id);
        let layout = tcx
            .optimized_mir(id)
            .coroutine_layout_raw()
            .ok_or("missing frame layout")?;
        let captures = a.as_coroutine().upvar_tys();
        let mut fields = vec![self.ty(tcx.types.u32)?];
        for t in captures.iter() {
            fields.push(self.ty(t)?)
        }
        for field in layout.field_tys.iter() {
            let ty = if self.config.structural {
                ty::EarlyBinder::bind(tcx, field.ty)
                    .instantiate(tcx, a)
                    .skip_norm_wip()
            } else {
                field.ty
            };
            fields.push(self.ty(Ty::new_option(tcx, ty))?)
        }
        let orders = self.config.bindings.cancel_order.get(&n);
        if orders.is_some_and(|o| o.len() + 3 != layout.variant_fields.len()) {
            return Err(format!("invalid cancellation states for {n}"));
        }
        let mut states = vec![];
        for (i, fs) in layout.variant_fields.iter().skip(3).enumerate() {
            let fields = fs.iter().map(|f| f.as_u32()).collect::<Vec<_>>();
            let order = orders.map(|all| &all[i]);
            if let Some(order) = order {
                let mut expected = fields.clone();
                let mut actual = order.clone();
                expected.sort_unstable();
                actual.sort_unstable();
                if expected != actual {
                    return Err(format!("invalid cancellation order for {n}"));
                }
            }
            states.push(json!({"fields":fields,"dropOrder":order}))
        }
        let poll = if self.config.structural {
            json!(open::definition(id))
        } else {
            json!(symbol(&n))
        };
        Ok(aggregate(
            json!({"frame":{"poll":poll,"captures":captures.len(),"states":states}}),
            fields,
        ))
    }

    fn adt(&mut self, d: ty::AdtDef<'tcx>, a: Args<'tcx>) -> Result<Value> {
        let tcx = self.tcx;
        let id = d.did();
        let path = tcx.def_path_str(id);
        if id.is_local() {
            return self.nominal(d, a, &path);
        }
        let n = library_type(tcx, id)
            .ok_or_else(|| format!("unsupported external type {path} {a:?}"))?;
        let first = || a.type_at(0);
        match n {
            "Box" => return Ok(json!({"boxed":{"pointee":self.ty(first())?}})),
            "Unique" => return Ok(json!({"raw":{"kind":"Not","pointee":self.ty(first())?}})),
            "ManuallyDrop" => return Ok(json!({"manuallyDrop":{"element":self.ty(first())?}})),
            "MaybeUninit" => return Ok(json!({"maybeUninit":{"element":self.ty(first())?}})),
            "DynMetadata" => return Ok(json!({"dynMetadata":{"object":self.ty(first())?}})),
            "Context" => return Ok(json!("taskContext")),
            "NonNull" if matches!(first().kind(),ty::Adt(inner,_) if library_type(tcx,inner.did()) == Some("Context")) => {
                return Ok(json!({"raw":{"kind":"Mut","pointee":self.ty(first())?}}))
            }
            "RangeFull" | "Global" | "PhantomData" => return Ok(json!("unit")),
            "Option" | "Range" => {
                return Ok(aggregate(json!(n.to_lowercase()), vec![self.ty(first())?]))
            }
            "Result" => {
                return Ok(aggregate(
                    json!("result"),
                    vec![self.ty(first())?, self.ty(a.type_at(1))?],
                ))
            }
            "ControlFlow" => {
                return Ok(aggregate(
                    json!("result"),
                    vec![self.ty(a.type_at(1))?, self.ty(first())?],
                ))
            }
            "Ordering" => {
                return Ok(aggregate(
                    json!({"tagged":{"name":"std::cmp::Ordering","arities":[0,0,0],"tag":"i8","values":[-1,0,1]}}),
                    vec![],
                ))
            }
            "Arguments" => {
                let s = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tcx.types.str_);
                return Ok(record("std::fmt::Arguments", vec![self.ty(s)?]));
            }
            "Poll" | "Pin" | "PinMacroHelper" | "ResumeTy" => (),
            "RawVec" | "RawVecInner" | "NonNull" | "UsizeNoHighBit" | "Vec"
                if self.config.flags.iter().any(|f| f == "-O") =>
            {
                ()
            }
            _ => return self.model_type(d, &path, n, a),
        }
        self.nominal(d, a, n)
    }

    pub(super) fn nominal(&mut self, d: ty::AdtDef<'tcx>, a: Args<'tcx>, n: &str) -> Result<Value> {
        let tcx = self.tcx;
        if d.is_union() {
            return Err(format!("unsupported union {n}"));
        }
        let mut fields = vec![];
        let mut arities = vec![];
        for v in d.variants().iter() {
            arities.push(v.fields.len());
            for field in &v.fields {
                fields.push(
                    self.ty(tcx.erase_and_anonymize_regions(field.ty(tcx, a).skip_norm_wip()))?,
                )
            }
        }
        // Without an integer repr a fieldless enum can still have
        // explicit discriminants. Reserve the ordinal wire form for
        // indices. A scalar literal otherwise needs its actual tag width
        // and signedness to recover the declared constructor.
        let tag = if let Some(repr) = d.repr().int {
            Some(repr.to_ty(tcx).to_string())
        } else if d.is_enum()
            && arities.len() > 1
            && arities.iter().all(|&n| n == 0)
            && d.discriminants(tcx)
                .any(|(i, v)| v.val != i.as_usize() as u128)
        {
            use rustc_abi::{Primitive, TagEncoding, Variants};
            let t = Ty::new_adt(tcx, d, a);
            let layout = tcx
                .layout_of(self.body.typing_env(tcx).as_query_input(t))
                .map_err(|_| format!("unknown discriminant layout for {n}"))?;
            let Variants::Multiple {
                tag,
                tag_encoding: TagEncoding::Direct,
                ..
            } = &layout.variants
            else {
                return Err(format!("expected direct discriminants for {n}"));
            };
            let Primitive::Int(size, signed) = tag.primitive() else {
                return Err(format!("expected integer discriminants for {n}"));
            };
            Some(format!(
                "{}{}",
                if signed { 'i' } else { 'u' },
                size.size().bits()
            ))
        } else {
            None
        };
        let k = if let Some(tag) = tag {
            let values = d
                .discriminants(tcx)
                .map(|(_, v)| {
                    v.to_string()
                        .parse::<i128>()
                        .map_err(|_| format!("invalid discriminant {v}"))
                })
                .collect::<Result<Vec<_>>>()?;
            json!({"tagged":{"name":n,"arities":arities,"tag":tag,"values":values}})
        } else {
            json!({"adt":{"name":n,"arities":arities}})
        };
        Ok(aggregate(k, fields))
    }
}
