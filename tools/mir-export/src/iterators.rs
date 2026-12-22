// Local: Connect rustc iterator substitutions to the polymorphic MIR
// adapters in Rust.Translation.Emit.Iterators and tools/rust/iter.rs.
use super::*;
use calls::direct;
use syntax::tag;
use types::library_type;

impl<'tcx> Export<'_, 'tcx> {
    // In 1.100.1 a FlatMap<I,U,F> contains FlattenCompat<Map<I,F>,...>.
    // Read the actual Map type out of that field instead of rebuilding it.
    pub fn flatten(
        &self,
        d: ty::AdtDef<'tcx>,
        a: Args<'tcx>,
    ) -> Result<(Ty<'tcx>, Ty<'tcx>, Ty<'tcx>)> {
        let tcx = self.tcx;
        let outer = if library_type(tcx, d.did()) == Some("FlatMap") {
            let field = d
                .non_enum_variant()
                .fields
                .iter()
                .next()
                .ok_or("missing FlatMap field")?;
            let t = field.ty(tcx, a).skip_norm_wip();
            let ty::Adt(_, args) = t.kind() else {
                return Err("unexpected FlatMap layout".into());
            };
            args.type_at(0)
        } else {
            a.type_at(0)
        };
        let item = self.associated(outer, self.iter_trait(false)?, 0)?;
        let inner = self.associated(item, self.iter_trait(true)?, 1)?;
        Ok((outer, item, inner))
    }

    pub fn adapter(&mut self, t: Ty<'tcx>, key: usize) -> Result<(Value, Vec<usize>)> {
        let tcx = self.tcx;
        let iter = self.iter_trait(false)?;
        let into = self.iter_trait(true)?;
        let vec_op = |method: &str| symbol(&format!("rattle_vec_{method}"));
        if key == 1012 {
            return Ok(match *t.kind() {
                ty::Array(e, n) => (
                    helper(json!("fromArray")),
                    vec![self.ty(e)?, self.const_arg(n)?],
                ),
                ty::Ref(_, inner, m) => match *inner.kind() {
                    ty::Array(e, n) => (
                        helper(json!({"fromArrayRef":tag(m)})),
                        vec![self.ty(e)?, self.const_arg(n)?],
                    ),
                    ty::Slice(e) => (helper(json!({"fromSlice":tag(m)})), vec![self.ty(e)?]),
                    ty::Adt(d, a) if library_type(tcx, d.did()) == Some("Vec") => (
                        vec_op(if m.is_mut() { "iter_mut" } else { "iter" }),
                        vec![self.ty(a.type_at(0))?],
                    ),
                    _ => return Err(format!("unsupported reference iterator {t:?}")),
                },
                ty::Adt(d, a) if library_type(tcx, d.did()) == Some("Vec") => {
                    (vec_op("into_iter"), vec![self.ty(a.type_at(0))?])
                }
                _ if self.associated(t, into, 1)? == t => {
                    (helper(json!("fromIterator")), vec![self.ty(t)?])
                }
                _ => return Err(format!("unsupported collection {t:?}")),
            });
        }
        let ty::Adt(d, a) = *t.kind() else {
            return Err(format!("unsupported iterator {t:?}"));
        };
        if key != 1010 {
            return Err(format!("unsupported trait {key}"));
        }
        let n = library_type(tcx, d.did()).ok_or_else(|| format!("unsupported iterator {t:?}"))?;
        let e = a.types().next().ok_or("expected iterator argument")?;
        Ok(match n {
            "VecIntoIter" => (vec_op("next"), vec![self.ty(e)?]),
            "ArrayIntoIter" => (
                helper(json!("arrayNext")),
                vec![self.ty(e)?, self.const_arg(a.const_at(1))?],
            ),
            "Iter" | "IterMut" => (
                helper(json!({"sliceNext":if n=="IterMut"{"Mut"}else{"Not"}})),
                vec![self.ty(e)?],
            ),
            "Range" => (helper(json!({"rangeNext":e.to_string()})), vec![]),
            "Map" | "FilterMap" | "Filter" => {
                let closure = a.type_at(1);
                let ty::Closure(id, _) = *closure.kind() else {
                    return Err("expected iterator closure".into());
                };
                let item = self.associated(t, iter, 0)?;
                let k = match n {
                    "Map" => "map",
                    "FilterMap" => "filterMap",
                    _ => "filter",
                };
                (
                    helper(json!({"lazyNext":[k,symbol(&name(tcx,id))]})),
                    vec![
                        self.ty(e)?,
                        self.ty(closure)?,
                        self.ty(item)?,
                        self.evidence(e, iter)?,
                    ],
                )
            }
            "Zip" | "Chain" | "Enumerate" | "Take" | "Skip" => {
                let mut args = self.substitutions(a.iter())?;
                for x in a.types() {
                    args.push(self.evidence(x, iter)?)
                }
                (symbol(&format!("rattle_{}_next", n.to_lowercase())), args)
            }
            "Flatten" | "FlatMap" => {
                let (outer, c, inner) = self.flatten(d, a)?;
                (
                    symbol("rattle_flatten_next"),
                    vec![
                        self.ty(outer)?,
                        self.ty(c)?,
                        self.ty(inner)?,
                        self.evidence(outer, iter)?,
                        self.evidence(c, into)?,
                        self.evidence(inner, iter)?,
                    ],
                )
            }
            _ => return Err(format!("unsupported iterator adapter {t:?}")),
        })
    }

    pub fn iter_call(&mut self, id: DefId, op: &str, a: Args<'tcx>) -> Result<Value> {
        let tcx = self.tcx;
        let iter = self.iter_trait(false)?;
        let into = self.iter_trait(true)?;
        let t = a.type_at(0);
        let model = |op: &str, args| direct(symbol(&format!("rattle_{op}")), args);
        match op {
            "into_iter" => {
                if matches!(t.kind(), ty::Param(_) | ty::Alias(..)) {
                    if self.evidence(t, iter).is_ok() {
                        return Ok(json!("intoIter"));
                    }
                    return self.method(into, id, a);
                }
                if let ty::Adt(d, _) = t.kind() {
                    if d.did().is_local() && self.associated(t, into, 1)? != t {
                        return self.method(into, id, a);
                    }
                }
                let inner = if let ty::Ref(_, p, _) = *t.kind() {
                    p
                } else {
                    t
                };
                if matches!(inner.kind(),ty::Adt(d,_) if library_type(tcx,d.did()) == Some("Vec")) {
                    let (f, args) = self.adapter(t, 1012)?;
                    return Ok(direct(f, args));
                }
                return Ok(json!("intoIter"));
            }
            "zip" | "chain" => {
                return Ok(model(
                    op,
                    vec![
                        self.ty(t)?,
                        self.ty(a.type_at(1))?,
                        self.evidence(a.type_at(1), into)?,
                    ],
                ))
            }
            "take" | "skip" | "enumerate" => return Ok(model(op, vec![self.ty(t)?])),
            "count" | "last" | "nth" => {
                return Ok(model(op, vec![self.ty(t)?, self.evidence(t, iter)?]))
            }
            "map" | "filter" | "filter_map" => {
                return Ok(direct(
                    helper(json!("pair")),
                    vec![self.ty(t)?, self.ty(a.type_at(a.len() - 1))?],
                ))
            }
            "flatten" | "flat_map" => {
                let mut args = vec![self.ty(t)?];
                let c = if op == "flat_map" {
                    args.push(self.ty(a.type_at(2))?);
                    a.type_at(1)
                } else {
                    self.associated(t, iter, 0)?
                };
                args.push(self.ty(self.associated(c, into, 1)?)?);
                return Ok(model(op, args));
            }
            "collect" => {
                let ty::Adt(d, args) = a.type_at(1).kind() else {
                    return Err("unknown collection".into());
                };
                if library_type(tcx, d.did()) != Some("Vec") {
                    return Err("expected Vec".into());
                }
                return Ok(model(
                    "vec_collect",
                    vec![
                        self.ty(args.type_at(0))?,
                        self.ty(t)?,
                        self.evidence(t, iter)?,
                    ],
                ));
            }
            "next" | "next_back" | "len" => (),
            _ => return Err(format!("unsupported iterator method {op}")),
        }
        if let ty::Adt(d, args) = t.kind() {
            if let Some(n) = library_type(tcx, d.did()) {
                match n {
                    "Range" if op == "next" => {
                        return Ok(json!({"rangeNext":{"element":self.ty(args.type_at(0))?}}))
                    }
                    "Iter" | "IterMut" if op != "len" => {
                        return Ok(json!({"sliceNext":{"back":op=="next_back"}}))
                    }
                    "VecIntoIter" => {
                        let method = if op == "len" { "iter_len" } else { op };
                        return Ok(model(
                            &format!("vec_{method}"),
                            vec![self.ty(args.type_at(0))?],
                        ));
                    }
                    "ArrayIntoIter" if op != "len" => {
                        return Ok(json!({"arrayNext":{"back":op=="next_back"}}))
                    }
                    _ if op == "next" => {
                        let (f, args) = self.adapter(t, 1010)?;
                        return Ok(direct(f, args));
                    }
                    _ => return Err(format!("unsupported iterator method {t:?}::{op}")),
                }
            }
        }
        self.method(iter, id, a)
    }
}
