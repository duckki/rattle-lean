// Local: Explicit bindings for the Rust library models in tools/rust.
use super::*;
use calls::direct;
use types::{aggregate, library_type, record};

impl<'tcx> Export<'_, 'tcx> {
    pub fn model_type(
        &mut self,
        d: ty::AdtDef<'tcx>,
        path: &str,
        n: &str,
        a: Args<'tcx>,
    ) -> Result<Value> {
        let tcx = self.tcx;
        let first = || {
            a.types()
                .next()
                .ok_or_else(|| format!("no type for {path}"))
        };
        Ok(match n {
            "Iter" | "IterMut" => {
                json!({"sliceIter":{"kind":if n=="IterMut"{"Mut"}else{"Not"},"element":self.ty(first()?)?}})
            }
            "ArrayIntoIter" => aggregate(
                json!("arrayIter"),
                vec![self.ty(Ty::new_array_with_const_len(tcx, first()?, a.const_at(1)))?],
            ),
            "Vec" | "VecIntoIter" => {
                let p = self.ty(Ty::new_mut_ptr(tcx, first()?))?;
                let w = self.ty(tcx.types.usize)?;
                if n == "Vec" {
                    record("Vec", vec![p, w, w])
                } else {
                    record("RattleVecIter", vec![p, w, w, w])
                }
            }
            "String" => {
                let p = self.ty(Ty::new_mut_ptr(tcx, tcx.types.u8))?;
                let w = self.ty(tcx.types.usize)?;
                let bytes = self.intern(record("Vec", vec![p, w, w]));
                let elem = self.ty(tcx.types.u8)?;
                self.intern(json!({"dropArgs":{"owner":bytes,"actual":[elem]}}));
                record("String", vec![bytes])
            }
            "Map" | "Filter" | "FilterMap" => aggregate(
                json!({"tuple":{"arity":2}}),
                vec![self.ty(first()?)?, self.ty(a.type_at(1))?],
            ),
            "Zip" => record(n, vec![self.ty(first()?)?, self.ty(a.type_at(1))?]),
            "Enumerate" | "Skip" | "Take" => {
                record(n, vec![self.ty(first()?)?, self.ty(tcx.types.usize)?])
            }
            "Chain" => record(
                n,
                vec![
                    self.ty(Ty::new_option(tcx, first()?))?,
                    self.ty(a.type_at(1))?,
                ],
            ),
            "Flatten" | "FlatMap" => {
                let (outer, _, inner) = self.flatten(d, a)?;
                record(
                    "RattleFlatten",
                    vec![
                        self.ty(Ty::new_option(tcx, outer))?,
                        self.ty(Ty::new_option(tcx, inner))?,
                    ],
                )
            }
            _ => return Err(format!("unsupported external type {path} {a:?}")),
        })
    }
    pub fn model_call(&mut self, n: &str, op: &str, a: Args<'tcx>) -> Result<Value> {
        let t = a.types().next();
        let adt = match t.map(|t| t.kind()) {
            Some(ty::Adt(d, args)) => library_type(self.tcx, d.did()).map(|s| (s, *args)),
            _ => None,
        };
        let model = |name: String, args| direct(symbol(&name), args);
        let vec_op = |op: &str, args| model(format!("rattle_vec_{op}"), args);
        let string = |op: &str| model(format!("rattle_string_{op}"), vec![]);
        if let Some((s, ts)) = adt {
            if s == "ManuallyDrop" && matches!(op, "deref" | "deref_mut") {
                return Ok(json!({"storage":{"method":op,"element":self.ty(ts.type_at(0))?}}));
            }
            if s == "Vec" && !n.starts_with("std::vec::") {
                let ty = self.ty(ts.type_at(0))?;
                if op == "from" {
                    let ty::Array(_, len) = *a.type_at(1).kind() else {
                        return Err("expected Vec from array".into());
                    };
                    return Ok(vec_op("from_array", vec![ty, self.const_arg(len)?]));
                }
                let method = match op {
                    "default" => "new",
                    "deref" => "as_slice",
                    "deref_mut" => "as_mut_slice",
                    "index" | "index_mut" => op,
                    _ => return Err(format!("unsupported Vec method {n}")),
                };
                return Ok(vec_op(method, vec![ty]));
            }
            if s == "String" && !n.starts_with("std::string::String::") {
                return Ok(string(match op {
                    "default" => "new",
                    "from" | "clone" | "add" => op,
                    "to_string" => "clone",
                    "add_assign" => "push_str",
                    "deref" => "as_str",
                    "index" if matches!(a.type_at(1).kind(),ty::Adt(d,_) if library_type(self.tcx,d.did()) == Some("RangeFull")) => {
                        "full"
                    }
                    "index" => "range",
                    _ => return Err(format!("unsupported String method {n}")),
                }));
            }
        }
        if n.starts_with("std::string::String::") {
            return Ok(string(op));
        }
        if matches!(op, "to_owned" | "to_string") && t.is_some_and(|x| x.is_str()) {
            return Ok(string("from"));
        }
        if n.starts_with("std::vec::") {
            let method = if n.starts_with("std::vec::IntoIter::") && op == "as_slice" {
                "remaining"
            } else {
                op
            };
            return Ok(vec_op(method, vec![self.ty(a.type_at(0))?]));
        }
        if op == "box_assume_init_into_vec_unsafe" {
            return Ok(vec_op("from_box", self.substitutions(a.iter())?));
        }
        if n.starts_with("std::option::") || n.starts_with("std::result::") {
            let kind = if n.starts_with("std::option::") {
                "option"
            } else {
                "result"
            };
            let target = match (kind, op) {
                ("option", "unwrap") => "require_value".into(),
                ("option", "unwrap_or") => "unwrap_value".into(),
                ("option", "take") => "take_value".into(),
                ("option", "as_ref") => "option_ref".into(),
                ("result", "ok") => "result_ok".into(),
                ("result", "unwrap_or") => "result_default".into(),
                _ => format!("rattle_{kind}_{op}"),
            };
            return Ok(model(target, self.substitutions(a.iter())?));
        }
        if n.starts_with("core::slice::") {
            let method = match op {
                "get" | "get_mut" if !a.type_at(1).is_usize() => {
                    if op == "get" {
                        "get_range"
                    } else {
                        "get_range_mut"
                    }
                }
                "last" => "last_ref",
                _ => op,
            };
            return Ok(model(
                format!("rattle_{method}"),
                vec![self.ty(a.type_at(0))?],
            ));
        }
        if matches!(op, "index" | "index_mut") {
            let (prefix, args) = match *a.type_at(0).kind() {
                ty::Array(e, c) => ("array_", vec![self.ty(e)?, self.const_arg(c)?]),
                ty::Slice(e) => ("", vec![self.ty(e)?]),
                _ => return Err(format!("unsupported indexing {n}")),
            };
            let suffix = if op == "index_mut" { "_mut" } else { "" };
            return Ok(model(format!("rattle_{prefix}range{suffix}"), args));
        }
        Err(format!("unsupported call {n} {a:?}"))
    }
}
