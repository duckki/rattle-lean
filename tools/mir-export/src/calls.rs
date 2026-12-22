// Local: Rust 1.100.1 external ABI of Rust.MIR.Callee. Match resolved
// definition paths (never a pretty-printed MIR operand) and typed arguments.
use super::*;

pub fn direct(body: Value, args: Vec<usize>) -> Value {
    json!({"direct":{"body":body,"args":args}})
}
pub fn memory(op: &str) -> Value {
    json!({"memory":{"operation":op}})
}
fn pointer(op: &str) -> Value {
    json!({"pointerMethod":{"method":op}})
}

impl<'tcx> Export<'_, 'tcx> {
    pub fn callee(&mut self, id: DefId, a: Args<'tcx>) -> Result<Value> {
        let tcx = self.tcx;
        let n = name(tcx, id);
        let op = tcx.item_name(id);
        let op = op.as_str();
        let first = || {
            a.types()
                .next()
                .ok_or_else(|| format!("missing receiver for {n}"))
        };
        if let Some(binding) = self.config.bindings.imports.get(&n) {
            if id.is_local() {
                return Err(format!("import shadows local function {n}"));
            }
            return Ok(match binding {
                Import::Generic(to) => direct(symbol(to), self.substitutions(a.iter())?),
                Import::Monomorphic { monomorphic } => direct(symbol(monomorphic), vec![]),
            });
        }
        if id.is_local() {
            if self.config.model && matches!(op, "rattle_map_bytes" | "rattle_unmap_bytes") {
                return Ok(memory(op));
            }
            if let Some(tr) = tcx.trait_of_assoc(id) {
                return self.method(tr, id, a);
            }
            return Ok(direct(symbol(&n), self.arguments(id, a)?));
        }
        // An explicitly supplied external trait can use the same witness
        // convention as a local trait, including a callable type parameter.
        if let Some(tr) = tcx.trait_of_assoc(id) {
            if self
                .config
                .bindings
                .traits
                .contains_key(&tcx.def_path_str(tr))
                && matches!(
                    first()?.kind(),
                    ty::Param(_) | ty::Alias(..) | ty::Dynamic(..)
                )
            {
                return self.method(tr, id, a);
            }
        }
        Ok(match n.as_str() {
            "std::ops::Add::add" if matches!(first()?.kind(), ty::Param(_)) => {
                self.method(tcx.lang_items().add_trait().ok_or("missing Add")?, id, a)?
            }
            "std::ops::Fn::call" | "std::ops::FnMut::call_mut" | "std::ops::FnOnce::call_once" => {
                let ty::Closure(d, args) = first()?.kind() else {
                    return Err("unsupported callable".into());
                };
                let actual = self.closure_args(*d, args)?;
                json!({"closure":{"body":symbol(&name(tcx,*d)),"args":actual}})
            }
            "std::future::IntoFuture::into_future" => json!("intoFuture"),
            "std::future::Future::poll" => {
                let d = match first()?.kind() {
                    ty::Coroutine(d, _) => *d,
                    _ => ty::Instance::try_resolve(tcx, self.body.typing_env(tcx), id, a)
                        .map_err(|_| "Future::poll")?
                        .ok_or("unknown future")?
                        .def_id(),
                };
                direct(symbol(&name(tcx, d)), vec![])
            }
            "std::pin::pin_new_unchecked_in_helper" => json!("pin"),
            p if p.starts_with("std::pin::Pin::") => json!(match op {
                "get_mut" => "pinGet",
                "as_mut" => "pinMut",
                "new_unchecked" => "pinNew",
                _ => return Err(format!("unsupported {n}")),
            }),
            "std::ops::Try::branch" => json!("tryBranch"),
            "std::ops::FromResidual::from_residual" => json!("fromResidual"),
            "std::rt::panic_fmt" | "core::panicking::panic_fmt" => json!("panicFmt"),
            "std::fmt::Arguments::<'a>::from_str" => json!("formatLiteral"),
            "std::convert::From::from" if first()?.is_integral() || first()?.is_char() => {
                json!({"intFrom":{"src":self.ty(a.type_at(1))?,"dest":self.ty(first()?)?}})
            }
            "std::char::methods::<impl char>::from_u32_unchecked" => {
                json!({"intFrom":{"src":self.ty(tcx.types.u32)?,"dest":self.ty(tcx.types.char) ?}})
            }
            "std::cmp::Ord::cmp" => json!({"ordCmp":{"receiver":self.ty(first()?)?}}),
            "std::mem::drop" => direct(helper(json!("dropValue")), vec![self.ty(first()?)?]),
            "std::mem::size_of"
            | "std::mem::size_of_val"
            | "std::mem::align_of"
            | "std::mem::align_of_val" => {
                json!({"layoutQuery":{"align":op.starts_with("align"),"value":op.ends_with("_val"),"target":self.ty(first()?)?}})
            }
            "std::mem::swap" | "std::mem::replace" | "std::mem::forget" => {
                memory(&format!("mem_{op}"))
            }
            "std::hint::assert_unchecked" | "core::hint::assert_unchecked" => memory("assume"),
            "std::ptr::drop_in_place" => {
                let (t, b) = match first()?.kind() {
                    ty::Slice(t) => (*t, true),
                    _ => (first()?, false),
                };
                direct(helper(json!({"dropInPlace":b})), vec![self.ty(t)?])
            }
            "core::str::<impl str>::as_bytes" => json!("strBytes"),
            "core::str::<impl str>::len" => json!("strLen"),
            p if p.starts_with("std::ptr::") || p.starts_with("std::slice::from_raw_parts") => {
                match op {
                    "read"
                    | "write"
                    | "read_unaligned"
                    | "write_unaligned"
                    | "write_bytes"
                    | "swap"
                    | "replace"
                    | "copy"
                    | "copy_nonoverlapping"
                    | "copy_to"
                    | "copy_from"
                    | "copy_to_nonoverlapping"
                    | "copy_from_nonoverlapping" => memory(op),
                    _ => pointer(op),
                }
            }
            p if p.starts_with("core::slice::") && matches!(op, "as_mut_ptr" | "as_ptr") => {
                pointer(op)
            }
            p if p.starts_with("core::slice::") && matches!(op, "iter" | "iter_mut") => {
                json!("intoIter")
            }
            p if p.starts_with("std::boxed::Box::") && op == "new" => {
                json!({"boxNew":{"element":self.ty(first()?)?}})
            }
            p if p.starts_with("std::boxed::Box::")
                || p.starts_with("std::mem::MaybeUninit::")
                || p.starts_with("std::mem::ManuallyDrop::") =>
            {
                let mut elem = first()?;
                let method = match op {
                    "assume_init_drop" | "drop" => {
                        return Ok(direct(
                            helper(json!({"dropInPlace":false})),
                            vec![self.ty(elem)?],
                        ))
                    }
                    "new_uninit" => "box_uninit",
                    "assume_init" if p.starts_with("std::boxed::") => {
                        elem = Ty::new_adt(
                            tcx,
                            tcx.lang_items()
                                .maybe_uninit()
                                .map(|id| tcx.adt_def(id))
                                .ok_or("missing MaybeUninit")?,
                            tcx.mk_args(&[elem.into()]),
                        );
                        "box_assume_init"
                    }
                    "new" if p.contains("ManuallyDrop") => "manual",
                    "new" => "init",
                    _ => op,
                };
                json!({"storage":{"method":method,"element":self.ty(elem)?}})
            }
            p if p.starts_with("core::num::")
                || p.starts_with("core::f32::")
                || p.starts_with("core::f64::")
                || p.starts_with("std::f64::") =>
            {
                let owner = tcx.impl_of_assoc(id).ok_or("missing numeric impl")?;
                let recv = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
                json!({"numeric":{"method":op,"receiver":self.ty(recv)?}})
            }
            p if p.starts_with("std::iter::") => self.iter_call(id, op, a)?,
            _ => self.model_call(&n, op, a)?,
        })
    }
}
