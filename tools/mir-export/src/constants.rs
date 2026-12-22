// Local: rustc scalar constants, allocations and initializer trees for Rust.MIR.
use super::*;
impl<'tcx> Export<'_, 'tcx> {
    // Reconstruct only the straight-line initializer fragment expressible
    // in MIR.Initializer. Preserve static addresses instead of flattening
    // references to the bytes currently stored at their targets.
    fn initial(&mut self, b: &mir::Body<'tcx>, promoted: bool) -> Result<Value> {
        use mir::{
            interpret::{GlobalAlloc, Scalar},
            Operand as O, Rvalue as R, StatementKind as S,
        };
        let tcx = self.tcx;
        if b.basic_blocks.len() != 1 {
            return Err("initializer control flow".into());
        }
        let bb = &b.basic_blocks[mir::START_BLOCK];
        if !matches!(bb.terminator().kind, mir::TerminatorKind::Return) {
            return Err("initializer does not return".into());
        }
        let mut locals = vec![Value::Null; b.local_decls.len()];
        for stmt in &bb.statements {
            let pair = match &stmt.kind {
                S::StorageLive(_) | S::StorageDead(_) | S::Nop => continue,
                S::Assign(pair) => pair,
                _ => return Err(format!("unsupported initializer {stmt:?}")),
            };
            let dest = pair.0.as_local().ok_or("projected initializer")?.as_usize();
            let mut operand = |o: &mir::Operand<'tcx>| -> Result<Value> {
                match o {
                    O::Copy(p) | O::Move(p) if p.projection.is_empty() => {
                        Ok(locals[p.local.as_usize()].clone())
                    }
                    O::Constant(c) => {
                        let v = c
                            .const_
                            .eval(tcx, b.typing_env(tcx), c.span)
                            .map_err(|_| "invalid initializer constant")?;
                        match v {
                            mir::ConstValue::Scalar(Scalar::Int(i)) => {
                                Ok(json!({"scalar":{"bits":i.to_bits(i.size())}}))
                            }
                            mir::ConstValue::Scalar(Scalar::Ptr(p, _)) => {
                                let (prov, off) = p.prov_and_relative_offset();
                                if off.bytes() != 0 {
                                    return Err("static with interior offset".into());
                                }
                                let GlobalAlloc::Static(id) = tcx.global_alloc(prov.alloc_id())
                                else {
                                    return Err("unnamed initializer edge".into());
                                };
                                self.named(id)?;
                                Ok(json!({"address":{"name":tcx.def_path_str(id)}}))
                            }
                            _ => Err(format!("unsupported initializer constant {c:?}")),
                        }
                    }
                    _ => Err(format!("unsupported initializer operand {o:?}")),
                }
            };
            let value = match &pair.1 {
                R::Use(o, _) => operand(o)?,
                R::Ref(_, _, p)
                    if (promoted && p.projection.is_empty() && dest == 0)
                        || matches!(&p.projection[..], [mir::ProjectionElem::Deref]) =>
                {
                    locals[p.local.as_usize()].clone()
                }
                R::Repeat(o, _) => json!({"fill":{"element":operand(o)?}}),
                R::Aggregate(k, _)
                    if matches!(**k, mir::AggregateKind::Tuple)
                        && pair.0.ty(&b.local_decls, tcx).ty.is_unit() =>
                {
                    json!({"scalar":{"bits":0}})
                }
                R::Aggregate(k, fields) => {
                    let v = match &**k {
                        mir::AggregateKind::Adt(_, v, ..) => v.as_u32(),
                        mir::AggregateKind::Array(_) | mir::AggregateKind::Tuple => 0,
                        _ => return Err(format!("unsupported initializer aggregate {k:?}")),
                    };
                    let fields = fields.iter().map(operand).collect::<Result<Vec<_>>>()?;
                    json!({"construct":{"variant":v,"fields":fields}})
                }
                other => return Err(format!("unsupported initializer {other:?}")),
            };
            locals[dest] = value;
        }
        Ok(locals.swap_remove(0))
    }
    pub fn thread_local(&mut self, id: DefId, def: u64) -> Result<()> {
        if self.types.iter().any(|v| v["threadLocal"]["id"] == def) {
            return Ok(());
        }
        if !id.is_local() {
            return Err("external thread local requires a binding".into());
        }
        let b = self.tcx.mir_for_ctfe(id);
        let element = self.ty(b.return_ty())?;
        let initial = self.initial(b, false)?;
        self.push(json!({"threadLocal":{"id":def,"mutable":self.tcx.is_mutable_static(id),"element":element,"initial":initial}}));
        Ok(())
    }
    fn named(&mut self, id: DefId) -> Result<usize> {
        if let Some((_, i)) = self.statics.iter().find(|(d, _)| *d == id) {
            return Ok(*i);
        }
        if !id.is_local() {
            return Err(format!("external static {id:?}"));
        }
        let tcx = self.tcx;
        let b = tcx.mir_for_ctfe(id);
        let slot = self.promotions.len();
        self.promotions.push(Value::Null);
        self.statics.push((id, slot));
        let pointee = self.ty(b.return_ty())?;
        let value = self.initial(b, false)?;
        self.promotions[slot] = json!({"pointee":pointee,"initial":{"named":{"name":tcx.def_path_str(id),"writable":tcx.is_mutable_static(id),"value":value}}});
        Ok(slot)
    }
    pub fn literal(&self, o: &mir::Operand<'tcx>) -> Result<String> {
        let mir::Operand::Constant(c) = o else {
            return Err("expected a panic literal".into());
        };
        let mir::Const::Val(v @ mir::ConstValue::Slice { .. }, _) = c.const_ else {
            return Err("expected a string slice".into());
        };
        let bytes = v
            .try_get_slice_bytes_for_diagnostics(self.tcx)
            .ok_or("missing string bytes")?;
        Ok(format!(
            "{:?}",
            std::str::from_utf8(bytes).map_err(|e| e.to_string())?
        ))
    }
    pub fn constant(&mut self, c: mir::Const<'tcx>) -> Result<(usize, Value)> {
        use mir::ConstValue::*;
        let t = c.ty();
        if self.config.structural {
            return Ok((self.ty(t)?, self.open.value(c)));
        }
        if let ty::FnDef(id, a) = *t.kind() {
            let item = self.callee(id, a.no_bound_vars().ok_or("bound callee")?)?;
            return Ok((self.push(json!({"fnDef":{"fn":item}})), json!("ZeroSized")));
        }
        if let mir::Const::Ty(_, k) = c {
            if matches!(k.kind(), ty::ConstKind::Param(_)) {
                return Ok((self.length(k)? as usize, json!("ZeroSized")));
            }
        }
        let tcx = self.tcx;
        let v = c
            .eval(tcx, self.body.typing_env(tcx), rustc_span::DUMMY_SP)
            .map_err(|_| format!("unevaluated constant {c:?}"))?;
        let ty = self.ty(t)?;
        let val = match v {
            ZeroSized => json!("ZeroSized"),
            Scalar(mir::interpret::Scalar::Int(i)) => {
                json!({"Scalar":{"value":{"Int":{"bits":i.to_bits(i.size()),"sizeBytes":i.size().bytes()}}}})
            }
            Scalar(mir::interpret::Scalar::Ptr(p, _)) => {
                use mir::interpret::GlobalAlloc;
                let (prov, off) = p.prov_and_relative_offset();
                if off.bytes() != 0 {
                    return Err("interior constant pointer".into());
                }
                let (allocation, immutable) = match tcx.global_alloc(prov.alloc_id()) {
                    GlobalAlloc::Static(id) => (self.named(id)?, !tcx.is_mutable_static(id)),
                    GlobalAlloc::Memory(mem) => {
                        let ty::Ref(_, t, _) = *t.kind() else {
                            return Err("untyped constant pointer".into());
                        };
                        let pointee = self.ty(t)?;
                        let initial = if let mir::Const::Unevaluated(u, _) = c {
                            let b = &tcx.promoted_mir(u.def)
                                [u.promoted.ok_or("non-promoted reference")?];
                            self.initial(b, true)?
                        } else if matches!(t.kind(),ty::Array(e,_) if *e==tcx.types.u8) {
                            let data = mem.inner();
                            let bytes =
                                data.inspect_with_uninit_and_ptr_outside_interpreter(0..data.len());
                            json!({"array":{"values":bytes}})
                        } else {
                            return Err(format!("unsupported reference {c:?}"));
                        };
                        let slot = self.promotions.len();
                        self.promotions
                            .push(json!({"pointee":pointee,"initial":initial}));
                        (slot, true)
                    }
                    _ => return Err(format!("unsupported allocation {c:?}")),
                };
                json!({"Scalar":{"value":{"Ptr":{"pointer":{"Allocation":{"allocation":allocation,"offsetBytes":0,"immutable":immutable,"sharedRef":t.is_ref()}}}}}})
            }
            Slice { meta, .. } => {
                let bytes = v
                    .try_get_slice_bytes_for_diagnostics(tcx)
                    .ok_or("invalid slice")?;
                let pointee = self.ty(Ty::new_array(tcx, tcx.types.u8, meta))?;
                let allocation = self.promotions.len();
                self.promotions
                    .push(json!({"pointee":pointee,"initial":{"array":{"values":bytes}}}));
                json!({"Slice":{"allocation":allocation,"metadata":meta}})
            }
            _ => return Err(format!("unsupported constant {c:?} = {v:?}")),
        };
        Ok((ty, val))
    }
}
