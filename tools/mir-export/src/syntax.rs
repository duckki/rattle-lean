// Local: rustc_middle::mir::syntax (1.100.1) to the JSON constructors derived
// from Miri.MIR.Syntax. Unknown instructions fail the entire capture.
use super::*;
use rustc_middle::ty::adjustment::PointerCoercion;

pub fn tag(v: impl std::fmt::Debug) -> Value {
    Value::String(format!("{v:?}"))
}

pub(super) fn unwind(a: mir::UnwindAction) -> Value {
    match a {
        mir::UnwindAction::Cleanup(b) => json!({"Cleanup":{"target":b.as_u32()}}),
        mir::UnwindAction::Terminate(r) => json!({"Terminate":{"reason":tag(r)}}),
        _ => tag(a),
    }
}

fn cast(k: mir::CastKind) -> Value {
    if let mir::CastKind::PointerCoercion(c, s) = k {
        let c = match c {
            PointerCoercion::ReifyFnPointer(s) => json!({"ReifyFnPointer":{"safety":tag(s)}}),
            PointerCoercion::ClosureFnPointer(s) => json!({"ClosureFnPointer":{"safety":tag(s)}}),
            _ => tag(c),
        };
        json!({"PointerCoercion":{"coercion":c,"source":tag(s)}})
    } else {
        tag(k)
    }
}

impl<'tcx> Export<'_, 'tcx> {
    pub(super) fn span(&mut self, s: Span) -> Result<Value> {
        if self.config.erase_locations || s.is_dummy() {
            let id = self
                .spans
                .iter()
                .position(|s| s["file"] == "<generated>")
                .unwrap_or_else(|| {
                    self.spans.push(json!({"file":"<generated>","lo":0,"hi":0}));
                    self.spans.len() - 1
                });
            return Ok(json!({"id":id}));
        }
        let map = self.tcx.sess.source_map();
        let lo = map.lookup_byte_offset(s.lo());
        let hi = map.lookup_byte_offset(s.hi());
        if lo.sf.start_pos != hi.sf.start_pos {
            return Err("missing or cross-file span".into());
        }
        let entry = json!({"file":lo.sf.name.prefer_remapped_unconditionally().to_string(),"lo":lo.pos.0,"hi":hi.pos.0});
        self.spans.push(entry);
        Ok(json!({"id":self.spans.len()-1}))
    }
    fn info(&mut self, s: mir::SourceInfo) -> Result<Value> {
        Ok(
            json!({"span":self.span(s.span)?,"scope":if self.config.erase_locations{0}else{s.scope.as_u32()}}),
        )
    }
    pub(super) fn place(&mut self, p: mir::Place<'tcx>) -> Result<Value> {
        use mir::ProjectionElem::*;
        if p.projection.iter().any(|s| {
            matches!(
                s,
                Subslice {
                    from_end: false,
                    ..
                }
            )
        }) {
            self.ty(p.ty(&self.body.local_decls, self.tcx).ty)?;
        }
        let mut steps = vec![];
        for elem in p.projection.iter() {
            steps.push(match elem {
                Deref=>json!("Deref"),
                Field(i,t)=>json!({"Field":{"field":i.as_u32(),"ty":self.ty(t)?}}),
                Index(i)=>json!({"Index":{"localId":i.as_u32()}}),
                ConstantIndex{offset,min_length,from_end}=>json!({"ConstantIndex":{"offset":offset,"minLength":min_length,"fromEnd":from_end}}),
                Subslice{from,to,from_end}=>json!({"Subslice":{"fromIndex":from,"toIndex":to,"fromEnd":from_end}}),
                Downcast(n,v)=>json!({"Downcast":{"name":n.map(|s|s.to_string()),"variant":v.as_u32()}}),
                OpaqueCast(t)=>json!({"OpaqueCast":{"ty":self.ty(t)?}}),
                UnwrapUnsafeBinder(t)=>json!({"UnwrapUnsafeBinder":{"ty":self.ty(t)?}}),
                PhantomDeref=>return Err("phantom dereference".into())
            });
        }
        Ok(json!({"localId":p.local.as_u32(),"projection":steps}))
    }
    pub(super) fn const_operand(&mut self, c: &mir::ConstOperand<'tcx>) -> Result<Value> {
        let span = self.span(c.span)?;
        let (ty, value) = self.constant(c.const_)?;
        Ok(
            json!({"span":span,"userType":c.user_ty.filter(|_|!self.config.erase_locations).map(|u|u.as_u32()),
                    "value":{"Val":{"value":value,"ty":ty}}}),
        )
    }
    pub(super) fn operand(&mut self, o: &mir::Operand<'tcx>) -> Result<Value> {
        Ok(match o {
            mir::Operand::Copy(p) => json!({"Copy":{"place":self.place(*p)?}}),
            mir::Operand::Move(p) => json!({"Move":{"place":self.place(*p)?}}),
            mir::Operand::Constant(c) => json!({"Constant":{"constant":self.const_operand(c)?}}),
            mir::Operand::RuntimeChecks(c) if self.config.structural => {
                json!({"RuntimeChecks":{"check":tag(c)}})
            }
            mir::Operand::RuntimeChecks(c) => {
                let sess = self.tcx.sess;
                self.ty(self.tcx.types.bool)?;
                self.intern(json!({"checks":{"ub":sess.ub_checks(),"contracts":sess.contract_checks(),"overflow":sess.overflow_checks()}}));
                json!({"RuntimeChecks":{"check":tag(c)}})
            }
        })
    }
    fn generic_args(&mut self, args: Args<'tcx>) -> Result<Vec<Value>> {
        let mut actual = vec![];
        for a in args.iter() {
            if let Some(t) = a.as_type() {
                actual.push(json!({"Type":{"ty":self.ty(t)?}}))
            } else if let Some(c) = a.as_const() {
                for value in self.const_args(c)? {
                    actual.push(json!({"Const":{"value":value}}));
                }
            } else if self.config.structural {
                actual.push(json!({"Lifetime":{"region":"Erased"}}))
            }
        }
        Ok(actual)
    }
    fn aggregate(&mut self, k: &mir::AggregateKind<'tcx>) -> Result<Value> {
        use mir::AggregateKind::*;
        Ok(match *k {
            Tuple => json!("Tuple"),
            Array(t) => json!({"Array":{"elementType":self.ty(t)?}}),
            RawPtr(t, m) => json!({"RawPtr":{"pointeeType":self.ty(t)?,"mutability":tag(m)}}),
            Closure(id, a) | Coroutine(id, a) | CoroutineClosure(id, a) => {
                let kind = match k {
                    Closure(..) => "Closure",
                    Coroutine(..) => "Coroutine",
                    CoroutineClosure(..) => "CoroutineClosure",
                    _ => unreachable!(),
                };
                let (def, args) = if self.config.structural {
                    (json!(open::definition(id)), self.generic_args(a)?)
                } else {
                    (symbol(&name(self.tcx, id)), vec![])
                };
                json!({(kind):{"definition":def,"arguments":args}})
            }
            Adt(id, v, args, u, active) => {
                let def = if self.config.structural {
                    json!(open::definition(id))
                } else {
                    json!({"$adt":self.tcx.def_path_str(id)})
                };
                json!({"Adt":{"definition":def,"variant":v.as_u32(),"arguments":self.generic_args(args)?,
                    "userType":u.filter(|_|!self.config.erase_locations).map(|u|u.as_u32()),"activeField":active.map(|i|i.as_u32())}})
            }
        })
    }
    fn rvalue(&mut self, r: &mir::Rvalue<'tcx>) -> Result<Value> {
        use mir::Rvalue::*;
        Ok(match r {
            Use(a, k) => {
                json!({"Use":{"operand":self.operand(a)?,"retag":if k.yes(){"Yes"}else{"No"}}})
            }
            Repeat(a, c) => {
                let operand = self.operand(a)?;
                let count = if self.config.structural {
                    self.open_repeat(*c) as u64
                } else {
                    self.length(*c)?
                };
                json!({"Repeat":{"operand":operand,"count":count}})
            }
            Ref(_, b, p) => {
                let b = match b {
                    mir::BorrowKind::Shared => json!("Shared"),
                    mir::BorrowKind::Mut { kind } => json!({"Mut":{"kind":tag(kind)}}),
                    _ => return Err("analysis borrow in runtime MIR".into()),
                };
                json!({"Ref":{"region":"Erased","borrow":b,"place":self.place(*p)?}})
            }
            RawPtr(k, p) => json!({"RawPtr":{"kind":tag(k),"place":self.place(*p)?}}),
            Cast(k, a, t) => {
                if !self.config.structural
                    && matches!(
                        k,
                        mir::CastKind::PointerCoercion(PointerCoercion::Unsize, _)
                    )
                {
                    self.unsize(a.ty(&self.body.local_decls, self.tcx), *t)?;
                }
                json!({"Cast":{"kind":cast(*k),"operand":self.operand(a)?,"targetType":self.ty(*t)?}})
            }
            BinaryOp(op, ab) => {
                json!({"BinaryOp":{"operator":tag(op),"left":self.operand(&ab.0)?,"right":self.operand(&ab.1)?}})
            }
            UnaryOp(op, a) => json!({"UnaryOp":{"operator":tag(op),"operand":self.operand(a)?}}),
            Discriminant(p) => json!({"Discriminant":{"place":self.place(*p)?}}),
            Aggregate(k, xs) => {
                json!({"Aggregate":{"kind":self.aggregate(k)?,"operands":xs.iter().map(|x|self.operand(x)).collect::<Result<Vec<_>>>()?}})
            }
            CopyForDeref(p) => json!({"CopyForDeref":{"place":self.place(*p)?}}),
            Reborrow(t, m, p) => {
                json!({"Reborrow":{"ty":self.ty(*t)?,"mutability":tag(m),"place":self.place(*p)?}})
            }
            WrapUnsafeBinder(a, t) => {
                json!({"WrapUnsafeBinder":{"operand":self.operand(a)?,"targetType":self.ty(*t)?}})
            }
            ThreadLocalRef(id) => {
                let def = open::definition(*id);
                if !self.config.structural {
                    self.thread_local(*id, def)?
                }
                json!({"ThreadLocalRef":{"definition":def}})
            }
        })
    }
    pub fn statement(&mut self, s: &mir::Statement<'tcx>) -> Result<Value> {
        use mir::StatementKind::*;
        let info = self.info(s.source_info)?;
        let kind = match &s.kind {
            Assign(a) => {
                json!({"Assign":{"destination":self.place(a.0)?,"value":self.rvalue(&a.1)?}})
            }
            StorageLive(i) => json!({"StorageLive":{"localId":i.as_u32()}}),
            StorageDead(i) => json!({"StorageDead":{"localId":i.as_u32()}}),
            SetDiscriminant {
                place,
                variant_index,
            } => {
                json!({"SetDiscriminant":{"place":self.place(**place)?,"variant":variant_index.as_u32()}})
            }
            PlaceMention(p) => json!({"PlaceMention":{"place":self.place(**p)?}}),
            Intrinsic(k) => {
                let op = match &**k {
                    mir::NonDivergingIntrinsic::Assume(a) => {
                        json!({"Assume":{"condition":self.operand(a)?}})
                    }
                    mir::NonDivergingIntrinsic::CopyNonOverlapping(c) => {
                        json!({"CopyNonOverlapping":{"args":{
                        "source":self.operand(&c.src)?,"destination":self.operand(&c.dst)?,"count":self.operand(&c.count)?}}})
                    }
                };
                json!({"Intrinsic":{"intrinsic":op}})
            }
            Nop => json!("Nop"),
            ConstEvalCounter => json!("ConstEvalCounter"),
            FakeRead(pair) => {
                let cause = match pair.0 {
                    mir::FakeReadCause::ForLet(d) => {
                        json!({"ForLet":{"closure":d.map(|d|open::definition(d.to_def_id()))}})
                    }
                    mir::FakeReadCause::ForMatchedPlace(d) => {
                        json!({"ForMatchedPlace":{"closure":d.map(|d|open::definition(d.to_def_id()))}})
                    }
                    other => tag(other),
                };
                json!({"FakeRead":{"cause":cause,"place":self.place(pair.1)?}})
            }
            AscribeUserType(pair, v) => {
                let projection = pair.1.projs.iter().map(projection_kind).collect::<Vec<_>>();
                json!({"AscribeUserType":{"place":self.place(pair.0)?,"projection":{"base":pair.1.base.as_u32(),"projections":projection},"variance":tag(v)}})
            }
            Coverage(k) => {
                use mir::coverage::CoverageKind;
                let c = match k {
                    CoverageKind::Point { point_kind, hir_id } => {
                        json!({"Point":{"pointKind":tag(point_kind),"hirId":{"owner":hir_id.owner.def_id.local_def_index.as_u32(),"localId":hir_id.local_id.as_u32()}}})
                    }
                    CoverageKind::BlockMarker { id } => json!({"BlockMarker":{"id":id.as_u32()}}),
                    CoverageKind::VirtualCounter { bcb } => {
                        json!({"VirtualCounter":{"basicCoverageBlock":bcb.as_u32()}})
                    }
                };
                json!({"Coverage":{"coverage":c}})
            }
            BackwardIncompatibleDropHint { place, reason } => {
                json!({"BackwardIncompatibleDropHint":{"place":self.place(**place)?,"reason":tag(reason)}})
            }
        };
        Ok(json!({"sourceInfo":info,"kind":kind}))
    }
    fn assertion(&mut self, m: &mir::AssertMessage<'tcx>) -> Result<Value> {
        use mir::AssertKind::*;
        Ok(match m {
            BoundsCheck { len, index } => {
                json!({"BoundsCheck":{"length":self.operand(len)?,"index":self.operand(index)?}})
            }
            Overflow(op, a, b) => {
                json!({"Overflow":{"operator":tag(op),"left":self.operand(a)?,"right":self.operand(b)?}})
            }
            OverflowNeg(a) => json!({"OverflowNeg":{"operand":self.operand(a)?}}),
            DivisionByZero(a) => json!({"DivisionByZero":{"operand":self.operand(a)?}}),
            RemainderByZero(a) => json!({"RemainderByZero":{"operand":self.operand(a)?}}),
            MisalignedPointerDereference { required, found } => {
                json!({"MisalignedPointerDereference":{"required":self.operand(required)?,"found":self.operand(found)?}})
            }
            NullPointerDereference => json!("NullPointerDereference"),
            NullReferenceConstructed => json!("NullReferenceConstructed"),
            InvalidEnumConstruction(a) => {
                json!({"InvalidEnumConstruction":{"operand":self.operand(a)?}})
            }
            ResumedAfterReturn(c) | ResumedAfterPanic(c) | ResumedAfterDrop(c) => {
                let key = match m {
                    ResumedAfterPanic(_) => "ResumedAfterPanic",
                    ResumedAfterDrop(_) => "ResumedAfterDrop",
                    _ => "ResumedAfterReturn",
                };
                let c = match c {
                    rustc_hir::CoroutineKind::Desugared(kind, source) => {
                        json!({"Desugared":{"kind":tag(kind),"source":tag(source)}})
                    }
                    rustc_hir::CoroutineKind::Coroutine(m) => {
                        json!({"Coroutine":{"movability":tag(m)}})
                    }
                };
                json!({(key):{"coroutine":c}})
            }
        })
    }
    pub fn terminator(&mut self, t: &mir::Terminator<'tcx>) -> Result<Value> {
        use mir::TerminatorKind::*;
        let info = self.info(t.source_info)?;
        let kind = match &t.kind {
            Return => json!("Return"),
            Unreachable => json!("Unreachable"),
            UnwindResume => json!("UnwindResume"),
            UnwindTerminate(r) => json!({"UnwindTerminate":{"reason":tag(r)}}),
            Goto { target } => json!({"Goto":{"target":target.as_u32(),"loopHints":[]}}),
            SwitchInt { discr, targets } => {
                let cases = targets
                    .iter()
                    .map(|(v, b)| json!({"Case":{"value":v,"target":b.as_u32()}}))
                    .collect::<Vec<_>>();
                json!({"SwitchInt":{"discriminant":self.operand(discr)?,"targets":{"cases":cases,"otherwise":targets.otherwise().as_u32()}}})
            }
            Drop {
                place,
                target,
                unwind: u,
                replace,
                drop: None,
            } => {
                json!({"Drop":{"place":self.place(*place)?,"target":target.as_u32(),"unwind":unwind(*u),"replace":replace,"asyncDrop":null}})
            }
            Assert {
                cond,
                expected,
                msg,
                target,
                unwind: u,
            } => {
                json!({"Assert":{"condition":self.operand(cond)?,"expected":expected,"message":self.assertion(msg)?,"target":target.as_u32(),"unwind":unwind(*u)}})
            }
            Call {
                func,
                args,
                fn_span,
                ..
            }
            | TailCall {
                func,
                args,
                fn_span,
            } => {
                let mut args = &args[..];
                let function = if !self.config.structural
                    && func.const_fn_def().is_some_and(|(id, _)| {
                        self.tcx.def_path_str(id) == "core::panicking::panic"
                    }) {
                    let [arg] = args else {
                        return Err("invalid panic arguments".into());
                    };
                    let literal = self.literal(&arg.node)?;
                    let ty = self.push(json!({"fnDef":{"fn":{"panic":{"literal":literal}}}}));
                    args = &[];
                    json!({"Constant":{"constant":{"span":self.span(*fn_span)?,"userType":null,"value":{"Val":{"value":"ZeroSized","ty":ty}}}}})
                } else {
                    self.operand(func)?
                };
                let args = args
                    .iter()
                    .map(|a| {
                        Ok(json!({"span":self.span(a.span)?,"operand":self.operand(&a.node)?}))
                    })
                    .collect::<Result<Vec<_>>>()?;
                let span = self.span(*fn_span)?;
                if let Call {
                    destination,
                    target,
                    unwind: u,
                    call_source,
                    ..
                } = &t.kind
                {
                    json!({"Call":{"function":function,"arguments":args,"destination":self.place(*destination)?,"target":target.map(|b|b.as_u32()),
                        "unwind":unwind(*u),"source":tag(call_source),"functionSpan":span}})
                } else {
                    json!({"TailCall":{"function":function,"arguments":args,"functionSpan":span}})
                }
            }
            InlineAsm { .. } => self.assembly(&t.kind)?,
            FalseEdge {
                real_target,
                imaginary_target,
            } => {
                json!({"FalseEdge":{"realTarget":real_target.as_u32(),"imaginaryTarget":imaginary_target.as_u32()}})
            }
            FalseUnwind {
                real_target,
                unwind: u,
            } => json!({"FalseUnwind":{"realTarget":real_target.as_u32(),"unwind":unwind(*u)}}),
            Yield { .. } | CoroutineDrop | Drop { drop: Some(_), .. } => {
                return Err("expected post-transform runtime MIR".into())
            }
        };
        Ok(json!({"sourceInfo":info,"kind":kind}))
    }
}

fn projection_kind(p: &mir::ProjectionKind) -> Value {
    use mir::ProjectionElem::*;
    match p {
        Field(i, _) => json!({"Field":{"index":i.as_u32()}}),
        Index(_) => json!("Index"),
        OpaqueCast(_) => json!("OpaqueCast"),
        UnwrapUnsafeBinder(_) => json!("UnwrapUnsafeBinder"),
        ConstantIndex {
            offset,
            min_length,
            from_end,
        } => json!({"ConstantIndex":{"offset":offset,"minLength":min_length,"fromEnd":from_end}}),
        Subslice { from, to, from_end } => {
            json!({"Subslice":{"fromIndex":from,"toIndex":to,"fromEnd":from_end}})
        }
        Downcast(n, v) => json!({"Downcast":{"name":n.map(|s|s.to_string()),"variant":v.as_u32()}}),
        Deref | PhantomDeref => tag(p),
    }
}
