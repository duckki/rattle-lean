// Local: Resolve trait objects and dictionaries with rustc's selection query.
// Method order comes from the declaration, not the source order of an impl.
use super::*;
use rustc_middle::traits::ImplSource;
use rustc_span::sym;

pub struct Spec {
    pub id: usize,
    pub methods: Vec<String>,
    associated: Vec<DefId>,
}

impl<'tcx> Export<'_, 'tcx> {
    pub fn iter_trait(&self, into: bool) -> Result<DefId> {
        self.tcx
            .get_diagnostic_item(if into {
                sym::IntoIterator
            } else {
                sym::Iterator
            })
            .ok_or("missing iterator trait".into())
    }
    pub fn trait_spec(&self, tr: DefId) -> Result<Spec> {
        let tcx = self.tcx;
        let n = tcx.def_path_str(tr);
        let id = if Some(tr) == tcx.lang_items().add_trait() {
            0
        } else if Some(tr) == tcx.get_diagnostic_item(sym::Iterator) {
            1010
        } else if Some(tr) == tcx.get_diagnostic_item(sym::IntoIterator) {
            1012
        } else {
            *self
                .config
                .bindings
                .traits
                .get(&n)
                .ok_or_else(|| format!("unbound trait {n}"))?
        };
        let mut methods = vec![];
        let mut associated = vec![];
        for item in tcx.associated_items(tr).in_definition_order() {
            if item.is_fn() {
                if id != 1010 || item.name().as_str() == "next" {
                    methods.push(item.name().to_string())
                }
            } else if item.is_type() && id != 0 {
                associated.push(item.def_id)
            }
        }
        Ok(Spec {
            id,
            methods,
            associated,
        })
    }

    // Return obligations in binder order, including bounds inherited
    // from an impl. Sized and Copy require no runtime argument.
    fn obligations(&self, id: DefId) -> Result<Vec<(u32, DefId)>> {
        let tcx = self.tcx;
        let clauses = tcx.clauses_of(id);
        let mut result = if let Some(parent) = clauses.parent {
            self.obligations(parent)?
        } else {
            vec![]
        };
        let lang = tcx.lang_items();
        for (c, _) in clauses.clauses {
            let Some(ty::ClauseKind::Trait(t)) = c.kind().no_bound_vars() else {
                continue;
            };
            let tr = t.def_id();
            if [lang.sized_trait(), lang.copy_trait()].contains(&Some(tr)) {
                continue;
            }
            if matches!(tcx.def_kind(id), DefKind::Trait) {
                continue;
            }
            let ty::Param(p) = t.self_ty().kind() else {
                return Err(format!("unsupported constraint {t:?}"));
            };
            if Some(tr) == lang.add_trait() && t.trait_ref.args.type_at(1) != t.self_ty() {
                return Err("expected Add<Self>".into());
            }
            result.push((p.index, tr));
        }
        Ok(result)
    }
    pub fn signature(&mut self, id: DefId) -> Result<()> {
        let tcx = self.tcx;
        // Skip rustc's synthetic closure kind, signature and upvar
        // parameters. The enclosing item owns the actual generic ABI.
        let nested = matches!(
            tcx.def_kind(id),
            DefKind::Closure | DefKind::SyntheticCoroutineBody
        );
        let id = if nested {
            tcx.typeck_root_def_id(id)
        } else {
            id
        };
        let g = tcx.generics_of(id);
        let mut own = vec![];
        for i in 0..g.count() {
            let p = g.param_at(i, tcx);
            let kind = match p.kind {
                ty::GenericParamDefKind::Lifetime => continue,
                ty::GenericParamDefKind::Type { .. } => "type",
                ty::GenericParamDefKind::Const { .. } => {
                    let t = tcx.type_of(p.def_id).instantiate_identity().skip_norm_wip();
                    let kind = match t.kind() {
                        ty::Uint(ty::UintTy::Usize) => "usize",
                        ty::Int(ty::IntTy::I128) | ty::Uint(ty::UintTy::U128) => "wide",
                        ty::Int(_) | ty::Uint(_) | ty::Bool | ty::Char => "scalar",
                        _ => return Err(format!("unsupported binder {}", p.name)),
                    };
                    let ty = self.ty(t)?;
                    self.push(json!({"constParam":{"index":self.binders.len(),"type":ty}}));
                    kind
                }
            };
            if i >= g.parent_count {
                own.push(self.binders.len())
            }
            self.parameters.push(p.index);
            self.binders
                .push(json!({"name":p.name.as_str(),"kind":kind}));
            if kind == "wide" {
                // Keep the low word at the source binder. A synthetic high
                // word follows it, including in method and closure arguments.
                let index = self.binders.len();
                let ty = self.ty(tcx.types.usize)?;
                self.push(json!({"constParam":{"index":index,"type":ty}}));
                self.parameters.push(p.index);
                self.binders
                    .push(json!({"name":format!("{}$hi", p.name),"kind":"usize"}));
                if i >= g.parent_count {
                    own.push(index);
                }
            }
        }
        for (clause, _) in tcx.clauses_of(id).clauses {
            match clause.kind().no_bound_vars() {
                Some(ty::ClauseKind::Trait(t)) => {
                    let Some(k) = (if Some(t.def_id()) == tcx.lang_items().sized_trait() {
                        Some("sized")
                    } else if Some(t.def_id()) == tcx.lang_items().copy_trait() {
                        Some("copy")
                    } else {
                        None
                    }) else {
                        continue;
                    };
                    if let ty::Param(p) = t.self_ty().kind() {
                        self.bounds.push(json!({(k):self.parameter(p.index)?}))
                    }
                }
                Some(ty::ClauseKind::Projection(p))
                    if Some(p.projection_term.trait_def_id(tcx))
                        == tcx.lang_items().add_trait() =>
                {
                    let ty::Param(param) = p.self_ty().kind() else {
                        return Err("non-parameter Add".into());
                    };
                    if p.term.as_type() != Some(p.self_ty()) {
                        return Err("expected Add<Output=Self>".into());
                    }
                    self.bounds
                        .push(json!({"addOutput":self.parameter(param.index)?}))
                }
                _ => (),
            }
        }
        for (j, (index, tr)) in self.obligations(id)?.into_iter().enumerate() {
            let spec = self.trait_spec(tr)?;
            let s = self.parameter(index)?;
            let arg = self.binders.len() + j;
            if index as usize >= g.parent_count {
                own.push(arg)
            }
            if spec.id == 0 {
                self.bounds.push(json!({"add":s}))
            }
            self.push(json!({"bound":{"index":arg,"self":s,"trait":spec.id,"methods":if spec.id==0{0}else{spec.methods.len()},"associated":spec.associated.len()}}));
        }
        if !nested && tcx.impl_of_assoc(id).is_some() && !own.is_empty() {
            self.push(json!({"methodParams":{"own":own}}));
        }
        Ok(())
    }

    pub fn projection(&mut self, alias: ty::AliasTy<'tcx>) -> Result<Value> {
        let ty::Projection { def_id } = alias.kind else {
            return Err(format!("unsupported alias {alias:?}"));
        };
        let tr = alias.trait_def_id(self.tcx);
        let spec = self.trait_spec(tr)?;
        let slot = spec
            .associated
            .iter()
            .position(|&d| d == def_id)
            .ok_or("unknown associated type")?;
        let witness = self.evidence(alias.self_ty(), tr)?;
        Ok(json!({"associated":{"witness":witness,"slot":slot}}))
    }
    pub fn unsize(&mut self, src: Ty<'tcx>, dst: Ty<'tcx>) -> Result<()> {
        let target = |t: Ty<'tcx>| match *t.kind() {
            ty::RawPtr(t, _) | ty::Ref(_, t, _) => Some(t),
            ty::Adt(d, a) if d.is_box() => Some(a.type_at(0)),
            _ => None,
        };
        if let (Some(s), Some(d)) = (target(src), target(dst)) {
            if let ty::Dynamic(ps, _) = d.kind() {
                self.evidence(
                    s,
                    ps.principal().ok_or("missing trait")?.skip_binder().def_id,
                )?;
            }
        }
        Ok(())
    }

    pub fn substitutions(
        &mut self,
        args: impl Iterator<Item = ty::GenericArg<'tcx>>,
    ) -> Result<Vec<usize>> {
        let mut res = vec![];
        for a in args {
            if let Some(t) = a.as_type() {
                res.push(self.ty(t)?)
            }
            if let Some(c) = a.as_const() {
                res.extend(self.const_args(c)?)
            }
        }
        Ok(res)
    }
    pub fn closure_args(&mut self, id: DefId, args: Args<'tcx>) -> Result<Vec<usize>> {
        let parent = self.tcx.typeck_root_def_id(id);
        let inherited = self.tcx.mk_args(args.as_closure().parent_args());
        self.arguments(parent, inherited)
    }

    pub fn arguments(&mut self, id: DefId, args: Args<'tcx>) -> Result<Vec<usize>> {
        let mut res = self.substitutions(args.iter())?;
        for (p, tr) in self.obligations(id)? {
            res.push(self.evidence(args.type_at(p as usize), tr)?)
        }
        Ok(res)
    }

    pub fn associated(&self, t: Ty<'tcx>, tr: DefId, slot: usize) -> Result<Ty<'tcx>> {
        let tcx = self.tcx;
        let id = *self
            .trait_spec(tr)?
            .associated
            .get(slot)
            .ok_or("invalid projection")?;
        let p = Ty::new_projection(tcx, ty::IsRigid::No, id, [t]);
        tcx.try_normalize_erasing_regions(self.body.typing_env(tcx), ty::Unnormalized::new_wip(p))
            .map_err(|_| format!("unresolved {p:?}"))
    }

    pub fn evidence(&mut self, t: Ty<'tcx>, tr: DefId) -> Result<usize> {
        let spec = self.trait_spec(tr)?;
        if let ty::Param(p) = t.kind() {
            let i = self.parameter(p.index)?;
            if let Some(w) = self
                .types
                .iter()
                .position(|v| v["bound"]["self"] == i && v["bound"]["trait"] == spec.id)
            {
                return Ok(w);
            }
        }
        let s = self.ty(t)?;
        if let ty::Alias(_, a) = t.kind() {
            if spec.id == 1010 && a.trait_def_id(self.tcx) == self.iter_trait(true)? {
                return Ok(self.intern(json!({"projectedBound":{"self":s,"index":0,"trait":1010,"methods":1,"associated":1}})));
            }
        }
        if let Some(i) = self.types.iter().position(|v| {
            v["implementation"]["self"] == s && v["implementation"]["evidence"]["trait"] == spec.id
        }) {
            return Ok(i);
        }
        let tcx = self.tcx;
        let r = ty::TraitRef::new(tcx, tr, [t]);
        let selection = tcx
            .codegen_select_candidate(self.body.typing_env(tcx).as_query_input(r))
            .map_err(|e| format!("unresolved {r:?}: {e:?}"))?;
        let ImplSource::UserDefined(imp) = selection else {
            return Err(format!("unsupported witness {r:?}"));
        };
        let (methods, actual) = if imp.impl_def_id.is_local() {
            let mut methods = vec![];
            for m in &spec.methods {
                let id = tcx
                    .associated_items(imp.impl_def_id)
                    .in_definition_order()
                    .find(|x| x.is_fn() && x.name().as_str() == m)
                    .ok_or_else(|| format!("missing {m} in {r:?}"))?
                    .def_id;
                methods.push(symbol(&name(tcx, id)));
            }
            (methods, self.arguments(imp.impl_def_id, imp.args)?)
        } else {
            let (method, args) = self.adapter(t, spec.id)?;
            (vec![method], args)
        };
        let mut parts = vec![];
        let mut bounds = vec![];
        for (i, id) in spec.associated.iter().enumerate() {
            let part = if tcx.generics_of(*id).own_params.is_empty() {
                self.associated(t, tr, i)?
            } else {
                let item = tcx
                    .associated_items(imp.impl_def_id)
                    .in_definition_order()
                    .find(|x| x.is_type() && x.name() == tcx.item_name(*id))
                    .ok_or("missing GAT")?;
                let mut a = imp.args.to_vec();
                for p in &tcx.generics_of(item.def_id).own_params {
                    if !matches!(p.kind, ty::GenericParamDefKind::Lifetime) {
                        return Err("non-lifetime GAT".into());
                    }
                    a.push(tcx.lifetimes.re_erased.into())
                }
                tcx.type_of(item.def_id)
                    .instantiate(tcx, tcx.mk_args(&a))
                    .skip_norm_wip()
            };
            parts.push(self.ty(part)?);
            if spec.id == 1012 && i == 1 {
                bounds.push(self.evidence(part, self.iter_trait(false)?)?)
            }
        }
        Ok(self.push(json!({"implementation":{"self":s,"evidence":{"trait":spec.id,"methods":methods,"associated":parts.len(),"bounds":bounds.len()},
            "actual":actual,"parts":parts,"bounds":bounds}})))
    }
    pub fn method(&mut self, tr: DefId, id: DefId, args: Args<'tcx>) -> Result<Value> {
        let tcx = self.tcx;
        let spec = self.trait_spec(tr)?;
        let slot = spec
            .methods
            .iter()
            .position(|m| tcx.item_name(id).as_str() == m)
            .ok_or("method not in trait")?;
        let t = args.type_at(0);
        if t.is_trait() {
            return Ok(json!({"virtual":{"trait":spec.id,"slot":slot}}));
        }
        if matches!(t.kind(), ty::Alias(..))
            || matches!(t.kind(),ty::Param(p) if self.types.iter().any(|v|v["bound"]["self"]==self.parameter(p.index).unwrap_or(usize::MAX) && v["bound"]["trait"]==spec.id))
        {
            let witness = self.evidence(t, tr)?;
            let mut own = self.substitutions(args.iter().skip(tcx.generics_of(id).parent_count))?;
            for (p, b) in self.obligations(id)? {
                own.push(self.evidence(args.type_at(p as usize), b)?)
            }
            return Ok(json!({"method":{"witness":witness,"trait":spec.id,"slot":slot,"own":own}}));
        }
        let instance = ty::Instance::try_resolve(tcx, self.body.typing_env(tcx), id, args)
            .map_err(|_| "resolution failed")?
            .ok_or("ambiguous method")?;
        if !instance.def_id().is_local() {
            return Err(format!("missing external implementation {instance:?}"));
        }
        self.callee(instance.def_id(), instance.args)
    }
}
