// Local: Recover binding permissions before runtime MIR loses source slot identities.
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{
        self,
        visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor},
        Body, Local, Location, Place, ProjectionElem, SourceInfo, VarDebugInfoContents,
    },
    ty::{self, Ty, TyCtxt},
};

// Keep every whole initializer of a slot. A projection write, an
// exclusive borrow or any other mutation makes the slot ineligible.
// Destruction consumes a value and cannot initialize another one.
struct Assignments(Vec<Option<Vec<Location>>>);

impl<'tcx> Visitor<'tcx> for Assignments {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, loc: Location) {
        if context.is_mutating_use() && !place.is_indirect() {
            let init = &mut self.0[place.local.as_usize()];
            match context {
                PlaceContext::MutatingUse(MutatingUseContext::Store | MutatingUseContext::Call)
                    if place.projection.is_empty() =>
                {
                    if let Some(sites) = init {
                        sites.push(loc);
                    }
                }
                PlaceContext::MutatingUse(MutatingUseContext::Drop) => {}
                _ => *init = None,
            }
        }
        self.super_place(place, context, loc);
    }
}

// Identify the closest inlined call containing a source location.
fn inline_frame(body: &Body<'_>, scope: mir::SourceScope) -> Option<mir::SourceScope> {
    let data = &body.source_scopes[scope];
    if data.inlined.is_some() {
        Some(scope)
    } else {
        data.inlined_parent_scope
    }
}

fn inside_frame(body: &Body<'_>, scope: mir::SourceScope, frame: mir::SourceScope) -> bool {
    let mut current = inline_frame(body, scope);
    while let Some(i) = current {
        if i == frame {
            return true;
        }
        current = body.source_scopes[i].inlined_parent_scope;
    }
    false
}

// Start after each initializer. A cycle through any initializer must
// cross a new StorageLive, or leave the defining invocation for an
// inlined private slot.
fn repeats(body: &Body<'_>, sites: &[Location], cut: Option<Local>) -> bool {
    reaches_initializer(body, sites, cut, None)
}

fn reaches_initializer(
    body: &Body<'_>,
    sites: &[Location],
    cut: Option<Local>,
    frame: Option<mir::SourceScope>,
) -> bool {
    let mut visited = vec![false; body.basic_blocks.len()];
    let mut queue: Vec<_> = sites
        .iter()
        .map(|loc| (loc.block, loc.statement_index + 1))
        .collect();
    while let Some((block, start)) = queue.pop() {
        let bb = &body.basic_blocks[block];
        if start == 0 && std::mem::replace(&mut visited[block.as_usize()], true) {
            continue;
        }
        let next = sites
            .iter()
            .filter(|loc| loc.block == block && loc.statement_index >= start)
            .map(|loc| loc.statement_index)
            .min();
        let end = next.unwrap_or(bb.statements.len());
        if let Some(i) = cut {
            if bb
                .statements
                .iter()
                .take(end)
                .skip(start)
                .any(|s| matches!(s.kind, mir::StatementKind::StorageLive(j) if i == j))
            {
                continue;
            }
        }
        if next.is_some() {
            return true;
        }
        if frame.is_some_and(|f| !inside_frame(body, bb.terminator().source_info.scope, f)) {
            continue;
        }
        queue.extend(bb.terminator().successors().map(|j| (j, 0)));
    }
    false
}

#[derive(Clone, PartialEq, Eq)]
pub struct Assignment<'tcx> {
    ty: Ty<'tcx>,
    declaration: SourceInfo,
    initializers: Vec<SourceInfo>,
    callees: Option<Vec<DefId>>,
}

fn callee(body: &Body<'_>, loc: Location) -> Option<DefId> {
    let block = &body.basic_blocks[loc.block];
    if loc.statement_index != block.statements.len() {
        return None;
    }
    let mir::TerminatorKind::Call { func, .. } = &block.terminator().kind else {
        return None;
    };
    func.const_fn_def().map(|(id, _)| id)
}

// A call destination can survive inlining while its initializer moves
// into the callee. Follow the compiler's inline scopes back to the
// instruction in the caller, preserving its source scope and span.
// Declarations, initializer counts and uniqueness must still match.
fn caller_location(body: &Body<'_>, loc: Location) -> SourceInfo {
    let mut site = *body.source_info(loc);
    // rustc records the call's fn_span in the inline frame. It can
    // exclude the receiver that is part of the terminator's full span.
    let bb = &body.basic_blocks[loc.block];
    if loc.statement_index == bb.statements.len() {
        if let mir::TerminatorKind::Call { fn_span, .. } = bb.terminator().kind {
            if !fn_span.is_dummy() {
                site.span = fn_span;
            }
        }
    }
    loop {
        let scope = &body.source_scopes[site.scope];
        let frame = if scope.inlined.is_some() {
            scope
        } else if let Some(parent) = scope.inlined_parent_scope {
            &body.source_scopes[parent]
        } else {
            break;
        };
        let (Some((_, span)), Some(parent)) = (frame.inlined, frame.parent_scope) else {
            break;
        };
        site = SourceInfo {
            span,
            scope: parent,
        };
    }
    site
}

fn assignments<'tcx>(body: &Body<'tcx>) -> Vec<(Local, Vec<Location>, Assignment<'tcx>)> {
    let mut slots = Assignments(vec![Some(vec![]); body.local_decls.len()]);
    slots.visit_body(body);
    let candidates: Vec<_> = slots
        .0
        .into_iter()
        .enumerate()
        .filter_map(|(index, sites)| {
            let i = Local::from_usize(index);
            let sites = sites?;
            let d = &body.local_decls[i];
            if sites.is_empty() || index <= body.arg_count || d.mutability.is_mut() {
                return None;
            }
            let key = Assignment {
                ty: d.ty,
                declaration: d.source_info,
                initializers: sites
                    .iter()
                    .map(|&loc| caller_location(body, loc))
                    .collect(),
                callees: None,
            };
            Some((i, sites, key))
        })
        .collect();

    // Autoderef and a method call may create two temporaries of the
    // same type at identical locations. Use direct callees only to
    // break ties, and require the same tie in both stages. A unique
    // initializer can lose its call during optimization.
    let ambiguous: Vec<_> = candidates
        .iter()
        .enumerate()
        .map(|(n, (_, _, a))| {
            candidates
                .iter()
                .enumerate()
                .any(|(m, (_, _, b))| m != n && a == b)
        })
        .collect();
    candidates
        .into_iter()
        .zip(ambiguous)
        .filter_map(|((local, sites, mut key), tied)| {
            if tied {
                let calls = sites
                    .iter()
                    .map(|&loc| callee(body, loc))
                    .collect::<Option<_>>()?;
                key.callees = Some(calls);
            }
            Some((local, sites, key))
        })
        .collect()
}

// Scalar replacement can reuse an immutable temporary for a field of
// a mutable source variable. Remember the unprojected declaration, not
// just the type or the name shared by several nested loop bindings.
type Variable<'tcx> = (rustc_span::Symbol, SourceInfo, Ty<'tcx>);

struct Binding<'tcx> {
    key: Variable<'tcx>,
    mutable: bool,
    renewed: bool,
}

#[derive(Default)]
pub struct Before<'tcx> {
    renewed: Vec<Assignment<'tcx>>,
    variables: Vec<Binding<'tcx>>,
}

impl Before<'_> {
    pub fn is_empty(&self) -> bool {
        self.renewed.is_empty() && self.variables.is_empty()
    }
}

fn variables<'tcx>(body: &Body<'tcx>, renewed: &[Local]) -> Vec<Binding<'tcx>> {
    body.var_debug_info
        .iter()
        .filter_map(|v| {
            let VarDebugInfoContents::Place(p) = &v.value else {
                return None;
            };
            if v.composite.is_some() || !p.projection.is_empty() {
                return None;
            }
            let d = &body.local_decls[p.local];
            let local = p.local.as_usize() > body.arg_count && v.argument_index.is_none();
            Some(Binding {
                key: (v.name, v.source_info, d.ty),
                mutable: local && d.mutability.is_mut(),
                renewed: local && renewed.contains(&p.local),
            })
        })
        .collect()
}

// A previous query may already have consumed this body. Missing or
// ambiguous source evidence gives no additional permission.
pub fn before_optimization<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Before<'tcx> {
    if !matches!(
        tcx.def_kind(id),
        DefKind::Fn | DefKind::AssocFn | DefKind::Closure
    ) {
        return Before::default();
    }
    let early = tcx.mir_drops_elaborated_and_const_checked(id.expect_local());
    if early.is_stolen() {
        return Before::default();
    }
    let storage = early.borrow();
    let body = &*storage;
    let all = assignments(body);
    let (locals, renewed): (Vec<_>, Vec<_>) = all
        .iter()
        .enumerate()
        .filter_map(|(n, (local, sites, a))| {
            (all.iter()
                .enumerate()
                .all(|(m, (_, _, b))| m == n || b != a)
                && repeats(body, sites, None)
                && !repeats(body, sites, Some(*local)))
            .then(|| (*local, a.clone()))
        })
        .unzip();
    Before {
        renewed,
        variables: variables(body, &locals),
    }
}

// An inlined declaration can be absent from early caller MIR. Require
// one whole assignment, dominating all reads, with no access to the
// slot by address. A dereference reads the pointer value. The pointee
// remains subject to separate permissions.
struct Scratch {
    local: Local,
    init: Location,
    valid: bool,
    reads: Vec<Location>,
}

impl<'tcx> Visitor<'tcx> for Scratch {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, loc: Location) {
        if place.local == self.local && place.projection.first() == Some(&ProjectionElem::Deref) {
            self.reads.push(loc);
            self.visit_projection(place.as_ref(), context, loc);
        } else {
            self.super_place(place, context, loc);
        }
    }

    fn visit_local(&mut self, i: Local, context: PlaceContext, loc: Location) {
        if i != self.local {
            return;
        }
        match context {
            PlaceContext::NonUse(_) => {}
            PlaceContext::MutatingUse(MutatingUseContext::Store) if loc == self.init => {}
            PlaceContext::NonMutatingUse(
                NonMutatingUseContext::Copy
                | NonMutatingUseContext::Move
                | NonMutatingUseContext::Inspect,
            ) => self.reads.push(loc),
            _ => self.valid = false,
        }
    }
}

// A raw register can carry an entire source reference after inlining.
// Only a unique, renewed binding of the same pointee and mutability may
// supply its storage lifetime. No access to that pointee is inferred.
fn private_or_renewed<'tcx>(body: &Body<'tcx>, i: Local, early: &Before<'tcx>) -> bool {
    let mut views = body
        .var_debug_info
        .iter()
        .filter(|v| matches!(&v.value, VarDebugInfoContents::Place(p) if p.local == i));
    let Some(v) = views.next() else { return true };
    if views.next().is_some()
        || v.argument_index.is_some()
        || v.composite.is_some()
        || !matches!(&v.value, VarDebugInfoContents::Place(p) if p.projection.is_empty())
        || body
            .var_debug_info
            .iter()
            .filter(|w| w.name == v.name && w.source_info == v.source_info)
            .count()
            != 1
    {
        return false;
    }
    let ty::RawPtr(to, mode) = *body.local_decls[i].ty.kind() else {
        return false;
    };
    let mut matched = early
        .variables
        .iter()
        .filter(|b| b.key.0 == v.name && b.key.1 == v.source_info);
    let Some(b) = matched.next() else {
        return false;
    };
    b.renewed
        && matched.next().is_none()
        && matches!(*b.key.2.kind(), ty::Ref(_, t, k) if t == to && k == mode)
}

fn inlined_scratch<'tcx>(
    body: &Body<'tcx>,
    i: Local,
    sites: &[Location],
    early: &Before<'tcx>,
) -> bool {
    let [init] = sites else { return false };
    let d = &body.local_decls[i];
    let Some(frame) = inline_frame(body, d.source_info.scope) else {
        return false;
    };
    if !inside_frame(body, body.source_info(*init).scope, frame)
        || !(d.ty.is_integral()
            || d.ty.is_bool()
            || d.ty.is_char()
            || d.ty.is_floating_point()
            || d.ty.is_raw_ptr())
        || !private_or_renewed(body, i, early)
    {
        return false;
    }
    let mut slot = Scratch {
        local: i,
        init: *init,
        valid: true,
        reads: Vec::new(),
    };
    slot.visit_body(body);
    let dom = body.basic_blocks.dominators();
    slot.valid
        && !slot.reads.is_empty()
        && slot
            .reads
            .iter()
            .all(|&loc| loc != *init && dom.is_reachable(loc.block) && init.dominates(loc, dom))
        && !reaches_initializer(body, sites, None, Some(frame))
}

pub fn recover<'tcx>(body: &Body<'tcx>, early: &Before<'tcx>) -> Vec<usize> {
    let all = assignments(body);
    all.iter()
        .enumerate()
        .filter_map(|(n, (i, sites, a))| {
            let renewed = early.renewed.contains(a)
                && all
                    .iter()
                    .enumerate()
                    .all(|(m, (_, _, b))| m == n || b != a);
            // Prefer an explicit lifetime boundary when optimization
            // preserved it on all paths through the slot.
            (repeats(body, sites, None)
                && (renewed
                    || !repeats(body, sites, Some(*i))
                    || inlined_scratch(body, *i, sites, early)))
            .then_some(i.as_usize())
        })
        .collect()
}

// A fragment provides no permission to borrow, address or update
// subobjects. Every use of its optimized slot must be a plain scalar
// operation. Debug information does not grant access to any memory.
struct PrivateScalar(Local, bool);

impl<'tcx> Visitor<'tcx> for PrivateScalar {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
        if place.local == self.0 {
            self.1 &= place.projection.is_empty()
                && matches!(
                    context,
                    PlaceContext::NonUse(_)
                        | PlaceContext::NonMutatingUse(
                            NonMutatingUseContext::Copy
                                | NonMutatingUseContext::Move
                                | NonMutatingUseContext::Inspect
                        )
                        | PlaceContext::MutatingUse(
                            MutatingUseContext::Store | MutatingUseContext::Call
                        )
                );
        }
    }
}

pub fn mutable_fragments<'tcx>(
    body: &Body<'tcx>,
    early: &Before<'tcx>,
) -> Vec<(usize, Vec<usize>)> {
    if !early.variables.iter().any(|b| b.mutable)
        || !body.var_debug_info.iter().any(|v| v.composite.is_some())
    {
        return vec![];
    }
    assignments(body)
        .into_iter()
        .filter_map(|(i, sites, a)| {
            if !a.ty.is_integral()
                || !repeats(body, &sites, None)
                || !repeats(body, &sites, Some(i))
                || early.renewed.contains(&a)
            {
                return None;
            }
            let mut views = body
                .var_debug_info
                .iter()
                .filter(|v| matches!(&v.value, VarDebugInfoContents::Place(p) if p.local == i));
            let v = views.next()?;
            let VarDebugInfoContents::Place(p) = &v.value else {
                return None;
            };
            if !p.projection.is_empty() || views.next().is_some() || v.argument_index.is_some() {
                return None;
            }
            let fragment = v.composite.as_ref()?;
            let key = (v.name, v.source_info, fragment.ty);
            let mut declarations = early.variables.iter().filter(|b| b.key == key);
            if !declarations.next()?.mutable || declarations.next().is_some() {
                return None;
            }
            let ProjectionElem::Field(_, ty) = fragment.projection.last()? else {
                return None;
            };
            if *ty != a.ty {
                return None;
            }
            let path = fragment
                .projection
                .iter()
                .map(|step| match step {
                    ProjectionElem::Field(field, _) => Some(field.as_usize()),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            let mut private = PrivateScalar(i, true);
            private.visit_body(body);
            private.1.then_some((i.as_usize(), path))
        })
        .collect()
}
