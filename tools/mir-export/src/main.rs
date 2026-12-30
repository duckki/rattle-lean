// Local: Export polymorphic runtime MIR from rustc 1.100.1. As in lean-miri
// c8daa215 exporter/src/main.rs, read instance_mir before substitution.
#![feature(rustc_private)]
extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_target;
extern crate rustc_trait_selection;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir,
    ty::{self, Ty, TyCtxt},
};
use rustc_span::Span;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};

mod assembly;
mod bindings;
mod calls;
mod constants;
mod iterators;
mod models;
mod open;
mod syntax;
mod traits;
mod types;

type Result<T> = std::result::Result<T, String>;
type Args<'tcx> = ty::GenericArgsRef<'tcx>;

struct Export<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    config: &'a Config,
    types: Vec<Value>,
    ids: Vec<(Ty<'tcx>, usize)>,
    resolving: Vec<Ty<'tcx>>,
    deferred: Vec<(usize, Ty<'tcx>)>,
    promotions: Vec<Value>,
    statics: Vec<(DefId, usize)>,
    spans: Vec<Value>,
    binders: Vec<Value>,
    bounds: Vec<Value>,
    parameters: Vec<u32>,
    open: open::Tables<'tcx>,
}

#[derive(Default)]
struct Config {
    roots: Vec<String>,
    flags: Vec<String>,
    models: Vec<String>,
    erase_locations: bool,
    model: bool,
    structural: bool,
    binding_storage: bool,
    edition: Option<String>,
    binary: bool,
    bindings: Bindings,
}

#[derive(serde::Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Import {
    Generic(String),
    Monomorphic { monomorphic: String },
}

// These choices belong to the linked program. Everything about source
// declarations, field layouts and trait selection comes from rustc.
#[derive(Default, serde::Deserialize)]
#[serde(default, deny_unknown_fields, rename_all = "camelCase")]
struct Bindings {
    imports: BTreeMap<String, Import>,
    traits: BTreeMap<String, usize>,
    coroutine_drops: Vec<String>,
    cancel_order: BTreeMap<String, Vec<Vec<u32>>>,
}

impl Bindings {
    fn validate(&self) -> Result<()> {
        let mut ids = std::collections::BTreeSet::from([0, 1010, 1012]);
        for (tr, &id) in &self.traits {
            if tr.is_empty() || !ids.insert(id) {
                return Err(format!("invalid or duplicate trait ID for {tr}"));
            }
        }
        let mut drops = std::collections::BTreeSet::new();
        for n in &self.coroutine_drops {
            if !drops.insert(n) || self.cancel_order.contains_key(n) {
                return Err(format!("conflicting cancellation bindings for {n}"));
            }
        }
        Ok(())
    }
}

fn symbol(name: &str) -> Value {
    json!({"$fn":name})
}
fn helper(item: Value) -> Value {
    json!({"$helper":item})
}

impl<'a, 'tcx> Export<'a, 'tcx> {
    fn function(
        tcx: TyCtxt<'tcx>,
        body: &'a mir::Body<'tcx>,
        config: &'a Config,
        name: &str,
        id: DefId,
        drop_body: bool,
        allocations: &mut open::Allocations,
    ) -> Result<Value> {
        let phase = match body.phase {
            mir::MirPhase::Runtime(mir::RuntimePhase::Optimized) => "Optimized",
            mir::MirPhase::Runtime(mir::RuntimePhase::Initial)
                if drop_body || config.structural =>
            {
                "Initial"
            }
            mir::MirPhase::Runtime(mir::RuntimePhase::PostCleanup) if config.structural => {
                "PostCleanup"
            }
            phase => return Err(format!("unsupported MIR phase {phase:?}")),
        };
        if body.tainted_by_errors.is_some() {
            return Err(format!(
                "expected untainted optimized runtime MIR, got {:?}",
                body.phase
            ));
        }
        let mut f = Self {
            tcx,
            body,
            config,
            types: vec![],
            ids: vec![],
            resolving: vec![],
            deferred: vec![],
            promotions: vec![],
            statics: vec![],
            spans: vec![],
            binders: vec![],
            bounds: vec![],
            parameters: vec![],
            open: open::Tables::default(),
        };
        if !config.structural {
            f.signature(id)?;
        }
        let locals = body
            .local_decls
            .iter()
            .map(|d| f.ty(d.ty))
            .collect::<Result<Vec<_>>>()?;
        let mut blocks = Vec::new();
        for (i, bb) in body.basic_blocks.iter().enumerate() {
            let statements = bb
                .statements
                .iter()
                .enumerate()
                .map(|(j, s)| f.statement(s).map_err(|e| format!("bb{i}[{j}]: {e}")))
                .collect::<Result<Vec<_>>>()?;
            let term = f
                .terminator(bb.terminator())
                .map_err(|e| format!("bb{i}: {e}"))?;
            blocks.push(json!({"statements":statements,"terminator":term,"cleanup":bb.is_cleanup}));
        }
        let body = json!({"phase":{"Runtime":{"phase":phase}},"argumentCount":body.arg_count,
                "spreadArgument":body.spread_arg.map(|l|l.as_u32()),"locals":locals,"basicBlocks":blocks});
        if config.structural {
            return Ok(f.open_item(name, id, drop_body, body, allocations));
        }
        let mut i = 0;
        while i < f.deferred.len() {
            let (index, pointer) = f.deferred[i];
            f.types[index] = match *pointer.kind() {
                ty::Ref(_, p, k) => json!({"ref":{"kind":syntax::tag(k),"pointee":f.ty(p)?}}),
                ty::RawPtr(p, k) => json!({"raw":{"kind":syntax::tag(k),"pointee":f.ty(p)?}}),
                ty::Adt(_, a) => json!({"boxed":{"pointee":f.ty(a.type_at(0))?}}),
                _ => return Err("invalid deferred type".into()),
            };
            i += 1;
        }
        let count = f.binders.len() + f.types.iter().filter(|t| t.get("bound").is_some()).count();
        Ok(
            json!({"binders":f.binders,"bounds":f.bounds,"spans":f.spans,"scopes":f.body.source_scopes.len(),
            "item":{"name":name,"parameters":count,"types":f.types,"promotions":f.promotions,
                "body":body}}),
        )
    }
}

struct Driver<'a> {
    config: &'a Config,
    result: Option<Result<Vec<Value>>>,
}

fn name(tcx: TyCtxt<'_>, id: DefId) -> String {
    if let Some(imp) = tcx.impl_of_assoc(id) {
        let receiver = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
        if let ty::Adt(d, ..) = receiver.kind() {
            let owner = tcx.def_path_str(d.did());
            if let DefKind::Impl { of_trait: true } = tcx.def_kind(imp) {
                let tr = tcx.impl_trait_ref(imp).skip_binder().def_id;
                if Some(tr) == tcx.lang_items().drop_trait() {
                    return format!("Drop::{owner}");
                }
                if Some(tr) == tcx.lang_items().future_trait() {
                    return format!("Future::{owner}");
                }
            }
        }
    }
    tcx.def_path_str(id)
}

type EarlyBindings<'tcx> = HashMap<DefId, bindings::Before<'tcx>>;

impl Driver<'_> {
    fn export<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        mut early: EarlyBindings<'tcx>,
    ) -> Result<Vec<Value>> {
        let mut items = vec![];
        for &key in tcx.mir_keys(()) {
            let id = key.to_def_id();
            if matches!(
                tcx.def_kind(id),
                DefKind::Fn
                    | DefKind::AssocFn
                    | DefKind::Closure
                    | DefKind::SyntheticCoroutineBody
                    | DefKind::Ctor(..)
            ) {
                items.push((
                    if self.config.structural {
                        tcx.def_path_str(id)
                    } else {
                        name(tcx, id)
                    },
                    id,
                ));
            }
        }
        let mut selected = vec![];
        if !self.config.roots.is_empty() {
            for n in &self.config.roots {
                if selected.iter().any(|(p, _)| p == n) {
                    return Err(format!("duplicate root {n}"));
                }
                let mut found = items.iter().filter(|(p, _)| p == n);
                selected.push(
                    found
                        .next()
                        .ok_or_else(|| format!("missing function {n}"))?
                        .clone(),
                );
                if found.next().is_some() {
                    return Err(format!("ambiguous root {n}"));
                }
            }
        } else {
            selected = items
        }
        let mut out = vec![];
        let mut drops = vec![];
        let mut allocations = open::Allocations::default();
        for (n, id) in selected {
            let bindings = early.remove(&id).unwrap_or_default();
            let body = tcx.instance_mir(ty::InstanceKind::Item(id));
            out.push(
                Export::function(tcx, body, self.config, &n, id, false, &mut allocations)
                    .map_err(|e| format!("{n}: {e}"))?,
            );
            if self.config.binding_storage {
                let renewed = bindings::recover(body, &bindings);
                if !renewed.is_empty() {
                    out.last_mut().unwrap()["renewedLocals"] = json!(renewed);
                }
            }
            let fragments = bindings::mutable_fragments(body, &bindings);
            if !fragments.is_empty() {
                out.last_mut().unwrap()["mutableFragments"] = json!(fragments);
            }
            if self.config.structural && body.coroutine_drop().is_some()
                || self.config.bindings.coroutine_drops.contains(&n)
            {
                let drop = body
                    .coroutine_drop()
                    .ok_or_else(|| format!("missing coroutine drop for {n}"))?;
                let item = Export::function(
                    tcx,
                    drop,
                    self.config,
                    &format!("Drop::{n}"),
                    id,
                    true,
                    &mut allocations,
                )
                .map_err(|e| format!("Drop::{n}: {e}"))?;
                if self.config.structural {
                    out.push(item);
                } else {
                    drops.push(item);
                }
            }
        }
        out.extend(drops);
        Ok(out)
    }

    fn finish<'tcx>(&mut self, tcx: TyCtxt<'tcx>, early: EarlyBindings<'tcx>) -> Compilation {
        tcx.dcx().emit_stashed_diagnostics();
        tcx.dcx().abort_if_errors();
        tcx.dcx().flush_delayed();
        self.result = Some(self.export(tcx, early));
        Compilation::Stop
    }
}

impl Callbacks for Driver<'_> {
    fn after_expansion<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        if !self.config.binding_storage {
            return Compilation::Continue;
        }
        // Analysis may request the optimized MIR of a coroutine before
        // the normal export callback. Collect the original storage facts
        // while available, then perform the driver's full analysis before
        // matching them to the bodies actually exported.
        let mut early = EarlyBindings::new();
        for &key in tcx.mir_keys(()).iter().rev() {
            let id = key.to_def_id();
            let slots = bindings::before_optimization(tcx, id);
            if !slots.is_empty() {
                early.insert(id, slots);
            }
        }
        tcx.ensure_ok().analysis(());
        self.finish(tcx, early)
    }

    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        self.finish(tcx, EarlyBindings::new())
    }
}

fn compile(file: &str, config: &Config) -> Result<Vec<Value>> {
    let mut args = [
        "rustc",
        "--sysroot",
        env!("EXPORT_SYSROOT"),
        config.edition.as_deref().unwrap_or("--edition=2021"),
        if config.binary {
            "--crate-type=bin"
        } else {
            "--crate-type=lib"
        },
        "--emit=metadata",
        file,
    ]
    .map(String::from)
    .to_vec();
    // Open captures use the same crate name as the ordinary rustc invocation.
    if !config.structural {
        args.push("--crate-name=mir_input".into());
    }
    args.extend(config.flags.iter().cloned());
    let mut driver = Driver {
        config,
        result: None,
    };
    let status =
        rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut driver));
    if status != std::process::ExitCode::SUCCESS {
        return Err("rustc analysis failed".into());
    }
    driver.result.ok_or("analysis did not complete")?
}

// Resolve children first so a helper may name a compiler-owned closure.
fn visit_objects(v: &mut Value, visit: &mut impl FnMut(&mut Value) -> Result<()>) -> Result<()> {
    match v {
        Value::Object(o) => {
            for x in o.values_mut() {
                visit_objects(x, visit)?;
            }
            visit(v)?;
        }
        Value::Array(a) => {
            for x in a {
                visit_objects(x, visit)?;
            }
        }
        _ => (),
    }
    Ok(())
}

// Rustc DefIds are local to each compiler session. Allocate disjoint
// ranges for compiler items, requested Lean helpers and nominal types.
fn link(functions: &mut [Value]) -> Result<Vec<Value>> {
    if functions.is_empty() {
        return Err("empty MIR export".into());
    }
    let mut ids = BTreeMap::new();
    for (i, f) in functions.iter().enumerate() {
        let name = f["item"]["name"].as_str().ok_or("missing function name")?;
        if ids.insert(name.to_owned(), i).is_some() {
            return Err(format!("duplicate function {name}"));
        }
    }
    let mut helpers = vec![];
    for f in functions.iter_mut() {
        visit_objects(f, &mut |v| {
            if let Some(n) = v.get("$fn").and_then(Value::as_str) {
                *v = json!(ids
                    .get(n)
                    .ok_or_else(|| format!("unresolved function {n}"))?);
            } else if let Some(h) = v.get("$helper") {
                let i = helpers.iter().position(|x| x == h).unwrap_or_else(|| {
                    helpers.push(h.clone());
                    helpers.len() - 1
                });
                *v = json!(ids.len() + i);
            }
            Ok(())
        })?;
    }
    // Keep the standard constructors at their established fixture indices.
    let mut adts = vec![
        String::from("std::option::Option"),
        "std::result::Result".into(),
        "std::ops::Range".into(),
    ];
    for f in functions {
        visit_objects(f, &mut |v| {
            if let Some(n) = v.get("$adt").and_then(Value::as_str) {
                let i = adts.iter().position(|a| a == n).unwrap_or_else(|| {
                    adts.push(n.into());
                    adts.len() - 1
                });
                *v = json!(ids.len() + helpers.len() + i);
            }
            Ok(())
        })?;
    }
    Ok(helpers)
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let source = args.next().filter(|s| !s.starts_with('-')).ok_or(
        "usage: mir-export FILE.rs [ROOT ...] [--open] [--bindings FILE.json] [--library FILE.rs]",
    )?;
    let mut config = Config::default();
    let mut libraries = vec![];
    let mut bindings = false;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--binding-storage" => config.binding_storage = true,
            "--open" => config.structural = true,
            "--edition=2015" | "--edition=2018" | "--edition=2021" | "--edition=2024" => {
                config.edition = Some(arg)
            }
            "--crate-type=bin" => config.binary = true,
            "--extern" | "-L" => config
                .flags
                .extend([arg, args.next().ok_or("missing dependency")?]),
            "-Cinstrument-coverage" => config.flags.push(arg),
            "--erase-locations" => config.erase_locations = true,
            "--cfg" => config
                .flags
                .extend([arg, args.next().ok_or("missing cfg")?]),
            "-O"
            | "-Coverflow-checks=no"
            | "-Coverflow-checks=yes"
            | "-Cpanic=abort"
            | "-Cpanic=unwind" => config.flags.push(arg),
            "--bindings" => {
                if bindings {
                    return Err("duplicate bindings".into());
                }
                bindings = true;
                config.bindings = serde_json::from_str(
                    &std::fs::read_to_string(args.next().ok_or("missing bindings")?)
                        .map_err(|e| e.to_string())?,
                )
                .map_err(|e| e.to_string())?
            }
            "--library" => libraries.push(args.next().ok_or("missing library")?),
            "--model" => config.models.push(args.next().ok_or("missing model")?),
            _ if arg.starts_with('-') => return Err(format!("unknown option {arg}")),
            _ => config.roots.push(arg),
        }
    }

    if !config.structural && config.binding_storage {
        return Err("--binding-storage requires --open".into());
    }
    if config.structural && (bindings || !libraries.is_empty() || !config.models.is_empty()) {
        return Err("--open does not link models, libraries or bindings".into());
    }
    config.bindings.validate()?;
    let mut functions = compile(&source, &config)?;
    let mut data = json!({"schema":"rust-mir-1","compiler":env!("EXPORT_COMMIT"),"target":env!("EXPORT_TARGET")});
    if config.structural {
        data["bodies"] = Value::Array(functions);
        println!("{data}");
        return Ok(());
    }
    for n in config
        .bindings
        .coroutine_drops
        .iter()
        .chain(config.bindings.cancel_order.keys())
    {
        if !functions.iter().any(|f| {
            f["item"]["name"] == *n
                && f["item"]["types"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|t| t["aggregate"]["kind"]["frame"]["poll"]["$fn"] == *n)
        }) {
            return Err(format!("missing coroutine {n}"));
        }
    }
    config.bindings.coroutine_drops.clear();
    config.bindings.cancel_order.clear();
    config.roots.clear();
    config.flags.clear();
    config.binary = false;
    config.edition = None;
    for path in libraries {
        functions.extend(compile(&path, &config)?)
    }
    config.model = true;
    config.flags.push("-Coverflow-checks=no".into());
    for model in &config.models {
        if !matches!(
            model.as_str(),
            "vec" | "string" | "iter" | "option" | "views"
        ) {
            return Err(format!("unknown model {model}"));
        }
        functions.extend(compile(
            &format!("{}/../rust/{model}.rs", env!("CARGO_MANIFEST_DIR")),
            &config,
        )?);
    }
    let helpers = link(&mut functions)?;
    data["functions"] = Value::Array(functions);
    data["helpers"] = Value::Array(helpers);
    println!("{data}");
    Ok(())
}
