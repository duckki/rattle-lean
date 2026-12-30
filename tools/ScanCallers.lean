-- Local: Scan caller-only imports separately from closed dependency linking.
import Rust.Proofs.Coverage.RegionInputs
import Rust.Proofs.Coverage.Callbacks
import Rust.Proofs.Coverage.Replay
open Rust Rust.Coverage Rust.Translation Rust.Translation.Import

namespace Scan

-- Pretty-printing a long list can introduce physical lines in the TSV.
private def indices (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def path (p : Rust.Borrow.Places.Path) : List String :=
  p.map fun side => match side with
    | .left => "left"
    | .right => "right"
    | .behind => "behind"

private def contract (item : OpenItem) (site : Nat × Obligation) : Lean.Json :=
  let ref := site.2.directType.bind fun t => item.types[t]?.bind (·.function)
  Lean.Json.mkObj [
    ("block",Lean.toJson site.1),("typeSlot",Lean.toJson site.2.directType),
    ("name",Lean.toJson (ref.map (·.path))),("definition",Lean.toJson (ref.map (·.definition))),
    ("preserveOrigins",.bool site.2.extract.isNone),("retain",.arr #[]),
    ("extract",Lean.toJson (site.2.extract.map fun (i,p) => (i,path p))),
    ("statics",Lean.toJson (site.2.statics.map path)),
    ("fresh",Lean.toJson (site.2.fresh.map path)),
    ("inactive",Lean.toJson (site.2.inactive.map path)),
    ("families",Lean.toJson (site.2.families.map fun (p,root,ty,q,exclusive) => Lean.Json.mkObj [
      ("to",Lean.toJson (path p)),("root",Lean.toJson root),("fieldType",Lean.toJson ty),
      ("field",Lean.toJson (path q)),("mutable",Lean.toJson exclusive)])),
    ("views",Lean.toJson (site.2.views.map fun ((i,p),qs) => Lean.Json.mkObj [
      ("argument",Lean.toJson i),("from",Lean.toJson (path p)),("to",Lean.toJson (qs.map (path ∘ Prod.fst))),
      ("projections", Lean.toJson (qs.map (path ∘ Prod.snd)))])),
    ("returns",Lean.toJson (site.2.returns.map fun ((i,p),q) => Lean.Json.mkObj [
      ("argument",Lean.toJson i),("from",Lean.toJson (path p)),("to",Lean.toJson (path q))]))]

private def flagPaths (root : LinkedRoot) (p : Modes) (f : Rattle.Language.Function)
    (n : Nat) : Option (List Nat × List Nat) := do
  let m ← root.projected[0]?
  let flags := Flags.candidates m
  guard (!flags.isEmpty)
  -- Bound the ternary product. A smaller selection still has to prove
  -- the borrow judgment, including both successors of any unknown test.
  let simple := if flags.length = 1 then [flags] else (flags.take 2) :: flags.map (fun i => [i])
  -- Destructuring can leave several independent drop obligations.
  -- Try the joint state last, visiting only the reachable rows.
  let sets := if flags.length > 2 then simple ++ [flags.take 6] else simple
  sets.findSome? fun selected => do
    let g := source false root p (fun _ => False) selected
    guard (fitsTree g.rows 900)
    let bounds ← pathBounds false root p f n (fun _ => False) selected
    return (selected,bounds)

private def layoutRequirements (profile : ParameterFields.Profile)
    (excluded : Storage.FieldExclusions := []) : String := Id.run do
  let a := profile.layout
  let alternatives := profile.alternatives.map fun ((r,offset,trail),_,n) =>
    let (i,slot) := a.slot r
    Lean.Json.mkObj ([("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
      ("variants",Lean.toJson (List.range n))] ++
      (if trail.isEmpty then [] else [("tagPath",Lean.toJson trail)]) ++
      offset.toList.map fun d => ("pointerOffset",Lean.toJson d))
  let entries := a.domains.flatMap fun (r,cells) => cells.filterMap fun cell => do
    let (_,ns) ← cell.domain
    let (i,slot) := a.slot r
    return Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
      ("offset",Lean.toJson cell.offset),("values",Lean.toJson ns)]
  let entries := entries ++ a.variants.map fun g =>
    let (i,slot) := a.slot g.holder
    Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
      ("offset",Lean.toJson g.selector),("values",Lean.toJson g.values)]
  let guards := a.variants.flatMap fun g => g.payloads.map fun x =>
    let (i,slot) := a.slot g.holder
    Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
      ("selectorOffset",Lean.toJson g.selector),("states",Lean.toJson x.requires),
      ("offset",Lean.toJson x.offset),("tag",Lean.toJson x.tag),("ty",Lean.toJson (reprStr x.ty))]
  let restrictions := (Replay.restrictions a excluded).map fun ((i,slot),off,trail,vs) =>
    Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
      ("offset",Lean.toJson off),("trail",Lean.toJson trail),("excluded",Lean.toJson vs)]
  let captures := a.variants.flatMap fun g => g.payloads.flatMap fun x =>
    a.savedPointers.filterMap fun ((key,trail),off,cap,t) => do
      guard (x.key = key)
      let (i,slot) := a.slot g.holder
      return Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
        ("offset",Lean.toJson x.offset),("trail",Lean.toJson trail),("pointerOffset",Lean.toJson off),
        ("exclusive",Lean.toJson cap),("referent",Lean.toJson (reprStr t))]
  let headers := (Replay.headers a).map fun ((i,p),off,data,len,t,n,cap) =>
    Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path p)),("offset",Lean.toJson off),
      ("data",Lean.toJson data),("length",Lean.toJson len),("element",Lean.toJson (reprStr t)),
      ("minimum",Lean.toJson n),("exclusive",Lean.toJson cap)]
  let replacements := a.replacements.map fun (r,off) =>
    let (i,slot) := a.slot r
    Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
      ("offset",Lean.toJson off)]
  let targets := a.targets.map fun ((r,off),cap,t) =>
    let (i,slot) := a.slot r
    let payload := if off == 0 && slot.isEmpty then a.payloads.lookup i else none
    Lean.Json.mkObj ([("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
      ("offset",Lean.toJson off),("exclusive",Lean.toJson cap),("referent",Lean.toJson (reprStr t))] ++
      payload.toList.map fun p => ("payload",Lean.toJson (path p)))
  let children := a.children.map fun ((r,off),i,key) =>
    let (_,parent) := a.slot r
    let views := ((a.domains.lookup key).getD []).map fun cell =>
      Lean.Json.mkObj [("offset",Lean.toJson cell.offset),("ty",Lean.toJson (reprStr cell.ty)),
        ("exclusive",Lean.toJson (a.cap key))]
    let link := [("arg",Lean.toJson i),("path",Lean.toJson (path parent)),
      ("offset",Lean.toJson off),("child",Lean.toJson (path (a.slot key).2))]
    Lean.Json.mkObj (if views.isEmpty then link else ("views",.arr views.toArray) :: link)
  let graph := a.readGraph.map fun (key,alternatives) =>
    let (i,slot) := a.slot key
    let cells := alternatives.map fun c => Lean.Json.mkObj
      [("type",Lean.toJson (reprStr c.ty)),("tags",Lean.toJson c.tags),("edges",Lean.toJson c.edges)]
    let input := if a.roots.contains key then
        [("arg",Lean.toJson i),("path",Lean.toJson (path slot))] else []
    Lean.Json.mkObj (input ++ [("key",Lean.toJson key),("alternatives",.arr cells.toArray)])
  let fixed := a.fixed.eraseDupsBy (fun x y => x.1 == y.1) |>.map fun (key,cell) =>
    let (i,slot) := a.slot cell.holder
    Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path slot)),
      ("offset",Lean.toJson cell.offset),("publication",Lean.toJson key),
      ("type",Lean.toJson (reprStr cell.ty))]
  let render := fun key (items : List Lean.Json) =>
    if items.isEmpty then "" else " " ++ key ++ "=" ++ Lean.Json.compress (.arr items.toArray)
  return render "inputDomains" entries ++ render "inputSlots" targets ++
    render "inputLinks" children ++ render "inputVariants" alternatives ++
    render "inputGuards" guards ++ render "inputExclusions" restrictions ++ render "fixedInputs" fixed ++
    render "inputGraphs" graph ++ render "inputReplacements" replacements ++ render "inputCaptures" captures ++
    render "inputHeaders" headers

/-- Record input requirements from the selected derivation.
    Each entry names the argument, component path and byte offset. -/
private def inputRequirements (c : Caller) (m : MIR.Function) (s : Borrow.Flow.Source)
    (backed returned : Bool) (hints : Control.Hints) : String := Id.run do
  if !((List.range c.target.parameters.length).any fun i =>
      (s.reference i).isSome || !(s.fields i).isEmpty || !(Storage.ownerSlots s i).isEmpty) then return ""
  let D := Linked.declarations c.image
  let independent := m.parameters > 0
  let some F ← if independent then pure (independentFrame c) else do
    let some env := Rattle.Language.instantiate D c.target.generics [] | pure none
    let some result := Rattle.Language.concrete_type D.target env c.target.result | pure none
    pure (some (Linked.frame c.image c.target env result))
    | return ""
  let limits := parameterLimits m
  let plain := fun layout => ({layout} : ParameterFields.Profile)
  let some profile ← do
    if (ParameterFields.recursiveLayout F s c.target).isNone then
      let some basic := ParameterFields.infer F s c.target limits | return ""
      if basic.domains.isEmpty && (ParameterFields.infer F s c.target limits true).isNone &&
          (ParameterFields.observed F c.target basic).isEmpty then return ""
    let cells := callerContracts F m c backed returned
    let certify := fun _ : Unit =>
      (ParameterFields.certify F s c.target cells (importedSignature c F)
        m.body.basicBlocks.size hints limits).map Prod.fst
    if independent then
      if directCallerFrame c m s hints F cells then return ""
      pure (certify ())
    else
      match Replay.choose backed returned c m s hints with
      | .components => pure (certify ())
      | .control plan =>
        -- A batched proof can use the same input requirements as a
        -- single check. Report the layout selected by the actual rows.
        let some nested := plan.components | return ""
        pure ((Replay.layout false nested F s c m cells).map plain)
      | _ => return ""
    | return ""
  let cells := callerContracts F m c backed returned
  let links := profile.layout.links F c.target cells (importedSignature c F)
  return layoutRequirements profile (profile.layout.exclusions F c.target links hints)

/-- Name every requested class of import evidence at the reporting site. -/
private structure ContractUse where
  backed : Bool := false
  returned : Bool := false
  components : Bool := false
  exclusive : Bool := false
  owners : Bool := false
  stable : StableTags := []
  slots : List (Nat × Rust.Storage.Linear.Trail × Rattle.Language.Ty × Bool) := []
  resultTags : List (Nat × ResultCases.Sites) := []
  argumentTags : List (Nat × Nat × ResultCases.Sites) := []
  constantTags : List (Nat × ResultCases.Sites) := []
  resultReads : ResultViews.Reads := []
  byteSite : Option ByteProvider.Site := none
  exact : Bool := false
  words : Bool := false
  indexed : Bool := false
  symbolicInputs : Bool := false
  headers : Option HeaderPlan := none
  callbacks : Callbacks.Locations := []

private def scanContracts (item : OpenItem) (conditioned : ConditionalCaller)
    (lenders : Bool) (projected : List Nat := []) : Bool × String :=
  Id.run do
    let c := conditioned.caller
    let obligations := Lean.Json.compress (.arr (conditioned.effects.map (contract item)))
    let some m := c.root.crate[0]? | return (false,"lower\t-\t-\tmissing caller\t[]\t[]\t[]")
    let constants := fun (use : ContractUse) (regions : RegionRequests) =>
      (readOnlyRoots c use.resultReads).constants.map fun d => Lean.Json.mkObj ([
      ("entry",Lean.toJson d.entry),("storageSlot",Lean.toJson d.slot),
      ("storage",Lean.toJson d.storage),("literal",Lean.toJson d.literal)] ++
      ((use.constantTags.lookup d.entry).toList.map fun tags => ("constantTags",Lean.toJson tags)) ++
      (if use.exact then ((byteValues item c).lookup d.entry).toList.map fun n =>
        ("exactByte",Lean.toJson n) else []) ++
      (if use.words then ((wordValues item c).lookup d.entry).toList.map fun n =>
        ("exactUsize",Lean.toJson n) else []) ++
      if let some (_,off) := use.byteSite.filter (·.1 == d.entry) then
        [("protectedByte",Lean.toJson off),("byteCuts",Lean.toJson (ByteProvider.cuts item c))]
      else if use.backed && regions.ordinaryCell d.entry then
        (d.pointee.toList.map fun p => ("sharedCell",Lean.toJson p.1)) ++
        (d.exclusive.toList.map fun p => ("exclusiveCell",Lean.toJson p.1))
      else [])
    let primitives := (Footprints.requiredPrimitives c.target.body).map fun
      | .expose => Lean.Json.mkObj [("primitive",.str "exposeProvenance")]
    let threads := c.threads.map fun (d,_) => Lean.Json.mkObj [
      ("entry",Lean.toJson d.entry),("threadLocal",Lean.toJson d.definition),
      ("typeSlot",Lean.toJson d.slot),("mutable",Lean.toJson d.mutable),
      ("element",Lean.toJson d.element)]
    let releases := c.releases.map fun (d,_) => Lean.Json.mkObj [
      ("entry",Lean.toJson d.entry),("releaseOwner",Lean.toJson d.owner),
      ("element",Lean.toJson d.element),("reporting",Lean.toJson d.reporting)]
    let tables := c.tables.map fun t => Lean.Json.mkObj [
      ("entry",Lean.toJson t.entry),("receiver",Lean.toJson t.receiver),
      ("interface",Lean.toJson t.interface),("trait",Lean.toJson t.trait),
      ("methods",Lean.toJson t.methods)]
    let drops := c.drops.map fun d => Lean.Json.mkObj [
      ("self",Lean.toJson d.self),("witness",Lean.toJson d.witness),
      ("dropTrait",Lean.toJson d.trait),("table",Lean.toJson d.table),
      ("normal",Lean.toJson d.normal),("reporting",Lean.toJson d.reporting)]
    let names := fun (stores : StoreRequirements) (use : ContractUse) =>
      let regions := if !use.stable.isEmpty then callerRegions (resultProfile c use.components use.exclusive use.owners)
        else if use.indexed then callerRegions c else
        if use.symbolicInputs then symbolicRequirements c else {inputs := [], results := [], cells := []}
      let describe := fun key (paths : List (Nat × Rust.Storage.Linear.Trail))
          (pair : Nat × Rattle.Language.Ty × Option Bool) => Lean.Json.mkObj ([
        (key,Lean.toJson pair.1),("element",Lean.toJson (reprStr pair.2.1))] ++
        (if key == "regionInput" && pair.1 ≥ c.target.parameters.length then
          [("fixed",Lean.toJson true)] else []) ++
        (if key == "regionResult" then (regions.fixedCounts.lookup pair.1).toList.map fun n =>
          ("fixedCount",Lean.toJson n) else []) ++
        ((paths.lookup pair.1).toList.map fun pre => ("resultPath",Lean.toJson pre)) ++
        pair.2.2.toList.map fun cap => ("elementAccess",Lean.toJson (if cap then "exclusive" else "read")))
      let cells := regions.cells.map fun (id,cell) =>
        Lean.Json.mkObj [("regionCell",Lean.toJson id),("resultPath",Lean.toJson cell.path),
          ("offset",Lean.toJson cell.offset),("minimumLength",Lean.toJson cell.bound.minimum),
          ("header",Lean.toJson (reprStr cell.ty)),("element",Lean.toJson (reprStr cell.view.element)),
          ("elementAccess",.str "read")]
      let headers := use.headers.toList.flatMap fun plan =>
        plan.requests.map fun req =>
          let (i,slot) := plan.layout.slot req.holder
          Lean.Json.mkObj [("regionHeader",Lean.toJson i),("path",Lean.toJson (path slot)),
            ("offset",Lean.toJson req.offset),("lengthCutoff",Lean.toJson plan.cutoff),
            ("element",Lean.toJson (reprStr req.element)),("elementAccess",.str "read")]
      let callbacks := use.callbacks.map fun (x,entries,provider) =>
          let source := match provider with
            | .argument i => [("callbackArgument",Lean.toJson i)]
            | .result id => [("callbackResult",Lean.toJson id)]
            | .cells ids trail => [("callbackCells",Lean.toJson ids),("resultPath",Lean.toJson trail)]
            | .input (i,slot) offset field =>
              [("callbackInput",Lean.toJson i),("path",Lean.toJson (path slot))] ++
              if field.isEmpty then [] else
                [("callbackField",Lean.toJson (path field)),("offset",Lean.toJson offset)]
          Lean.Json.mkObj ([("callbackDestination",Lean.toJson x),
            ("callbackEntries",Lean.toJson entries)] ++ source)
      let selected := resultProfile c use.components use.exclusive use.owners
      let shares := if use.returned then
        (resultCells selected).filter (fun (id,_) => regions.ordinaryCell id)
        else []
      let views := if use.components then viewCells selected else []
      let full := if use.components && use.exclusive then viewCells selected true else []
      let mutableCells := if use.exclusive then exclusiveResultCells selected else []
      let nullary := if use.returned then c.nullary else []
      let writable := if use.returned then writableCells c else []
      let nonzero := if use.returned then nonzeroStorage c else []
      let bounded := if use.returned then boundedStorage c else []
      Lean.Json.compress <| Lean.Json.arr <| List.toArray <|
      (item.clauseConflict?.toList.map fun conflict =>
        Lean.Json.mkObj [("clauseConflict",Lean.toJson conflict)]) ++
      (c.root.info.addressBindings.map fun ((i,atPath),cap,bound) =>
        Lean.Json.mkObj ([("addressBinding",Lean.toJson (i,path atPath)),
          ("exclusive",Lean.toJson cap),("lender",Lean.toJson (bound.map fun (p,q) => (p,path q)))] ++
          (if c.root.info.addressRanges.contains i then [("addressRange",.bool true)] else []) ++
          (if atPath.isEmpty && (borrowedInputs c.root).contains i then [("borrowedInput",.bool true)] else []) ++
          if c.root.info.resultAddresses.contains (i,atPath) then [("throughResult",.bool true)] else [])) ++
      (stores.bounds.map fun ((i,p),(j,q)) => Lean.Json.mkObj [
        ("storeBound", Lean.toJson ((i,path p),(j,path q)))]) ++
      (stores.lasting.map fun k => Lean.Json.mkObj [("lastingLoan", Lean.toJson k)]) ++
      (if stores.enclosure.holders.isEmpty then [] else
        [Lean.Json.mkObj [("privateHolders",Lean.toJson stores.enclosure.holders),
          ("guardLoans",Lean.toJson stores.enclosure.guards),
          ("delegatedViews",Lean.toJson stores.enclosure.delegates)]]) ++
      (c.resultAliases.map fun (id,i) => Lean.Json.mkObj [("resultAlias",Lean.toJson [id,i])]) ++
      (c.scalarResults.map fun (id,trail,v) => Lean.Json.mkObj [
        ("scalarResult",Lean.toJson id),("resultPath",Lean.toJson trail),
        ("value",match v with
          | .ptr ⟨n,.no_provenance⟩ => Lean.Json.mkObj [("address",Lean.toJson n)]
          | .int _ (.pos n) => Lean.Json.mkObj [("word",Lean.toJson n)]
          | _ => Lean.toJson (reprStr v))]) ++
      (c.guards.map fun (id,j,i,k) => Lean.Json.mkObj [("normalGuard",Lean.toJson [id,j,i,k])]) ++
      (use.slots.map fun (id,trail,t,cap) => Lean.Json.mkObj [
        ("slotTarget",Lean.toJson id),("resultPath",Lean.toJson trail),
        ("pointee",Lean.toJson (reprStr t)),("exclusive",Lean.toJson cap)]) ++
      (use.resultReads.map fun (id,trail,t,again) => Lean.Json.mkObj ([
        ("resultRead",Lean.toJson id),("resultPath",Lean.toJson trail),
        ("targetType",Lean.toJson (reprStr t))] ++
        if again then [("recursive",.bool true)] else [])) ++
      (use.stable.map fun (id,indirect,n) => Lean.Json.mkObj [
        ("stableTag",Lean.toJson id),("throughSlot",Lean.toJson indirect),("variants",Lean.toJson n)]) ++
      (regions.references.map fun (id,x,t) => Lean.Json.mkObj ([
        ("referenceSlot",Lean.toJson id),("targetLocal",Lean.toJson x),("targetType",Lean.toJson (reprStr t))] ++
        ((regions.chains.lookup id).toList.map fun ts => ("readChain",Lean.toJson (ts.map reprStr))) ++
        ((regions.referencePaths.lookup id).toList.map fun pre => ("resultPath",Lean.toJson pre)) ++
        ((regions.owners.lookup id).toList.flatMap fun (full,pre) =>
          [("targetExclusive",Lean.toJson full),("ownerPayload",Lean.toJson (path pre))]) ++
        ((regions.parents.lookup id).toList.flatMap fun (reg,ty) =>
          [("parentLocal",Lean.toJson reg),("parentType",Lean.toJson (reprStr ty))]))) ++
      (regions.inputs.map (describe "regionInput" [])) ++ (regions.results.map (describe "regionResult" regions.resultPaths)) ++
      primitives ++ cells ++ headers ++ callbacks ++ constants use regions ++
      threads ++ releases ++ tables ++ drops ++
      ((c.imports.map fun d => (d.entry,d.slot,d.definition,d.name,d.reporting,d.assembly,d.allocator)).eraseDups.map
        fun (entry,slot,id,name,reporting,assembly,allocator) => Lean.Json.mkObj ([
          ("entry",Lean.toJson entry),("typeSlot",Lean.toJson slot),
          ("name",Lean.toJson name),("reporting",Lean.toJson reporting)] ++
            (match allocator with
             | some (j,owner,field) => [("allocatorDrop",Lean.toJson j),
                 ("ownerType",Lean.toJson owner),("allocatorType",Lean.toJson field)]
             | none => [(if assembly.isSome then "assemblyBlock" else "definition",Lean.toJson id)]) ++
            ((use.resultTags.lookup entry).toList.map fun sites => ("resultTags",Lean.toJson sites)) ++
            ((use.argumentTags.lookup entry).toList.map fun req => ("argumentTags",Lean.toJson req)) ++
            ((nullary.lookup entry).toList.map fun k => ("nullaryResult",Lean.toJson k)) ++
            ((shares.lookup entry).toList.map fun (cell,_) => ("sharedCell",Lean.toJson cell)) ++
            ((mutableCells.lookup entry).toList.map fun cell => ("exclusiveResult",Lean.toJson cell)) ++
            ((views.lookup entry).toList.map fun fields => ("sharedFields",Lean.toJson fields)) ++
            ((full.lookup entry).toList.map fun fields => ("exclusiveFields",Lean.toJson fields)) ++
            (if nonzero.contains entry then [("nonzeroStorage",Lean.toJson true)] else []) ++
            (if bounded.contains entry then [("storageExtent",Lean.toJson true)] else []) ++
            (writable.lookup entry).toList.map fun cell => ("writableCell",Lean.toJson cell)))
    let reps := Lean.Json.compress <| Lean.toJson c.representations
    let p := linkedModes c.root item m
    let f := c.target
    let graph := ResultBounds.project c.root p (fun _ => False)
    let s := graph.bind (some f)
    let n := m.body.basicBlocks.size
    -- A reporting terminator sends its operands to separate success and
    -- unwind rows. Check the rows actually named by the common prefix.
    let count := m.calls.body.basicBlocks.size
    let original := List.range count
    let some edges := original.mapM graph.rows |
      return (false,s!"rows\t-\t-\tmissing caller access row\t{names {} {}}\t{obligations}\t{reps}")
    let outcomes := (edges.flatMap Prod.snd).filter (· >= count)
    let rows := original ++ outcomes.eraseDups
    let some split := outcomes.eraseDups.mapM (fun j => (graph.rows j).map (j,·)) |
      return (false,s!"rows\t-\t-\tmissing caller access row\t{names {} {}}\t{obligations}\t{reps}")
    let pending := rows.filter (fun j => (s.routes j).isNone)
    let basic := checkBorrow c.root p f n
    let pathBudget := 900
    let eligible :=
      let table := edges.toArray
      let cached := fun j => table[j]? <|> split.lookup j
      !basic && pending.isEmpty && fitsTree cached pathBudget
    let direct := if eligible then pathBounds false c.root p f n (fun _ => False) else none
    let choices := if eligible && direct.isNone && splitOrigins s rows 32 then
        pathBounds true c.root p f n (fun _ => False)
      else none
    let special := if !basic && direct.isNone && choices.isNone && pending.isEmpty then
        flagPaths c.root p f n
      else none
    -- Recheck both judgments on the reduced graph. This depends only
    -- on the original caller, before proposing any extra store bounds.
    let proposal := Thunk.mk fun _ => branchContracts item c
    let narrow := Thunk.mk fun _ => do
      let omitted := branchOmissions proposal.get m s
      guard (!omitted.isEmpty)
      -- Local tests can miss an incoming edge at a different block.
      -- Check the reduced dispatcher before exploring its loan states.
      let reduced := (restrictEdges graph omitted).bind (some f)
      guard (callerCheckWith false c m reduced || callerCheckWith true c m reduced {} true ||
        (!proposal.get.argumentTags.isEmpty && callerCheckWith true proposal.get m reduced {} true))
      let bounds ← pathBounds false c.root p f n (fun _ => False) (graph := true) (omitted := omitted)
      pure (omitted,bounds)
    -- If even one visit per row exceeds the path budget, try verified
    -- omissions before multiplying loan states at joins. Prefer the whole
    -- graph on smaller inputs and on any failure of the reduced proof.
    let large := (edges ++ split.map Prod.snd).foldl (fun cost row =>
      cost + row.1.length + 1) 0 > pathBudget
    let early := if !basic && !eligible && pending.isEmpty && special.isNone && large then
        narrow.get
      else none
    let cyclic := if !basic && !eligible && pending.isEmpty && special.isNone && early.isNone then
        pathBounds false c.root p f n (fun _ => False) (graph := true)
      else none
    let flags := (special.map Prod.fst).getD []
    let ordinary := direct <|> choices <|> special.map Prod.snd <|> early.map Prod.snd <|> cyclic
    let separated := if !basic && ordinary.isNone && pending.isEmpty then do
        let (plan,copies) ← proposeCopies c.root p f
        let width := rowCount c.root
        let blocks := copies.map (·.1 % width)
        guard (blocks.eraseDups.length < blocks.length)
        let bounds ← pathBounds false c.root p f n (fun _ => False) [] (some plan) true copies
        pure (copies,bounds)
      else none
    let tagged := if !basic && ordinary.isNone && separated.isNone && pending.isEmpty then do
        let body ← c.root.projected[0]?
        -- On a loop the drop flag can be live across a back edge.
        -- Refine the graph first, then partition its incoming loans.
        -- A discriminant and a private Boolean use different projections.
        let tags := Flags.Tags.candidates body
        let bits := Flags.candidates body
        -- A drop flag can distinguish paths with the same discriminant
        -- after the payload has been moved. Share the six available slots.
        let mixed := if tags.isEmpty || bits.isEmpty then [] else
          [bits.take 3 ++ tags.take (6 - min bits.length 3) ++ bits.drop 3]
        ([tags,bits] ++ mixed).findSome? fun candidates => do
          let flags := candidates.take 6
          guard (!flags.isEmpty)
          let (plan,copies) ← proposeCopies c.root p f flags
          let bounds ← pathBounds false c.root p f n (fun _ => False) flags (some plan) true copies
          pure (flags,copies,bounds)
      else none
    let flags := (tagged.map Prod.fst).getD flags
    let partition := separated <|> tagged.map Prod.snd
    let copies := (partition.map Prod.fst).getD []
    let extended := ordinary <|> partition.map Prod.snd
    let silent := if !basic && extended.isNone && pending.isEmpty then do
        let blocks := discardBlocks c
        guard (!blocks.isEmpty)
        let dropped := withDiscards c
        let root := dropped.root
        let p := linkedModes root item m
        let direct := pathBounds false root p f n (fun _ => False) (graph := true)
        if let some bounds := direct then return (blocks,[],[],bounds,({} : StoreRequirements))
        let body ← root.projected[0]?
        let selected := (Flags.candidates body).take 6
        if !selected.isEmpty then
          if let some bounds := pathBounds false root p f n (fun _ => False) selected (graph := true) then
            return (blocks,selected,[],bounds,{})
        -- A silent drop can still join different sets of live loans.
        -- Partition the same rows used by the eventual caller proof.
        if let some (plan,copies) := proposeCopies root p f selected then
          if let some bounds := pathBounds false root p f n (fun _ => False) selected (some plan) true copies then
            return (blocks,selected,copies,bounds,{})
        -- A release can consume a partially moved object in the same
        -- graph that stores another component. Derive both obligations
        -- on this caller and keep each of them in the report.
        [[],selected].eraseDups.findSome? fun flags => do
          let (stores,copies,bounds) ← proposeStores dropped p n true false flags <|>
            proposeStores dropped p n true true flags
          pure (blocks,flags,copies,bounds,stores)
      else none
    let flags := (silent.map (·.2.1)).getD flags
    let copies := (silent.map (·.2.2.1)).getD copies
    let extended := extended <|> silent.map (·.2.2.2.1)
    let storage := if !basic && extended.isNone && pending.isEmpty then
        proposeStores c p n (!eligible) <|> proposeStores c p n true true
      else none
    let guarded := if !basic && extended.isNone && storage.isNone && pending.isEmpty then do
        let body ← c.root.projected[0]?
        let selected := if projected.isEmpty then (Flags.candidates body).take 6 else projected
        guard (!selected.isEmpty)
        let result ← proposeStores c p n true false selected <|> proposeStores c p n true true selected
        pure (selected,result)
      else none
    let storage := storage <|> guarded.map Prod.snd
    let narrowed := if !basic && extended.isNone && storage.isNone && pending.isEmpty then
        narrow.get
      else early
    -- A redundant edge can end a stored loan prematurely. Restrict the
    -- original graph first and propose a partition of that same graph.
    -- Both the typing check and replay use the complete proposed graph.
    let refined := if !basic && extended.isNone && storage.isNone &&
        narrowed.isNone && pending.isEmpty then do
      let omitted := branchOmissions proposal.get m s
      guard (!omitted.isEmpty)
      let body ← c.root.projected[0]?
      -- Rows are sparse and the partition search is already bounded.
      -- A truncated list can conflate distinct cleanup states.
      let selected := if projected.isEmpty then Flags.candidates body else projected
      -- A cleanup can need both a proved branch restriction and
      -- a release of its remaining fields. Recompute the plan on
      -- each candidate source, including its permissions and flags.
      [[],discardBlocks c].eraseDups.findSome? fun blocks => do
        let candidate := if blocks.isEmpty then c else withDiscards c
        let mode := if blocks.isEmpty then p else linkedModes candidate.root item m
        let omitted := if blocks.isEmpty then omitted else
          let actual := ResultBounds.project candidate.root mode (fun _ => False)
          branchOmissions (branchContracts item candidate) m (actual.bind (some f))
        guard (!omitted.isEmpty)
        [[],selected].eraseDups.findSome? fun flags => do
          let (plan,copies) ← proposeCopies candidate.root mode f flags omitted
          let direct := pathBounds false candidate.root mode f n (fun _ => False)
            flags (some plan) true copies omitted
          if let some bounds := direct then
            return (blocks,omitted,flags,{},copies,bounds)
          if let some result := proposeStores candidate mode n true true flags omitted then
            return (blocks,omitted,flags,result)
          guard (!blocks.isEmpty)
          let source := (baseProjection false candidate.root mode (fun _ => False) omitted).bind (some f)
          let scope := proposeEnclosure source plan
          guard (!scope.holders.isEmpty && !scope.guards.isEmpty)
          let scopedCaller := withEnclosure candidate scope
          let bounds ← pathBounds false scopedCaller.root mode f n (fun _ => False)
            flags (some plan) true copies omitted
          pure (blocks,omitted,flags,{enclosure := scope},copies,bounds)
      else none
    let blocks := (silent.map Prod.fst <|> refined.map Prod.fst).getD []
    let refined := refined.map Prod.snd
    let releases := if blocks.isEmpty then [] else releasedFields c
    let borrowedHeaders := if blocks.isEmpty then [] else headerReleases c
    let c := if blocks.isEmpty then c else withDiscards c
    let p := if blocks.isEmpty then p else linkedModes c.root item m
    let storage := storage <|> refined.map (·.2.2)
    let flags := (refined.map (·.2.1) <|> guarded.map Prod.fst).getD flags
    let hints := flagHints c.root flags
    let stores := (storage.map Prod.fst <|> silent.map (·.2.2.2.2)).getD {}
    let c := if !stores.bounds.isEmpty then withStoreBounds c stores.bounds stores.lasting else c
    let c := if stores.enclosure.holders.isEmpty then c else withEnclosure c stores.enclosure
    let copies := (storage.map (·.2.1)).getD copies
    let extended := extended <|> storage.map (·.2.2)
    let omitted := (refined.map Prod.fst <|> narrowed.map Prod.fst).getD []
    let extended := extended <|> narrowed.map Prod.snd
    let s := if choices.isSome || special.isSome || partition.isSome || silent.isSome ||
        storage.isSome || narrowed.isSome then
        (source choices.isSome c.root p (fun _ => False) flags copies omitted).bind (some f)
      else s
    let generic := m.parameters > 0
    let stage := if generic then "generic" else "ok"
    let same := generic && uniformCheck s f
    let symbolic := generic && !same && Symbolic.check c.image s f && Symbolic.witness c.image f
    let genericCalls := generic && !same && !symbolic &&
      Symbolic.checkCalls c.image s f (callerTypes c) n (callerMethods c) hints &&
      Symbolic.witnessWith c.image f (callerActuals c)
    let independent := generic && !same && !symbolic && !genericCalls
    let check := fun backed caller returned =>
      if independent then independentCandidate backed caller m s hints returned
      else callerCheckWith backed caller m s hints returned
    let typed := same || symbolic || genericCalls || check false c false
    let backed := !typed &&
      (!(sharedCells c).isEmpty || !(exclusiveCells c).isEmpty) && check true c false
    -- Try whole cells before field views. An indexed provider and a
    -- separate storage provider may appear in the same signature table.
    let shared := fun (accept : Caller → Bool) => Id.run do
      if (!c.guards.isEmpty || !c.resultAliases.isEmpty || !c.scalarResults.isEmpty || !c.nullary.isEmpty || !(resultCells c).isEmpty || !(writableCells c).isEmpty) &&
          accept (resultProfile c false false) then return some false
      let fields := resultProfile c true false
      if !(viewCells fields).isEmpty && accept fields then return some true
      return none
    let selected := if typed || backed then none else shared fun r => check true r true
    let components := selected.getD false
    let returned := selected.isSome
    let backed := backed || returned
    let exact := !generic && !typed && !backed && scalarCheck item c m s hints
    let words := !generic && !typed && !backed && !exact && wordCheck item c m s hints
    let hasInputs := !generic && !typed && !backed && !exact && !words && argumentCheck c m s hints
    let backed := backed || hasInputs
    let tryRegions := !generic && !typed && !backed && !exact && !words
    let directRegion := tryRegions && regionCheck c m s hints
    let splitElements := tryRegions && !directRegion && !(callerRegions c).inputs.isEmpty &&
      (elementTests c m s hints).all id
    let indexed := directRegion || splitElements
    let headers := if !generic && !typed && !backed && !exact && !words && !indexed &&
        headerCheck c m s hints then headerPlan c s else none
    let backed := backed || words || indexed || headers.isSome
    let callbacks := if !generic && !typed && !backed && !exact &&
        Callbacks.check c m s hints then Callbacks.propose c s else none
    let backed := backed || callbacks.isSome
    let checkFields := fun extra =>
      (Symbolic.checkFieldsAt c.image s f (callerTypes c) n (callerMethods c) hints
        (callerActuals c) (parameterLimits m) [] extra (parameterPayload m) (symbolicRegions c)).map Prod.fst
    let fields := if !typed && !backed && !exact && (independent || !generic) then checkFields none else none
    let arguments := if independent && !typed && !backed && fields.isNone then
        (Callbacks.argumentLayout c m s hints).bind fun a =>
          (Callbacks.argumentSites c).map (·,a.1)
      else none
    let fields := fields <|> arguments.map Prod.snd
    let typed := typed || backed || exact || fields.isSome
    -- First try the result contracts alone. A caller that also reads
    -- through a pointer in an argument needs both sets of evidence.
    let profiles := if independent && !typed then
      (if !(sharedCells c).isEmpty || !(exclusiveCells c).isEmpty then [(false,false)] else []) ++
      (if !c.nullary.isEmpty || !(resultCells c).isEmpty || !(writableCells c).isEmpty then [(true,false)] else []) ++
      (if !(viewCells (resultProfile c true false)).isEmpty then [(true,true)] else [])
      else []
    let rules := fun (r : Bool × Bool) => publishedRules (resultProfile c r.2 false) r.1
    let checkResults := fun contracts =>
      (Symbolic.checkResultsAt c.image s f (callerTypes c) n (callerMethods c) hints
        (callerActuals c) contracts).isSome
    let directResults := profiles.find? fun r => checkResults (rules r)
    let combined := if directResults.isSome then none else profiles.findSome? fun r =>
      (checkFields (some (rules r))).map (r,·)
    let fields := fields <|> combined.map Prod.snd
    let structured := fields.isSome
    let published := directResults.isSome || combined.isSome
    let (returned,components) := (directResults <|> combined.map Prod.fst).getD (returned,components)
    let backed := backed || published
    let typed := typed || published
    -- Prefer proofs that do not require exclusive access to returned storage.
    let exclusiveProfiles := if typed then [] else Id.run do
      let mut options := []
      for owners in [false,true] do
        if owners && !c.imports.any (fun d => d.pointee.isSome && d.exclusiveResult.isSome) then break
        let plain := resultProfile c false true owners
        let available := !(exclusiveResultCells plain).isEmpty
        if available then options := options ++ [((false,owners),plain)]
        if available && !(resultViews c).isEmpty || !(viewCells c true).isEmpty then
          options := options ++ [((true,owners),resultProfile c true true owners)]
      return options
    let exclusiveProfile := fun (accept : Caller → Bool) =>
      (exclusiveProfiles.find? fun (_,r) => accept r).map Prod.fst
    let plain := exclusiveProfile fun r => check true r true
    -- A symbolic body can use the same exclusive result contract as a
    -- concrete one. Resolve the cell again in each admissible frame.
    let publishedFull := if !independent || plain.isSome then none else
      exclusiveProfile fun r => checkResults (publishedRules r true)
    let together := if !independent || plain.isSome || publishedFull.isSome then none else
      exclusiveProfiles.findSome? fun (p,r) =>
        (checkFields (some (publishedRules r true))).map (p,·)
    let slots := if !independent || plain.isSome || publishedFull.isSome || together.isSome then none else
      exclusiveProfiles.findSome? fun (p,r) => do
        guard (!(slotTargets r).isEmpty)
        (checkFields (some (slotRules r))).map (p,·)
    let together := together <|> slots
    let fields := fields <|> together.map Prod.snd
    let structured := structured || together.isSome
    let published := published || publishedFull.isSome || together.isSome
    let plain := plain <|> publishedFull <|> together.map Prod.fst
    let combined := if typed || generic || plain.isSome then none else Id.run do
      let requests := callerRegions c
      if requests.empty then return none
      let prove := fun (split : Bool) => Id.run do
        let accept := fun r => if split then (elementTests r m s hints true).all id else regionCheck r m s hints true
        if let some fields := shared accept then return some (fields,false,false)
        return (exclusiveProfile accept).map fun (fields,owners) => (fields,true,owners)
      if let some profile := prove false then return some (profile,false)
      if requests.inputs.isEmpty then return none
      return (prove true).map (·,true)
    let splitElements := splitElements || combined.any Prod.snd
    let profile := (plain.map fun (fields,owners) => (fields,true,owners)) <|> combined.map Prod.fst
    -- A nested load can require both a selected payload of a
    -- returned value and a graph of pointers in a constant. Rebuild
    -- exactly the same combination of obligations in kernel replay.
    let observations := if typed || profile.isSome then none else Id.run do
      let candidates := [(true,false,false),(false,true,false),(false,false,true),
        (false,true,true),(true,true,false),(true,false,true),(true,true,true)]
      for (tags,constants,reads) in candidates do
        if reads && generic then continue
        if constants && (withConstantCases item c).constantTags.isEmpty then continue
        let accept := fun (caller : Caller) => Id.run do
          let r := if tags then withResultCases caller else caller
          if tags && r.resultTags.isEmpty then return false
          let r := if constants then withConstantCases item r else r
          let r := if reads then withResultReads r else r
          if reads && r.resultReads.isEmpty then return false
          return check true r true
        if accept (resultProfile c false false) then
          return some ((false,false,false),tags,constants,reads)
        if !(viewCells (resultProfile c true false)).isEmpty &&
            accept (resultProfile c true false) then
          return some ((true,false,false),tags,constants,reads)
        if let some (fields,owners) := exclusiveProfile accept then
          return some ((fields,true,owners),tags,constants,reads)
      return none
    let profile := profile <|> observations.map Prod.fst
    let stable := if typed || generic || profile.isSome then none else Id.run do
      let accept := fun r => !(stableTags r m).isEmpty && (variantTests r m s hints true true).all id
      if let some fields := shared accept then return some (fields,false,false)
      return (exclusiveProfile accept).map fun (fields,owners) => (fields,true,owners)
    let profile := profile <|> stable
    let (components,exclusive,owners) := profile.getD (components,false,false)
    let indexed := indexed || combined.isSome || stable.isSome
    let returned := returned || profile.isSome
    let backed := backed || profile.isSome
    let typed := typed || profile.isSome
    let cellCallbacks := if independent && !typed && Callbacks.checkCells c m s hints then
        Callbacks.cellSites c
      else none
    let typed := typed || cellCallbacks.isSome
    let byteSite := if typed || generic then none else
      (ByteProvider.suggestions item c).find? fun site => ByteProvider.check item c m s site hints
    let exact := exact || byteSite.isSome
    let backed := backed || byteSite.isSome
    let blocked := !generic && !typed && byteSite.isNone && item.clauseConflict?.isSome &&
      Linked.qualifiedCheck c.image f s
    let typed := typed || byteSite.isSome || blocked
    let extended := if !omitted.isEmpty && !typed then none else extended
    let safe := basic || extended == some []
    let bounds :=
      if let some required := extended then
        if required.isEmpty then "" else s!" outlivesResult={indices required}"
      else if typed && !safe && ResultBounds.check c.root p f then
        s!" outlivesResult={indices (ResultBounds.required graph).eraseDups}"
      else ""
    let detail := if pending.isEmpty then "-" else s!"pending={indices pending}"
    let method := if refined.isSome || silent.isSome then
        let pruned := if omitted.isEmpty then "" else
          s!"omittedEdges={Lean.Json.compress (Lean.toJson omitted)} "
        let partsLabel := if copies.isEmpty && refined.isNone then "" else "partitioned "
        let guarded := if flags.isEmpty then "" else s!"flags={indices flags} "
        let extra := if releases.isEmpty then "" else
          s!"unreadReleases={Lean.Json.compress (Lean.toJson releases)} "
        let loans := if borrowedHeaders.isEmpty then "" else
          s!"headerReleases={Lean.Json.compress (Lean.toJson borrowedHeaders)} "
        let drops := if blocks.isEmpty then "" else s!"discards={indices blocks} "
        s!"{pruned}{partsLabel}{loans}{extra}{drops}graph {guarded}paths"
      else if special.isSome then s!"flags={indices flags} paths"
      else if tagged.isSome || (guarded.isSome && !copies.isEmpty) then
        s!"partitioned graph flags={indices flags} paths"
      else if separated.isSome || (storage.isSome && !copies.isEmpty) then "partitioned graph paths"
      else if guarded.isSome then s!"graph flags={indices flags} paths"
      else if storage.isSome then (if eligible then "paths" else "graph paths")
      else if narrowed.isSome then s!"omittedEdges={Lean.Json.compress (Lean.toJson omitted)} graph paths"
      else if cyclic.isSome then "graph paths"
      else if choices.isSome then "alternatives paths" else if direct.isSome then "paths" else detail
    let layout := if blocked then "no-instantiation " else if symbolic then "symbolic " else if genericCalls then "parametric "
      else if structured then (if published then "structured published " else "structured ")
      else if published then "published "
      else if cellCallbacks.isSome then "uniform "
      else if independent && typed then "independent " else ""
    let site := if returned then resultProfile c components exclusive owners else c
    let site := if observations.any (·.2.1) then withResultCases site else site
    let site := if observations.any (·.2.2.1) then withConstantCases item site else site
    let site := if observations.any (·.2.2.2) then withResultReads site else site
    let args := if hasInputs then argumentPlan c m s else none
    let domains := if let some a := args then layoutRequirements {layout := a}
      else if let some plan := callbacks then
        (plan.layout.map fun a => layoutRequirements {layout := a}).getD ""
      else if let some plan := headers then layoutRequirements {layout := plan.layout}
      else if let some a := fields then layoutRequirements {layout := a}
      else if !blocked && cellCallbacks.isNone && (!generic || independent) && typed && !published && !exact && !words && !indexed && !hasInputs then
        inputRequirements site m s backed returned hints
      else ""
    let callbacks := (cellCallbacks <|> arguments.map Prod.fst <|>
      callbacks.bind Callbacks.Plan.locations).getD []
    let imports := names stores
      {backed,returned,components,exclusive,owners,exact,words,indexed,headers,callbacks,
        slots := if slots.isSome then slotTargets site else [],
        stable := if stable.isSome then stableTags site m else [],
        symbolicInputs := structured && arguments.isNone, resultTags := site.resultTags,
        argumentTags := site.argumentTags,
        constantTags := site.constantTags,resultReads := site.resultReads,byteSite}
    let declarations := (ownerFields s f.parameters.length).map fun (i,p,inner) =>
      Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path p)),("payload",Lean.toJson (path inner))]
    let fields := if declarations.isEmpty then "" else
      s!" ownerFields={Lean.Json.compress (.arr declarations.toArray)}"
    let emptyCells := if c.emptyReferents.isEmpty then "" else
      let required := c.emptyReferents.map fun (i,t,_) => [i,t]
      s!" emptyReferents={Lean.Json.compress (Lean.toJson required)}"
    let argumentProfile := if !hasInputs then "" else
      let values := fun (xs : List (Nat × List (Nat × Nat) × Nat)) => xs.map fun (i,trail,value) =>
        Lean.Json.mkObj [("arg",Lean.toJson i),("trail",Lean.toJson trail),("value",Lean.toJson value)]
      let nonzero := (args.toList.flatMap nonzeroCells).map fun ((i,p),off) =>
        Lean.Json.mkObj [("arg",Lean.toJson i),("path",Lean.toJson (path p)),("offset",Lean.toJson off)]
      let render := fun key (items : List Lean.Json) => if items.isEmpty then "" else
        key ++ "=" ++ Lean.Json.compress (.arr items.toArray) ++ " "
      render "inputWords" (values (inputWords m)) ++ render "inputLimits" (values (inputLimits m)) ++
        render "nonzeroCells" nonzero
    let elementProfile := if !splitElements then "" else
      let site := if returned then resultProfile c components exclusive owners else c
      -- The first two tests check the frame and nonempty family.
      s!"elementCases={(elementTests site m s hints returned).length - 2} "
    let casts := if generic then Symbolic.plainCasts f else []
    let layouts := if casts.isEmpty then "" else " plainCasts=" ++ Lean.Json.compress (Lean.toJson casts)
    let profile := (if lenders then "lenders " else "") ++ (if owners then "owners " else "") ++
      argumentProfile ++ elementProfile ++ (if !callbacks.isEmpty then "callbacks " else "") ++
      (if !site.resultReads.isEmpty then "resultReads " else "")
    return (typed && ((c.guards.isEmpty && c.scalarResults.isEmpty && c.resultAliases.isEmpty) || returned) && (safe || !bounds.isEmpty),
      s!"{stage}\t{typed}\t{safe}\t{layout}{profile}{method}{domains}{fields}{emptyCells}{layouts}{bounds}\t{imports}\t{obligations}\t{reps}")

def scanCaller (doc : OpenDocument) (i : Nat) : String := Id.run do
  let some item := doc.bodies[i]? | return "lower\t-\t-\tmissing item\t[]\t[]\t[]"
  let opened ← match doc.caller i with
    | .ok c => pure c
    | .error e => return s!"lower\t-\t-\t{e}\t[]\t[]\t[]"
  -- Field tests can prune paths only in conjunction with a successful
  -- dispatcher proof. Keep the original report on a failed attempt.
  let check := fun (c : ConditionalCaller) lenders => Id.run do
    let first := scanContracts item c lenders
    if first.1 then return first
    let some body := c.caller.root.projected[0]? | return first
    let selected := (Flags.projectedFlags body).take 6
    if selected.isEmpty then return first
    let second := scanContracts item c lenders selected
    if second.1 then return second
    -- A drop flag can guard cleanup of a temporary that was never
    -- saved across suspension. Try one initially clear field at a
    -- time, only after the unrestricted caller fails. Report the
    -- selected slot and condition alongside the other input guards.
    for key in selected.reverse do
      let flags := selected.map fun k => if k == key then Flags.excluding body k true else k
      let attempt := scanContracts item c lenders flags
      if attempt.1 && attempt.2.contains "inputExclusions=" then return attempt
    return first
  -- Ask for a constructor value only after the weaker contracts fail.
  let attempt := fun (conditioned : ConditionalCaller) lenders => Id.run do
    let (solved,report) := check conditioned lenders
    if solved then return (true,report)
    let guarded := withNormalGuards conditioned.caller
    if !guarded.guards.isEmpty then
      let (ok,revised) := check {conditioned with caller := guarded} lenders
      if ok then return (true,revised)
    let scalars := withScalarResults conditioned.caller
    if !scalars.scalarResults.isEmpty then
      let (ok,revised) := check {conditioned with caller := scalars} lenders
      if ok then return (true,revised)
    let aliases := withResultAliases doc item conditioned.caller
    if !aliases.resultAliases.isEmpty then
      let (ok,revised) := check {conditioned with caller := aliases} lenders
      if ok then return (true,revised)
    let caller := withConstructors doc item conditioned.caller
    if caller.nullary.isEmpty then return (false,report)
    let (ok,revised) := check {conditioned with caller} lenders
    return if ok then (true,revised) else (false,report)
  -- Address evidence is independent of which explicit transfer
  -- contracts the provider supplies. Retry both sets of obligations.
  let withBindings := fun (base : ConditionalCaller) lenders => Id.run do
    let (complete,report) := attempt base lenders
    if complete then return (true,report)
    let anchored := withAddresses base.caller
    if anchored.root.info.addressBindings.isEmpty then return (false,report)
    let (ok,extra) := attempt {base with caller := anchored} lenders
    if ok then return (true,extra)
    let longer := withResultAddresses anchored
    if longer.root.info.resultAddresses.isEmpty then return (false,report)
    let (ok,extra) := attempt {base with caller := longer} lenders
    return if ok then (true,extra) else (false,report)
  let base := opened.conditional
  -- A loop inside a scoped allocation can enumerate many repeated
  -- branches before discovering a missing length. Try the explicit
  -- scalar profile on such dispatchers before varying unrelated field
  -- and cleanup permissions. Both certificates are still required.
  if let .seq _ (.seq (.loop (.seq (.switch _ arms) .skip)) .skip) :=
      Rust.Storage.dispatchBody base.caller.target.body then
    if Linear.allocates arms then
      let scalar := withScalarResults base.caller
      if !scalar.scalarResults.isEmpty then
        let (solved,report) := check {base with caller := scalar} false
        if solved then return report
        let anchored := withAddresses scalar
        if !anchored.root.info.addressBindings.isEmpty then
          let (solved,report) := check {base with caller := anchored} false
          if solved then return report
  let (complete,report) := withBindings base false
  if complete then return report
  let nested := base.effects.any fun (_,o) => o.returns.any fun (_,q) => q.head? == some .behind
  if !nested && !item.types.any (fun t =>
      (t.function.any fun f => f.hasLocalBody?.getD false || f.returnLender?.isSome) ||
      (t.shape? matches some (.aggregate (.closure ..) _)) ||
      (t.shape? == some .unit && t.hidden?.isSome && t.copyable? == some true)) then return report
  let alternate := opened.withLenders
  if alternate.effects == base.effects then return report
  let (solved,revised) := withBindings alternate true
  return if solved then revised else report

end Scan

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected captures directory")
  IO.println "capture\tindex\tstage\ttyped\tborrow\tdetail\timports\teffects\trepresentations"
  for file in (← System.FilePath.readDir dir).qsort (fun a b => a.fileName < b.fileName) do
    unless file.fileName.endsWith ".json" do continue
    let .ok doc := parseOpen (← IO.FS.readFile file.path) | throw (IO.userError file.fileName)
    for i in [:doc.bodies.size] do
      IO.println s!"{file.fileName}\t{i}\t{Scan.scanCaller doc i}"
