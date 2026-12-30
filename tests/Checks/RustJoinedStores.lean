-- Local: Kernel checks for component lifetimes across shared origin joins.
import Rust.Proofs.Coverage.GraphReplay

namespace Tests.JoinedStores
open Rust.Coverage Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rattle.Typing

private def first : Slot := (0,[.left])
private def second : Slot := (0,[.right])
private def destination : Slot := (1,[.behind])
private def modes : Modes := fun _ _ => {copyable := true,writable := true}
private def target : Rattle.Language.Function := ⟨⟨0,[]⟩,[.named 0,.non_null],.non_null,[.non_null,.non_null],.skip⟩

private def check (reverse left right : Bool) (again := false) (literal := false)
    (audit := false) : Bool :=
  let links := [(first,(2,[])),(second,(2,[]))]
  let merge : Route :=
    {arguments := [⟨first,false⟩,⟨second,false⟩], dest := (2,[])
     constants := if literal then [((2,[]),.program)] else []
     links := if reverse then links.reverse else links}
  let repeatMerge : Route :=
    {arguments := [⟨first,false⟩,⟨(2,[]),false⟩], dest := (3,[])
     links := [(first,(3,[])),((2,[]),(3,[]))]}
  let selected : Slot := if again then (3,[]) else (2,[])
  let store : Route :=
    {arguments := [⟨selected,false⟩],dest := destination,links := [(selected,destination)]}
  let steps : List Step := [.route merge] ++ (if again then [.route repeatMerge] else []) ++ [.route store]
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun i => if i == 1 then some true else if i == 2 || i == 3 then some false else none
    fields := fun i => if i == 0 then [([.left],false),([.right],false)]
      else if i == 1 then [([.behind],false)] else []
    outlivesResult := fun _ => False
    regions := {stores := (if left then [(first,destination)] else []) ++
      (if right then [(second,destination)] else [])}}
  let result := LoanPaths.confirm src target modes rfl 4 [(0,steps)]
  if audit then result.any fun p =>
    p.stores.eraseDups == [(first,destination),(second,destination)]
  else result.isSome

-- The proposal must keep both roots even when the links are reversed.
example : ∀ reverse again literal : Bool,
    check reverse true true again literal true := by decide +kernel

-- Both orders must agree. Rejoining an already merged reference
-- with the first field must keep the second field's obligation.
example : ∀ reverse left right again : Bool,
    check reverse left right again = (left && right) := by decide +kernel

-- A literal alternative cannot discharge either stored lifetime.
example : ∀ reverse left right again : Bool,
    check reverse left right again true = (left && right) := by decide +kernel

-- Shared references from distinct parameters must keep both bounds,
-- even when the arguments have identical field paths and one origin
-- is selected a second time through a temporary.
private def acrossInputs (reverse again : Bool) (duration : Option Duration := none) :=
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.non_null,.non_null],.non_null,[.non_null,.non_null],.skip⟩
  let links : List (Slot × Slot) := [((0,[]),(3,[])),((1,[]),(3,[]))]
  let merge : Route :=
    {arguments := [⟨(0,[]),false⟩,⟨(1,[]),false⟩], dest := (3,[])
     constants := duration.toList.map ((3,[]),·)
     links := if reverse then links.reverse else links}
  let send : Route :=
    {arguments := [⟨(3,[]),false⟩] ++ (if again then [⟨(0,[]),false⟩] else [])
     dest := (2,[]), links := [((3,[]),(2,[]))] ++ (if again then [((0,[]),(2,[]))] else [])}
  let steps : List Step := [.route merge,.route send,.giveBack 2]
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun i => i == 0
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun _ => some false
    outlivesResult := fun _ => False}
  (LoanPaths.confirm src fn modes rfl 4 [(0,steps)]).map (·.inputs.eraseDups)

example : ∀ reverse again : Bool, acrossInputs reverse again = some [0,1] := by decide +kernel

example : ∀ reverse again : Bool, acrossInputs reverse again (some .program) = some [0,1] :=
  by decide +kernel
example : (acrossInputs false false (some .thread)).isNone := by decide +kernel
example : (acrossInputs false false (some .fresh)).isNone := by decide +kernel

private def bothInputs := (Root.input first).combine [(1,first.2)]
example : bothInputs = (Root.input (1,first.2)).combine [first,first] := by decide +kernel
private def sources : Source := {
  accesses := fun _ _ => none, permissions := permissions modes
  reference := fun _ => some false, outlivesResult := fun _ => False}
example : (Origins.allowedRoot sources 1 (1,[]) bothInputs).isNone := by decide +kernel
example : (Origins.resultLender sources 2 (some bothInputs)).map (·.inputs) = some [0,1] :=
  by decide +kernel

-- Even one expired local invalidates a mixed result.
private def mixed (valid : Bool) (keys : List Key := []) : Bool :=
  let r : Route :=
    {arguments := [⟨(0,[]),false⟩],dest := (1,[]),links := [((0,[]),(1,[]))]
     constants := [((1,[]),.program)]}
  let env : Environment := {
    active := fun _ => none
    lookup := fun s => if s == (0,[]) then some ⟨none,keys,valid⟩ else none}
  (Origins.transfer sources env r).isSome

example : mixed true := by decide +kernel
example : !mixed false := by decide +kernel
example : !mixed true [7] := by decide +kernel

private def acrossStores (left right : Bool) : Regions where
  stores := (if left then [(first,destination)] else []) ++
    (if right then [((1,first.2),destination)] else [])

example : ∀ left right : Bool,
    (acrossStores left right).permitsStore destination (some bothInputs) ↔ (left && right) :=
  by decide +kernel

-- Both the stored reference and all possible enclosing lenders
-- require bounds to this very field. An unknown lender cannot escape.
private def indirectStore (value left right : Bool) (lender := some bothInputs)
    (keys : List Key := []) :=
  let regions := {acrossStores left right with
    stores := (if value then [(second,destination)] else []) ++ (acrossStores left right).stores}
  let src := {sources with regions, fields := fun i => if i == 1 then [([.behind],false)] else []}
  let e : Environment := {
    active := fun _ => none
    lookup := fun _ => some ⟨some (.input second),keys,true⟩
    lenders := fun _ _ => [lender]}
  let r : Route :=
    {arguments := [⟨second,false⟩],dest := destination,links := [(second,destination)]}
  ((Origins.storeBound src e r second destination).isSome,Origins.observedStores src e r)

example : ∀ value left right : Bool,
    (indirectStore value left right).1 = (value && left && right) := by decide +kernel
example : (indirectStore true true true).2 =
    [(second,destination),(first,destination),((1,first.2),destination)] := by decide +kernel
example : !(indirectStore true true true none).1 := by decide +kernel
example : !(indirectStore true true true (some .thread)).1 := by decide +kernel
example : !(indirectStore true true true (keys := [7])).1 := by decide +kernel

private def named (both : Bool) : Regions where
  region s := if s == first || (both && s == second) then some 7 else none

private def combined := (Root.input first).combine [second]

example : combined = (Root.input second).combine [first] := by decide +kernel
example : ((named false).ofRoot combined).isNone := by decide +kernel
example : (named true).ofRoot combined = some 7 := by decide +kernel
example : (Origins.satisfies (named false) (some combined) (some 7)).isNone := by decide +kernel
example : (Origins.satisfies (named true) (some combined) (some 7)).isSome := by decide +kernel

-- A store through an exclusive loan of the binding changes the
-- reference returned from that binding. Reborrowing the caller's own
-- storage instead still requires a lifetime bound at the store.
private def writeBinding (outside bound mismatch : Bool) :=
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.non_null,.non_null],.non_null,[.non_null,.non_null],.skip⟩
  let incoming : Slot := (1,[])
  let dest : Slot := (3,[.behind])
  let slot : Slot := (0,if outside then [.behind] else [])
  let assign : Route :=
    {arguments := [⟨incoming,false⟩],dest,links := [(incoming,dest)]}
  let send : Route :=
    {arguments := [⟨slot,false⟩],dest := (2,[]),links := [(slot,(2,[]))]}
  let steps : List Step := [.borrow ⟨0,3,7,slot.2,true⟩,.route assign,.finish 0 7,
    .route send,.giveBack 2]
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun i => i == 0
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun i => some (i == 3 || (i == 0 && (outside || mismatch)))
    fields := fun i => if i == 3 || (i == 0 && outside) then [([.behind],false)] else []
    outlivesResult := fun _ => False
    regions := {stores := if bound then [(incoming,dest)] else []}}
  (LoanPaths.confirm src fn modes rfl 4 [(0,steps)]).map (·.inputs.eraseDups)

example : writeBinding false false false = some [1] := by decide +kernel
example : writeBinding false false true = none := by decide +kernel
example : writeBinding true false false = none := by decide +kernel
example : writeBinding true true false = some [1] := by decide +kernel

-- A local store is not a way to replace a joined origin by the old
-- origin of the binding. The next outward store still needs both fields.
private def viaLocal (reverse left right : Bool) :=
  let fn := {target with parameters := [.named 0,.non_null,.non_null]}
  let x : Slot := (2,[])
  let y : Slot := (3,[])
  let dest : Slot := (4,[.behind])
  let links := [(first,y),(second,y)]
  let merge : Route :=
    {arguments := [⟨first,false⟩,⟨second,false⟩],dest := y,
     links := if reverse then links.reverse else links}
  let assign : Route := {arguments := [⟨y,false⟩],dest,links := [(y,dest)]}
  let publish : Route :=
    {arguments := [⟨x,false⟩],dest := destination,links := [(x,destination)]}
  let steps : List Step := [.route merge,.borrow ⟨2,4,7,[],true⟩,.route assign,
    .finish 2 7,.route publish]
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun i => if i == 1 || i == 4 then some true
      else if i == 2 || i == 3 then some false else none
    fields := fun i => if i == 0 then [([.left],false),([.right],false)]
      else if i == 1 || i == 4 then [([.behind],false)] else []
    outlivesResult := fun _ => False
    regions := {stores := [(x,destination)] ++
      (if left then [(first,destination)] else []) ++
      (if right then [(second,destination)] else [])}}
  (LoanPaths.confirm src fn modes rfl 4 [(0,steps)]).isSome

example : ∀ reverse left right : Bool, viaLocal reverse left right = (left && right) :=
  by decide +kernel

-- The same write has different paths through the two loans. A
-- receiver-specific bound still has to cover both joined inputs.
private def nestedStore (reverse left right mismatch : Bool) : Bool :=
  let fn := {target with variables := [.non_null,.non_null,.non_null]}
  let y : Slot := (2,[])
  let dest : Slot := (4,[.behind,.left])
  let middle : Slot := (3,[.behind,.behind,.right,.left])
  let outer : Slot := (1,[.behind,.left,.behind,.right,.left])
  let links := [(first,y),(second,y)]
  let merge : Route :=
    {arguments := [⟨first,false⟩,⟨second,false⟩],dest := y,
     links := if reverse then links.reverse else links}
  let assign : Route := {arguments := [⟨y,false⟩],dest,links := [(y,dest)]}
  let top : Loan := ⟨1,3,1,[.behind,.left],true⟩
  let inner : Loan := ⟨3,4,2,[.behind,.behind,.right],true⟩
  let steps : List Step := [.route merge,.borrow top,.borrow inner,.route assign,
    .finish 3 2,.finish 1 1]
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun i => if i == 0 then none else some (i != 2)
    fields := fun i => if i == 0 then [([.left],false),([.right],false)]
      else if i == 1 then [([.behind,.left],true),(outer.2,false)]
      else if i == 3 then [([.behind],true),(middle.2,mismatch)]
      else if i == 4 then [(dest.2,false)] else []
    outlivesResult := fun _ => False
    regions := {stores := (if left then [(first,dest)] else []) ++
      (if right then [(second,dest)] else [])}}
  let after := steps.foldl Flow.update (initial src fn)
  (LoanPaths.confirm src fn modes rfl 4 [(0,steps)]).isSome &&
    [outer,middle,dest].all (fun slot => (after.lookup slot).bind Origin.root == some combined) &&
    (after.lookup (1,[.behind,.left])).bind Origin.root == some (.input (1,[.behind,.left]))

example : ∀ reverse left right mismatch : Bool,
    nestedStore reverse left right mismatch = (left && right && !mismatch) := by decide +kernel

-- A conditional input has two absent alternatives. Dropping them must
-- never drop either of the two live fields of argument zero.
private def conditionalStore (reverse left right : Bool)
    (absent := true) (stale := false) (live := true) : Bool :=
  let a : Slot := (3,[.left])
  let b : Slot := (3,[.right])
  let out : Slot := (2,[])
  let links := [(a,out),(b,out)] ++ if live then [(first,out),(second,out)] else []
  let merge : Route := {arguments := [⟨(3,[]),false⟩,⟨(0,[]),false⟩],dest := out
                        links := if reverse then links.reverse else links}
  let store : Route := {arguments := [⟨out,false⟩],dest := destination,links := [(out,destination)]}
  let src : Source := {
    accesses := fun _ _ => none
    permissions := permissions modes
    reference := fun i => if i == 1 then some true else if i == 2 then some false else none
    fields := fun i => if i == 0 || i == 3 then [([.left],false),([.right],false)]
      else if i == 1 then [([.behind],false)] else []
    variants := fun s => if s.1 == 3 then [[]] else []
    outlivesResult := fun _ => False
    regions := {stores := (if left then [(first,destination)] else []) ++
      (if right then [(second,destination)] else [])}}
  let initial := initialAt src 2
  let env := {initial with
    absent := fun s => absent && (s == a || s == b)
    lookup := fun s => if stale && s == a then some ⟨some .static,[1],false⟩ else initial.lookup s}
  (Origins.transfer src env merge).isSome &&
    (Origins.transfer src (route env merge) store).isSome

example : ∀ reverse left right : Bool,
    conditionalStore reverse left right = (left && right) := by decide +kernel
-- An unknown origin, a recorded but expired loan, and an empty set of
-- suppliers for an unconditional result all fail in either order.
example : ∀ reverse : Bool, !conditionalStore reverse true true false := by decide +kernel
example : ∀ reverse : Bool, !conditionalStore reverse true true true true := by decide +kernel
example : ∀ reverse : Bool, !conditionalStore reverse true true (live := false) := by decide +kernel

-- A call may install a joined shared reference through a mutable
-- receiver. Inspect the pre-call join separately so that failure of an
-- earlier agreement check cannot hide a missing installation bound.
private def installJoined (reverse left right : Bool) (conflict := false)
    (consumed := true) (exclusive := false) (moved := true) (leak := false) : Bool :=
  let incoming : Slot := (2,[])
  let other : Slot := (3,[])
  let pairs := [(first,incoming),(second,incoming)]
  let select : Route :=
    {arguments := [⟨first,false⟩,⟨second,false⟩],dest := incoming
     links := if reverse then pairs.reverse else pairs}
  let r : Route := {
    arguments := [⟨(1,[]),consumed⟩,⟨incoming,exclusive && moved⟩,⟨other,false⟩]
    dest := (4,[])
    links := if leak then [(incoming,(4,[]))] else []
    requires := [(incoming,.install destination)] ++
      if conflict then [(other,.install destination)] else []}
  let src : Source := {
    accesses := fun _ _ => none
    permissions := permissions modes
    reference := fun i => if i == 1 then some true else if i == 2 then some exclusive
      else if i == 3 then some false else if i == 4 && leak then some exclusive else none
    fields := fun i => if i == 0 then [([.left],false),([.right],false)]
      else if i == 1 then [([.behind],exclusive)] else []
    outlivesResult := fun _ => False
    regions := {
      region := fun t =>
        if t == destination || t == other || t == incoming ||
            (left && t == first) || (right && t == second) then some 7
        else none }}
  let base := initialAt src 4
  let e := if exclusive then base else route base select
  (Origins.transfer src e r).isSome

example : ∀ reverse left right : Bool,
    installJoined reverse left right = (left && right) := by decide +kernel
example : !installJoined false true true (conflict := true) := by decide +kernel
example : !installJoined false true true (consumed := false) := by decide +kernel

-- An exclusive input must move and cannot also be returned.
example : installJoined false true true (exclusive := true) := by decide +kernel
example : !installJoined false true true (exclusive := true) (moved := false) := by decide +kernel
example : !installJoined false true true (exclusive := true) (leak := true) := by decide +kernel

-- A shared borrow may be stored in a disjoint field of its exclusive
-- holder. Each publication needs a bound and keeps the loan live.
private def published (bound : Bool) (twice : Bool) (drops : List Path)
    (release := true) (lasting := false) : Bool :=
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.non_null],.non_null,[.non_null],.skip⟩
  let a : Slot := (0,[.behind,.right,.left])
  let b : Slot := (0,[.behind,.right,.right])
  let store := fun d => Step.route {
    arguments := [⟨(1,[]),false⟩],dest := d,links := [((1,[]),d)]}
  let steps : List Step :=
    [.borrow ⟨0,1,7,[.behind,.left],false⟩,store a] ++
    (if twice then [store b] else []) ++ drops.map (Step.destroy 0) ++
    (if release then [.finish 0 7] else [])
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions modes
    reference := fun i => some (i == 0)
    fields := fun i => if i == 0 then [(a.2,false),(b.2,false)] else []
    outlivesResult := fun _ => False
    regions := {
      stores := (if bound then [((0,[]),a)] else []) ++ [((0,[]),b)]
      lasting := if lasting then [7] else []}}
  (LoanPaths.confirm src fn modes rfl 4 [(0,steps)]).isSome

example : published true false [[.behind,.right,.left]] := by decide +kernel
example : published true true [[.behind,.right]] := by decide +kernel
example : published true true [[.behind,.right,.left],[.behind,.right,.right]] := by decide +kernel
example : published true true [] (release := false) := by decide +kernel
example : !published false false [[.behind,.right]] := by decide +kernel
example : !published true false [] := by decide +kernel
example : !published true false [[.behind,.right,.right]] := by decide +kernel
example : !published true true [[.behind,.right,.left]] := by decide +kernel
example : !published true true [[.behind,.right]] (lasting := true) := by decide +kernel

-- Taking a stored reference out of a field consumes the old location.
-- The local still depends on the same key. Attempting to use the local
-- after release must fail even when the old field no longer pins it.
private def takePublished (move take readAfter : Bool) (twice := false)
    (readBefore := false) : Bool :=
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.non_null],.non_null,[.non_null,.non_null],.skip⟩
  let a : Slot := (0,[.behind,.right,.left])
  let b : Slot := (0,[.behind,.right,.right])
  let store := fun d => Step.route {
    arguments := [⟨(1,[]),false⟩],dest := d,links := [((1,[]),d)]}
  let transfer := Step.route {
    arguments := [⟨a,move⟩],dest := (2,[]),links := [(a,(2,[]))]}
  let read := Step.read 2 [] false
  let steps : List Step :=
    [.borrow ⟨0,1,7,[.behind,.left],false⟩,store a] ++
    (if twice then [store b] else []) ++ [transfer] ++
    (if readBefore then [read] else []) ++ [.finish 0 7] ++
    (if readAfter then [read] else [])
  let permissionsAt : Modes := fun i p => {modes i p with take := take && (i,p) == a}
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions permissionsAt
    reference := fun i => some (i == 0)
    fields := fun i => if i == 0 then [(a.2,false),(b.2,false)] else []
    outlivesResult := fun _ => False
    regions := {stores := [((0,[]),a),((0,[]),b)]}}
  (LoanPaths.confirm src fn permissionsAt rfl 4 [(0,steps)]).isSome

example : takePublished true true false (readBefore := true) := by decide +kernel
example : !takePublished true false false := by decide +kernel
example : !takePublished false true false := by decide +kernel
example : !takePublished true true true := by decide +kernel
example : !takePublished true true false (twice := true) := by decide +kernel

-- Relocation between siblings must preserve the publication under
-- its new address until destruction. Copying keeps both obligations.
private def movePublished (move take bound : Bool) (drops : List Path) : Bool :=
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.non_null],.non_null,[.non_null],.skip⟩
  let a : Slot := (0,[.behind,.right,.left])
  let b : Slot := (0,[.behind,.right,.right])
  let store := Step.route {arguments := [⟨(1,[]),false⟩],dest := a,links := [((1,[]),a)]}
  let transfer := Step.route {arguments := [⟨a,move⟩],dest := b,links := [(a,b)]}
  let steps : List Step := [.borrow ⟨0,1,7,[.behind,.left],false⟩,store,transfer] ++
    drops.map (.destroy 0 ·) ++ [.finish 0 7]
  let permissionsAt : Modes := fun i p => {modes i p with take := take && (i,p) == a}
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing steps 0) else none
    permissions := permissions permissionsAt
    reference := fun i => some (i == 0)
    fields := fun i => if i == 0 then [(a.2,false),(b.2,false)] else []
    outlivesResult := fun _ => False
    regions := {stores := [((0,[]),a)] ++ (if bound then [((0,[]),b)] else [])}}
  (LoanPaths.confirm src fn permissionsAt rfl 4 [(0,steps)]).isSome

example : movePublished true true true [[.behind,.right,.right]] := by decide +kernel
example : !movePublished true true true [] := by decide +kernel
example : !movePublished true true false [[.behind,.right,.right]] := by decide +kernel
example : !movePublished true false true [[.behind,.right,.right]] := by decide +kernel
example : !movePublished false true true [[.behind,.right,.right]] := by decide +kernel
example : !movePublished true true true [[.behind,.right,.left]] := by decide +kernel
example : movePublished false true true [[.behind,.right,.right],[.behind,.right,.left]] := by decide +kernel

-- A proposed join or cached row must retain the whole set of pins.
-- Reusing a holder register cannot make a later drop discharge the old debt.
private def auditPins : Bool :=
  let src : Source := {
    accesses := fun _ _ => none
    permissions := permissions modes
    reference := fun i => some (i == 0)
    fields := fun i => if i == 0 then [([.behind,.right],false)] else []
    outlivesResult := fun _ => False}
  let m := FlowCheck.Memory.initial src target
  let lent := m.step (.borrow ⟨0,1,7,[.behind,.left],false⟩)
  let d : Slot := (0,[.behind,.right])
  let r : Route := {arguments := [⟨(1,[]),false⟩],dest := d,links := [((1,[]),d)]}
  let stored := lent.step (.route r)
  let snap := FlowCheck.Replay.Snapshot.capture stored
  let replaced := stored.step (.route {arguments := [],dest := (0,[]),links := []})
  let moved := stored.step (.read 0 [] true)
  let dropped := Step.destroy 0 d.2
  let protectedAfter := fun (n : FlowCheck.Memory src) =>
    decide ((n.step dropped).env.pins = [(7,none)])
  decide (snap.pins = [(7,some d)]) &&
    FlowCheck.Replay.agrees stored (some snap) &&
    -- Omitting all local names may not hide an active loan or a stored key.
    !FlowCheck.Live.compare [(0,[])] 0 m lent &&
    !FlowCheck.Live.compare [(0,[])] 0 stored ({snap with pins := []}.memory src) &&
    !FlowCheck.Live.compare [(0,[])] 0 stored replaced &&
    -- An indirect destination and the operand are both inputs.
    FlowCheck.Live.check [(0,[0,1])] 0 [.route r] [] &&
    !FlowCheck.Live.check [(0,[1])] 0 [.route r] [] &&
    !FlowCheck.Live.check [(0,[0])] 0 [.route r] [] &&
    -- Even without another direct read, an active loan can lead a
    -- store through its owner. Compare both directions at a join.
    !FlowCheck.Live.compare [(0,[])] 0 lent (lent.step (.deinit 0)) &&
    !FlowCheck.Live.compare [(0,[])] 0 (lent.step (.deinit 0)) lent &&
    FlowCheck.Live.compare [(0,[])] 0 (lent.step (.finish 0 7))
      ((lent.step (.deinit 0)).step (.finish 0 7)) &&
    FlowCheck.Live.compare [(0,[])] 0 stored (stored.checkpoint true).val &&
    !FlowCheck.Replay.agrees stored (some {snap with pins := []}) &&
    !FlowCheck.Replay.agrees stored (some {snap with pins := [(7,none)]}) &&
    (stored.step dropped).env.pins.isEmpty &&
    protectedAfter replaced && protectedAfter moved && protectedAfter (stored.step (.deinit 0))

example : auditPins := by decide +kernel

-- A common program point can have different witnesses for origins and
-- places. Neither witness can be omitted or taken from a different row.
private def independent : Bool :=
  let src : Source := {
    accesses := fun _ _ => none
    permissions := permissions modes
    reference := fun _ => none
    outlivesResult := fun _ => False}
  let n := FlowCheck.start src target
  let origin := {n with places := FlowCheck.put n.places (0,⟨[],.move⟩)}
  let place := {n with mem := n.mem.step (.borrow ⟨0,1,7,[],false⟩)}
  let names := FlowCheck.Names.index [(0,[])]
  let covers := FlowCheck.covers names 0 n.mem n.places
  covers [origin,place] && covers [place,origin] &&
    !covers [origin] && !covers [place] &&
    !covers [{origin with pc := 1},place] && !covers [origin,{place with pc := 1}]

example : independent := by decide +kernel

-- The lifetime rule is limited to one exclusive holder. The active
-- leaf key cannot hide a short-lived ancestor or an extra dereference.
private def sibling (lasting : Bool) (owner := 0) (stored : Path := [.behind,.right])
    (taken : Path := [.behind,.left]) (reserved := false) (moved := false) : Bool :=
  let src : Source := {
    accesses := fun _ _ => none
    permissions := permissions modes
    reference := fun i => some (i == 0)
    regions := {lasting := if lasting then [3] else []}
    outlivesResult := fun _ => False}
  let d : Slot := (0,stored)
  let r : Route := {arguments := [⟨(0,[]),moved⟩],dest := d,links := [((1,[]),d)]}
  let e : Environment := {
    active := fun k => if k == 7 then some ⟨⟨owner,1,7,taken,false⟩,reserved⟩ else none
    lookup := fun s => if s == (0,[]) then some ⟨some (.input (0,[])),[3],true⟩ else none}
  decide (StoreLifetime src e r d ⟨some (.input (0,[])),[7,3],true⟩)

example : sibling true := by decide +kernel
example : !sibling false := by decide +kernel
example : !sibling true (owner := 2) := by decide +kernel
example : !sibling true (reserved := true) := by decide +kernel
example : !sibling true (moved := true) := by decide +kernel
example : !sibling true (stored := [.behind,.left,.left]) := by decide +kernel
example : !sibling true (stored := [.behind]) := by decide +kernel
example : !sibling true (stored := [.behind,.right,.behind]) := by decide +kernel
example : !sibling true (taken := [.behind,.left,.behind]) := by decide +kernel


-- Destroying a local value may not reveal the old owner before the
-- replacement has succeeded. A failed call, write to a sibling, or
-- change of holder cannot release the loan.
private def replaceLocal (steps : List Step) (refs := true) (nested := false) : Bool :=
  let fn : Rattle.Language.Function :=
    ⟨⟨0,[]⟩,[.named 0,.non_null],.unit,[.unit,.non_null,.non_null],.skip⟩
  let p : Path := [.behind,.left]
  let setup : List Step :=
    [.borrow ⟨0,3,7,[],true⟩] ++
    (if nested then [.borrow ⟨3,4,8,[.behind],true⟩] else []) ++
    [.destroy (if nested then 4 else 3) p]
  let xs := setup ++ steps
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (xs.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    routes := fun i => if i == 0 then some (routing xs 0) else none
    permissions := permissions modes
    reference := fun i => if i == 1 then some false else if i == 3 || i == 4 then some true else none
    fields := fun i => if !refs then [] else if i == 0 then [([.left],false)]
      else if i == 3 || i == 4 then [(p,false)] else []
    outlivesResult := fun _ => False}
  (LoanPaths.confirm src fn modes rfl 8 [(0,xs)]).isSome

private def restoreField : Step := .route {
  arguments := [⟨(1,[]),false⟩], dest := (3,[.behind,.left])
  links := [((1,[]),(3,[.behind,.left]))]}

example : replaceLocal [restoreField,.finish 0 7,.read 0 [.left] false] := by decide +kernel
example : !replaceLocal [.finish 0 7] := by decide +kernel
example : !replaceLocal [.finish 0 7,restoreField] := by decide +kernel
example : !replaceLocal [.write 3 [.behind,.right],.finish 0 7] false := by decide +kernel
private def failedCall : Step :=
  .route {arguments := [],links := [],effectInput := some ⟨(1,[]),false⟩,dest := (3,[.behind,.left])}

example : !replaceLocal [failedCall,.finish 0 7] false := by decide +kernel
example : replaceLocal [failedCall,.write 3 [.behind,.left],.finish 0 7] false := by decide +kernel
example : replaceLocal [.write 3 [.behind,.left],.finish 0 7] false := by decide +kernel
example : replaceLocal [.write 4 [.behind,.left],.finish 3 8,.finish 0 7] false true :=
  by decide +kernel
example : !replaceLocal [.finish 3 8] false true := by decide +kernel
example : !replaceLocal [.finish 0 7] false true := by decide +kernel

private def auditReplacement : Bool :=
  let src : Source := {
    accesses := fun _ _ => none, permissions := permissions modes
    reference := fun i => if i == 3 then some true else none
    outlivesResult := fun _ => False}
  let m := FlowCheck.Memory.initial src target
  let loan := Step.borrow ⟨0,3,7,[],true⟩
  let hole := (m.step loan).step (.destroy 3 [.behind,.left])
  let snap := FlowCheck.Replay.Snapshot.capture hole
  let lost := (hole.step (.deinit 3)).step (.borrow ⟨1,3,8,[],true⟩)
  let filled := Step.write 3 [.behind,.left]
  decide (snap.holes = [(7,some (3,[.behind,.left]))]) &&
    FlowCheck.Replay.agrees hole (some snap) &&
    !FlowCheck.Replay.agrees hole (some {snap with holes := []}) &&
    !FlowCheck.Live.compare [(0,[])] 0 hole ({snap with holes := []}.memory src) &&
    decide ((lost.step filled).env.holes = [(7,none)]) &&
    (hole.step filled).env.holes.isEmpty

example : auditReplacement := by decide +kernel

namespace Interior

private def cell : Slot := (1,[.behind,.left])
private def parent : Slot := (0,[.left])
private def loan : Loan := ⟨0,1,7,[],false⟩
private def effect : Route := {
  arguments := [⟨(1,[]),true⟩,⟨(2,[]),true⟩]
  dest := (4,[])
  links := []
  requires := [((2,[]),.install cell)] }

private def source (allow := true) (extra := false) (named := false) : Source := {
  accesses := fun _ _ => none
  permissions := permissions modes
  outlivesResult := fun _ => False
  reference := fun i => if [1,2,5].contains i then some false else none
  fields := fun i =>
    let parts : List Path := if extra then [[.left],[.right]] else [[.left]]
    if i == 0 then parts.map (·,false)
    else if i == 1 || i == 5 then parts.map (fun p => (.behind :: p,false))
    else []
  interior := fun t => allow && t == cell
  regions := {region := fun t => if named && (t == parent || t == cell) then some 8 else none} }

private def before (src : Source) (reserved := false) :=
  let prior := issue (initialAt src 1) ⟨0,5,9,[],false⟩ false
  let value := issue prior ⟨3,2,8,[],false⟩ false
  issue value loan reserved

private def accepts (src : Source) (r := effect) (reserved := false) :=
  (Origins.transfer src (before src reserved) r).isSome

example : accepts (source) := by decide +kernel
example : !accepts (source false) := by decide +kernel
example : !accepts (source true true) := by decide +kernel
example : !accepts (source true false true) := by decide +kernel
example : !accepts (source) (reserved := true) := by decide +kernel
example : !accepts (source) {effect with arguments := [⟨(1,[]),false⟩,⟨(2,[]),true⟩]} := by decide +kernel
example : !accepts (source) {effect with «requires» := [((2,[]),.install (1,[.behind,.right]))]} := by decide +kernel

-- A prior alias cannot observe stale fields, and the new value
-- retains its own (different) loan until that loan ends.
private def after := writeThrough (before (source)) effect
example : ((before (source)).origins 5).map Origin.valid = some true := by decide +kernel
example : (after.origins 5).map Origin.valid = some false := by decide +kernel
example : (after.lookup parent).map Origin.keys = some [8] := by decide +kernel
example : (after.lookup parent).map Origin.valid = some true := by decide +kernel
example : ((expire after 8).lookup parent).map Origin.valid = some false := by decide +kernel

end Interior

end Tests.JoinedStores
