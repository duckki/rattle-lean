-- Local: A constructive open embedding of lean-miri runtime syntax into Rattle typed bodies.
module

public import Rust.Translation.Emit.TypedBody

@[expose] public section
namespace Rust.Structural
open Miri.MIR Rattle
open Rust.TypedBody.Emit (site seq arms)

/-! A reference construction for representability. All data instructions below
    are straight-line. Only the control translation can write the dispatch
    register. Open symbols have no access to either branch continuation. -/

-- A library or external call uses the same reporting convention as a
-- local call. A target need not supply an executable body for this proof.
inductive Symbol where
  | direct (id : Nat) (actual : Typed.Arguments)
  | method (witness trait slot : Nat) (actual : Typed.Arguments)
  | virtual (part : Option Nat) (trait slot : Nat) (actual : Typed.Arguments)
deriving Repr

-- Reserve [first, first+31) for TypedBody.languageItems. In a crate,
-- first is its size, so every local function keeps its original ID.
def symbolId (first id : Nat) := if id < first then id else id + 31

def Symbol.callee (first : Nat) : Symbol → Typed.Callee
  | .direct id a => .function (symbolId first id) a
  | .method w tr i a => .method w tr i a
  | .virtual p tr i a => .dyn_method p tr i a

-- Open ABI of the operations that depend on layout, elaboration or target
-- primitives. Dynamic inputs are *always* separate, ordered call arguments.
inductive Primitive where
  | constant (value : MirConst)
  | projection (step : ProjectionElem)
  | storage (live : Bool)
  | tag (variant : Nat)
  | cast (kind : CastKind) (target : TyId)
  | binary (op : BinOp)
  | metadata
  | reborrow (ty : TyId) (kind : Mutability)
  | assume
  | assembly (kind : InlineAsmMacro) (template : Array InlineAsmTemplatePiece)
    (operands : Array InlineAsmOperand) (options : InlineAsmOptions)
  | copyNonoverlapping
  | drop

-- Temporary names are relative to a source location. Use distinct banks
-- for the inputs, the result and the address of the destination.
inductive Port where
  | input (index : Nat)
  | output
  | status
  | address
  | index (n : Nat)
  | pointer (n : Nat)
  | intermediate (n : Nat)
deriving DecidableEq, Repr

structure Key where
  atSite : Location
  port : Port
  -- Distinguish projection chains belonging to different input operands.
  input : Option Nat := none
deriving DecidableEq, Repr

-- The environment chooses signatures, substitutions and representations.
-- It never supplies a statement, a block or a control-flow graph.
structure Interface where
  first : Nat
  table : Typed.Table
  word : Typed.Ty
  wordType : Typed.term_at table word = some (.scalar (.int .u32))
  result : Typed.Ty
  ty : TyId → Typed.Ty
  tempType : Key → Typed.Ty
  projectionType : Place → Nat → Typed.Ty
  repeatCount : TypeConstId → Typed.Ty
  staticId : DefId → Nat
  checks : RuntimeChecks → Bool
  boolean : Typed.Ty
  float : Location → Bool
  primitive : Key → Primitive → Symbol
  -- None designates an indirect call through the function operand.
  resolve : Location → ConstOperand → Option Symbol

-- Atoms are a small fragment of Typed.Statement. Keeping the destinations
-- explicit allows the construction to allocate temporaries automatically.
inductive Path where
  | root (i : Nat)
  | deref (p : Path) (t : Typed.Ty)
  | through (pointer : Key) (t : Typed.Ty)
  | field (p : Path) (variant : Option Nat) (i : Nat) (t : Typed.Ty)
  | element (p : Path) (index : Key) (t : Typed.Ty)
deriving Repr

inductive Value where
  | literal (ty bits : Nat)
  | read (p : Path) (consume : Bool)
  | payload (k : Key) (t : Typed.Ty)
  | borrow (access : Typed.Access) (p : Path)
  | address (p : Path)
  | variant (p : Path)
  | tls (id : Nat)
  | unary (op : Language.UnaryOp) (x : Key)
  | binary (op : Language.BinaryOp) (x y : Key)
  | subtractFromZero (ty : Typed.Ty) (x : Key)
  | construct (variant : Nat) (inputs : List Key)
  | repeat (x : Key) (count : Typed.Ty)
  | use (x : Key)
deriving Repr

inductive Step where
  | letValue (dest : Key) (value : Value)
  | invoke (dest : Key) (callee : Symbol ⊕ Key) (inputs : List Key)
  | write (p : Path) (x : Key)
deriving Repr

abbrev Data := List Step

def input (l : Location) (i : Nat) : Key := ⟨l,.input i,none⟩
def output (l : Location) : Key := ⟨l,.output,none⟩
def status (l : Location) : Key := ⟨l,.status,none⟩
def addr (l : Location) : Key := ⟨l,.address,none⟩

def primitive (e : Interface) (dest : Key) (op : Primitive) (xs : List Key) : Step :=
  .invoke dest (.inl (e.primitive dest op)) xs

-- Downcast selects the variant of the next field. A dynamic index is
-- evaluated once, before its containing place is used.
def path (e : Interface) (l : Location) (arg : Option Nat) (p : Place) : Data × Path :=
  Id.run do
    let mut code := []
    let mut q := Path.root p.localId
    let mut variant := none
    for (step,n) in p.projection.toList.zipIdx do
      let ty := e.projectionType p n
      match step with
      | .Deref =>
          -- Slice indexing reads the two words of the reference itself.
          -- A thin dereference here would discard its length.
          unless (p.projection[n + 1]? matches some (.Index _))
                  && Typed.is_slice (TypedBody.languageItems e.first) e.table ty do
            q := .deref q ty
      | .Downcast _ v => variant := some v
      | .Field i _ =>
          q := .field q variant i ty
          variant := none
      | .Index i =>
          let x : Key := ⟨l,.index n,arg⟩
          code := code ++ [.letValue x (.read (.root i) false)]
          q := .element q x ty
      | .ConstantIndex ..
      | .Subslice ..
      | .OpaqueCast _
      | .UnwrapUnsafeBinder _
      | .PhantomDeref =>
          let x : Key := ⟨l,.pointer n,arg⟩
          let y : Key := ⟨l,.intermediate n,arg⟩
          code := code ++ [.letValue x (.address q),primitive e y (.projection step) [x]]
          q := .through y ty
    return (code,q)

def operand (e : Interface) (l : Location) (i : Nat) (x : Operand) : Data :=
  let dest := input l i
  match x with
  | .Copy p | .Move p =>
      let (pre,q) := path e l (some i) p
      pre ++ [.letValue dest (.read q (x matches .Move _))]
  | .RuntimeChecks c => [.letValue dest (.literal e.boolean (e.checks c).toNat)]
  | .Constant c =>
      match c.value with
      | .Val (.Scalar (.Int bits _)) _ =>
          [.letValue dest (.literal (e.tempType dest) bits)]
      | _ => [primitive e dest (.constant c.value) []]

def inputs (l : Location) (xs : List Operand) :=
  xs.zipIdx.map fun (_,i) => input l i

def operands (e : Interface) (l : Location) (xs : List Operand) : Data :=
  xs.zipIdx.flatMap fun (x,i) => operand e l i x

def binary (fp : Bool) : BinOp → Option Language.BinaryOp
  | .Add => some (.add (if fp then .any_nan else .wrapping))
  | .Sub => some (.sub (if fp then .any_nan else .wrapping))
  | .Mul => some (.mul (if fp then .any_nan else .wrapping))
  | .Div => some (.div (if fp then .any_nan else .strict))
  | .Rem => some (.rem (if fp then .any_nan else .strict))
  | .AddUnchecked => some (.add .strict)
  | .SubUnchecked => some (.sub .strict)
  | .MulUnchecked => some (.mul .strict)
  | .BitXor => some .bit_xor
  | .BitAnd => some .bit_and
  | .BitOr => some .bit_or
  | .Shl => some (.shl .wrapping)
  | .Shr => some (.shr .wrapping)
  | .ShlUnchecked => some (.shl .strict)
  | .ShrUnchecked => some (.shr .strict)
  | .Eq => some .eq
  | .Lt => some .lt
  | .Le => some .le
  | .Ne => some .ne
  | .Ge => some .ge
  | .Gt => some .gt
  | .AddWithOverflow | .SubWithOverflow | .MulWithOverflow | .Cmp | .Offset => none

def variant : AggregateKind → Nat
  | .Adt _ i .. => i
  | .Tuple
  | .Array ..
  | .Closure ..
  | .Coroutine ..
  | .CoroutineClosure ..
  | .RawPtr .. => 0

def rvalue (e : Interface) (l : Location) (r : Rvalue) : Data :=
  let out := output l
  let x := input l 0
  let y := input l 1
  let put := Step.letValue out
  let op := primitive e out
  let atPlace :=
    fun p (value : Path → Value) =>
      let (pre,q) := path e l (some 0) p
      pre ++ [put (value q)]
  match r with
  | .Use a _ | .WrapUnsafeBinder a _ => operand e l 0 a ++ [put (.use x)]
  | .Repeat a n => operand e l 0 a ++ [put (.repeat x (e.repeatCount n))]
  | .Ref _ k p => atPlace p (.borrow (if k matches .Mut _ then .unique else .shared))
  | .RawPtr .FakeForPtrMetadata (p@⟨i,#[.Deref]⟩) =>
      -- This temporary carries the two words of the slice. It never
      -- reads the pointee or creates a second exclusive capability.
      if Typed.is_slice (TypedBody.languageItems e.first) e.table
          (e.projectionType p 0) then
        [.letValue x (.read (.root i) false),put (.use x)]
      else
        atPlace p .address
  | .RawPtr _ p => atPlace p .address
  | .ThreadLocalRef id => [put (.tls (e.staticId id))]
  | .Cast k a t => operand e l 0 a ++ [op (.cast k t) [x]]
  | .UnaryOp tag a =>
      operand e l 0 a
      ++ [match tag with
          | .Not => put (.unary .not x)
          | .Neg =>
              if e.float l then
                put (.unary .neg x)
              else
                put (.subtractFromZero (e.tempType out) x)
          | .PtrMetadata => op .metadata [x]]
  | .BinaryOp tag a b =>
      operand e l 0 a
      ++ operand e l 1 b
      ++ [match binary (e.float l) tag with
          | some f => put (.binary f x y)
          | none => op (.binary tag) [x,y]]
  | .Discriminant p => atPlace p .variant
  | .Aggregate k xs =>
      operands e l xs.toList ++ [put (.construct (variant k) (inputs l xs.toList))]
  | .CopyForDeref p => atPlace p (fun q => .read q false)
  | .Reborrow t m p =>
      let (pre,q) := path e l (some 0) p
      pre ++ [.letValue x (.address q),op (.reborrow t m) [x]]

def write (e : Interface) (l : Location) (p : Place) : Data :=
  let (pre,q) := path e l none p
  pre ++ [.write q (output l)]

def statement (e : Interface) (l : Location) (st : StatementKind) : Data :=
  let withAddr :=
    fun p op =>
      let (pre,q) := path e l none p
      pre ++ [.letValue (addr l) (.address q), primitive e (output l) op [addr l]]
  match st with
  | .Assign p r => rvalue e l r ++ write e l p
  | .StorageLive i => withAddr ⟨i,#[]⟩ (.storage true)
  | .StorageDead i => withAddr ⟨i,#[]⟩ (.storage false)
  | .SetDiscriminant p v => withAddr p (.tag v)
  | .PlaceMention p =>
      let (pre,q) := path e l none p
      pre ++ [.letValue (addr l) (.address q)]
  | .Intrinsic (.Assume a) =>
      operand e l 0 a ++ [primitive e (output l) .assume [input l 0]]
  | .Intrinsic (.CopyNonOverlapping a) =>
      let xs := [a.source,a.destination,a.count]
      operands e l xs ++ [primitive e (output l) .copyNonoverlapping (inputs l xs)]
  | .FakeRead ..
  | .AscribeUserType ..
  | .Coverage ..
  | .ConstEvalCounter
  | .Nop
  | .BackwardIncompatibleDropHint .. => []

-- The control translation uses a uniform reporting ABI. A call returns
-- None on unwind, Some(value) on success. Drop reports a panic bit.
inductive End where
  | jump (target : Nat)
  | branch (test : Key) (yes no : End)
  | cases (value : Key) (choices : List SwitchTarget) (otherwise : End)
  | report (value : Key) (onSuccess : Data) (next : Option Nat) (panic : End)
  | finish (value : Key)
  | resume
  | abort
  | unreachable
deriving Repr

structure Row where
  code : Data
  last : End
deriving Repr

def panic (u : UnwindAction) : End :=
  match u with
  | .Cleanup i => .jump i
  | .Continue => .resume
  | .Terminate _ => .abort
  | .Unreachable => .unreachable

def resolve (e : Interface) (l : Location) : Operand → Option Symbol
  | .Constant c => e.resolve l c
  | .Copy _ | .Move _ | .RuntimeChecks _ => none

def call (e : Interface) (l : Location) (f : Operand) (xs : Array SpannedOperand)
    : Data :=
  let vs := xs.toList.map (·.operand)
  let (pre,target) :=
    match resolve e l f with
    | some sym => ([],Sum.inl sym)
    | none => (operand e l vs.length f,Sum.inr (input l vs.length))
  pre ++ operands e l vs ++ [.invoke (status l) target (inputs l vs)]

-- A target-specific import receives dynamic inputs and output addresses
-- in operand order. It returns the index of a normal successor, or an
-- out-of-range selector to report unwinding. Only this code emits edges.
def asmArgs (a : InlineAsmTerminator) : List (Operand ⊕ Place) :=
  a.operands.toList.flatMap
    fun
    | .In _ v => [.inl v]
    | .InOut _ _ v p => .inl v :: p.toList.map Sum.inr
    | .Out _ _ p => p.toList.map Sum.inr
    | .Const _ | .SymFn _ | .SymStatic _ | .Label _ => []

def asmTargets (a : InlineAsmTerminator) :=
  a.targets.toList.zipIdx.map fun (j,k) => SwitchTarget.Case k j

def assembly (e : Interface) (l : Location) (a : InlineAsmTerminator) : Data :=
  let xs := asmArgs a
  let pre :=
    xs.zipIdx.flatMap
      fun
      | (.inl v,i) => operand e l i v
      | (.inr p,i) =>
          let (steps,q) := path e l (some i) p
          steps ++ [.letValue (input l i) (.address q)]
  let op := Primitive.assembly a.asmMacro a.template a.operands a.options
  pre ++ [primitive e (status l) op ((List.range xs.length).map (input l))]

def terminator (e : Interface) (l : Location) : TerminatorKind → Row
  | .Goto i _ | .FalseEdge i _ | .FalseUnwind i _ => ⟨[],.jump i⟩
  | .SwitchInt a ts =>
      ⟨operand e l 0 a,.cases (input l 0) ts.cases.toList (.jump ts.otherwise)⟩
  | .Return =>
      ⟨
        [
          -- rustc may leave the return slot unwritten for unit.
          .letValue (output l)
            (if Typed.term_at e.table (e.tempType (output l))
                matches some (.scalar .unit) then
                .literal (e.tempType (output l)) 0
              else
                .read (.root 0) true),
          .letValue (status l) (.construct 1 [output l])
        ],
        .finish (status l)
      ⟩
  | .UnwindResume => ⟨[],.resume⟩
  | .UnwindTerminate _ => ⟨[],.abort⟩
  | .Unreachable => ⟨[],.unreachable⟩
  | .Call f xs p next u .. =>
      let commit :=
        match next with
        | none => []
        | some _ =>
            .letValue (output l) (.payload (status l) (e.tempType (output l)))
            :: write e l p
      ⟨call e l f xs,.report (status l) commit next (panic u)⟩
  | .TailCall f xs _ => ⟨call e l f xs,.finish (status l)⟩
  | .Assert a expected _ next u =>
      let code := operand e l 0 a
      let x := input l 0
      if expected then
        ⟨code,.branch x (.jump next) (panic u)⟩
      else
        ⟨
          code ++ [.letValue (output l) (.unary .not x)],
          .branch (output l) (.jump next) (panic u)
        ⟩
  | .Drop p next u _ none =>
      let (pre,q) := path e l none p
      ⟨
        pre ++ [.letValue (addr l) (.address q),primitive e (status l) .drop [addr l]],
        .branch (status l) (panic u) (.jump next)
      ⟩
  | .InlineAsm a =>
      ⟨assembly e l a,.cases (status l) (asmTargets a) (panic a.unwind)⟩
  -- Not in the domain of embed. The compiler elaborates suspensions and
  -- asynchronous drops.
  | .Drop _ _ _ _ (some _) | .Yield .. | .CoroutineDrop => ⟨[],.unreachable⟩

def statements (e : Interface) (i : Nat) (b : BasicBlock) : List Data :=
  b.statements.toList.zipIdx.map fun (s,n) => statement e ⟨i,n⟩ s.kind

def row (e : Interface) (i : Nat) (b : BasicBlock) : Row :=
  let r := terminator e ⟨i,b.statements.size⟩ b.terminator.kind
  ⟨(statements e i b).flatten ++ r.code,r.last⟩

def Step.defined : Step → List Key
  | .letValue k _ | .invoke k .. => [k]
  | .write .. => []

def End.defined : End → List Key
  | .branch _ y n => y.defined ++ n.defined
  | .report _ commit _ unwind => commit.flatMap Step.defined ++ unwind.defined
  | .cases _ _ other => other.defined
  | .jump _ | .finish _ | .resume | .abort | .unreachable => []

def Row.defined (r : Row) := r.code.flatMap Step.defined ++ r.last.defined

-- Parameters, pc, temporaries, a reporting slot, then the stack homes.
-- The read-back proof only uses variable indices and actual Typed syntax.
structure Frame where
  arity : Nat
  localTypes : Array TyId
  keys : List Key
  env : Interface

def frame (e : Interface) (b : Body) : Frame :=
  ⟨
    b.argumentCount,
    b.locals,
    (b.basicBlocks.toList.zipIdx.flatMap fun (bb,i) => (row e i bb).defined).eraseDups,
    e
  ⟩

namespace Frame
variable (s : Frame)

def locals := s.localTypes.size
def localType (i : Nat) := s.env.ty (s.localTypes[i]?.getD 0)
def pc := s.arity
def tmp (k : Key) := s.arity + 1 + s.keys.idxOf k
def result := s.arity + 1 + s.keys.length
def base := s.result + 1
-- Total even on malformed fragments. The source check below ensures
-- every local index is in range and the minimum is always i.
def home (i : Nat) := s.base + min i (s.locals - 1)

def decl (t : Typed.Ty) (h : Typed.Home) : Typed.Declaration := ⟨site,t,true,false,h⟩
def params := (List.range s.arity).map fun i => decl (s.localType (i + 1)) .in_local
def temps := s.keys.map fun k => decl (s.env.tempType k) .in_local
def homes := (List.range (max 1 s.locals)).map fun i => decl (s.localType i) .on_stack

def vars :=
  s.params
  ++ [decl s.env.word .in_local]
  ++ s.temps
  ++ [decl s.env.result .in_local]
  ++ s.homes

def place : Path → Typed.Place
  | .root i => .variable (s.home i)
  | .deref p t => .deref (place p) t
  | .through x t => .deref (.variable (s.tmp x)) t
  | .field p none i t => .field (place p) i t
  | .field p (some v) i t => .payload (place p) v i t
  | .element p x t => .element (place p) (s.tmp x) t

def move (k : Key) : Typed.Operand := .move (s.tmp k)

def value : Value → Typed.Rvalue
  | .literal t bits => .operand (.constant t bits)
  | .read p true => .take (s.place p)
  | .read p false => .read (s.place p)
  | .payload k t => .take (.payload (.variable (s.tmp k)) 1 0 t)
  | .borrow a p => .borrow a (s.place p)
  | .address p => .address (s.place p)
  | .variant p => .variant_of (s.place p)
  | .tls id => .thread_local id
  | .unary op x => .unary op (s.move x)
  | .binary op x y => .binary op (s.move x) (s.move y)
  | .subtractFromZero t x => .binary (.sub .wrapping) (.constant t 0) (s.move x)
  | .construct v xs => .construct v (xs.map s.move)
  | .repeat x n => .repeat (s.move x) n
  | .use x => .operand (s.move x)

def step : Step → Typed.Statement
  | .letValue k v => .assign (s.tmp k) (s.value v)
  | .invoke k (.inl sym) xs => .call (s.tmp k) (sym.callee s.env.first) (xs.map s.move)
  | .invoke k (.inr f) xs => .call (s.tmp k) (.indirect (s.tmp f)) (xs.map s.move)
  | .write p x => .write (s.place p) (s.move x)

def prepend (xs : Data) (rest : Typed.Body) : Typed.Body :=
  xs.foldr (fun op => .seq site (s.step op)) rest

def jump (i : Nat) : Typed.Body := seq [.assign s.pc (.operand (.constant s.env.word i))]

def choices (ts : List SwitchTarget) (other : Typed.Body) : Typed.Arms :=
  arms (ts.map fun (.Case k i) => (k,s.jump i)) other

-- Rattle's switch consumes integer bits. The old pc is dead inside
-- a selected arm. Use its u32 slot for the Boolean cast until the
-- chosen successor assigns the next block number.
def selectCases (k : Key) (cs : Typed.Arms) : Typed.Body :=
  if Typed.term_at s.env.table (s.env.tempType k) matches some (.scalar .bool) then
    seq [.assign s.pc (.cast (s.move k)),.switch (.variable s.pc) cs]
  else
    seq [.switch (.variable (s.tmp k)) cs]

def finish : End → Typed.Body
  | .jump i => s.jump i
  | .branch k y n => seq [.branch (s.move k) (finish y) (finish n)]
  | .cases k ts other => s.selectCases k (s.choices ts (finish other))
  | .report k commit next u =>
      let ok :=
        s.prepend commit
          (match next with
            | some i => s.jump i
            | none => seq [.unreachable])
      seq [.switch (.variable (s.tmp k)) (.arm [1] ok (.otherwise (finish u)))]
  | .finish x => seq [.return (s.move x)]
  | .resume => seq [.assign s.result (.construct 0 []),.return (.move s.result)]
  | .abort => seq [.abort]
  | .unreachable => seq [.unreachable]

def block (i : Nat) (bb : BasicBlock) : Typed.Body :=
  let r := row s.env i bb
  s.prepend r.code (s.finish r.last)

def branches (bbs : List BasicBlock) (start : Nat := 0) :=
  arms (bbs.zipIdx start |>.map fun (bb,i) => (i,s.block i bb)) (seq [.unreachable])

def copyIn (xs : List Nat) (rest : Typed.Body) :=
  xs.foldr (fun i => Typed.Body.seq site (.write (.variable (s.home (i + 1))) (.move i)))
    rest

def dispatch (bbs : List BasicBlock) : Typed.Body :=
  seq
    [
      .assign s.pc (.operand (.constant s.env.word 0)),
      .loop (seq [.switch (.variable s.pc) (s.branches bbs)])
    ]

def scopeVars := (List.range s.vars.length).drop s.arity

def function (bbs : List BasicBlock) : Typed.Function where
  table := s.env.table
  parameter_count := s.arity
  result := s.env.result
  variables := s.vars
  flagged := []
  must_move := []
  body := seq [.scope s.scopeVars (s.copyIn (List.range s.arity) (s.dispatch bbs))]

end Frame

def runtimeTerm : TerminatorKind → Bool
  | .Drop _ _ _ _ (some _) | .Yield .. | .CoroutineDrop => false
  | .InlineAsm _
  | .Drop _ _ _ _ none
  | .Goto ..
  | .UnwindResume
  | .UnwindTerminate ..
  | .Return
  | .Unreachable
  | .SwitchInt ..
  | .Call ..
  | .TailCall ..
  | .Assert ..
  | .FalseEdge ..
  | .FalseUnwind .. => true

-- Phase, local references and real successors are checked on source
-- syntax. No generated code or lowering result enters the domain.
def localPlace (n : Nat) (p : Place) : Bool :=
  p.localId < n
  && p.projection.all
      fun
      | .Index i => decide (i < n)
      | .PhantomDeref => false
      | .Deref
      | .Field ..
      | .ConstantIndex ..
      | .Subslice ..
      | .Downcast ..
      | .OpaqueCast _
      | .UnwrapUnsafeBinder _ => true

def localOperand (n : Nat) : Operand → Bool
  | .Copy p | .Move p => localPlace n p
  | .Constant _ | .RuntimeChecks _ => true

def localRvalue (n : Nat) : Rvalue → Bool
  | .Use a _ | .Repeat a _ | .UnaryOp _ a | .Cast _ a _ | .WrapUnsafeBinder a _ =>
      localOperand n a
  | .Ref _ (.Fake _) _ => false
  | .Ref _ _ p | .RawPtr _ p | .Discriminant p | .CopyForDeref p | .Reborrow _ _ p =>
      localPlace n p
  | .ThreadLocalRef _ => true
  | .BinaryOp _ a b => localOperand n a && localOperand n b
  | .Aggregate _ xs => xs.all (localOperand n)

def localStatement (n : Nat) : StatementKind → Bool
  | .Assign p r => localPlace n p && localRvalue n r
  | .StorageLive i | .StorageDead i => decide (i < n)
  | .SetDiscriminant p _ | .PlaceMention p => localPlace n p
  | .Intrinsic (.Assume a) => localOperand n a
  | .Intrinsic (.CopyNonOverlapping a) =>
      [a.source,a.destination,a.count].all (localOperand n)
  | .FakeRead ..
  | .AscribeUserType ..
  | .Coverage ..
  | .ConstEvalCounter
  | .Nop
  | .BackwardIncompatibleDropHint .. => true

def localTerm (n : Nat) : TerminatorKind → Bool
  | .SwitchInt a _ | .Assert a .. => localOperand n a
  | .InlineAsm a =>
      (asmArgs a).all
        fun
        | .inl v => localOperand n v
        | .inr p => localPlace n p
  | .Drop p .. => localPlace n p
  | .Call f xs p .. =>
      localOperand n f && xs.all (fun x => localOperand n x.operand) && localPlace n p
  | .TailCall f xs _ => localOperand n f && xs.all (fun x => localOperand n x.operand)
  | _ => true

def successors : TerminatorKind → List BasicBlockId
  | .InlineAsm a => a.targets.toList ++ Translation.Storage.handler a.unwind
  | t => Translation.Storage.successors t

def runtimeBlock (b : Body) (bb : BasicBlock) : Bool :=
  let t := bb.terminator.kind
  runtimeTerm t
  && localTerm b.locals.size t
  && bb.statements.all (fun st => localStatement b.locals.size st.kind)
  && (successors t).all (· < b.basicBlocks.size)

def runtime (b : Body) : Bool :=
  (b.phase matches .Runtime _)
  && b.argumentCount < b.locals.size
  && b.basicBlocks[0]?.any (fun bb => !bb.cleanup)
  && b.basicBlocks.size ≤ 2 ^ 32
  && b.basicBlocks.all (runtimeBlock b)

def embed (e : Interface) (b : Body) : Option Typed.Function :=
  if runtime b then some ((frame e b).function b.basicBlocks.toList) else none

def item (first : Nat) (env : Nat → Interface) (src : Body × Nat) : TypedBody.Item :=
  let b := src.1
  let s := frame {env src.2 with first} b
  ⟨s.function b.basicBlocks.toList,some b.argumentCount⟩

def moduleOf (c : Array Body) (env : Nat → Interface) : TypedBody.Module :=
  ⟨c.size,c.toList.zipIdx.map (item c.size env)⟩

def embedCrate (c : Array Body) (env : Nat → Interface) : Option TypedBody.Module :=
  if c.all runtime then some (moduleOf c env) else none

end Rust.Structural
