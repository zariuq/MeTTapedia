module

public import Lean.CoreM
public import Mettapedia.Validation.MeTTa.Relay.PairedFields
public import Mettapedia.Languages.MeTTa.Relay.InductionEquations
public import Lean.Util.Recognizers
public import Mettapedia.Languages.MeTTa.Relay.SignatureFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenDomains

/-!
# An independent kernel target for scoped Relay articles

The target starts without a prelude. Each declared family generates its own
recursor. Paths live in Type, not Prop. No installed name, proof of
termination or cached typing verdict is taken from the producer. This
checks the target judgment, not a converse from Lean validity to Relay
derivability. In particular no silent universe coercion is generated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.KernelReplay

open _root_.Lean
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

abbrev Result := Except String

def kernel {A : Type} : Except Kernel.Exception A → Result A
  | .ok x => .ok x
  | .error e => .error (match e with
    | .deterministicTimeout | .excessiveMemory | .deepRecursion | .interrupted => "budget"
    | .other s => s
    | .unknownConstant _ n => s!"missing {n}"
    | .appTypeMismatch _ _ f expected actual =>
      s!"application {f}: expected {expected}, inferred {actual}"
    | .declTypeMismatch _ _ _ => "declaration type"
    | _ => "kernel")

def install (env : Environment) (d : Declaration) : Result Environment :=
  kernel (env.addDeclCore (Core.getMaxHeartbeats {}).toUSize
    (maxRecDepth.get {}).toUSize d none)

def arrow (x : Name) (A B : Expr) := mkForall x .default A B

def basis (empty : Environment) : Result Environment := do
  let u := Level.param `u
  let v := Level.param `v
  let path := mkConst `Path [u]
  let pair := mkConst `SumPair [u,v]
  let ty := mkSort u.succ
  let pt := arrow `A ty (arrow `x (mkBVar 0) (arrow `y (mkBVar 1) ty))
  let refl := arrow `A ty (arrow `x (mkBVar 0)
    (mkApp3 path (mkBVar 1) (mkBVar 0) (mkBVar 0)))
  let e ← install empty (.inductDecl [`u] 2 [⟨`Path,pt,[⟨`Path.refl,refl⟩]⟩] false)
  let family := arrow `x (mkBVar 0) (mkSort v.succ)
  let pt := arrow `A ty (arrow `B family (mkSort (mkLevelMax u.succ v.succ)))
  let intro := arrow `A ty (arrow `B family (arrow `x (mkBVar 1)
    (arrow `y (mkApp (mkBVar 1) (mkBVar 0)) (mkApp2 pair (mkBVar 3) (mkBVar 2)))))
  let e ← install e (.inductDecl [`u,`v] 2 [⟨`SumPair,pt,[⟨`SumPair.mk,intro⟩]⟩] false)
  let e ← install e (.inductDecl [] 0 [⟨`Point,mkSort .one,[⟨`point,mkConst `Point⟩]⟩] false)
  let e ← install e (.inductDecl [] 0 [⟨`Bit,mkSort .one,
      [⟨`Bit.off,mkConst `Bit⟩,⟨`Bit.on,mkConst `Bit⟩]⟩] false)
  let F := arrow `i (mkConst `Point) (mkSort .one)
  install e (.inductDecl [] 0 [⟨`One,F,[⟨`star,mkApp (mkConst `One) (mkConst `point)⟩]⟩] false)

/-- A private, one-step universe lift with one stored element. A value
can be projected back without identifying its type with its image.
Only the explicitly selected lifted interpretation installs this basis. -/
def withLifts (env : Environment) : Result Environment := do
  let u := Level.param `u
  let A := mkSort u.succ
  let F := arrow `A A (mkSort u.succ.succ)
  let K := arrow `A A (arrow `x (mkBVar 0)
    (mkApp (mkConst `Raise [u]) (mkBVar 1)))
  install env (.inductDecl [`u] 1 [⟨`Raise,F,[⟨`Raise.up,K⟩]⟩] false)

def liftType (i : Nat) (k : Nat) (A : Expr) : Expr :=
  Nat.rec (motive := fun _ => Expr) A
    (fun j T => mkApp (mkConst `Raise [.ofNat (i+j)]) T) k

structure Scope where
  env : Environment
  ctx : LocalContext := {}
  forming : Option (Name × Expr) := none
  vars : Array Expr := #[]

def Scope.bind (s : Scope) (A : Expr) : Scope × Expr :=
  let id := FVarId.mk (.num .anonymous s.vars.size)
  let v := mkFVar id
  ({s with ctx := s.ctx.mkLocalDecl id `x A, vars := s.vars.push v},v)

def Scope.infer (s : Scope) (e : Expr) : Result Expr :=
  kernel (Kernel.check s.env s.ctx e)
def Scope.reduce (s : Scope) (e : Expr) := kernel (Kernel.whnf s.env s.ctx e)

def Scope.arrow (s : Scope) (T : Expr) : Result (Expr × Expr) := do
  let .forallE _ a b _ ← s.reduce T | throw "function expected"
  return (a,b)

/-- The target uses successor sorts exclusively for source universes. -/
def Scope.sort (s : Scope) (T : Expr) : Result Level := do
  let .sort l ← s.reduce T | throw "sort expected"
  let some level := l.dec | throw "not a source universe"
  return level

def Scope.level (s : Scope) (A : Expr) : Result Level := do
  s.sort (← s.infer A)

def endLevel (s : Scope) (T : Expr) : Nat → Result Level
  | 0 => s.sort T
  | n+1 => do
    let (a,b) ← s.arrow T
    let (next,x) := s.bind a
    endLevel next (b.instantiate1 x) n

theorem liftType_add (i k l : Nat) (A : Expr) :
    liftType i (k+l) A = liftType (i+k) l (liftType i k A) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change mkApp (mkConst `Raise [.ofNat (i+(k+l))]) (liftType i (k+l) A) =
      mkApp (mkConst `Raise [.ofNat (i+k+l)]) (liftType (i+k) l (liftType i k A))
    rw [ih,Nat.add_assoc]

def lifted (s : Scope) : Bool := s.forming.isNone && (s.env.find? `Raise).isSome

def same (s : Scope) (a b : Expr) : Result Bool :=
  if a == b then .ok true else kernel (Kernel.isDefEq s.env s.ctx a b)

def exposed (s : Scope) : Nat → Expr → Result (Nat × Expr)
  | 0,_ => .error "lift depth"
  | k+1,T => do
    let A ← s.reduce T
    if A.isAppOfArity `Raise 1 then
      let (n,B) ← exposed s k A.appArg!
      return (n+1,B)
    return (0,A)

def peel (s : Scope) (k : Nat) (t T : Expr) : Result (Expr × Expr) := do
  let (n,A) ← exposed s k T
  return (Nat.rec t (fun _ x => Expr.proj `Raise 0 x) n,A)

/-- Action on identity evidence, by the already generated based
eliminator. The proof argument occurs as the major premise. -/
def pathAction (s : Scope) (A B f x y proof : Expr) : Result Expr := do
  let u ← s.level A
  let v ← s.level B
  let image := mkApp f x
  let path := mkApp2 (mkConst `Path [u]) A x
  let result := mkApp2 (mkConst `Path [v]) B image
  let motive := mkLambda `z .default A
    (mkLambda `p .default (mkApp path (mkBVar 0)) (mkApp result (mkApp f (mkBVar 1))))
  let base := mkApp2 (mkConst `Path.refl [v]) B image
  return mkAppN (mkConst `Path.rec [v.succ,u]) #[A,x,motive,base,y,proof]

/-- Reindex an already typed term into the requested representation.
Each projection removes a private wrapper, never a universe level from
a source sort. In particular there is no general downcast on types. -/
def align : Nat → Scope → Expr → Expr → Expr → Result Expr
  | 0,_,_,_,_ => .error "lift depth"
  | k+1,s,t,T,U => do
    if ← same s T U then return t
    let a ← s.reduce T
    let b ← s.reduce U
    if let .sort l := a then
      if let .sort h := b then
        -- A level-polymorphic constructor law has no concrete
        -- interval to fill. Only definitional conversion may settle it.
        if l.hasParam || h.hasParam then return t
        let some (i+1) := l.toNat | throw "type level"
        let some (j+1) := h.toNat | throw "type level"
        -- A provisional motive supplies domains, not its result level.
        -- On a descending request leave the mismatch for the kernel.
        return if i < j then liftType i (j-i) t else t
    if b.isAppOfArity `Raise 1 then
      let inner := b.appArg!
      return mkApp2 (mkConst `Raise.up b.getAppFn.constLevels!) inner (← align k s t a inner)
    if a.isAppOfArity `Raise 1 then
      return ← align k s (.proj `Raise 0 t) a.appArg! b
    if let .forallE _ A B _ := a then
      if let .forallE _ X Y _ := b then
        if !(← same s A X) then throw "function domain"
        let (next,x) := s.bind A
        let image ← align k next (mkApp t x) (B.instantiate1 x) (Y.instantiate1 x)
        return mkLambda `x .default A (image.abstract #[x])
    if let some (A,B) := a.app2? `SumPair then
      if let some (X,Y) := b.app2? `SumPair then
        let first := Expr.proj `SumPair 0 t
        let x ← align k s first A X
        let y ← align k s (.proj `SumPair 1 t) (mkApp B first) (mkApp Y x)
        return mkApp4 (mkConst `SumPair.mk b.getAppFn.constLevels!) X Y x y
    if a.isAppOfArity `Path 3 && b.isAppOfArity `Path 3 then
      let args := a.getAppArgs
      let A := args[0]!
      let B := b.getAppArgs[0]!
      if ← same s A B then return t
      let (next,z) := s.bind A
      let image ← align k next z A B
      let f := mkLambda `z .default A (image.abstract #[z])
      return ← pathAction s A B f args[1]! args[2]! t
    return t

def present (s : Scope) (t : Expr) (goal : Option Expr) : Result Expr := do
  let some U := goal | return t
  if !lifted s then return t
  align (maxRecDepth.get {}) s t (← s.infer t) U

def unwrap (s : Scope) (t : Expr) : Result Expr := do
  if !lifted s then return t
  return (← peel s (maxRecDepth.get {}) t (← s.infer t)).1

abbrev Operand := Scope → Option Expr → Result Expr

/-- Fill only missing annotations. All supplied arguments remain in
the final term which is submitted to the kernel. -/
def applyArgs (s : Scope) (f : Expr) : List Operand → Result Expr
  | [] => .ok f
  | xs => do
    let mut T ← s.infer f
    let mut out := f
    for op in xs do
      if lifted s then
        let (g,domain) ← peel s (maxRecDepth.get {}) out T
        out := g
        T := domain
      let (A,B) ← s.arrow T
      let a ← op s (some A)
      out := mkApp out a
      T := B.instantiate1 a
    return out

def source (n : Name) : Name := .str `Source (match n with | .str _ v => v | _ => n.toString)

def unitValue : Name := .num .anonymous 0

def booleanValue (b : Bool) : Name := .num .anonymous (if b then 2 else 1)

def expected (goal : Option Expr) : Result Expr :=
  match goal with
  | none => .error "a domain is required"
  | some A => .ok A

/-- A private final index prevents judgmental uniqueness of the source
value. Only the index has target unit eta. A source motive lifts by
ignoring the index, since every index converts to the chosen point. -/
def fiberKind : Expr → Bool
  | .forallE _ A B _ => A.isConstOf `Point || fiberKind B
  | _ => false

def fiber (s : Scope) (n : Name) : Bool :=
  match s.env.find? n with
  | some (.inductInfo d) => fiberKind d.type
  | _ => false

def point : Operand := fun _ _ => .ok (mkConst `point)

def atResult (f : Expr → Expr) : Expr → Expr
  | .forallE n A B bi => .forallE n A (atResult f B) bi
  | T => f T

/-- A recursor applied to the parameters exposes the entire motive
telescope. Its final universe need not be the family's universe.
The trial type supplies binder domains only. Reconstruct the universe
from the actual motive, then check all methods at that instantiation. -/
def eliminate (s : Scope) (name : Name) (levels : List Level)
    (xs : List Operand) : Result Expr := do
  let recName := .str name "rec"
  let some (.recInfo info) := s.env.find? recName | throw "missing recursor"
  if info.k || info.numMotives != 1 || info.levelParams.length != levels.length + 1 then
    throw "unexpected recursor"
  let motive :: rest := xs.drop info.numParams | throw "missing motive"
  let trial ← applyArgs s (mkConst recName (.one :: levels)) (xs.take info.numParams)
  let (A,_) ← s.arrow (← s.infer trial)
  let (f,rest) ← if fiber s name then do
    let h :: tail := rest | throw "missing method"
    let (_,B) ← s.arrow A
    let g ← motive s (some (B.instantiate1 (mkConst `point)))
    pure (mkLambda `i .default (mkConst `Point) g,h :: point :: tail)
  else do
    pure (← motive s (some A),rest)
  let l ← endLevel s (← s.infer f) (info.numIndices + 1)
  let recFn := mkAppN (mkConst recName (l.succ :: levels)) trial.getAppArgs
  let useName := Name.str name "induct"
  let op := if (s.env.find? useName).isSome then
      mkAppN (mkConst useName [l]) trial.getAppArgs
    else recFn
  applyArgs s (mkApp op f) rest

def call (s : Scope) (name : Name) (args : List Operand) : Result Expr := do
  if name == `J then
    let carrier :: rest := args | throw "missing carrier"
    let A ← carrier s none
    return ← eliminate s `Path [← s.level A] ((fun _ _ => .ok A) :: rest)
  if name == `IndG then return ← eliminate s (source `Nat) [] args
  if name == unitValue then return ← applyArgs s (mkConst `star) args
  if name == `Bool then return ← applyArgs s (mkConst `Bit) args
  if name == booleanValue true then return ← applyArgs s (mkConst `Bit.on) args
  if name == booleanValue false then return ← applyArgs s (mkConst `Bit.off) args
  if name == `Unit then return ← applyArgs s (mkApp (mkConst `One) (mkConst `point)) args
  if let .num parent _ := name then
    return ← eliminate s (source parent) [] args
  let target := source name
  if let some (forming,localHead) := s.forming then
    if forming == target then return ← applyArgs s localHead args
  applyArgs s (mkConst target) (if fiber s target then args ++ [point] else args)

def funTerm (s : Scope) (goal : Option Expr) (written : Option Operand)
    (body : Operand) : Result Expr := do
  let hint ← goal.mapM s.arrow
  let A ← match written with
    | some explicit => explicit s none
    | none => expected (hint.map Prod.fst)
  let (next,x) := s.bind A
  let b ← body next (hint.map fun p => p.2.instantiate1 x)
  return mkLambda `x .default A (b.abstract #[x])

def use (args : List Operand) (head : Operand) : Operand :=
  fun s goal => do
    let hint ← if args.isEmpty && lifted s then
        goal.mapM fun U => do return (← exposed s (maxRecDepth.get {}) U).2
      else pure (if args.isEmpty then goal else none)
    let x ← head s hint
    present s (← applyArgs s x args) goal

def build : {n : Nat} → ATm Nat n → List Operand → Operand
  | _,.app f x,args => build f (build x [] :: args)
  | _,.const c,args => fun s goal => do present s (← call s c args) goal
  | _,.head i,args => use args fun _ _ => .ok (mkSort (.ofNat (i+1)))
  | _,.var i,args => use args fun s _ => do
    let some x := s.vars[s.vars.size - i.val - 1]? | throw "variable"
    return x
  | _,.lamTyped A b,args => use args fun s goal => funTerm s goal (some (build A [])) (build b [])
  | _,.lamBare b,args => use args fun s goal => funTerm s goal none (build b [])
  | _,.pi a b,args => use args fun s _ => do
    let A ← build a [] s none
    let (next,x) := s.bind A
    return arrow `x A ((← build b [] next none).abstract #[x])
  | _,.sigma a b,args => use args fun s _ => do
    let A ← build a [] s none
    let (next,x) := s.bind A
    let B ← build b [] next none
    let f := mkLambda `x .default A (B.abstract #[x])
    return mkApp2 (mkConst `SumPair [← s.level A,← next.level B]) A f
  | _,.pair a b,args => use args fun s goal => do
    let pair ← s.reduce (← expected goal)
    let some (A,B) := pair.app2? `SumPair | throw "pair expected"
    let x ← build a [] s (some A)
    let y ← build b [] s (some (mkApp B x))
    return mkApp4 (mkConst `SumPair.mk pair.getAppFn.constLevels!) A B x y
  | _,.fst a,args => use args fun s _ => return .proj `SumPair 0 (← unwrap s (← build a [] s none))
  | _,.snd a,args => use args fun s _ => return .proj `SumPair 1 (← unwrap s (← build a [] s none))
  | _,.id a x y,args => use args fun s _ => do
    let A ← build a [] s none
    return mkApp3 (mkConst `Path [← s.level A]) A
      (← build x [] s (some A)) (← build y [] s (some A))
  | _,.refl x,args => use args fun s goal => do
    if let some want := goal then
      let T ← s.reduce want
      if T.isAppOfArity `Path 3 then
        let A := T.getAppArgs[0]!
        return mkApp2 (mkConst `Path.refl T.getAppFn.constLevels!) A (← build x [] s (some A))
    let point ← build x [] s none
    let A ← s.infer point
    return mkApp2 (mkConst `Path.refl [← s.level A]) A point

open Mettapedia.Languages.MeTTa.Relay
open InductionArticle SignatureFormation

/-- Reuse the source principle, changing just the result universe of
its motive into a level variable. This checks every use at once. -/
def methodType (u : Level) : Nat → {k : Nat} → Scope → Term k → Result Expr
  | p,_,s,.pi a b => do
    let A ← build (ATm.ofTm a) [] s none
    let A := if p == 0 then atResult (fun _ => mkSort u.succ) A else A
    let (next,x) := s.bind A
    let B ← match p with
      | 0 => build (ATm.ofTm b) [] next none
      | p+1 => methodType u p next b
    return arrow `x A (B.abstract #[x])
  | _,_,_,_ => .error "incomplete motive telescope"

def adapterName (familyName : Name) : Name := .str familyName "induct"

def introduceChecked (env : Environment) (n : Name) (ty body : Expr) (levels : List Name := []) :
    Result Environment :=
  (install env (.defnDecl {
    name := n, type := ty, value := body, levelParams := levels
    safety := .safe, hints := .regular 1 })).mapError fun msg => s!"{n}: {msg}"

/-- A constructor equation is a closed identity at its full function
type. Parameters, motive, methods and fields are all still variables.
The sides come from the source computation rule, not the adapter. -/
def checkEquation (env : Environment) (d : Article) (i : Nat) : Result Unit := do
  let some eq := InductionEquations.law ⟨d,0⟩ i | throw "missing computation law"
  let s : Scope := {env}
  let v := Level.param `v
  let T ← methodType v d.params s eq.type
  let lhs ← build (ATm.ofTm eq.left) [] s (some T)
  let rhs ← build (ATm.ofTm eq.right) [] s (some T)
  let u ← s.level T
  let goal := mkApp3 (mkConst `Path [u]) T lhs rhs
  let proof := mkApp2 (mkConst `Path.refl [u]) T lhs
  introduceChecked env (.num (source d.name) i) goal proof [`v] >>= fun _ => .ok ()

def pairedFamily (env : Environment) (d : Article) (T : Expr)
    (ctors : List Constructor) : Result Environment := do
  let n := source d.name
  let plans := d.constructors.map Entry.printed
  let all := plans.map fun qs => List.replicate d.params .data ++ qs
  let assembled ← (ctors.zip all).mapM fun (c,qs) => do
    let privateName := Name.str c.name "fields"
    return Constructor.mk privateName (← PairedFields.constructor qs c.type)
  let mut target ← install env (.inductDecl [] d.params [⟨n,T,assembled⟩] false)
  for c in ctors, qs in all, flat in assembled do
    let adapter ← PairedFields.constructorBody qs c.type flat.name
    target ← introduceChecked target c.name c.type adapter
  let some principle := InductionPrinciple.principle d 0 | throw "missing induction principle"
  let u := Level.param `v
  let original ← methodType u d.params {env := target} principle
  let recFn := mkConst (.str n "rec") [u.succ]
  let recType ← kernel (Kernel.check target {} recFn)
  let body ← PairedFields.adapter d.params plans original recType recFn
  introduceChecked target (adapterName n) original body [`v]

def introduceFamily (env : Environment) (d : Article) : Result Environment := do
  if !verify d then throw "family structure"
  let n := source d.name
  let T ← build (ATm.ofTm d.kind) [] {env} none
  -- Constructor types are open in the family being declared. In
  -- particular, computing a pair universe may need the family under
  -- several binders. Never add a provisional constant to the kernel.
  let (base,head) := Scope.bind {env} T
  let scope := {base with forming := some (n,head)}
  let ctors ← d.constructors.mapM fun e => do
    let type ← build (ATm.ofTm e.body) [] scope none
    return Constructor.mk (source e.label) ((type.abstract #[head]).instantiate1 (mkConst n))
  if d.constructors.any (fun e => e.printed.any PairedFields.hasPair) then
    return ← pairedFamily env d T ctors
  if let [ctor] := ctors then
    if T.getForallArity == d.params && ctor.type.getForallArity == d.params then
      let F := atResult (fun B => arrow `i (mkConst `Point) B) T
      let K := atResult (fun t => mkApp t (mkConst `point)) ctor.type
      return ← install env (.inductDecl [] d.params [⟨n,F,[{ctor with type := K}]⟩] false)
  install env (.inductDecl [] d.params [⟨n,T,ctors⟩] false)

def equations (env : Environment) (d : Article) : List Nat → Result Unit
  | [] => .ok ()
  | i :: is => checkEquation env d i >>= fun _ => equations env d is

def family (env : Environment) (d : Article) : Result Environment := do
  let next ← introduceFamily env d
  equations next d (List.range d.constructors.length)
  return next

def define (env : Environment) (n : Name) (claim : Claim) (hide : Bool) : Result Environment := do
  let A ← build claim.type [] {env} none
  let v ← build claim.term [] {env} (some A)
  install env (if hide then
    .opaqueDecl {name := n, type := A, value := v, levelParams := [], isUnsafe := false}
  else .defnDecl {name := n, type := A, value := v, levelParams := [], safety := .safe,
                  hints := .regular 1})

def extend (env : Environment) : Item → Result Environment
  | .family d => (family env d).mapError fun e => s!"{d.name}: {e}"
  | .definition d =>
    (define env (source d.name) ⟨d.type,d.value⟩ d.opaqueBody).mapError fun e => s!"{d.name}: {e}"

def claimAt (env : Environment) (c : Claim) : Result Unit := do
  define env `Answer c true >>= fun _ => .ok ()

/-- The caller supplies the source notation. Only the receiver can
install declarations or choose the kernel in which the answers are checked. -/
structure Reader (C I : Type) where
  row : C → I → Result (C × Item)
  goal : C → I → Result Claim

variable {C I : Type}

structure Snapshot (C : Type) where
  names : C
  env : Environment

structure Branch (I : Type) where
  rows : List I
  questions : List I

variable (r : Reader C I)

def step (s : Snapshot C) (i : I) : Result (Snapshot C) := do
  let (next,d) ← r.row s.names i
  return ⟨next,← extend s.env d⟩

def answer (s : Snapshot C) (q : I) : Result Unit := do
  claimAt s.env (← r.goal s.names q)

def answers (s : Snapshot C) : List I → Result Unit
  | [] => .ok ()
  | q :: qs => answer r s q >>= fun _ => answers s qs

def settle (s : Snapshot C) (branch : Branch I) : Result Unit := do
  let final ← branch.rows.foldlM (step r) s
  answers r final branch.questions

def fork (s : Snapshot C) (base : List I) (bs : List (Branch I)) : List (Result Unit) :=
  let prepared := base.foldlM (step r) s
  bs.map fun branch => prepared >>= fun state => settle r state branch

theorem unshare (s : Snapshot C) (base : List I) (bs : List (Branch I)) :
    fork r s base bs =
      bs.map fun b => settle r s {b with rows := base ++ b.rows} := by
  simp [fork,settle,bind_assoc]

/-- Every checked branch has a left-to-right derivation through the
received declarations. No successful edge from a different branch
can supply a definition. -/
inductive Entered (s : Snapshot C) : List I → Snapshot C → Prop
  | start : Entered s [] s
  | add {xs t d u i c} :
      Entered s xs t → r.row t.names i = .ok (c,d) →
      extend t.env d = .ok u → Entered s (xs ++ [i]) ⟨c,u⟩

theorem entered_iff (s t : Snapshot C) (xs : List I) :
    Entered r s xs t ↔ xs.foldlM (step r) s = .ok t := by
  constructor
  · intro h
    induction h with
    | start => rfl
    | add _ parse typed ih =>
      rw [List.foldlM_append,ih]
      simp only [List.foldlM_cons,List.foldlM_nil,bind_pure]
      simp [step,parse,typed,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · induction xs using List.reverseRecOn generalizing t with
    | nil =>
      intro ok
      cases ok
      exact .start
    | append_singleton ys i ih =>
      rw [List.foldlM_append]
      cases previous : ys.foldlM (step r) s with
      | error => intro bad; cases bad
      | ok a =>
        simp only [List.foldlM_cons,List.foldlM_nil,bind_pure]
        change step r a i = .ok t → _
        unfold step
        cases parse : r.row a.names i with
        | error => intro bad; cases bad
        | ok pair =>
          obtain ⟨c,d⟩ := pair
          cases typed : extend a.env d with
          | error => simp [typed,Bind.bind,Except.bind]
          | ok env =>
            intro h
            have eq : Snapshot.mk c env = t := by simpa [typed,Bind.bind,Except.bind,Pure.pure,Except.pure] using h
            subst t
            exact .add (ih a previous) parse typed

/-- A positive answer includes target code for the precise question;
the kernel admitted that closed declaration, with its body, without
using any of the other queries as a premise. -/
def Submitted (s : Snapshot C) (q : I) : Prop :=
  ∃ (c : Claim) (A v : Expr) (out : Environment),
    r.goal s.names q = .ok c ∧
    build c.type [] {env := s.env} none = .ok A ∧
    build c.term [] {env := s.env} (some A) = .ok v ∧
    install s.env (.opaqueDecl {name := `Answer, type := A, value := v, levelParams := [], isUnsafe := false}) = .ok out

private theorem bind_ok {X Y : Type} (a : Result X) (f : X → Result Y) (y : Y) :
    (a >>= f) = .ok y ↔ ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a <;> simp [Bind.bind,Except.bind]

theorem answer_iff (s : Snapshot C) (q : I) :
    answer r s q = .ok () ↔ Submitted r s q := by
  simp only [answer,claimAt,define,bind_assoc,bind_ok,Submitted]
  constructor
  · rintro ⟨c,h,A,ha,v,hv,out,ho,_⟩
    exact ⟨c,A,v,out,h,ha,hv,ho⟩
  · rintro ⟨c,A,v,out,h,ha,hv,ho⟩
    exact ⟨c,h,A,ha,v,hv,out,ho,trivial⟩

theorem answers_iff (s : Snapshot C) (qs : List I) :
    answers r s qs = .ok () ↔ ∀ q ∈ qs, Submitted r s q := by
  induction qs with
  | nil => simp [answers]
  | cons q qs ih =>
    rw [answers,bind_ok]
    rw [show (∃ x, answer r s q = .ok x ∧ answers r s qs = .ok ()) ↔
      (answer r s q = .ok () ∧ answers r s qs = .ok ()) from
      ⟨fun ⟨(),h⟩ => h, fun h => ⟨(),h⟩⟩,answer_iff,ih]
    simp

theorem settle_iff (s : Snapshot C) (b : Branch I) :
    settle r s b = .ok () ↔
      ∃ t, Entered r s b.rows t ∧ ∀ q ∈ b.questions, Submitted r t q := by
  simp only [settle,bind_ok,entered_iff,answers_iff]

theorem fork_iff (s : Snapshot C) (base : List I) (bs : List (Branch I))
    (i : Nat) (inside : i < bs.length) :
    (fork r s base bs)[i]? = some (.ok ()) ↔
      ∃ t, Entered r s (base ++ bs[i].rows) t ∧
        ∀ q ∈ bs[i].questions, Submitted r t q := by
  rw [unshare,List.getElem?_map,List.getElem?_eq_getElem inside]
  simp only [Option.map_some,Option.some.injEq,settle_iff]

/-- The kernel judgment retained for a constructor is about two
*different* source programs. One uses the eliminator; the other invokes
the method with the declared fields and recursive calls. -/
def SubmittedLaw (env : Environment) (d : Article) (i : Nat) : Prop :=
  ∃ eq T lhs rhs u next,
    InductionEquations.law ⟨d,0⟩ i = some eq ∧
    methodType (.param `v) d.params {env} eq.type = .ok T ∧
    build (ATm.ofTm eq.left) [] {env} (some T) = .ok lhs ∧
    build (ATm.ofTm eq.right) [] {env} (some T) = .ok rhs ∧
    Scope.level {env} T = .ok u ∧
    introduceChecked env (.num (source d.name) i)
      (mkApp3 (mkConst `Path [u]) T lhs rhs)
      (mkApp2 (mkConst `Path.refl [u]) T lhs) [`v] = .ok next

theorem checkEquation_iff (env : Environment) (d : Article) (i : Nat) :
    checkEquation env d i = .ok () ↔ SubmittedLaw env d i := by
  unfold checkEquation SubmittedLaw
  cases h : InductionEquations.law ⟨d,0⟩ i with
  | none => simp
  | some eq =>
    simp only [Option.some.injEq,bind_ok]
    constructor
    · rintro ⟨T,ht,l,hl,r,hr,u,hu,e,he,_⟩
      exact ⟨eq,T,l,r,u,e,rfl,ht,hl,hr,hu,he⟩
    · rintro ⟨_,T,l,r,u,e,rfl,ht,hl,hr,hu,he⟩
      exact ⟨T,ht,l,hl,r,hr,u,hu,e,he,trivial⟩

theorem equations_iff (env : Environment) (d : Article) (is : List Nat) :
    equations env d is = .ok () ↔ ∀ i ∈ is, SubmittedLaw env d i := by
  induction is with
  | nil => simp [equations]
  | cons i is ih =>
    rw [equations,bind_ok]
    rw [show (∃ x, checkEquation env d i = .ok x ∧ equations env d is = .ok ()) ↔
      (checkEquation env d i = .ok () ∧ equations env d is = .ok ()) from
      ⟨fun ⟨(),h⟩ => h, fun h => ⟨(),h⟩⟩,checkEquation_iff,ih]
    simp

theorem family_iff (env next : Environment) (d : Article) :
    family env d = .ok next ↔ introduceFamily env d = .ok next ∧
      ∀ i < d.constructors.length, SubmittedLaw next d i := by
  simp only [family, bind_ok,Pure.pure,Except.pure,Except.ok.injEq]
  have unit (p : Result Unit) : (∃ x, p = .ok x) ↔ p = .ok () :=
    ⟨fun ⟨(),h⟩ => h, fun h => ⟨(),h⟩⟩
  simp [unit,equations_iff]

end Mettapedia.Validation.MeTTa.Relay.KernelReplay
