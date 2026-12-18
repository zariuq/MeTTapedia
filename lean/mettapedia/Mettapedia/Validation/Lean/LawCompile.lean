module

public import Mettapedia.Validation.Lean.DerivationReplay

/-!
# One compiler from LeanLogic proof graphs to proofs in a target logic

`compile` reads the proof graph of one judgment exactly as
`DerivationReplay.readProof` does: each node gets its LeanLogic derivation,
built with the same public constructors, so an accepted graph derives its
judgment in LeanLogic (`Node.derivable`). Each node also gets its side in a
target logic, from the sides of its premises, by the target's image of the
node's kind. After every node the target's own conversion `Target.own` is
applied with the node's address: there the target collapses what its own
conversion decides and marks what may be shared.

A target is either given directly by its thirteen images (`Target`), or, for
a target that prints proofs, by a law map (`LawMap`: one membership image and
one equation image per node kind, as typed data) and a printer (`Printer`:
the reading of terms and levels, the target's conversion, its reflexivity and
its names). `LawMap.target` turns a law map and a printer into a `Target`:
membership and equation proofs are built on demand, an equation whose sides
the target's conversion identifies is reflexivity, whatever chain of
inferences the kernel used, and each proof of a node carries the node's key,
so that a printer states a proof used more than once as one claim.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.LawCompile

open Lean4Lean
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Validation.Lean.DerivationReplay

/-! ## The kinds of nodes -/

/-- The thirteen kinds of nodes of the evidence. -/
inductive Kind where
  | var | sortEq | const | defeq | symm | trans | app | lam | pi | conv | beta | eta | proofIrrel
  deriving DecidableEq, Repr, Inhabited

/-! ## Targets -/

/-- A target: the side of a judgment `Γ ⊢ a ≡ b : T`, the image of each node kind
from the sides of its premises, and the target's own conversion, which the
compiler applies at every node with the node's address. Premise sides are results, so that a target may read them only on demand. -/
structure Target where
  Side : List VExpr → VExpr → VExpr → VExpr → Type
  var : (Γ : List VExpr) → (i : Nat) → (A : VExpr) → Except String (Side Γ (.bvar i) (.bvar i) A)
  sortEq : (Γ : List VExpr) → (l m : VLevel) → Except String (Side Γ (.sort l) (.sort m) (.sort (.succ l)))
  const : (Γ : List VExpr) → (c : Lean.Name) → (ls ms : List VLevel) → (T : VExpr) →
    Except String (Side Γ (.const c ls) (.const c ms) T)
  defeq : (Γ : List VExpr) → (df : VDefEq) → (ls : List VLevel) →
    Except String (Side Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls))
  symm : {Γ : List VExpr} → {a b T : VExpr} → Except String (Side Γ a b T) → Except String (Side Γ b a T)
  trans : {Γ : List VExpr} → {a b c T : VExpr} → Except String (Side Γ a b T) → Except String (Side Γ b c T) →
    Except String (Side Γ a c T)
  app : {Γ : List VExpr} → {f g A B x y : VExpr} → Except String (Side Γ f g (.forallE A B)) →
    Except String (Side Γ x y A) → Except String (Side Γ (.app f x) (.app g y) (B.inst x))
  lam : {Γ : List VExpr} → {A A' b b' T : VExpr} → {u : VLevel} → Except String (Side Γ A A' (.sort u)) →
    Except String (Side (A :: Γ) b b' T) → Except String (Side Γ (.lam A b) (.lam A' b') (.forallE A T))
  pi : {Γ : List VExpr} → {A A' B B' : VExpr} → {u v : VLevel} → Except String (Side Γ A A' (.sort u)) →
    Except String (Side (A :: Γ) B B' (.sort v)) →
    Except String (Side Γ (.forallE A B) (.forallE A' B') (.sort (.imax u v)))
  conv : {Γ : List VExpr} → {A B e e' : VExpr} → {u : VLevel} → Except String (Side Γ A B (.sort u)) →
    Except String (Side Γ e e' A) → Except String (Side Γ e e' B)
  beta : {Γ : List VExpr} → {A b T x : VExpr} → Except String (Side (A :: Γ) b b T) →
    Except String (Side Γ x x A) → Except String (Side Γ (.app (.lam A b) x) (b.inst x) (T.inst x))
  eta : {Γ : List VExpr} → {f A B : VExpr} → Except String (Side Γ f f (.forallE A B)) →
    Except String (Side Γ (.lam A (.app f.lift (.bvar 0))) f (.forallE A B))
  proofIrrel : {Γ : List VExpr} → {P x y : VExpr} → Except String (Side Γ P P (.sort .zero)) →
    Except String (Side Γ x x P) → Except String (Side Γ y y P) → Except String (Side Γ x y P)
  own : {Γ : List VExpr} → {a b T : VExpr} → (address : Nat) → Except String (Side Γ a b T) →
    Except String (Side Γ a b T)

/-! ## The graph walk -/

section Walk

variable (X : Target) (env : VEnv) (U : Nat) (hs : List Mettapedia.Languages.MM0.LeanLogic.Term)

/-- A node: its judgment, its LeanLogic derivation and its side in the target. -/
structure Node (Γ : List VExpr) where
  a : VExpr
  b : VExpr
  ty : VExpr
  cited : Cited env U hs Γ a b ty
  side : Except String (X.Side Γ a b ty)

/-- The derivation and the side of a node, if it states exactly this judgment. -/
def Node.as {Γ : List VExpr} (n : Node X env U hs Γ) (a b ty : VExpr) :
    Option (Cited env U hs Γ a b ty × Except String (X.Side Γ a b ty)) :=
  if h : n.a = a ∧ n.b = b ∧ n.ty = ty then
    match n, h with
    | ⟨_, _, _, c, s⟩, ⟨rfl, rfl, rfl⟩ => some (c, s)
  else none

abbrev Read := ReadGraph (Node X env U hs)

variable (hc : LeanCore.EnvClosed env) (eqs : EquationLookup env)

/-- One node: its LeanLogic derivation as in `DerivationReplay`, and the
target's image of its kind. -/
def image (Γ : List VExpr) (child : (Δ : List VExpr) → Nat → Read X env U hs (Node X env U hs Δ))
    (s : Step) : Read X env U hs (Node X env U hs Γ) := do
  match s with
  | .var i =>
    let some ⟨A, x⟩ := lookupVar Γ i | failure
    return ⟨.bvar i, .bvar i, A, ⟨varD x, allCited_varD x⟩, X.var Γ i A⟩
  | .sortEq l m =>
    let some ⟨w⟩ := proveLevelEquiv U l m | failure
    let d := levelD (env := env) (n := Γ.length) (H := hyps Γ) w.1 w.2.1 w.2.2
    return ⟨.sort l, .sort m, .sort (.succ l), ⟨sortEqD d, allCited_sortEqD (allCited_levelD w.1 w.2.1 w.2.2)⟩,
      X.sortEq Γ l m⟩
  | .const c ls ms =>
    let some ⟨ci, ⟨found⟩⟩ := lookupConst env c | failure
    let some ⟨⟨wf, wf', equiv⟩⟩ := proveLevelsEquiv U ls ms | failure
    if len : ls.length = ci.uvars then
      if lic : declarationApart c ci ∈ hs then
        return ⟨.const c ls, .const c ms, ci.type.instL ls,
          ⟨constD hc found wf wf' len equiv, allCited_constD hc found wf wf' len equiv lic⟩,
          X.const Γ c ls ms (ci.type.instL ls)⟩
      else failure
    else failure
  | .defeq i j ls =>
    let some ⟨df, found⟩ := eqs i j | failure
    let some ⟨wf⟩ := proveLevelsWF U ls | failure
    if len : ls.length = df.uvars then
      if lic : equationApart df ∈ hs then
        return ⟨df.lhs.instL ls, df.rhs.instL ls, df.type.instL ls,
          ⟨extraD hc found wf len, allCited_extraD hc found wf len lic⟩, X.defeq Γ df ls⟩
      else failure
    else failure
  | .symm i =>
    let p ← child Γ i
    return ⟨p.b, p.a, p.ty, ⟨symmD p.cited.val, allCited_symmD p.cited.property⟩, X.symm p.side⟩
  | .trans i j =>
    let p ← child Γ i
    let q ← child Γ j
    let some (qc, qs) := q.as X env U hs p.b q.b p.ty | failure
    return ⟨p.a, q.b, p.ty, ⟨transD p.cited.val qc.val, allCited_transD p.cited.property qc.property⟩,
      X.trans p.side qs⟩
  | .app i j =>
    let f ← child Γ i
    let .forallE A B := f.ty | failure
    let some (fc, fs) := f.as X env U hs f.a f.b (.forallE A B) | failure
    let x ← child Γ j
    let some (xc, xs) := x.as X env U hs x.a x.b A | failure
    return ⟨.app f.a x.a, .app f.b x.b, B.inst x.a, ⟨appD fc.val xc.val, allCited_appD fc.property xc.property⟩,
      X.app fs xs⟩
  | .lam i j =>
    let a ← child Γ i
    let .sort u := a.ty | failure
    let some (ac, asd) := a.as X env U hs a.a a.b (.sort u) | failure
    let b ← child (a.a :: Γ) j
    return ⟨.lam a.a b.a, .lam a.b b.b, .forallE a.a b.ty,
      ⟨lamD ac.val b.cited.val, allCited_lamD ac.property b.cited.property⟩, X.lam asd b.side⟩
  | .pi i j =>
    let a ← child Γ i
    let .sort u := a.ty | failure
    let some (ac, asd) := a.as X env U hs a.a a.b (.sort u) | failure
    let b ← child (a.a :: Γ) j
    let .sort v := b.ty | failure
    let some (bc, bs) := b.as X env U hs b.a b.b (.sort v) | failure
    return ⟨.forallE a.a b.a, .forallE a.b b.b, .sort (.imax u v),
      ⟨piD ac.val bc.val, allCited_piD ac.property bc.property⟩, X.pi asd bs⟩
  | .conv i j =>
    let a ← child Γ i
    let .sort u := a.ty | failure
    let some (ac, asd) := a.as X env U hs a.a a.b (.sort u) | failure
    let b ← child Γ j
    let some (bc, bs) := b.as X env U hs b.a b.b a.a | failure
    return ⟨b.a, b.b, a.b, ⟨convD ac.val bc.val, allCited_convD ac.property bc.property⟩, X.conv asd bs⟩
  | .beta i j =>
    let x ← child Γ j
    let some (xc, xs) := x.as X env U hs x.a x.a x.ty | failure
    let b ← child (x.ty :: Γ) i
    let some (bc, bs) := b.as X env U hs b.a b.a b.ty | failure
    return ⟨.app (.lam x.ty b.a) x.a, b.a.inst x.a, b.ty.inst x.a,
      ⟨betaD bc.val xc.val, allCited_betaD bc.property xc.property⟩, X.beta bs xs⟩
  | .eta i =>
    let f ← child Γ i
    let .forallE A B := f.ty | failure
    let some (fc, fs) := f.as X env U hs f.a f.a (.forallE A B) | failure
    return ⟨.lam A (.app f.a.lift (.bvar 0)), f.a, .forallE A B, ⟨etaD fc.val, allCited_etaD fc.property⟩,
      X.eta fs⟩
  | .proofIrrel i j k =>
    let prop ← child Γ i
    let some (pc, ps) := prop.as X env U hs prop.a prop.a (.sort .zero) | failure
    let x ← child Γ j
    let some (xc, xs) := x.as X env U hs x.a x.a prop.a | failure
    let y ← child Γ k
    let some (yc, ys) := y.as X env U hs y.a y.a prop.a | failure
    return ⟨x.a, y.a, prop.a, ⟨proofIrrelD pc.val xc.val yc.val,
      allCited_proofIrrelD pc.property xc.property yc.property⟩, X.proofIrrel ps xs ys⟩

/-- A node at its address: its image, then the target's own conversion. -/
def step (Γ : List VExpr)
    (child : (Δ : List VExpr) → Nat → Read X env U hs (Node X env U hs Δ)) :
    Nat × Step → Read X env U hs (Node X env U hs Γ)
  | (addr, s) => do
    let n ← image X env U hs hc eqs Γ child s
    return { n with side := X.own addr n.side }

/-- Read the proof graph of one judgment and compile its nodes. -/
def compile (Γ : List VExpr) (dag : Array Step) : Option (Node X env U hs Γ) :=
  readGraph (Node X env U hs) (step X env U hs hc eqs) Γ (dag.mapIdx fun i s => (i, s))

include hc in
/-- The judgment of a node is derivable in LeanLogic, hence lean4lean's typed
equality: the graph walk builds the derivation with the producer's own
constructors. -/
theorem Node.derivable {Γ : List VExpr} (n : Node X env U hs Γ) :
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ n.a n.b n.ty)) ∧
      env.IsDefEq U Γ n.a n.b n.ty := by
  have src : LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ n.a n.b n.ty)) :=
    ⟨leanRows, LeanLogicSource.rules_read, ⟨n.cited.val⟩⟩
  exact ⟨src, (LeanLogicSource.derivable_iff env U hc Γ n.a n.b n.ty).mp src⟩

/-- A compiled judgment that matches the expected one is derivable. -/
theorem compile_sound {Γ : List VExpr} {dag : Array Step} {n : Node X env U hs Γ} {a b T : VExpr}
    {c : Cited env U hs Γ a b T} {s : Except String (X.Side Γ a b T)}
    (_ : compile X env U hs hc eqs Γ dag = some n) (h : n.as X env U hs a b T = some (c, s)) :
    env.IsDefEq U Γ a b T := by
  unfold Node.as at h
  split at h
  · rename_i e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact (Node.derivable X env U hs hc n).2
  · contradiction

end Walk


/-! ## Law maps

A printing target proves the reading of a judgment `Γ ⊢ a ≡ b : T` twice: its
membership `a ∈ T` and its equation `a = b`, both under the membership
hypotheses of the context's locals. A law map gives, for each node kind, one
image for each, as a law of the target library applied to arguments that the
node supplies. -/

/-- A term of a node: of its conclusion, of a premise, or a part of one. -/
inductive Part where
  | left | right | type
  | premLeft (i : Nat) | premRight (i : Nat) | premType (i : Nat)
  /-- The function and the argument of an application. -/
  | fn (p : Part) | arg (p : Part)
  /-- The domain and the body of an abstraction or a product. -/
  | dom (p : Part) | body (p : Part)
  deriving DecidableEq, Repr, Inhabited

/-- An argument of a law. -/
inductive Arg where
  /-- The reading of a term of the node's context. -/
  | read (p : Part)
  /-- The body of a binder as a function of its local. -/
  | readBody (p : Part)
  /-- The reading of the level of a sort, its proof of being a level, and the
  equation of the levels of two sorts. -/
  | level (p : Part) | levelNat (p : Part) | levelEq (p q : Part)
  /-- The membership and the equation of a premise. -/
  | mem (i : Nat) | eqn (i : Nat)
  /-- The same for a premise under a new local, abstracted over it and its hypothesis. -/
  | memUnder (i : Nat) | eqnUnder (i : Nat)
  /-- The membership hypothesis of the node's local. -/
  | hypothesis
  /-- The typing and the unfolding theorem of the constant at a part, at its levels. -/
  | typing (p : Part) | unfolding (p : Part)
  /-- A term of the target library. -/
  | const (name : String)
  /-- A law of the target library applied to arguments: its binders and hypotheses in order. -/
  | law (name : String) (args : List Arg)
  /-- `same` when the target's conversion identifies the two parts, `other` otherwise. -/
  | byConv (p q : Part) (same other : Arg)
  deriving Repr, Inhabited

/-- The two images of a node kind. -/
structure Image where
  mem : Arg
  eqn : Arg
  deriving Repr, Inhabited

/-- A law map: the images of the thirteen kinds, and the equation of two sides
that the target's conversion identifies (`refl`, over the part `left`). -/
structure LawMap where
  images : Kind → Image
  refl : Arg

/-! ## Printed proofs -/

/-- The statement of a proof: a membership or an equation, under the
membership hypotheses of the context's locals (their domains, outermost first). -/
inductive Stmt (Tm : Type) where
  | mem (ctx : List Tm) (a T : Tm)
  | eqn (ctx : List Tm) (a b : Tm)
  deriving Repr, Inhabited

/-- Proofs of a printing target. A proof marked with a key may be stated once as
a claim, quantified over the context's locals, and applied to them at each use. -/
inductive Proof (Tm : Type) where
  | name (n : String)
  | hyp (k : Nat)
  | apply (f : Proof Tm) (args : List (Tm ⊕ Proof Tm))
  | under (k : Nat) (body : Proof Tm)
  | share (key : Nat) (stmt : Thunk (Except String (Stmt Tm))) (body : Proof Tm)

instance {Tm : Type} : Inhabited (Proof Tm) := ⟨.name ""⟩

/-- What a printing target supplies: its terms, the reading of Lean terms at a
depth (a binder at depth `d` binds local `d`), the reading of levels with their
proofs, the target's conversion (a sound approximation: terms it identifies must
be convertible for the target's checkers), the terms of its library, and the
typing and unfolding theorems of Lean constants. -/
structure Printer where
  Tm : Type
  read : Nat → VExpr → Except String Tm
  /-- The body of a binder whose local is `d`, as a function of that local. -/
  readBody : Nat → VExpr → Except String Tm
  level : VLevel → Except String Tm
  levelNat : VLevel → Except String (Proof Tm)
  levelEq : VLevel → VLevel → Except String (Proof Tm)
  conv : Tm → Tm → Bool
  const : String → Tm
  typing : Lean.Name → List VLevel → Except String (Proof Tm)
  unfolding : Lean.Name → List VLevel → Except String (Proof Tm)

/-- A judgment's printed side: the readings of its context, sides and type, and
its proofs, built on demand: membership, equation, and reflexivity. -/
structure PSide (Tm : Type) where
  depth : Nat
  ctx : Thunk (Except String (List Tm))
  a : Tm
  b : Tm
  T : Tm
  mem : Thunk (Except String (Proof Tm))
  eqn : Thunk (Except String (Proof Tm))
  refl : Thunk (Except String (Proof Tm))

/-- A judgment of a node. -/
structure Judg where
  Γ : List VExpr
  a : VExpr
  b : VExpr
  T : VExpr

/-- A premise: its judgment and its side. -/
structure Prem (Tm : Type) where
  j : Judg
  side : Except String (PSide Tm)

section Laws

variable (P : Printer) (M : LawMap)

/-- The readings of a context's domains, outermost first. -/
def readCtx : List VExpr → Except String (List P.Tm)
  | [] => .ok []
  | A :: Γ => do return (← readCtx Γ) ++ [← P.read Γ.length A]

/-- A premise of a node. -/
def premAt (prems : Array (Prem P.Tm)) (i : Nat) : Except String (Prem P.Tm) :=
  match prems[i]? with
  | some f => .ok f
  | none => .error s!"an image cites premise {i} of a node without it"

/-- A term at a part of a node, with its depth. -/
def part (j : Judg) (prems : Array (Prem P.Tm)) : Part → Except String (Nat × VExpr)
  | .left => .ok (j.Γ.length, j.a)
  | .right => .ok (j.Γ.length, j.b)
  | .type => .ok (j.Γ.length, j.T)
  | .premLeft i => do let f ← premAt P prems i; return (f.j.Γ.length, f.j.a)
  | .premRight i => do let f ← premAt P prems i; return (f.j.Γ.length, f.j.b)
  | .premType i => do let f ← premAt P prems i; return (f.j.Γ.length, f.j.T)
  | .fn p => do
    match ← part j prems p with
    | (d, .app f _) => return (d, f)
    | _ => throw "an image reads the function of a term that is not an application"
  | .arg p => do
    match ← part j prems p with
    | (d, .app _ a) => return (d, a)
    | _ => throw "an image reads the argument of a term that is not an application"
  | .dom p => do
    match ← part j prems p with
    | (d, .lam A _) | (d, .forallE A _) => return (d, A)
    | _ => throw "an image reads the domain of a term that is not a binder"
  | .body p => do
    match ← part j prems p with
    | (d, .lam _ b) | (d, .forallE _ b) => return (d + 1, b)
    | _ => throw "an image reads the body of a term that is not a binder"

/-- The level of a sort at a part. -/
def sortLevel (j : Judg) (prems : Array (Prem P.Tm)) (p : Part) : Except String VLevel := do
  match ← part P j prems p with
  | (_, .sort l) => return l
  | _ => throw "an image reads the level of a term that is not a sort"

/-- The constant at a part, with its levels. -/
def constAt (j : Judg) (prems : Array (Prem P.Tm)) (p : Part) : Except String (Lean.Name × List VLevel) := do
  match ← part P j prems p with
  | (_, .const c ls) => return (c, ls)
  | _ => throw "an image cites the theorem of a term that is not a constant"

/-- The side of a premise. -/
def premSide (prems : Array (Prem P.Tm)) (i : Nat) : Except String (PSide P.Tm) := do
  (← premAt P prems i).side

/-- A proof, or an explanation. -/
def asProof : P.Tm ⊕ Proof P.Tm → Except String (Proof P.Tm)
  | .inr p => .ok p
  | .inl _ => .error "an image gives a term where a proof is expected"

mutual
/-- A law argument of a node: a term or a proof. -/
def eval (j : Judg) (prems : Array (Prem P.Tm)) : Arg → Except String (P.Tm ⊕ Proof P.Tm)
  | .read p => do
    let (d, e) ← part P j prems p
    unless d = j.Γ.length do throw "an image reads a term outside the node's context"
    return .inl (← P.read d e)
  | .readBody p => do
    let (d, e) ← part P j prems p
    unless d = j.Γ.length + 1 do throw "an image reads a binder body at another depth"
    return .inl (← P.readBody j.Γ.length e)
  | .level p => do return .inl (← P.level (← sortLevel P j prems p))
  | .levelNat p => do return .inr (← P.levelNat (← sortLevel P j prems p))
  | .levelEq p q => do return .inr (← P.levelEq (← sortLevel P j prems p) (← sortLevel P j prems q))
  | .mem i => do return .inr (← (← premSide P prems i).mem.get)
  | .eqn i => do return .inr (← (← premSide P prems i).eqn.get)
  | .memUnder i => do
    let s ← premSide P prems i
    unless s.depth = j.Γ.length + 1 do throw "an image abstracts a premise without a new local"
    return .inr (.under j.Γ.length (← s.mem.get))
  | .eqnUnder i => do
    let s ← premSide P prems i
    unless s.depth = j.Γ.length + 1 do throw "an image abstracts a premise without a new local"
    return .inr (.under j.Γ.length (← s.eqn.get))
  | .hypothesis => do
    match j.a with
    | .bvar i =>
      if i < j.Γ.length then return .inr (.hyp (j.Γ.length - 1 - i))
      else throw "a variable outside its context"
    | _ => throw "the hypothesis of a term that is not a variable"
  | .typing p => do let (c, ls) ← constAt P j prems p; return .inr (← P.typing c ls)
  | .unfolding p => do let (c, ls) ← constAt P j prems p; return .inr (← P.unfolding c ls)
  | .const n => .ok (.inl (P.const n))
  | .law n args => do return .inr (.apply (.name n) (← evalList j prems args))
  | .byConv p q same other => do
    let (d, x) ← part P j prems p
    let (d', y) ← part P j prems q
    if d = d' && P.conv (← P.read d x) (← P.read d' y) then eval j prems same else eval j prems other
/-- The arguments of a law, in order. -/
def evalList (j : Judg) (prems : Array (Prem P.Tm)) : List Arg → Except String (List (P.Tm ⊕ Proof P.Tm))
  | [] => .ok []
  | a :: as => do return (← eval j prems a) :: (← evalList j prems as)
end

/-- An image of a node, as a proof. -/
def proof (j : Judg) (prems : Array (Prem P.Tm)) (a : Arg) : Except String (Proof P.Tm) := do
  asProof P (← eval P j prems a)

/-- The side of a node of kind `k`: its readings now, its proofs on demand. -/
def interpret (k : Kind) (j : Judg) (prems : Array (Prem P.Tm)) : Except String (PSide P.Tm) := do
  let d := j.Γ.length
  let a ← P.read d j.a
  let b ← P.read d j.b
  let T ← P.read d j.T
  let img := M.images k
  return { depth := d, ctx := Thunk.mk fun _ => readCtx P j.Γ, a, b, T
           mem := Thunk.mk fun _ => proof P j prems img.mem
           eqn := Thunk.mk fun _ => proof P j prems img.eqn
           refl := Thunk.mk fun _ => proof P j prems M.refl }

/-- The target's own conversion at a node: an equation whose sides the target
identifies is reflexivity, whatever inferences the kernel used; the node's
other proofs carry its key (two per address: membership and equation). -/
def own (addr : Nat) (s : Except String (PSide P.Tm)) : Except String (PSide P.Tm) := do
  let sd ← s
  let mark (key : Nat) (stmt : List P.Tm → Stmt P.Tm) (p : Thunk (Except String (Proof P.Tm))) :
      Thunk (Except String (Proof P.Tm)) :=
    Thunk.mk fun _ => do
      let body ← p.get
      return .share key (Thunk.mk fun _ => do return stmt (← sd.ctx.get)) body
  let eqn := if P.conv sd.a sd.b then sd.refl else mark (2 * addr + 1) (fun ctx => .eqn ctx sd.a sd.b) sd.eqn
  return { sd with mem := mark (2 * addr) (fun ctx => .mem ctx sd.a sd.T) sd.mem, eqn }

/-- The target of a law map and a printer. -/
def LawMap.target : Target where
  Side _ _ _ _ := PSide P.Tm
  var Γ i A := interpret P M .var ⟨Γ, .bvar i, .bvar i, A⟩ #[]
  sortEq Γ l m := interpret P M .sortEq ⟨Γ, .sort l, .sort m, .sort (.succ l)⟩ #[]
  const Γ c ls ms T := interpret P M .const ⟨Γ, .const c ls, .const c ms, T⟩ #[]
  defeq Γ df ls := interpret P M .defeq ⟨Γ, df.lhs.instL ls, df.rhs.instL ls, df.type.instL ls⟩ #[]
  symm := @fun Γ a b T p => interpret P M .symm ⟨Γ, b, a, T⟩ #[⟨⟨Γ, a, b, T⟩, p⟩]
  trans := @fun Γ a b c T p q => interpret P M .trans ⟨Γ, a, c, T⟩ #[⟨⟨Γ, a, b, T⟩, p⟩, ⟨⟨Γ, b, c, T⟩, q⟩]
  app := @fun Γ f g A B x y p q => interpret P M .app ⟨Γ, .app f x, .app g y, B.inst x⟩
    #[⟨⟨Γ, f, g, .forallE A B⟩, p⟩, ⟨⟨Γ, x, y, A⟩, q⟩]
  lam := @fun Γ A A' b b' T u p q => interpret P M .lam ⟨Γ, .lam A b, .lam A' b', .forallE A T⟩
    #[⟨⟨Γ, A, A', .sort u⟩, p⟩, ⟨⟨A :: Γ, b, b', T⟩, q⟩]
  pi := @fun Γ A A' B B' u v p q => interpret P M .pi ⟨Γ, .forallE A B, .forallE A' B', .sort (.imax u v)⟩
    #[⟨⟨Γ, A, A', .sort u⟩, p⟩, ⟨⟨A :: Γ, B, B', .sort v⟩, q⟩]
  conv := @fun Γ A B e e' u p q => interpret P M .conv ⟨Γ, e, e', B⟩
    #[⟨⟨Γ, A, B, .sort u⟩, p⟩, ⟨⟨Γ, e, e', A⟩, q⟩]
  beta := @fun Γ A b T x p q => interpret P M .beta ⟨Γ, .app (.lam A b) x, b.inst x, T.inst x⟩
    #[⟨⟨A :: Γ, b, b, T⟩, p⟩, ⟨⟨Γ, x, x, A⟩, q⟩]
  eta := @fun Γ f A B p => interpret P M .eta ⟨Γ, .lam A (.app f.lift (.bvar 0)), f, .forallE A B⟩
    #[⟨⟨Γ, f, f, .forallE A B⟩, p⟩]
  proofIrrel := @fun Γ Q x y p q r => interpret P M .proofIrrel ⟨Γ, x, y, Q⟩
    #[⟨⟨Γ, Q, Q, .sort .zero⟩, p⟩, ⟨⟨Γ, x, x, Q⟩, q⟩, ⟨⟨Γ, y, y, Q⟩, r⟩]
  own := @fun _ _ _ _ addr s => own P addr s

end Laws

end Mettapedia.Validation.Lean.LawCompile
