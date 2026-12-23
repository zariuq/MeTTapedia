module

public import Mettapedia.Languages.Micromath.Templates
public import Std.Data.HashMap

/-!
# Laws and evaluation facts from a kernel state

A kernel state after a dump and a proof of laws is a table of facts. This
file finds in it the facts that law instances use, each by an exact claim:

* the pairing axioms, at any pair (`Base.kit`);
* constancy of the named constants: `ctxId` and `false` from their axioms,
  `false` through the involution of `not`, and every other constant through its
  definition (`Base.constOfDef`);
* a proved law `true = s`, where the definitions of `s` unfold to the expected
  template (`Base.lawFact`), and the equation `l = r` from a proved `eq(l,r)`
  (`Base.eqElim`).

Every search returns `none` rather than assuming a fact. The derivations are
`TDeriv`s over the facts, so they are checked by construction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.Setup

open Terms Term Templates

/-- The facts of a kernel state, with the definitions it contains. -/
structure Base where
  /-- The fact in each theorem slot. -/
  slots : Array Claim
  /-- The slot of the first fact equal to each claim, keyed by its four symbols. -/
  index : Std.HashMap (Symbol × Symbol × Symbol × Symbol) Nat
  /-- The slot of the definition of each defined symbol. -/
  defs : Std.HashMap Symbol Nat

namespace Base

variable (B : Base)

/-- The facts, by slot. -/
def facts : Facts := fun i => B.slots[i]?

/-- A derivation of a fact present in the state. -/
def fact? (c : Claim) : Option (TDeriv B.facts (TClaim.ofClaim c)) :=
  match B.index[(c.out, c.f, c.x, c.y)]? with
  | none => none
  | some i => if h : B.slots[i]? = some c then some (.fact i h) else none

/-- The definition `s = f(x,y)` of a defined symbol. -/
def definition? (s : Symbol) : Option ((c : Claim) × TDeriv B.facts (TClaim.ofClaim ⟨s, c.f, c.x, c.y⟩)) :=
  match B.defs[s]? with
  | none => none
  | some i =>
    match h : B.slots[i]? with
    | some c =>
      if hs : c.out = s then
        have e : B.facts i = some ⟨s, c.f, c.x, c.y⟩ := by
          change B.slots[i]? = _
          rw [h, ← hs]
        some ⟨c, .fact i e⟩
      else none
    | none => none

/-- Unfold a symbol along its definitions until it is the expected term. An
operation position must already be the expected symbol. -/
def unfoldTo : (fuel : Nat) → (s : Symbol) → (t : Term) → Option (TDeriv B.facts (eqn (.sym s) t))
  | _, s, .sym s' => if h : s = s' then some (h ▸ .refl (.sym s)) else none
  | 0, _, .node _ _ _ => none
  | fuel+1, s, .node (.sym f) tx ty => do
    let ⟨c, d⟩ ← B.definition? s
    if hf : c.f = f then
      let ex ← unfoldTo fuel c.x tx
      let ey ← unfoldTo fuel c.y ty
      let d' : TDeriv B.facts ⟨.sym s, .sym f, .sym c.x, .sym c.y⟩ := hf ▸ d
      some ((TDeriv.appToEqn d').trans (TDeriv.congr (.sym f) ex ey))
    else none
  | _, _, .node _ _ _ => none

/-! ## Constancy -/

/-- From `c = c(X,X)` and `c = c(Y,Y)`, `c = c(x,y)` at any `x`, `y`. A law instance evaluates the
constants of its law at `y = Y`, where one step is enough. -/
def constOfLaws {c : Term} (a : TDeriv B.facts ⟨c, c, X, X⟩) (b : TDeriv B.facts ⟨c, c, Y, Y⟩)
    (x y : Term) : TDeriv B.facts ⟨c, c, x, y⟩ :=
  let atY (x : Term) : TDeriv B.facts ⟨c, c, x, Y⟩ :=
    .sub2 b (.proj2 x Y) (.proj2 x Y) b ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  if h : y = Y then h ▸ atY x
  else
    let atBoth : TDeriv B.facts ⟨c, c, y, y⟩ :=
      .sub1 a (.proj1 y Y) (.proj1 y Y) (atY y) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    .sub2 b (.proj2 x y) (.proj2 x y) atBoth ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A constant defined as `f(u,v)` from constants `u` and `v`. -/
def constOfDef {c f u v : Term} (d : TDeriv B.facts ⟨c, f, u, v⟩)
    (cu : ∀ x y, TDeriv B.facts ⟨u, u, x, y⟩) (cv : ∀ x y, TDeriv B.facts ⟨v, v, x, y⟩) :
    (x y : Term) → TDeriv B.facts ⟨c, c, x, y⟩ :=
  let at_ (x y : Term) : TDeriv B.facts ⟨c, c, x, y⟩ := .sub2 d (cu x y) (cv x y) d ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  B.constOfLaws (at_ X X) (at_ Y Y)

/-- The symbols of the dump that the constancy facts mention. -/
structure KernelSyms where
  not_ : Symbol
  and_ : Symbol
  false_ : Symbol
  upair : Symbol
  ite : Symbol

/-- `not` does not depend on its second argument, from the involution
axiom `X = not(not, not)`. -/
def notUnary (n : Symbol) (inv : TDeriv B.facts (TClaim.ofClaim ⟨0, n, n, n⟩)) :
    TDeriv B.facts ⟨.sym n, .sym n, X, X⟩ :=
  let nn : Term := .node (.sym n) (.sym n) (.sym n)
  let ex : TDeriv B.facts (eqn X nn) := inv.appToEqn
  let atNot : TDeriv B.facts ⟨.sym n, .sym n, nn, nn⟩ :=
    .sub1 inv (.define (.sym n) (.sym n) (.sym n)) (.define (.sym n) (.sym n) (.sym n))
      (.proj1 (.sym n) (.sym n)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  .sub1 atNot ex ex (.refl (.sym n)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- `false = false(X,X)`, from its definition `false = and(not, X)`. -/
def falseFirst (n a f : Symbol) (unaryNot : TDeriv B.facts ⟨.sym n, .sym n, X, X⟩)
    (d : TDeriv B.facts (TClaim.ofClaim ⟨f, a, n, 0⟩)) : TDeriv B.facts ⟨.sym f, .sym f, X, X⟩ :=
  .sub2 d unaryNot (.proj1 X X) d ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The evaluation facts of a dump: pairing and constancy. -/
def kit (V : Vocab) (S : KernelSyms) : Option (Kit B.facts) := do
  let pair := V.op .pair
  let pairFst ← B.fact? ⟨0, V.p0, pair, pair⟩
  let pairSnd ← B.fact? ⟨1, V.p1, pair, pair⟩
  let idA ← B.fact? ⟨V.cst .ctxId, V.cst .ctxId, 0, 0⟩
  let idB ← B.fact? ⟨V.cst .ctxId, V.cst .ctxId, 1, 1⟩
  let inv ← B.fact? ⟨0, S.not_, S.not_, S.not_⟩
  let falseDef ← B.fact? ⟨S.false_, S.and_, S.not_, 0⟩
  let falseB ← B.fact? ⟨S.false_, S.false_, 1, 1⟩
  let trueDef ← B.fact? ⟨V.cst .truth, S.not_, S.false_, S.false_⟩
  let twoDef ← B.fact? ⟨V.cst .two, S.upair, S.false_, V.cst .truth⟩
  let bvDef ← B.fact? ⟨V.cst .bvar0, V.p0, V.cst .ctxId, V.cst .ctxId⟩
  let tailDef ← B.fact? ⟨V.cst .ctxTail, V.p1, V.cst .ctxId, V.cst .ctxId⟩
  let cId := B.constOfLaws idA idB
  let cFalse := B.constOfLaws (B.falseFirst S.not_ S.and_ S.false_ (B.notUnary S.not_ inv) falseDef) falseB
  let cTrue := B.constOfDef trueDef cFalse cFalse
  let ⟨hf⟩ ← if h : V.cst .falsity = S.false_ then some (PLift.up h) else none
  let const : ∀ (k : KConst) (x y : Term), TDeriv B.facts ⟨V.c k, V.c k, x, y⟩
    | .truth => cTrue
    | .two => B.constOfDef twoDef cFalse cTrue
    | .bvar0 => B.constOfDef bvDef cId cId
    | .ctxId => cId
    | .ctxTail => B.constOfDef tailDef cId cId
    | .falsity => fun x y => by simp only [Vocab.c, hf]; exact cFalse x y
  let fstAt (a b : Term) : TDeriv B.facts ⟨a, .sym V.p0, V.bin .pair a b, V.bin .pair a b⟩ :=
    .sub1 pairFst (.define (.sym pair) a b) (.define (.sym pair) a b) (.proj1 a b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let sndAt (a b : Term) : TDeriv B.facts ⟨b, .sym V.p1, V.bin .pair a b, V.bin .pair a b⟩ :=
    .sub1 pairSnd (.define (.sym pair) a b) (.define (.sym pair) a b) (.proj2 a b)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  return ⟨V, fstAt, sndAt, const⟩

/-! ## Laws -/

/-- A proved law: a fact `true = s` whose definitions unfold to the template. -/
def lawFact (K : Kit B.facts) (L : Law) (candidates : List Symbol) :
    Option (TDeriv B.facts (eqn K.V.T (L.formal K.V))) :=
  candidates.firstM fun s => do
    let truth ← B.fact? ⟨K.V.cst .truth, s, 0, 1⟩
    let e ← B.unfoldTo 4096 s (L.formal K.V)
    return truth.trans e

/-- The equation `l = r` from a proved truth `true = eq(l,r)`. The kernel axioms
used are elimination of `eq` through `ite`, the true branch of `ite`, and that
`p0` is unary. -/
def eqElim (K : Kit B.facts) (S : KernelSyms) {l r : Term}
    (h : TDeriv B.facts (eqn K.V.T (K.V.bin .eq l r))) : Option (TDeriv B.facts (eqn l r)) := do
  let eqS := K.V.op .eq
  let pair := K.V.op .pair
  let elim ← B.fact? ⟨1, S.ite, eqS, pair⟩
  let trueBranch ← B.fact? ⟨K.V.p0, S.ite, K.V.cst .truth, 0⟩
  let p0Unary ← B.fact? ⟨K.V.p0, K.V.p0, 0, 0⟩
  let w := K.V.bin .pair l r
  -- r = ite(eq(l,r), pair(l,r))
  let i1 : TDeriv B.facts ⟨r, .sym S.ite, K.V.bin .eq l r, w⟩ :=
    .sub1 elim (.define (.sym eqS) l r) (.define (.sym pair) l r) (.proj2 l r) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  -- r = ite(true, pair(l,r))
  let i2 : TDeriv B.facts ⟨r, .sym S.ite, K.V.T, w⟩ :=
    .sub1 i1 h (.refl w) (.refl r) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  -- p0(w,Y) = ite(true, w)
  let i3 : TDeriv B.facts ⟨.node (.sym K.V.p0) w Y, .sym S.ite, K.V.T, w⟩ :=
    .sub1 trueBranch (K.const .truth w Y) (.proj1 w Y) (.define (.sym K.V.p0) w Y)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  -- r = p0(w,Y)
  let i4 : TDeriv B.facts (eqn r (.node (.sym K.V.p0) w Y)) :=
    .sub2 i3 (.refl K.V.T) (.refl w) i2 ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  -- p0(w,Y) = p0(w,w)
  let i5 : TDeriv B.facts ⟨.node (.sym K.V.p0) w Y, .sym K.V.p0, w, w⟩ :=
    .sub1 p0Unary (.proj1 w Y) (.proj1 w Y) (.define (.sym K.V.p0) w Y) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  -- p0(w,Y) = l
  let i6 : TDeriv B.facts (eqn (.node (.sym K.V.p0) w Y) l) :=
    .sub2 (K.fstAt l r) (.refl w) (.refl w) i5 ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  return (i4.trans i6).symm

end Base

end Mettapedia.Languages.Micromath.Setup
