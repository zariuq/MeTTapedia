module

public import Mettapedia.Languages.Micromath.Terms

/-!
# Proved laws and their instances

A law is a fact `true = law(X,Y)` whose statement is a template: named
constants and operations over parameters. Parameters are packed into `X` as a
binary tree of pairs, and a parameter is a path into that tree, reached from
`X` by the projections along the path. The C prover that proves each law once
(`MettaKernel/Curriculum/Micromath/LeanModel/lean-laws.c`) uses the same
packing.

An instance replaces `X` by the packed arguments and evaluates the statement
there (`Kit.evalAt`). The evaluation proof follows the template, so the
instance has exactly the instantiated statement as its type. Projections of
pairs reduce by the pairing axioms. Constants evaluate to themselves by their
constancy laws, which `Kit` carries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.Templates

open Terms Term

/-- Constants that occur in law statements. `falsity` is the empty set: the
proof of every proposition, and the empty type. -/
inductive KConst where
  | truth | two | bvar0 | ctxId | ctxTail | falsity
  deriving DecidableEq, Repr

/-- Operations that occur in law statements. A unary operation takes its
argument twice. `trunc`, `sum` and `sigma` are the menagerie of inductive
types: truncation, sum and dependent pair. The level operations are those of
the natural numbers (`nat` is the predicate, `pred` the union of the members)
and `imax`; `sortOf` is the sort at a level, and `chain` bounds the levels whose
sort lies in the next sort. -/
inductive KOp where
  | imp | and | eq | mem | lift | all | comp | pair | lett | round | app | lam | pi | next
  | trunc | sum | sigma
  | not | nat | succ | join | pred | subset | imax | sortOf | chain
  deriving DecidableEq, Repr

/-- The symbols of one dump for the named constants and operations. -/
structure Vocab where
  cst : KConst → Symbol
  op : KOp → Symbol
  p0 : Symbol
  p1 : Symbol
  /-- Whether the dump defines the next universe (`op .next`); a foundation
  without universes has no sort above Prop. -/
  universes : Bool
  /-- Whether the dump defines the menagerie (`op .trunc`, `.sum`, `.sigma`),
  which a dump defines when its questions mention an inductive type. -/
  menagerie : Bool
  /-- Whether the dump defines the level operations (`op .imax` and the
  natural numbers), which a dump defines when its questions mention a level. -/
  levels : Bool
  /-- Whether the dump also defines the sort at a level and the chain
  (`op .sortOf`, `.chain`), which need the universe axioms. -/
  sorts : Bool

namespace Vocab
variable (V : Vocab)
/-- A binary operation applied to two terms. -/
abbrev bin (f : KOp) (a b : Term) : Term := .node (.sym (V.op f)) a b
/-- A unary operation, applied with its argument twice. -/
abbrev un (f : KOp) (a : Term) : Term := .node (.sym (V.op f)) a a
/-- A named constant. -/
abbrev c (k : KConst) : Term := .sym (V.cst k)
/-- `true`. -/
abbrev T : Term := V.c .truth
end Vocab

/-- The shape of a packed argument tree. -/
inductive Shape where
  | leaf
  | split (l r : Shape)
  deriving DecidableEq, Repr

/-- A parameter: a path to a leaf of a shape. -/
inductive Path : Shape → Type where
  | here : Path .leaf
  | left {l r : Shape} : Path l → Path (.split l r)
  | right {l r : Shape} : Path r → Path (.split l r)

/-- Packed arguments of a shape. -/
inductive Args : Shape → Type where
  | leaf (t : Term) : Args .leaf
  | split {l r : Shape} : Args l → Args r → Args (.split l r)

namespace Shape

/-- The balanced shape of `n` parameters, split at `n/2` as in the C prover. -/
def balanced : (fuel n : Nat) → Shape
  | 0, _ => .leaf
  | fuel+1, n => if n ≤ 1 then .leaf else .split (balanced fuel (n / 2)) (balanced fuel (n - n / 2))

/-- The balanced shape of `n` parameters. -/
abbrev ofSize (n : Nat) : Shape := balanced n n

/-- The leaves of a shape, left to right. -/
def paths : (s : Shape) → List (Path s)
  | .leaf => [.here]
  | .split l r => (paths l).map .left ++ (paths r).map .right

/-- The leftmost leaf. -/
def first : (s : Shape) → Path s
  | .leaf => .here
  | .split l _ => .left (first l)

end Shape

instance (s : Shape) : Inhabited (Path s) := ⟨s.first⟩

/-- The projection chain from a root along a path: the formal parameter. -/
def chain (V : Vocab) (rt : Term) : {s : Shape} → Path s → Term
  | _, .here => rt
  | _, .left p => chain V (.node (.sym V.p0) rt rt) p
  | _, .right p => chain V (.node (.sym V.p1) rt rt) p

namespace Args

/-- The packed term: nested pairs. -/
def packed (V : Vocab) : {s : Shape} → Args s → Term
  | _, .leaf t => t
  | _, .split a b => V.bin .pair (packed V a) (packed V b)

/-- The argument at a leaf. -/
def get : {s : Shape} → Args s → Path s → Term
  | _, .leaf t, .here => t
  | _, .split a _, .left p => get a p
  | _, .split _ b, .right p => get b p

/-- Fill a shape from a list, left to right. Missing entries are `X`. -/
def fill : (s : Shape) → List Term → Args s × List Term
  | .leaf, t :: ts => (.leaf t, ts)
  | .leaf, [] => (.leaf X, [])
  | .split l r, ts =>
    let (a, rest) := fill l ts
    let (b, rest') := fill r rest
    (.split a b, rest')

/-- Arguments of the balanced shape of `n`, from a list. -/
abbrev ofList (n : Nat) (ts : List Term) : Args (Shape.ofSize n) := (fill (Shape.ofSize n) ts).1

end Args

/-- A law statement over the parameters of a shape. -/
inductive Tmpl (s : Shape) where
  | param (p : Path s)
  | const (c : KConst)
  | op (f : KOp) (a b : Tmpl s)

namespace Tmpl

variable {s : Shape}

/-- The statement, given the term of each parameter. -/
def toTerm (V : Vocab) (ρ : Path s → Term) : Tmpl s → Term
  | .param p => ρ p
  | .const c => V.c c
  | .op f a b => V.bin f (toTerm V ρ a) (toTerm V ρ b)

/-- A unary operation in a template. -/
abbrev un (f : KOp) (a : Tmpl s) : Tmpl s := .op f a a

end Tmpl

/-- Parameter `i` of the balanced shape of `n`. -/
abbrev P (n i : Nat) : Tmpl (Shape.ofSize n) := .param ((Shape.ofSize n).paths.getD i default)

/-- A proved law: its name in the C library, its number of parameters and its
statement. -/
structure Law where
  name : String
  arity : Nat
  stmt : Tmpl (Shape.ofSize arity)

/-- The statement of a law over its formal parameters, the projections of `X`. -/
abbrev Law.formal (V : Vocab) (L : Law) : Term := L.stmt.toTerm V (chain V X)

/-- The statement of a law at a list of arguments. -/
abbrev Law.at (V : Vocab) (L : Law) (ts : List Term) : Term :=
  L.stmt.toTerm V (Args.ofList L.arity ts).get

/-! ## Evaluating a template -/

/-- The facts that evaluating a template needs: the two pairing axioms at any
pair, and the constancy of each named constant. -/
structure Kit (base : Facts) where
  V : Vocab
  fstAt : ∀ a b, TDeriv base ⟨a, .sym V.p0, V.bin .pair a b, V.bin .pair a b⟩
  sndAt : ∀ a b, TDeriv base ⟨b, .sym V.p1, V.bin .pair a b, V.bin .pair a b⟩
  const : ∀ (k : KConst) (x y : Term), TDeriv base ⟨V.c k, V.c k, x, y⟩

namespace Kit

variable {base : Facts} (K : Kit base)

/-- Every leaf of the packed arguments `A` is the value of its projection
chain, given the value of the root. -/
def params {x y : Term} : {s : Shape} → (A : Args s) → (rt : Term) →
    TDeriv base ⟨A.packed K.V, rt, x, y⟩ → (p : Path s) → TDeriv base ⟨A.get p, chain K.V rt p, x, y⟩
  | _, .leaf _, _, ev, .here => ev
  | _, .split a b, rt, ev, .left p =>
    params a (.node (.sym K.V.p0) rt rt)
      (.sub2 (.define (.sym K.V.p0) rt rt) ev ev (K.fstAt (a.packed K.V) (b.packed K.V))
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) p
  | _, .split a b, rt, ev, .right p =>
    params b (.node (.sym K.V.p1) rt rt)
      (.sub2 (.define (.sym K.V.p1) rt rt) ev ev (K.sndAt (a.packed K.V) (b.packed K.V))
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) p

/-- A template at the packed arguments equals the template at the arguments. -/
def evalAt {s : Shape} (A : Args s) : (t : Tmpl s) →
    TDeriv base ⟨t.toTerm K.V A.get, t.toTerm K.V (chain K.V X), A.packed K.V, Y⟩
  | .param p => K.params A X (.proj1 (A.packed K.V) Y) p
  | .const k => K.const k (A.packed K.V) Y
  | .op f a b =>
    .sub2 (.define (.sym (K.V.op f)) (a.toTerm K.V (chain K.V X)) (b.toTerm K.V (chain K.V X)))
      (evalAt A a) (evalAt A b)
      (.define (.sym (K.V.op f)) (a.toTerm K.V A.get) (b.toTerm K.V A.get)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A proved truth law holds at any arguments. -/
def truthAt {L : Law} (law : TDeriv base (eqn K.V.T (L.formal K.V))) (A : Args (Shape.ofSize L.arity)) :
    TDeriv base (eqn K.V.T (L.stmt.toTerm K.V A.get)) :=
  let x := A.packed K.V
  let spec : TDeriv base ⟨K.V.T, L.formal K.V, x, Y⟩ :=
    .sub1 law (.proj1 x Y) (.proj2 x Y) (K.const .truth x Y) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  .sub2 (K.evalAt A L.stmt) (.refl x) (.refl Y) spec ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A proved equation between templates holds at any arguments. -/
def eqnAt {s : Shape} {l r : Tmpl s}
    (law : TDeriv base (eqn (l.toTerm K.V (chain K.V X)) (r.toTerm K.V (chain K.V X)))) (A : Args s) :
    TDeriv base (eqn (l.toTerm K.V A.get) (r.toTerm K.V A.get)) :=
  let x := A.packed K.V
  let s1 : TDeriv base ⟨l.toTerm K.V A.get, r.toTerm K.V (chain K.V X), x, Y⟩ :=
    .sub1 law (.proj1 x Y) (.proj2 x Y) (K.evalAt A l) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  .sub2 (K.evalAt A r) (.refl x) (.refl Y) s1 ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- `q = imp(T,q)` at any `q`, from the law `imp(T,X) = X`. -/
def trueImp (law : TDeriv base (eqn (K.V.bin .imp K.V.T X) X)) (q : Term) :
    TDeriv base ⟨q, .sym (K.V.op .imp), K.V.T, q⟩ :=
  let atX : TDeriv base ⟨X, .sym (K.V.op .imp), K.V.T, X⟩ := TDeriv.eqnToApp law.symm
  .sub1 atX (K.const .truth q Y) (.proj1 q Y) (.proj1 q Y) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Modus ponens: `T = imp(p,q)` and `T = p` give `T = q`, using `q = imp(T,q)`. -/
def detach {p q : Term} (pi : TDeriv base (eqn K.V.T (K.V.bin .imp p q)))
    (pp : TDeriv base (eqn K.V.T p)) (unit : TDeriv base ⟨q, .sym (K.V.op .imp), K.V.T, q⟩) :
    TDeriv base (eqn K.V.T q) :=
  .sub2 unit (.refl K.V.T) (.refl q)
    (.sub1 (.define (.sym (K.V.op .imp)) p q) pp (.refl q) pi ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Kit

end Mettapedia.Languages.Micromath.Templates
