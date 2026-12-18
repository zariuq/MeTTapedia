module

public import Mettapedia.Languages.Micromath.ModelExtension

/-!
# Micromath claims over composite terms

A term is a symbol or the superposition `f(x,y)` of three terms. A claim
`out = f(x,y)` over terms means what a kernel claim means, with a composite
term read as the superposition of its parts. Derivations (`TDeriv`) use the
starting facts, the five kernel rules with their exact guards, and one more
rule: the defining equation `node f x y = f(x,y)` of a composite term.

`TDeriv` is indexed by its conclusion, so a function returning a `TDeriv`
of a stated claim proves that claim by construction. Flattening
(`Micromath.Flatten`) names each composite term by a fresh defined symbol and
turns a derivation into a kernel instruction stream.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.Terms

open ModelExtension

/-- A symbol, or the superposition of three terms. -/
inductive Term where
  | sym (s : Symbol)
  | node (f x y : Term)
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace Term
/-- The first projection, symbol `0`. -/
abbrev X : Term := .sym 0
/-- The second projection, symbol `1`. -/
abbrev Y : Term := .sym 1
end Term

open Term

/-- `out = f(x,y)` over terms. -/
structure TClaim where
  out : Term
  f : Term
  x : Term
  y : Term
  deriving DecidableEq, Hashable, Repr

/-- A kernel claim, read over symbols. -/
def TClaim.ofClaim (c : Claim) : TClaim := ⟨.sym c.out, .sym c.f, .sym c.x, .sym c.y⟩

/-- The equation `s = t`, stated as `s = t(X,Y)`. -/
abbrev eqn (s t : Term) : TClaim := ⟨s, t, X, Y⟩

/-- The guard of the first substitution rule, exactly as in `Kernel`. -/
def Guard1 (main left right result : TClaim) : Prop :=
  left.f = main.x ∧ right.f = main.y ∧ right.x = left.x ∧ right.y = left.y ∧
  result.f = main.out ∧ result.x = left.x ∧ result.y = left.y

/-- The guard of the second substitution rule, exactly as in `Kernel`. -/
def Guard2 (main left right result : TClaim) : Prop :=
  left.f = main.x ∧ right.f = main.y ∧ right.x = left.x ∧ right.y = left.y ∧
  result.f = main.f ∧ result.x = left.out ∧ result.y = right.out

/-- Starting facts, addressed by theorem slot. -/
abbrev Facts := Nat → Option Claim

/-- Derivations from the starting facts. -/
inductive TDeriv (base : Facts) : TClaim → Type where
  | fact {c : Claim} (slot : Nat) (h : base slot = some c) : TDeriv base (TClaim.ofClaim c)
  | proj1 (a b : Term) : TDeriv base ⟨a, X, a, b⟩
  | proj2 (a b : Term) : TDeriv base ⟨b, Y, a, b⟩
  | refl (a : Term) : TDeriv base ⟨a, a, X, Y⟩
  | define (f x y : Term) : TDeriv base ⟨.node f x y, f, x, y⟩
  | sub1 {main left right result : TClaim} (pm : TDeriv base main) (pl : TDeriv base left)
      (pr : TDeriv base right) (ps : TDeriv base result) (g : Guard1 main left right result) :
      TDeriv base ⟨result.out, main.f, left.out, right.out⟩
  | sub2 {main left right result : TClaim} (pm : TDeriv base main) (pl : TDeriv base left)
      (pr : TDeriv base right) (ps : TDeriv base result) (g : Guard2 main left right result) :
      TDeriv base ⟨result.out, main.out, left.x, left.y⟩

/-! ## Meaning -/

universe u
variable {D : Type u}

/-- A term denotes the superposition of the operations of its symbols. -/
def denote (φ : Assignment D) : Term → BinaryOperation D
  | .sym s => φ s
  | .node f x y => superpose (denote φ f) (denote φ x) (denote φ y)

/-- A claim over terms holds for an interpretation of the symbols. -/
def THolds (φ : Assignment D) (c : TClaim) : Prop :=
  ∀ a b, denote φ c.out a b = denote φ c.f (denote φ c.x a b) (denote φ c.y a b)

theorem tholds_ofClaim (φ : Assignment D) (c : Claim) :
    THolds φ (TClaim.ofClaim c) ↔ Holds φ c := Iff.rfl

/-- Every derivation is sound in every interpretation that satisfies the starting facts
and interprets `X` and `Y` as the projections. -/
theorem TDeriv.sound {φ : Assignment D} (proj : Projects φ) {base : Facts}
    (valid : ∀ i c, base i = some c → Holds φ c) {c : TClaim} (d : TDeriv base c) :
    THolds φ c := by
  induction d with
  | fact slot h => exact valid _ _ h
  | proj1 a b =>
    intro P Q
    exact (proj.first _ _).symm
  | proj2 a b =>
    intro P Q
    exact (proj.second _ _).symm
  | refl a =>
    intro P Q
    change denote φ a P Q = denote φ a (φ 0 P Q) (φ 1 P Q)
    rw [proj.first, proj.second]
  | define f x y =>
    intro P Q
    rfl
  | @sub1 main left right result _ _ _ _ g hm hl hr hs =>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := g
    intro P Q
    have l := hl P Q
    have r := hr P Q
    have s := hs P Q
    rw [h1] at l
    rw [h2,h3,h4] at r
    rw [h5,h6,h7] at s
    exact s.trans ((hm _ _).trans (congrArg₂ (denote φ main.f) l.symm r.symm))
  | @sub2 main left right result _ _ _ _ g hm hl hr hs =>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := g
    intro P Q
    have l := hl P Q
    have r := hr P Q
    have s := hs P Q
    rw [h1] at l
    rw [h2,h3,h4] at r
    rw [h5,h6,h7] at s
    exact s.trans ((congrArg₂ (denote φ main.f) l r).trans (hm _ _).symm)

/-- An equation between terms holds pointwise. -/
theorem tholds_eqn_iff {φ : Assignment D} (proj : Projects φ) (s t : Term) :
    THolds φ (eqn s t) ↔ ∀ a b, denote φ s a b = denote φ t a b := by
  constructor
  · intro h a b
    have := h a b
    simpa [denote, proj.first, proj.second] using this
  · intro h a b
    change denote φ s a b = denote φ t (φ 0 a b) (φ 1 a b)
    rw [proj.first, proj.second]
    exact h a b

/-! ## Equational reasoning -/

namespace TDeriv

variable {base : Facts}

/-- `a = b`, `b = c` give `a = c`. -/
def trans {a b c : Term} (p : TDeriv base (eqn a b)) (q : TDeriv base (eqn b c)) :
    TDeriv base (eqn a c) :=
  .sub1 q (.proj1 X Y) (.proj2 X Y) p ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- `a = b` gives `b = a`. -/
def symm {a b : Term} (p : TDeriv base (eqn a b)) : TDeriv base (eqn b a) :=
  .sub2 p (.proj1 X Y) (.proj2 X Y) (.refl b) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Congruence of a superposition in both arguments. -/
def congr (f : Term) {a a' b b' : Term} (p : TDeriv base (eqn a a')) (q : TDeriv base (eqn b b')) :
    TDeriv base (eqn (.node f a b) (.node f a' b')) :=
  .sub2 (.define f a' b') p q (.define f a b) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- `o = f(a,b)` gives `o = node f a b`. -/
def appToEqn {o f a b : Term} (p : TDeriv base ⟨o, f, a, b⟩) : TDeriv base (eqn o (.node f a b)) :=
  .sub2 (.define f a b) (.refl a) (.refl b) p ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- `o = node f a b` gives `o = f(a,b)`. -/
def eqnToApp {o f a b : Term} (e : TDeriv base (eqn o (.node f a b))) : TDeriv base ⟨o, f, a, b⟩ :=
  .sub1 (.define f a b) (.refl a) (.refl b) e ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Rewrite the right side of a proved equation, for instance a truth `T = φ`. -/
def rewrite {t φ ψ : Term} (p : TDeriv base (eqn t φ)) (e : TDeriv base (eqn φ ψ)) :
    TDeriv base (eqn t ψ) := trans p e

end TDeriv

/-! ## Controls -/

namespace Controls

/-- Interpret every symbol as the first projection except `Y`. -/
def first : Assignment Bool := fun s => if s = 1 then second else ModelExtension.first

theorem first_projects : Projects first := by constructor <;> intros <;> rfl

/-- Positive: congruence through a fresh composite term is derivable from no facts. -/
def congruenceFromNothing : TDeriv (fun _ => none) (eqn (.node (.sym 5) X Y) (.node (.sym 5) X Y)) :=
  TDeriv.congr (.sym 5) (.refl X) (.refl Y)

/-- Negative: `X = Y` does not hold, so no derivation from no facts concludes it. -/
theorem no_projection_collapse (d : TDeriv (fun _ => none) (eqn X Y)) : False := by
  have h := (tholds_eqn_iff first_projects X Y).mp
    (TDeriv.sound first_projects (by intro i c h; cases h) d) true false
  exact Bool.noConfusion h

end Controls

end Mettapedia.Languages.Micromath.Terms
