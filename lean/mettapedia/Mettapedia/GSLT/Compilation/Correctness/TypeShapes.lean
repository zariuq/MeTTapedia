module

public import Mettapedia.GSLT.Compilation.Correctness.SortDisplays

/-!
# The shape of a type

A type computes to a product, a sum, an equality, a universe or a constant
with arguments, and only to one of these. A term that introduces one of the
first four fixes the shape of all its types.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConversionCoherence (StepStar)
open FormationSensitive (Typing)

variable {m n : Nat}

/-- The outermost constructor of a type. A constant is given with the
number of its arguments. -/
inductive Shape where
  | product | sum | equality | sort
  | constant (c : DeclName) (arguments : Nat)

def Shape.applied : Shape → Option Shape
  | .constant c k => some (.constant c (k+1))
  | _ => none

def shape : {n : Nat} → Term n → Option Shape
  | _, .pi _ _ => some .product
  | _, .sigma _ _ => some .sum
  | _, .id _ _ _ => some .equality
  | _, .head _ => some .sort
  | _, .const c => some (.constant c 0)
  | _, .app f _ => (shape f).bind Shape.applied
  | _, _ => none

variable {p q : Shape}

theorem shape_subst (t : Term m) : ∀ {p : Shape} {n : Nat} (s : Sub Tower.Head m n),
    shape t = some p → shape (subst s t) = some p := by
  induction t with
  | app f a ih _ =>
    intro p n s h
    obtain ⟨q,seen,same⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨q,ih s seen,same⟩
  | pi | sigma | id | head | const => exact fun _ h => h
  | _ => intro p n s h; cases h

theorem shape_step {t u : Term n}
    (step : StepCore Tower.rules.computation Tower.rules.headEq t u) :
    ∀ {p : Shape}, shape t = some p → shape u = some p := by
  induction step with
  | congAppFun _ ih =>
    intro p h
    obtain ⟨q,seen,same⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨q,ih seen,same⟩
  | congAppArg | head | congPiDom | congPiCod | congSigmaDom | congSigmaCod | congIdTy
  | congIdLeft | congIdRight => exact fun h => h
  | root bad => exact bad.elim
  | _ => intro p h; cases h

theorem shape_steps {A B : Term n} (go : StepStar Tower.rules A B) (h : shape A = some p) :
    shape B = some p := by
  induction go with
  | refl => exact h
  | tail _ step ih => exact shape_step step ih

/-- The type computes to one of this shape. -/
def HasShape (p : Shape) (A : Term n) : Prop :=
  ∃ B, Conv Tower.rules.headEq A B Tower.rules.computation ∧ shape B = some p

namespace HasShape

theorem of_eq {A : Term n} (h : shape A = some p) : HasShape p A := ⟨A,.refl _,h⟩

theorem pi (A : Term n) (B : Term (n+1)) : HasShape .product (.pi A B) := .of_eq rfl

theorem sigma (A : Term n) (B : Term (n+1)) : HasShape .sum (.sigma A B) := .of_eq rfl

theorem unique {A : Term n} (one : HasShape p A) (other : HasShape q A) : p = q := by
  obtain ⟨B,here,seen⟩ := one
  obtain ⟨C,there,found⟩ := other
  obtain ⟨K,l,r⟩ := LevelTower.churchRosser (.trans _ _ _ (.symm _ _ here) there)
  exact Option.some.inj ((shape_steps l seen).symm.trans (shape_steps r found))

theorem conv {A B : Term n} (h : HasShape p A)
    (same : Conv Tower.rules.headEq A B Tower.rules.computation) : HasShape p B := by
  obtain ⟨C,here,seen⟩ := h
  exact ⟨C,.trans _ _ _ (.symm _ _ same) here,seen⟩

variable {e : Entry}

theorem adjust {A B : Term n} (go : TypeAdjustment (rules e) A B) :
    HasShape p A → HasShape p B := by
  induction go with
  | refl _ => exact id
  | conversion same => exact fun h => h.conv same
  | cumulative _ =>
    intro h
    obtain rfl := h.unique (of_eq (p := .sort) rfl)
    exact of_eq rfl
  | trans _ _ one other => exact fun h => other (one h)

end HasShape

variable {e : Entry}

/-- A change of a type that is no universe is a computation. -/
theorem adjust_conv {A B : Term n} (go : TypeAdjustment (rules e) A B) (h : HasShape p A)
    (other : p ≠ .sort) : Conv Tower.rules.headEq A B Tower.rules.computation :=
  go.toConvOfSourceDisjointHeads fun u same =>
    other ((h.conv same).unique (.of_eq (p := .sort) (A := .head u) rfl))

/-! ### The types of products and of applied constants -/

theorem product_parts {D D' : Term n} {C C' : Term (n+1)}
    (same : Conv Tower.rules.headEq (.pi D C) (.pi D' C') Tower.rules.computation) :
    Conv Tower.rules.headEq D D' Tower.rules.computation ∧
      Conv Tower.rules.headEq C C' Tower.rules.computation :=
  ConversionCoherence.piComponentsOfChurchRosser
    (EmptyRootConversion.rootPiHeadNeutral Tower.rules rfl) LevelTower.churchRosser same

theorem product_adjust {D D' : Term n} {C C' : Term (n+1)}
    (go : TypeAdjustment (rules e) (.pi D C) (.pi D' C')) :
    Conv Tower.rules.headEq D D' Tower.rules.computation ∧
      Conv Tower.rules.headEq C C' Tower.rules.computation :=
  product_parts (adjust_conv go (.pi _ _) nofun)

private theorem constant_steps {c : DeclName} {a t : Term n}
    (go : StepStar Tower.rules (.app (.const c) a) t) :
    ∃ b, t = .app (.const c) b ∧ StepStar Tower.rules a b := by
  induction go with
  | refl => exact ⟨a,rfl,.refl⟩
  | tail _ step ih =>
    obtain ⟨b,rfl,before⟩ := ih
    cases step with
    | congAppFun inner => cases inner with | root bad => exact bad.elim
    | congAppArg inner => exact ⟨_,rfl,before.tail inner⟩
    | root bad => exact bad.elim

/-- A constant with one argument determines both of them. -/
theorem constant_parts {c d : DeclName} {a b : Term n}
    (same : Conv Tower.rules.headEq (.app (.const c) a) (.app (.const d) b)
      Tower.rules.computation) :
    c = d ∧ Conv Tower.rules.headEq a b Tower.rules.computation := by
  obtain ⟨K,l,r⟩ := LevelTower.churchRosser same
  obtain ⟨u,rfl,first⟩ := constant_steps l
  obtain ⟨v,eq,second⟩ := constant_steps r
  cases eq
  exact ⟨rfl,.trans _ _ _ (ConversionCoherence.stepStar_implies_conv first)
    (.symm _ _ (ConversionCoherence.stepStar_implies_conv second))⟩

/-! ### Typed terms -/

/-- The shape of the types of a term that introduces one. -/
def introduces : {n : Nat} → Term n → Option Shape
  | _, .pi _ _ | _, .sigma _ _ | _, .id _ _ _ | _, .head _ => some .sort
  | _, .lam _ => some .product
  | _, .pair _ _ => some .sum
  | _, .refl _ => some .equality
  | _, _ => none

theorem introduces_shape {Γ : Context n} {t A : Term n} (typing : Typing (rules e) Γ t A) :
    ∀ {p : Shape}, introduces t = some p → HasShape p A := by
  induction typing with
  | cumul _ up ih => exact fun h => (ih h).adjust (.cumulative up)
  | conv _ _ _ same ih _ => exact fun h => (ih h).conv same
  | headType | piForm | sigmaForm | lamIntro | pairIntro | idForm | reflIntro =>
    intro p h
    cases h
    exact .of_eq rfl
  | _ => intro p h; cases h

/-- The pair under a projection has a sum as its type. -/
theorem projection_shape {Γ : Context n} {t B : Term n} (typing : Typing (rules e) Γ t B) :
    ∀ {x : Term n}, t = .fst x ∨ t = .snd x →
      ∃ A, Typing (rules e) Γ x A ∧ HasShape .sum A := by
  induction typing with
  | fstElim h _ | sndElim h _ =>
    rintro x (eq | eq) <;> cases eq
    exact ⟨_,h,.of_eq rfl⟩
  | cumul _ _ ih => exact ih
  | conv _ _ _ _ ih _ => exact ih
  | _ => rintro x (eq | eq) <;> cases eq

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
