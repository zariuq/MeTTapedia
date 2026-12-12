module

public import Mettapedia.Logic.Relation.FibredConversion
public import Mettapedia.Logic.Relation.Normalization

/-!
# When formation-blind conversion is already fibred

A step on raw terms whose laws need no formation premise generates a formation-blind conversion,
the equivalence it generates on all raw terms. Its fibred counterpart (`stepDeclaration`) relates,
at each sort, the terms formed at that sort, through the steps between them.

When the step preserves formation at each sort and is confluent, the two agree on formed terms
(`eqvGen_iff_conversion`): the guard is redundant. Confluence is needed only on formed terms. If
joins of formed terms compose, the join on formed terms is the fibred conversion
(`join_iff_conversion`). A conversion between formed terms is a join, and
a reduction from a formed term never leaves its sort. Each hypothesis is needed. Without
preservation, a formed term can reduce out of its sort and meet another there
(`not_redundant_without_preservation`). Without confluence, two formed terms can be related through
a term that is formed at no sort (`not_redundant_without_confluence`).

This is the licence for a formation-blind checker of a simply sorted theory whose laws are all
untyped, as Megalodon's beta, eta and delta are. It fails for Lean, whose proof irrelevance needs
formation.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Logic.Relation.Fibred

open _root_.Relation
open Mettapedia.Logic.Relation (Confluent)

universe u r

variable {α : Type r} {I : Type u} (step : α → α → Prop) (Has : α → I → Prop)

/-- The terms formed at a sort. -/
abbrev FormedTerm (i : I) : Type r := {a : α // Has a i}

/-- **The fibred declaration of a step**: at each sort, the steps between terms formed there. It
has no frames: the step already carries its contexts. -/
def stepDeclaration : Declaration.{u, r, 0} (FormedTerm Has) where
  frames := { Frame := fun _ _ => PEmpty, plug := fun f _ => f.elim }
  laws := OrderHom.const _ (fun _ x y => step x.1 y.1)

/-- **Preservation**: a step from a term formed at a sort lands at that sort. -/
def Preserves : Prop :=
  ∀ {a b : α} {i : I}, step a b → Has a i → Has b i

variable {step Has}

/-- The fibred conversion of a step lies inside its formation-blind conversion. -/
theorem eqvGen_of_conversion {i : I} {x y : FormedTerm Has i}
    (related : Conversion (stepDeclaration step Has) i x y) : EqvGen step x.1 y.1 :=
  least (D := stepDeclaration step Has) (R := fun _ x y => EqvGen step x.1 y.1)
    (fun x => .refl x.1) (fun r => .symm _ _ r) (fun r s => .trans _ _ _ r s)
    (fun holds => .rel _ _ holds) (fun f => f.elim) related

/-- A reduction from a formed term stays at its sort, and is a fibred conversion. -/
theorem conversion_of_reduction (preserves : Preserves step Has) {i : I} {a d : α}
    (run : ReflTransGen step a d) (formed : Has a i) :
    ∃ formedEnd : Has d i,
      Conversion (stepDeclaration step Has) i ⟨a, formed⟩ ⟨d, formedEnd⟩ := by
  induction run with
  | refl => exact ⟨formed, refl _⟩
  | @tail b d _ last ih =>
      obtain ⟨formedB, toB⟩ := ih
      exact ⟨preserves last formedB,
        trans toB (contains (D := stepDeclaration step Has) (show step b d from last))⟩

/-- **The guard is redundant for a confluent step that preserves formation**: on formed terms of
one sort, the formation-blind conversion is the fibred conversion. -/
theorem eqvGen_iff_conversion (confluent : Confluent step) (preserves : Preserves step Has)
    {i : I} {x y : FormedTerm Has i} :
    EqvGen step x.1 y.1 ↔ Conversion (stepDeclaration step Has) i x y := by
  constructor
  · intro related
    obtain ⟨d, fromX, fromY⟩ := confluent.eqvGen_iff_join.mp related
    obtain ⟨formedX, toX⟩ := conversion_of_reduction (step := step) (Has := Has) preserves fromX x.2
    obtain ⟨formedY, toY⟩ := conversion_of_reduction (step := step) (Has := Has) preserves fromY y.2
    exact trans toX (symm toY)
  · exact eqvGen_of_conversion

/-- **Confluence on formed terms suffices.** For a step that preserves formation, if joins of
formed terms of one sort compose, then on formed terms of that sort the formation-blind join is
the fibred conversion. A join of formed terms runs through formed terms only, so no confluence on
other raw terms is needed. -/
theorem join_iff_conversion (preserves : Preserves step Has)
    (joinTrans : ∀ {i : I} {a b c : α}, Has a i → Has b i → Has c i →
      Join (ReflTransGen step) a b → Join (ReflTransGen step) b c → Join (ReflTransGen step) a c)
    {i : I} {x y : FormedTerm Has i} :
    Join (ReflTransGen step) x.1 y.1 ↔ Conversion (stepDeclaration step Has) i x y := by
  constructor
  · rintro ⟨d, fromX, fromY⟩
    obtain ⟨formedX, toX⟩ := conversion_of_reduction (step := step) (Has := Has) preserves fromX x.2
    obtain ⟨formedY, toY⟩ := conversion_of_reduction (step := step) (Has := Has) preserves fromY y.2
    exact trans toX (symm toY)
  · intro related
    exact least (D := stepDeclaration step Has) (R := fun _ x y => Join (ReflTransGen step) x.1 y.1)
      (fun x => ⟨x.1, .refl, .refl⟩) (fun ⟨d, xd, yd⟩ => ⟨d, yd, xd⟩)
      (fun {_} {x} {y} {z} first second => joinTrans x.2 y.2 z.2 first second)
      (fun {_} {_} {y} holds => ⟨y.1, .single holds, .refl⟩) (fun f => f.elim) related

/-! ## Each hypothesis is needed -/

namespace Controls

/-- Three raw terms. -/
inductive Point
  | a
  | b
  | c
  deriving DecidableEq

/-- `a` and `b` are formed at the one sort; `c` is formed at none. -/
def formedAt : Point → Unit → Prop
  | .a, _ => True
  | .b, _ => True
  | .c, _ => False

/-- `a → c` and `b → c`: confluent, but a formed term reduces out of its sort. -/
inductive leaves : Point → Point → Prop
  | a : leaves .a .c
  | b : leaves .b .c

/-- `c → a` and `c → b`: formation is preserved, vacuously, but the step is not confluent. -/
inductive splits : Point → Point → Prop
  | a : splits .c .a
  | b : splits .c .b

/-- At the one sort, a fibred conversion of either step relates `a` and `b` only if they are
equal: no step relates two formed terms. -/
theorem fibred_apart {step : Point → Point → Prop}
    (noFormedStep : ∀ x y : FormedTerm formedAt (), ¬ step x.1 y.1) :
    ¬ Conversion (stepDeclaration step formedAt) ()
      (⟨.a, trivial⟩ : FormedTerm formedAt ()) ⟨.b, trivial⟩ := by
  intro related
  have same := least (D := stepDeclaration step formedAt) (R := fun _ x y => x.1 = y.1)
    (fun _ => rfl) (fun r => r.symm) (fun r s => r.trans s)
    (fun {_} {x} {y} holds => (noFormedStep x y holds).elim) (fun f => f.elim) related
  cases same

theorem leaves_confluent : Confluent leaves := by
  have normalC : ∀ {t : Point}, ReflTransGen leaves .c t → t = .c := by
    intro t run
    induction run with
    | refl => rfl
    | tail _ step ih => subst ih; cases step
  have reach : ∀ {s t : Point}, ReflTransGen leaves s t → t = s ∨ t = .c := by
    intro s t run
    rcases run.cases_head with same | ⟨next, first, rest⟩
    · exact .inl same.symm
    · cases first <;> exact .inr (normalC rest)
  intro source left right toLeft toRight
  rcases reach toLeft with hl | hl <;> rcases reach toRight with hr | hr
  · subst hl
    subst hr
    exact ⟨_, .refl, .refl⟩
  · subst hl
    subst hr
    exact ⟨.c, toRight, .refl⟩
  · subst hl
    subst hr
    exact ⟨.c, .refl, toLeft⟩
  · subst hl
    subst hr
    exact ⟨.c, .refl, .refl⟩

/-- **Without preservation the guard is needed.** The step `a → c ← b` is confluent, and it
relates the formed terms `a` and `b` through `c`, which is formed at no sort; the fibred conversion
does not relate them. -/
theorem not_redundant_without_preservation :
    Confluent leaves ∧ EqvGen leaves .a .b ∧
      ¬ Conversion (stepDeclaration leaves formedAt) ()
        (⟨.a, trivial⟩ : FormedTerm formedAt ()) ⟨.b, trivial⟩ :=
  ⟨leaves_confluent,
    .trans _ _ _ (.rel _ _ .a) (.symm _ _ (.rel _ _ .b)),
    fibred_apart (fun x y holds => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      cases holds <;> exact hy)⟩

theorem splits_preserves : Preserves splits formedAt := by
  intro x y i step formed
  cases step <;> exact formed.elim

/-- **Without confluence the guard is needed.** The step `a ← c → b` preserves formation, and it
relates the formed terms `a` and `b` through `c`, which is formed at no sort; the fibred conversion
does not relate them. -/
theorem not_redundant_without_confluence :
    Preserves splits formedAt ∧ EqvGen splits .a .b ∧
      ¬ Conversion (stepDeclaration splits formedAt) ()
        (⟨.a, trivial⟩ : FormedTerm formedAt ()) ⟨.b, trivial⟩ :=
  ⟨splits_preserves,
    .trans _ _ _ (.symm _ _ (.rel _ _ .a)) (.rel _ _ .b),
    fibred_apart (fun x y holds => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      cases holds <;> exact hx)⟩

end Controls

/-! ## Axiom audit -/

#print axioms eqvGen_of_conversion
#print axioms eqvGen_iff_conversion
#print axioms join_iff_conversion
#print axioms Controls.not_redundant_without_preservation
#print axioms Controls.not_redundant_without_confluence

end Mettapedia.Logic.Relation.Fibred
