module

public import Mettapedia.Languages.Lean.Spec.InstanceObservation

/-!
# An interpretation active at one class of universe vectors

To distinguish two instances, keep just the observations at the
equivalence class of the first vector. Uniformity under changes
of spelling is essential. The construction permits a dependent
signature, provided the chosen shape has a type at each spelling
of that instance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InstanceObservation

open NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes
open Revision (Theory Derives)
open ShapeLogRelCore (SafeCtx)
open EqualityModel (Fragment)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

abbrev Equivalent (us vs : List VLevel) := List.Forall₂ (· ≈ ·) us vs

variable {t : Theory} {p : Profile} {m : TShape} {c : Name}
  {ls ms ks : List VLevel}

theorem symmetric (h : Equivalent ls ms) : Equivalent ms ls := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (Eq.symm a) ih

theorem chain (h : Equivalent ls ms) (h' : Equivalent ms ks) : Equivalent ls ks := by
  induction h generalizing ks with
  | nil => exact h'
  | cons a _ ih =>
    cases h' with
    | cons b rest => exact .cons (Eq.trans a b) (ih rest)

noncomputable def select (p : Profile) (c : Name) (ls : List VLevel) (m : TShape) : Profile := by
  classical
  exact fun n vs => if n = c then (if Equivalent ls vs then some m else none) else p n vs

theorem select_hit (p : Profile) (c : Name) (ls : List VLevel) (m : TShape) :
    select p c ls m c ls = some m := by
  unfold select
  rw [ite_eq_left rfl, ite_eq_left (show Equivalent ls ls from forall₂_equiv_refl _)]

theorem select_miss (no : ¬ Equivalent ls ms) :
    select p c ls m c ms = none := by
  simp [select,no]

/-- A new observable head with no prior observations and with a
type supplied by earlier symbols. -/
structure Point (t : Theory) (p : Profile) (c : Name) (ls : List VLevel) (m : TShape) : Prop where
  free : ∀ us, p c us = none
  refl : c ≠ eqReflName
  recursor : c ≠ recName eqName
  typed : ∀ ⦃ci us⦄, t.visible.lookup c = some ci → us.length = ci.uvars →
    Equivalent ls us → ∀ σ, ∃ d, LE_InterpWith (observes p) σ d (zetaErase (ci.type.instL us)) ∧ m.HasType d

theorem Point.keeps (point : Point t p c ls m) {a n vs} (h : observes p a n vs) :
    observes (select p c ls m) a n vs := by
  by_cases same : n = c
  · subst n
    obtain ⟨_,hit,_⟩ := h
    rw [point.free] at hit
    contradiction
  · simpa only [observes,select,ite_eq_right same] using h

theorem Admissible.add (ok : Admissible t p) (point : Point t p c ls m) :
    Admissible t (select p c ls m) where
  levels := by
    intro n us vs same
    by_cases atC : n = c
    · have eq : Equivalent ls us ↔ Equivalent ls vs :=
        ⟨fun h => chain h same,fun h => chain h (symmetric same)⟩
      by_cases yes : Equivalent ls us
      · simp [select,atC,yes,eq.mp yes]
      · simp [select,atC,yes,mt eq.mpr yes]
    · simp [select,atC,ok.levels n same]
  refl := by intro us; simp [select, Ne.symm point.refl, ok.refl]
  recursor := by intro us; simp [select, Ne.symm point.recursor, ok.recursor]
  typed := by
    intro n ci us a found len hit σ
    suffices obs : ∃ d, LE_InterpWith (observes p) σ d (zetaErase (ci.type.instL us)) ∧ a.HasType d by
      obtain ⟨d,sees,typed⟩ := obs
      exact ⟨d,sees.mono_Const point.keeps,typed⟩
    by_cases atC : n = c
    · subst n
      by_cases yes : Equivalent ls us
      · simp [select, yes] at hit
        cases hit
        exact point.typed found len yes σ
      · simp [select, yes] at hit
    · exact ok.typed found len (by simpa [select, atC] using hit) σ

theorem none_admissible (t : Theory) : Admissible t (fun _ _ => none) where
  levels := by intros; rfl
  refl := by intros; rfl
  recursor := by intros; rfl
  typed := by intro _ _ _ _ _ _ impossible; contradiction

/-- This conclusion applies at every possible result type, including
one reached by a conversion. -/
theorem required {U : Nat} {Γ : List LocalDecl} {T : Expr}
    (fragment : Fragment t) (laws : ∀ ⦃df⦄, t.equations df → df = eqIotaEqn)
    (ok : Admissible t p) (ctx : SafeCtx t U Γ) (point : Point t p c ls m)
    (nonzero : ¬ m ≤ TShape.bot)
    (proof : Derives t U .safe Γ (.const c ls) (.const c ms) T) : Equivalent ls ms := by
  by_contra miss
  exact separates (model fragment laws (ok.add point)) ctx point.recursor
    (select_hit ..) nonzero (select_miss miss) proof

end Mettapedia.Languages.Lean.Spec.InstanceObservation
