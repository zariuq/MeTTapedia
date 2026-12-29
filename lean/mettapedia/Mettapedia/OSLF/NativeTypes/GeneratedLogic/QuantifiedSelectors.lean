module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedEvidence

/-!
# Pointwise solutions, uniform solutions and specified selectors

The order of two typed binders distinguishes a dependent product from
a single common answer. A supplied selector has separate obligations of
totality, functionality and compliance. Sections keep the proof for
their particular input. Agreement of sections at every input detects
functionality precisely when a section exists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

variable {X : Type u} {S : Reading X} {A B : TypeExpr} {relation spec : Law 2}

def pair (x y : X) : Tuple X 2 := extend (extend empty x) y

def swap : Fin 2 → Fin 2 := Fin.cons 1 (Fin.cons 0 Fin.elim0)

theorem swap_pair (x y : X) : pair y x ∘ swap = pair x y := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact i.elim0

namespace Law

def total (A B : TypeExpr) (r : Law 2) : Law 0 := allOf A (someOf B r)
def functional (A B : TypeExpr) (r : Law 2) : Law 0 := allOf A (.neg (.count 2 B r))
def common (A B : TypeExpr) (r : Law 2) : Law 0 := someOf B (allOf A (r.rename swap))
def complies (A B : TypeExpr) (r spec : Law 2) : Law 0 := allOf A (allWithin B r spec)
def selector (A B : TypeExpr) (r spec : Law 2) : Law 0 :=
  (total A B r).both ((functional A B r).both (complies A B r spec))

end Law

abbrev Domain (S : Reading X) (A : TypeExpr) := {x : X // S.eligible A x}

abbrev Output (S : Reading X) (B : TypeExpr) (r : Law 2) (x : X) :=
  {y : X // S.eligible B y ∧ S.holds r (pair x y)}

abbrev Section (S : Reading X) (A B : TypeExpr) (r : Law 2) :=
  (x : Domain S A) → Output S B r x.val

theorem total_iff : S.valid (Law.total A B relation) ↔ Nonempty (Section S A B relation) := by
  rw [Reading.valid,Law.total,Reading.holds_all]
  constructor
  · intro h
    have choices : ∀ x : Domain S A, ∃ y, S.eligible B y ∧ S.holds relation (pair x.val y) :=
      fun x => Reading.holds_some.mp (h x.val x.property)
    exact ⟨fun x => ⟨Classical.choose (choices x),Classical.choose_spec (choices x)⟩⟩
  · rintro ⟨f⟩ x good
    exact Reading.holds_some.mpr ⟨(f ⟨x,good⟩).val,(f ⟨x,good⟩).property⟩

theorem functional_iff : S.valid (Law.functional A B relation) ↔
    ∀ x : Domain S A, ∀ a b : Output S B relation x.val, S.same a.val b.val := by
  rw [Reading.valid,Law.functional,Reading.holds_all]
  constructor
  · intro h x a b
    by_contra different
    exact (h x.val x.property) ⟨a.val,a.property,b.val,⟨b.property,different⟩,True.intro⟩
  · rintro h x typed ⟨a,ok,b,⟨valid,different⟩,_⟩
    exact different (h ⟨x,typed⟩ ⟨a,ok⟩ ⟨b,valid⟩)

theorem common_iff : S.valid (Law.common A B relation) ↔
    ∃ y : Domain S B, ∀ x : Domain S A, S.holds relation (pair x.val y.val) := by
  rw [Reading.valid,Law.common,Reading.holds_some]
  constructor
  · rintro ⟨y,admitted,all⟩
    refine ⟨⟨y,admitted⟩,fun x => ?_⟩
    have hit := Reading.holds_all.mp all x.val x.property
    change S.holds (relation.rename swap) (pair y x.val) at hit
    rwa [holds_rename,swap_pair] at hit
  · rintro ⟨y,h⟩
    refine ⟨y.val,y.property,Reading.holds_all.mpr ?_⟩
    intro x ok
    change S.holds (relation.rename swap) (pair y.val x)
    rw [holds_rename,swap_pair]
    exact h ⟨x,ok⟩

theorem total_of_common (h : S.valid (Law.common A B relation)) :
    S.valid (Law.total A B relation) := by
  obtain ⟨y,all⟩ := common_iff.mp h
  exact total_iff.mpr ⟨fun x => ⟨y.val,y.property,all x⟩⟩

/-- Fill one fibre with an arbitrary valid answer without changing the
chosen answer at any other request. -/
theorem section_through (inhabited : Nonempty (Section S A B relation))
    (x : Domain S A) (a : Output S B relation x.val) :
    ∃ f : Section S A B relation, f x = a := by
  classical
  obtain ⟨initial⟩ := inhabited
  exact ⟨Function.update initial x a,Function.update_self ..⟩

def Agree (f g : Section S A B relation) := ∀ x, S.same (f x).val (g x).val

theorem functionality_of_sections (total : S.valid (Law.total A B relation)) :
    S.valid (Law.functional A B relation) ↔ ∀ f g : Section S A B relation, Agree f g := by
  refine ⟨fun unique f g x => functional_iff.mp unique x (f x) (g x),?_⟩
  intro agree
  apply functional_iff.mpr
  intro x a b
  obtain ⟨f,eq⟩ := section_through (total_iff.mp total) x a
  obtain ⟨g,eq'⟩ := section_through (total_iff.mp total) x b
  rw [← eq,← eq']
  exact agree f g x

def Meets (f : Section S A B relation) (spec : Law 2) :=
  ∀ x, S.holds spec (pair x.val (f x).val)

theorem compliance_of_sections (total : S.valid (Law.total A B relation)) :
    S.valid (Law.complies A B relation spec) ↔ ∀ f : Section S A B relation, Meets f spec := by
  rw [Reading.valid,Law.complies,Reading.holds_all]
  constructor
  · intro h f x
    exact Reading.holds_allWithin.mp (h x.val x.property) _ (f x).property.1 (f x).property.2
  · intro h x typed
    apply Reading.holds_allWithin.mpr
    intro y admitted yes
    obtain ⟨f,eq⟩ := section_through (total_iff.mp total) ⟨x,typed⟩ ⟨y,admitted,yes⟩
    have bound := h f ⟨x,typed⟩
    rw [eq] at bound
    exact bound

/-- This characterizes the supplied relation. The existence of some
other implementation says nothing about these three obligations. -/
theorem selector_iff : S.valid (Law.selector A B relation spec) ↔
    Nonempty (Section S A B relation) ∧ (∀ f g : Section S A B relation, Agree f g) ∧
      ∀ f : Section S A B relation, Meets f spec := by
  constructor
  · rintro ⟨total,functional,complies⟩
    exact ⟨total_iff.mp total,(functionality_of_sections total).mp functional,
      (compliance_of_sections total).mp complies⟩
  · rintro ⟨sectionExists,h,k⟩
    have total := total_iff.mpr sectionExists
    exact ⟨total,(functionality_of_sections total).mpr h,(compliance_of_sections total).mpr k⟩

/-- Under a separating answer observation the product of selector
outputs is contractible. This conclusion is ordinarily false before
identifying the answer classes. -/
theorem selector_separated (separates : ∀ a b, S.same a b ↔ a = b) :
    S.valid (Law.selector A B relation spec) ↔
      ∃ f : Section S A B relation, Meets f spec ∧ ∀ g : Section S A B relation, f = g := by
  rw [selector_iff]
  constructor
  · rintro ⟨⟨f⟩,agree,meets⟩
    exact ⟨f,meets f,fun g => funext fun x => Subtype.ext ((separates _ _).mp (agree f g x))⟩
  · rintro ⟨f,meets,unique⟩
    exact ⟨⟨f⟩,(fun g h x => (separates _ _).mpr (by rw [← unique g,← unique h])),
      fun g => (unique g) ▸ meets⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified
