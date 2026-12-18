module

public import Mettapedia.Logic.WorldModel.ReferenceAlignment

/-!
# Discovering which trials can be compared

Two instruments number their trials independently. Calibration fields
are observed at both instruments; outcomes are not calibration fields.
A world is a bijection of local names preserving the chosen fields.
One feasible world is needed before a universal prediction is reported.
We characterize all possible partners of a trial, without enumerating
bijections. A predicted result can be forced before the partner is.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.TrialCorrespondence

open Mettapedia.Logic.TheoryModel

variable {A B P V H : Type*} (left : A → P → V) (right : B → P → V)

/-- The selected, not necessarily finite, questions about each trial. -/
def signatureOf (fields : Set P) (r : P → V) : fields → V := fun i => r i

def agreesAt (e : A ≃ B) (p : P) := ∀ a, left a p = right (e a) p

abbrev feasible (fields : Set P) := models (agreesAt left right) fields

theorem feasible_iff (fields : Set P) (e : A ≃ B) :
    e ∈ feasible left right fields ↔ ∀ a,
      signatureOf fields (left a) = signatureOf fields (right (e a)) := by
  constructor
  · intro h a; exact funext fun p => h p.property a
  · intro h p hp a; exact congrFun (h a) ⟨p,hp⟩

/-- A feasible table can be changed by exchanging the two proposed
partners, retaining all other assignments. This is a global extension
of the proposed pair, not just a local consistency test. -/
theorem partner_iff (fields : Set P) (consistent : (feasible left right fields).Nonempty)
    (x : A) (y : B) :
    (∃ e ∈ feasible left right fields, e x = y) ↔
      signatureOf fields (left x) = signatureOf fields (right y) := by
  classical
  constructor
  · rintro ⟨e,ok,rfl⟩
    exact (feasible_iff ..).mp ok x
  · intro same
    obtain ⟨e,m⟩ := consistent
    have old := (feasible_iff ..).mp m
    refine ⟨e.trans (Equiv.swap (e x) y),(feasible_iff ..).mpr ?_,by simp⟩
    intro a
    exact (old a).trans (Equiv.apply_swap_eq_self (v := fun b => signatureOf fields (right b))
      ((old x).symm.trans same) (e a)).symm

/-- A discovered association is a forced decision only when the
observation is constant on the entire compatible block. -/
theorem forced_iff (fields : Set P) (consistent : (feasible left right fields).Nonempty)
    (x : A) (read : B → H) (h : H) :
    (∀ e ∈ feasible left right fields, read (e x) = h) ↔
      ∀ y, signatureOf fields (left x) = signatureOf fields (right y) → read y = h := by
  constructor
  · intro test y aligned
    obtain ⟨e,m,rfl⟩ := (partner_iff left right fields consistent x y).mpr aligned
    exact test e m
  · exact fun obs e m => obs _ ((feasible_iff ..).mp m x)

/-- A feasibility check before applying the universal test. The two
tables need not use the same local names. -/
theorem balanced [Finite A] [Finite B] (fields : Set P) :
    (feasible left right fields).Nonempty ↔
      ∀ s, Nat.card {x // signatureOf fields (left x) = s} =
        Nat.card {y // signatureOf fields (right y) = s} := by
  classical
  let l := fun x => signatureOf fields (left x)
  let r := fun y => signatureOf fields (right y)
  constructor
  · rintro ⟨e,ok⟩ s
    have same : ∀ a, l a = r (e a) := (feasible_iff ..).mp ok
    exact Nat.card_congr (e.subtypeEquiv (p := fun x => l x = s)
      (q := fun y => r y = s) fun x => by rw [same])
  · intro h
    have pieces (s : fields → V) : Nonempty ({a // l a = s} ≃ {b // r b = s}) := by
      let := Fintype.ofFinite {a // l a = s}
      let := Fintype.ofFinite {b // r b = s}
      refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact h s
    let piece := fun s => Classical.choice (pieces s)
    let e := (Equiv.sigmaFiberEquiv l).symm.trans
      ((Equiv.sigmaCongrRight piece).trans (Equiv.sigmaFiberEquiv r))
    exact ⟨e,(feasible_iff ..).mpr fun a => (piece (l a) ⟨a,rfl⟩).property.symm⟩

/-- Relative decision criterion. A selected field must distinguish the
trial from each rival with a different answer. It need not distinguish
rivals that agree in the evidence the caller requests. -/
theorem probes_iff (fields : Set P) (consistent : (feasible left right fields).Nonempty)
    (x : A) (read : B → H) (h : H) :
    (∀ e ∈ feasible left right fields, read (e x) = h) ↔
      ∀ y, read y ≠ h → ∃ p ∈ fields, left x p ≠ right y p := by
  rw [forced_iff _ _ fields consistent]
  constructor
  · intro all y bad
    by_contra! fixed
    exact bad (all y (funext fun p => fixed p p.property))
  · intro apart y ok
    by_contra bad
    obtain ⟨p,hp,e⟩ := apart y bad
    exact e (congrFun ok ⟨p,hp⟩)

open ReferenceAlignment

/-- Eliminate an unobservable common code by composing local dictionaries. -/
def relative (d : Dictionaries Bool A) : Equiv.Perm A := (d false).trans (d true).symm

theorem relative_iff (d : Dictionaries Bool A) (x y : A) :
    agrees d ⟨false,x,true,y⟩ ↔ relative d x = y := by
  exact ((d true).symm_apply_eq).symm

theorem translation_iff (other : A → P → V) (fields : Set P) (x y : A) :
    (∀ d, relative d ∈ feasible left other fields → agrees d ⟨false,x,true,y⟩) ↔
      ∀ e ∈ feasible left other fields, e x = y := by
  constructor
  · intro test e he
    let d : Dictionaries Bool A := fun i => if i then Equiv.refl A else e
    have eq : relative d = e := by ext; rfl
    have h := (relative_iff d x y).mp (test d (eq.symm ▸ he))
    exact eq ▸ h
  · exact fun obs d ok => (relative_iff ..).mpr (obs _ ok)

namespace Control

/-- Two local names suffice to expose a mismatch of block sizes.
Each row of one instrument has a possible partner, yet the whole
comparison is inconsistent. -/
def blanket (_ : Bool) (_ : Bool) := false
def split (x : Bool) (_ : Bool) := x

theorem bad_counts :
    (∀ x, ∃ y, signatureOf Set.univ (blanket x) = signatureOf Set.univ (split y)) ∧
    ¬ (feasible blanket split Set.univ).Nonempty := by
  refine ⟨fun _ => ⟨false,rfl⟩,?_⟩
  rintro ⟨e,good⟩
  have mismatch : false = e (e.symm true) := good (Set.mem_univ false) (e.symm true)
  rw [e.apply_symm_apply] at mismatch
  contradiction

theorem tag_needed :
    (feasible blanket split ∅).Nonempty ∧
    (∃ e ∈ feasible blanket split ∅, e false = true) ∧
    (∃ e ∈ feasible blanket split ∅, e false = false) :=
  ⟨⟨Equiv.refl _,fun {_} no => no.elim⟩, ⟨Equiv.swap false true,fun {_} no => no.elim,by simp⟩,
   ⟨Equiv.refl _,fun {_} no => no.elim,rfl⟩⟩

end Control

end Mettapedia.Logic.WorldModel.TrialCorrespondence
