module

public import Mettapedia.SetTheory.Hyperuniverse.PositivePlans
public import Mettapedia.Data.PositiveTest

/-!
# Requirements and exceptions of a positive compact class

Separate the finite named alternatives from a monotone test on
self-membership and the presence of named members. All assignments
on finitely many distinct members can occur away from the exceptions.
Thus the monotone function and the exceptional points it misses are
uniquely determined by the class. In particular, a finite change of
exceptions cannot conceal a difference of monotone functions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveFactors

open Mettapedia.Data
open Set

variable {P : Type}

abbrev Test (P : Type) := PositiveTest (Option P)

structure Form (P : Type) where
  names : List P
  test : Test P

def sees (x : N) : Option N → Prop
  | none => member x x
  | some a => member a x

def reading (v : P → N) (x : N) := sees x ∘ Option.map v

def Active (v : P → N) (t : Test P) (x : N) : Prop :=
  t.Holds (reading v x)

def Accepts (v : P → N) (f : Form P) (x : N) : Prop :=
  (∃ p ∈ f.names, v p = x) ∨ Active v f.test x

theorem closed (v : P → N) (t : Test P) : IsClosed {x | Active v t x} := by
  induction t with
  | none => exact isClosed_empty
  | all => exact isClosed_univ
  | atom a =>
    cases a with
    | none => exact isClosed_member_rel.preimage (continuous_id.prodMk continuous_id)
    | some p =>
      exact isClosed_member_rel.preimage (continuous_const.prodMk continuous_id)
  | both _ _ a b => exact a.inter b
  | either _ _ a b => exact a.union b

noncomputable def value (v : P → N) (f : Form P) : N :=
  codeOfClosed (s := {x | Accepts v f x})
    ((((List.finite_toSet f.names).image v).isClosed).union (closed v f.test))

theorem mem_value (v : P → N) (f : Form P) (x : N) :
    member x (value v f) ↔ Accepts v f x := member_codeOfClosed _

/-- Only the truth of finitely many atoms is requested. The single
realizing point works simultaneously, including at the self atom. -/
theorem realizes (v : P → N) (named : List P) (atoms : List (Option P))
    (w : Option N → Prop) :
    ∃ x : N, (∀ a ∈ named, v a ≠ x) ∧
      ∀ a ∈ atoms, reading v x a ↔ w (Option.map v a) := by
  classical
  let ps := named ++ atoms.filterMap id
  let seen := v '' {p | p ∈ ps}
  let requested := {a ∈ seen | w (some a)}
  obtain ⟨x,outside,self,_,choices⟩ :=
    PointTests.generic seen requested ((List.finite_toSet ps).image v)
      (fun _ h => h.1) (decide (w none))
  refine ⟨x,fun a ha e => outside ⟨a,List.mem_append_left _ ha,e⟩,?_⟩
  rintro (_|a) ha
  · exact self.trans (by simp)
  · have present : v a ∈ seen :=
      ⟨a,List.mem_append_right _ (List.mem_filterMap.mpr ⟨some a,ha,rfl⟩),rfl⟩
    exact (choices _ present).trans (and_iff_right present)

/-- Inclusion amounts to a finite test of the explicit alternatives
and a free implication, with aliases identified by their meaning. -/
theorem included_iff (v : P → N) (f g : Form P) :
    (∀ x, member x (value v f) → member x (value v g)) ↔
      (∀ a ∈ f.names, Accepts v g (v a)) ∧
        PositiveTest.Entails (Option.map v) f.test g.test := by
  simp only [mem_value]
  constructor
  · intro h
    refine ⟨fun a ha => h _ (Or.inl ⟨a,ha,rfl⟩),?_⟩
    intro w hit
    obtain ⟨x,unused,view⟩ := realizes v g.names (f.test.atoms ++ g.test.atoms) w
    have correct : Active v f.test x :=
      (f.test.congr (z := w ∘ Option.map v) fun a ha =>
        view a (List.mem_append_left _ ha)).mpr hit
    rcases h x (Or.inr correct) with ⟨p,hp,e⟩ | ok
    · exact (unused p hp e).elim
    · exact (g.test.congr (w := reading v x) fun a ha =>
        view a (List.mem_append_right _ ha)).mp ok
  · rintro ⟨explicit,free⟩ x (⟨a,ha,rfl⟩|ok)
    · exact explicit a ha
    · exact Or.inr (free (sees x) ok)

def exceptions (v : P → N) (f : Form P) : Set N :=
  {x | member x (value v f) ∧ ¬ Active v f.test x}

theorem finite_exceptions (v : P → N) (f : Form P) :
    (exceptions v f).Finite := by
  apply ((List.finite_toSet f.names).image v).subset
  intro x hx
  exact ((mem_value ..).mp hx.1).resolve_right hx.2

theorem reconstruct (v : P → N) (f : Form P) (x : N) :
    member x (value v f) ↔ x ∈ exceptions v f ∨ Active v f.test x := by
  by_cases hit : Active v f.test x
  · exact iff_of_true ((mem_value ..).mpr (Or.inr hit)) (.inr hit)
  · simp [exceptions,hit]

/-- The order of the spelling, extra disjuncts, and names already
covered by the test are not observable in the material value. -/
theorem canonical (v : P → N) (f g : Form P) :
    value v f = value v g ↔ exceptions v f = exceptions v g ∧
      ∀ w : Option N → Prop,
        f.test.Holds (w ∘ Option.map v) ↔ g.test.Holds (w ∘ Option.map v) := by
  constructor
  · intro eq
    have fw := ((included_iff v f g).mp (fun _ h => eq ▸ h)).2
    have bw := ((included_iff v g f).mp (fun _ h => eq.symm ▸ h)).2
    refine ⟨?_,fun w => ⟨fw w,bw w⟩⟩
    ext x
    have same : Active v f.test x ↔ Active v g.test x := ⟨fw (sees x),bw (sees x)⟩
    simp [exceptions,eq,same]
  · rintro ⟨e,h⟩
    apply member_ext
    intro x
    rw [reconstruct,reconstruct,e]
    exact or_congr Iff.rfl (h (sees x))

def assumed (x : N) : Option N → Prop
  | none => True
  | some a => member a x

/-- Only the monotone component may assume self-membership for
this test. The naming part has already been checked separately. -/
theorem diagonal (v : P → N) (f : Form P) :
    let x := value v f
    member x x ↔ (∃ p ∈ f.names, v p = x) ∨ f.test.Holds (assumed x ∘ Option.map v) := by
  intro x
  constructor
  · intro self
    rcases (mem_value ..).mp self with named | general
    · exact Or.inl named
    · exact Or.inr (f.test.mono (by rintro (_|a) h; exact trivial; exact h) general)
  · rintro (named|hit)
    · exact (mem_value ..).mpr (Or.inl named)
    · apply (AdjoinSelf.fixed_iff x).mp
      apply AdjoinSelf.cancel
      apply (mem_value v f _).mpr
      right
      refine f.test.mono ?_ hit
      rintro (_|a) h
      · exact AdjoinSelf.self x
      · exact AdjoinSelf.includes (x := x) (z := v a) h

/-- A monotone component that can fire anywhere fires at the
universal point. -/
theorem inhabited_iff (v : P → N) (t : Test P) :
    (∃ x, Active v t x) ↔ Active v t univSet := by
  constructor
  · rintro ⟨x,hit⟩
    refine t.mono ?_ hit
    rintro (_|a) _
    · exact member_univ_self
    · exact member_univ _
  · exact fun h => ⟨_,h⟩

end Mettapedia.SetTheory.Hyperuniverse.PositiveFactors
