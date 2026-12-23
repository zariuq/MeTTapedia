module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixExecution

/-!
# Every successful translation has a finite table of its own

A list of blocks determines all the proof pairs at its prefixes.
They suffice to realize this behavior, even if the original policy
is infinite or lacks a decision procedure. The construction keeps
the same cuts throughout.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

def ledger (rs : List (Row f)) : Table A B :=
  (List.range (rs.length+1)).filterMap fun n => recover (rs.take n)

theorem ledger_iff (rs : List (Row f)) (p : History A) (q : History B) :
    (p,q) ∈ ledger rs ↔ ∃ us, us <+: rs ∧ Segments p q us := by
  rw [ledger,List.mem_filterMap]
  constructor
  · rintro ⟨i,_,read⟩
    exact ⟨rs.take i,List.take_prefix _ _,(recover_iff ..).mp read⟩
  · rintro ⟨us,⟨tail,rfl⟩,ok⟩
    refine ⟨us.length,List.mem_range.mpr (by simp),?_⟩
    rw [List.take_left]
    exact (recover_iff ..).mpr ok

theorem ledger_size (rs : List (Row f)) : (ledger rs).length ≤ rs.length := by
  have empty : recover (f := f) [] = none := rfl
  rw [ledger,List.range_succ_eq_map,List.filterMap_cons]
  simp only [List.take_zero,empty]
  exact List.length_filterMap_le _ _ |>.trans (by simp)

theorem ledger_test (rs : List (Row f)) (R : History A → History B → Prop) :
    Licensed R rs ↔ ∀ p q, (p,q) ∈ ledger rs → R p q := by
  constructor
  · intro ok p q mem
    obtain ⟨us,pre,seg⟩ := (ledger_iff ..).mp mem
    exact ok _ pre p q seg
  · intro h us pre p q seg
    exact h _ _ ((ledger_iff ..).mpr ⟨us,pre,seg⟩)

theorem ledger_runs (rs : List (Row f)) (p : History A) (q : History B) :
    (p,q) ∈ ledger rs ↔ (player rs).image p = some q :=
  (ledger_iff rs p q).trans (plays rs p q).symm

theorem ledger_checked (rs : List (Row f)) : (uncovered f (ledger rs)).isEmpty = true := by
  apply (decides ..).mpr
  exact ⟨{player rs},fun p q => by simp [ledger_runs]⟩

theorem compact (R : History A → History B → Prop) (f : State A → State B)
    (p : History A) (q : History B) :
    (interior R f).carries p q ↔
      ∃ t : Table A B, (uncovered f t).isEmpty = true ∧ (p,q) ∈ t ∧
        t.length ≤ (word p.block.val).length ∧ (∀ x y, (x,y) ∈ t → R x y) := by
  constructor
  · intro h
    obtain ⟨rs,ok,seg⟩ := (interior_iff ..).mp h
    refine ⟨ledger rs,ledger_checked rs,(ledger_iff ..).mpr
      ⟨rs,⟨[],List.append_nil _⟩,seg⟩,?_,(ledger_test ..).mp ok⟩
    rw [← seg.2.2.1,source,List.length_map]
    exact ledger_size rs
  · rintro ⟨t,passes,member,_,small⟩
    exact greatest R (interpreter f t)
      (fun x y h => small x y (licensed f t x y h)) ((full f t passes p q).mpr member)

theorem every_finite {L M : Language} (a : Arrow L M) (p : History L.stage) (q : History M.stage) :
    a.carries p q ↔ ∃ t : Table L.stage M.stage, (uncovered a.term t).isEmpty = true ∧
      (p,q) ∈ t ∧ t.length ≤ (word p.block.val).length ∧
      (∀ x y, (x,y) ∈ t → a.carries x y) := by
  have h := compact a.carries a.term p q
  rw [(exact_iff ..).mpr (every a)] at h
  exact h

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
