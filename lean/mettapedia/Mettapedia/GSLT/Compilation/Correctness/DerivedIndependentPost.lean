module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentAfter

/-!
# Composition keeps every surviving receipt

First select from the original declarations and then transport the
selected blocks, or prepare the new local menus and select at the old
addresses. The two procedures return the identical checked history,
including on failure.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Menu

variable (m : Menu f) (u : Action B C g)

theorem play_word (p : History A) (is : List ℕ) (zs : List Event) :
    (∃ q, play m p is = some q ∧ word q.block.val = zs) ↔
      ∃ rs, rows m (authentic p.block.val) is = some rs ∧ target rs = zs := by
  constructor
  · rintro ⟨q,h,rfl⟩
    obtain ⟨rs,found,seg⟩ := (play_iff ..).mp h
    exact ⟨rs,found,seg.2.2.2⟩
  · rintro ⟨rs,yes,rfl⟩
    obtain ⟨src,ok⟩ := valid m yes
    obtain ⟨q,read⟩ := Independent.read (permits m) p.block (target rs) ⟨_,src,rfl,ok⟩
    exact ⟨⟨_,_,q⟩,(play_iff ..).mpr ⟨rs,yes,rfl,rfl,src,read.symm⟩,read⟩

/-- A new search with a nearby address cannot repair a rejected replay.
In both directions the exact original vector of positions is retained. -/
theorem later (p : History A) (is : List ℕ) (q : History C) :
    play (after m u) p is = some q ↔
      ∃ h, play m p is = some h ∧ imageOf u h = some q := by
  constructor
  · intro step
    obtain ⟨rs,old,run⟩ := (next_rows m u (authentic p.block.val) is _).mp
      ((play_word ..).mp ⟨q,step,rfl⟩)
    obtain ⟨h,prior,same⟩ := (play_word m p is (target rs)).mpr ⟨_,old,rfl⟩
    rw [← same] at run
    obtain ⟨b,hit,eq⟩ := (fixed_word u h.block _).mp run
    refine ⟨h,prior,?_⟩
    rw [imageOf,hit,Option.map_some]
    exact congrArg some (same_history _ _ eq)
  · rintro ⟨h,prior,seen⟩
    obtain ⟨rs,found,seg⟩ := (play_iff ..).mp prior
    obtain ⟨_,_,run⟩ := (fixed_iff ..).mpr seen
    rw [← seg.2.2.2] at run
    obtain ⟨z,ok,same⟩ := (play_word (after m u) p is _).mpr
      ((next_rows ..).mpr ⟨rs,found,run⟩)
    exact ok.trans (congrArg some (same_history _ _ same))

theorem receipt (p : History A) (is : List ℕ) (q : History C) :
    (is,q) ∈ issue (after m u) p ↔
      ∃ h, (is,h) ∈ issue m p ∧ imageOf u h = some q := by
  simp only [issued_iff,later]

theorem compiled : lift (permits (after m u)) =
    Derived.compose (lift (permits m)) (Derived.one (X := ⟨B⟩) (Y := ⟨C⟩) g u) := by
  rw [semantics,lift_comp,fixed_lift]

theorem sequence (p : History A) (is : List ℕ) :
    play (after m u) p is = (play m p is).bind (imageOf u) := by
  exact Option.ext fun z => (later ..).trans Option.bind_eq_some_iff.symm

end Menu

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
