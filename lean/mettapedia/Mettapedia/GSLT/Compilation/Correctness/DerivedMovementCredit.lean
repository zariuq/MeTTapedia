module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementCyclesFinite
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementDelay

/-!
# Extracting a progress bound from the same finite test

Count reachable endpoints in the graph of suppressed commands,
excluding the current one. Along each suppressed firing this
quantity decreases strictly. Conversions may stay inside a class
of mutually reachable terms.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Cycle

open Mettapedia.Logic.Relation (reachFrom mem_reachFrom_iff self_mem_reachFrom)
variable {X Y : Object} {r : Map X Y} {table : Word}

def credit (table : Word) (x : Pattern) : ℕ :=
  if used : x ∈ terms table then (reachFrom (arrow table) ⟨x,used⟩).card - 1 else 0

theorem limit (table : Word) (x : Pattern) :
    credit table x ≤ (terms table).card - 1 := by
  rw [credit]
  split
  · rename_i h
    have le := Finset.card_le_univ (reachFrom (arrow table) ⟨x,h⟩)
    simpa [Point] using Nat.sub_le_sub_right le 1
  · exact Nat.zero_le _

theorem decreases (safe : risk table = false) {c : Command} (hit : c ∈ table) :
    (proper [c]).length + credit table c.last ≤ credit table c.first := by
  obtain ⟨a,b⟩ := endpoints _ hit
  let x : Point table := ⟨_,a⟩
  let y : Point table := ⟨_,b⟩
  have one : arrow table x y := ⟨_,hit,rfl,rfl⟩
  have subset : reachFrom (arrow table) y ⊆ reachFrom (arrow table) x :=
    fun _ e => mem_reachFrom_iff.mpr (.head one (mem_reachFrom_iff.mp e))
  rw [credit,credit,dite_eq_left b,dite_eq_left a]
  change (proper [c]).length + ((reachFrom (arrow table) y).card - 1) ≤
    (reachFrom (arrow table) x).card - 1
  cases yes : c.event with
  | none =>
    have le := Finset.card_le_card subset
    simp only [proper,List.filterMap_cons,yes,List.filterMap_nil,List.length_nil]
    omega
  | some e =>
    have strict : reachFrom (arrow table) y ⊂ reachFrom (arrow table) x := by
      refine ⟨subset,fun back => ?_⟩
      have loop : risk table := by
        rw [risk,decide_eq_true_eq]
        exact ⟨x,y,⟨c,hit,rfl,rfl,Option.isSome_of_eq_some yes⟩,back (self_mem_reachFrom x)⟩
      rw [safe] at loop
      contradiction
    have lt := Finset.card_lt_card strict
    have pos := Finset.card_pos.mpr ⟨_,self_mem_reachFrom (r := arrow table) y⟩
    simp only [proper,List.filterMap_cons,yes,List.filterMap_nil,List.length_nil,List.length_cons]
    omega

def reserve (cover : Covers r table) (safe : risk table = false) : Reserve r where
  limit := (terms table).card - 1
  value := credit table
  bounded := limit table
  spend := fun {c _} h gone => decreases safe ((cover c).mpr ⟨_,h,gone⟩)

theorem enough (cover : Covers r table) (safe : risk table = false)
    {x : Run X} {y : Run Y} (ok : r.runs x y) {i n : ℕ}
    (seen : max 1 (terms table).card * n ≤ x.count i) : n ≤ y.count i := by
  apply (reserve cover safe).within ok
  have equal : (reserve cover safe).limit+1 = max 1 (terms table).card := by
    change (terms table).card - 1 + 1 = _
    omega
  rwa [equal]

end Cycle

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
