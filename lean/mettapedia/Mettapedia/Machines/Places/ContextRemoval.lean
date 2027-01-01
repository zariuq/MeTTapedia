module

public import Mettapedia.Machines.Places.ResidueSupport
public import Mettapedia.Machines.Places.ShiftOrigin
public import Mettapedia.Machines.LiveImageRegions
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms.Shifts

/-!
# Removing an unused prefix of a binding context

An origin need not come from the current table. It can be checked by
an image comparison. A second worker may compute the inverse directly,
using the least loose position. Their common domain in the limit is
exactly the set of shifted terms. This is purely syntactic. Transporting
the result of a language judgment is a further obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ContextRemoval

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open ResidueSupport SupportShape SharedTerms
open ImageAgreement Delayed.BindingTrees

variable {H State : Type} {t u : Term H} {n : Nat}

theorem used (t : Term H) (i : Nat) :
    i ∈ support t ↔ SharedTerms.freeAt t i = true := by
  rw [mem_support,plan_free]

theorem remove (ok : Skips n (support t)) :
    Term.lift 0 n (lower 0 n t) = t := by
  apply lift_lower
  intro j lt
  rw [Nat.zero_add]
  cases e : SharedTerms.freeAt t j with
  | false => rfl
  | true => exact (Nat.not_lt.mpr (ok j ((used ..).mpr e)) lt).elim

theorem origin (lifted : Term.lift 0 n u = t) :
    Skips n (support t) ∧ lower 0 n t = u := by
  subst t
  refine ⟨?_,lower_lift _ _ _⟩
  intro i h
  exact ((freeAt_lift_zero _ _ _).mp ((used ..).mp h)).1

theorem exact_at (t u : Term H) (n : Nat) :
    Term.lift 0 n u = t ↔ Skips n (support t) ∧ lower 0 n t = u := by
  refine ⟨origin,?_⟩
  rintro ⟨clear,rfl⟩
  exact remove clear

theorem exists_iff (t : Term H) (n : Nat) :
    (∃ u, Term.lift 0 n u = t) ↔ Skips n (support t) :=
  ⟨fun ⟨_,h⟩ => (origin h).1,fun ok => ⟨_,remove ok⟩⟩

theorem many (terms : List (Term H)) (n : Nat) :
    (∃ bases : List (Term H), bases.map (Term.lift 0 n) = terms) ↔ Skips n (terms.flatMap support) := by
  constructor
  · rintro ⟨bases,rfl⟩ i mem
    obtain ⟨lifted,hl,use⟩ := List.mem_flatMap.mp mem
    obtain ⟨base,_,eq⟩ := List.mem_map.mp hl
    exact (origin eq).1 i use
  · intro h
    refine ⟨terms.map (lower 0 n),?_⟩
    rw [List.map_map]
    have same := List.map_congr_left (l := terms) (f := Term.lift 0 n ∘ lower 0 n) (g := id)
      (fun x mem => remove (fun i use => h i (List.mem_flatMap.mpr ⟨x,mem,use⟩)))
    exact same.trans (List.map_id _)

theorem common_bound {terms : List (Term H)} {width cap high : Nat} {mask : Nat → Bool}
    (info : Describes width high mask (terms.flatMap support))
    (room : n ≤ depth cap high mask) :
    ∃ bases : List (Term H), bases.map (Term.lift 0 n) = terms := (many ..).mpr (guarantee room info)

def maximum (cap : Nat) (t : Term H) : Nat := min cap ((above 0 t).getD cap)

theorem maximum_iff (cap n : Nat) (t : Term H) :
    n ≤ maximum cap t ↔ n ≤ cap ∧ ∃ u, Term.lift 0 n u = t := by
  rw [maximum,le_min_iff,exists_iff]
  have property := above_isLeast 0 t
  cases h : above 0 t with
  | none =>
    rw [h] at property
    simp only [SharedTerms.IsLeast,Nat.zero_add] at property
    exact ⟨fun ok => ⟨ok.1,fun i hi => (property i ((used ..).mp hi)).elim⟩,fun ok => ⟨ok.1,ok.1⟩⟩
  | some i =>
    rw [h] at property
    simp only [SharedTerms.IsLeast,Nat.zero_add] at property
    exact ⟨fun ok => ⟨ok.1,fun j hj => le_trans ok.2 (property.2 j ((used ..).mp hj))⟩,
      fun ok => ⟨ok.1,ok.2 i ((used ..).mpr property.1)⟩⟩

theorem widen {width cap high : Nat} {mask : Nat → Bool}
    (info : Describes width high mask (support t)) :
    depth cap high mask ≤ maximum cap t :=
  (maximum_iff ..).mpr ⟨((depth_iff ..).mp le_rfl).1,⟨_,remove (guarantee le_rfl info)⟩⟩

abbrev Subject (H : Type) := Binders.View (Term H)

def raised (n : Nat) (u : Term H) : Subject H := ⟨.lift n,0,u⟩

variable [DecidableEq H] (memo : History (Subject H) State) (safe : memo.hits ⊆ Images.machine.earlyRegion)

include safe in
theorem hint {space fuel : Nat}
    (found : Images.machine.attempt memo space fuel (raised n u) (raised 0 t) = true) :
    Term.lift 0 n u = t := by
  have eq := Images.machine.attempt_sound memo safe found
  change Term.lift 0 n u = Term.lift 0 0 t at eq
  rwa [Images.lift_id] at eq

include safe in
theorem every_origin (n : Nat) (u t : Term H) :
    (∃ budget, Images.machine.attempt memo budget budget (raised n u) (raised 0 t) = true) ↔
      Skips n (support t) ∧ lower 0 n t = u := by
  rw [Images.machine.some_budget_iff memo safe,← exact_at]
  change Term.lift 0 n u = Term.lift 0 0 t ↔ _
  rw [Images.lift_id]

include safe in
/-- A hint obtained before identifiers were reused is harmless
provided the comparison is performed on their current meanings. -/
theorem stale_hint {old : Term H} (changed : old ≠ u) (before : Term.lift 0 n old = t)
    (space fuel : Nat) :
    Images.machine.attempt memo space fuel (raised n u) (raised 0 t) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact changed ((origin before).2.symm.trans (origin (hint memo safe hit)).2)

end Mettapedia.Machines.Places.ContextRemoval
