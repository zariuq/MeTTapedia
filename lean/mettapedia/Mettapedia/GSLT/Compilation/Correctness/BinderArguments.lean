module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-!
# Argument selection for an implicit binder telescope

Scopes are listed inside out. A complete naming can express an exchange.
An anonymous argument supplied by an implicit function field uses its
local position. When names differ, the common outer telescope can be
used if every shared label stays at its position. Partial exchanges
cannot be completed by guessing.

Lexical occurrences of a bound variable are resolved earlier. Here a
name is a label on a dependency of a schematic parameter. The use of
a parameter and the recovery of its value are separate questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderArguments

open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open CoreReduction (Binding Site)

export BinderPositions (Scope Unambiguous index slot named aligned positions select)

theorem positional (size depth : Nat) :
    (positions size depth).map Pattern.bvar = CaptureBindingSpec.captureSpine size depth := by
  simp [positions,CaptureBindingSpec.captureSpine,List.map_map,Function.comp_def]

/-- The public reader and the typed selector supply identical indices,
including the condition distinguishing a projected telescope. -/
theorem occurrence (d : Binding) (ys : Scope) (anchored : Bool) (js : List Nat) :
    CoreReduction.arguments d ys anchored = some (js.map Pattern.bvar) ↔
      select d.names ys = some js ∧ (anchored → named d.names ys = some js) := by
  rw [← BinderPositions.selected]
  simp only [CoreReduction.arguments,Option.map_eq_some_iff]
  constructor
  · rintro ⟨xs,hit,same⟩
    have injective : Function.Injective Pattern.bvar := fun _ _ h => Pattern.bvar.inj h
    have eq : xs = js := List.map_injective_iff.mpr injective same
    exact eq ▸ hit
  · exact fun hit => ⟨js,hit,rfl⟩

variable {xs ys : Scope} {args : List Nat}

theorem readings (ok : named xs ys = some args) :
    args.length = xs.length ∧
      ∀ i (hi : i < xs.length) (ha : i < args.length),
        slot ys xs[i] i = some args[i] := by
  have found := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp ok)
  refine ⟨by simpa using found.1.symm,?_⟩
  intro i hi ha
  simpa only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add] using
    found.2 i (by simpa) ha

theorem slot_choice {y : Option String} {i j : Nat} (ok : slot ys y i = some j) :
    (ys[j]? = some none ∧ j = i) ∨ (∃ x, y = some x ∧ ys[j]? = some (some x)) := by
  unfold slot at ok
  cases h : y.bind (index ys) with
  | none =>
    rw [h] at ok
    simp only [Option.orElse_none] at ok
    split at ok
    · obtain rfl := Option.some.inj ok
      exact .inl ⟨by assumption,rfl⟩
    · contradiction
  | some a =>
    rw [h] at ok
    obtain rfl := Option.some.inj ok
    obtain ⟨name,rfl,idx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bound,same,_⟩ := List.findIdx?_eq_some_iff_getElem.mp idx
    exact .inr ⟨name,rfl,by rw [List.getElem?_eq_getElem bound,beq_iff_eq.mp same]⟩

theorem named_distinct (ok : named xs ys = some args) (unique : Unambiguous xs) :
    args.Nodup := by
  obtain ⟨size,atIndex⟩ := readings ok
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt collide
  have il := hi.trans_eq size
  have jl := hj.trans_eq size
  have first := slot_choice (atIndex i il hi)
  have last := slot_choice (atIndex j jl hj)
  rw [collide] at first
  rcases first with ⟨_,ei⟩ | ⟨x,one,hx⟩ <;> rcases last with ⟨_,ej⟩ | ⟨y,two,hy⟩
  · exact (Nat.ne_of_lt lt) (ei.symm.trans ej)
  · grind
  · grind
  · have eq : x = y := Option.some.inj (Option.some.inj (hx.symm.trans hy))
    have disjoint := List.pairwise_iff_getElem.mp unique i j il jl lt
    simp [one,two,eq] at disjoint

theorem positional_distinct (size depth : Nat) : (positions size depth).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj
  simp [positions]

/-- A complete naming with distinct source labels, or a positional
renaming, supplies an injective spine. -/
theorem distinct (ok : select xs ys = some args) (unique : Unambiguous xs) :
    args.Nodup := by
  unfold select at ok
  cases hit : named xs ys with
  | some js =>
    simp only [hit] at ok
    cases ok
    exact named_distinct hit unique
  | none =>
    simp only [hit] at ok
    split at ok
    · cases ok
      exact positional_distinct _ _
    · contradiction

theorem bounds (ok : select xs ys = some args) :
    args.length = xs.length ∧ ∀ j ∈ args, j < ys.length := by
  unfold select at ok
  cases hit : named xs ys with
  | some js =>
    simp only [hit] at ok
    cases ok
    obtain ⟨size,slots⟩ := readings hit
    refine ⟨size,?_⟩
    intro j mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    rcases slot_choice (slots i (hi.trans_eq size) hi) with ⟨p,_⟩ | ⟨_,_,p⟩ <;>
      exact (List.getElem?_eq_some_iff.mp p).choose
  | none =>
    simp only [hit] at ok
    split at ok
    · rename_i valid
      cases ok
      refine ⟨by simp [positions],?_⟩
      intro j mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have := List.mem_range.mp hi
      omega
    · contradiction

/-- Every label visible at both ends still names its first lexical
occurrence. In particular every uniquely shared binder is preserved. -/
theorem shared (ok : select xs ys = some args)
    {x : String} {i j : Nat} (declared : xs[i]? = some (some x)) (visible : index ys x = some j) :
    args[i]? = some j := by
  obtain ⟨hi,atName⟩ := List.getElem?_eq_some_iff.mp declared
  unfold select at ok
  cases hit : named xs ys with
  | some js =>
    simp only [hit] at ok
    cases ok
    obtain ⟨size,slots⟩ := readings hit
    have inside : i < args.length := hi.trans_eq size.symm
    rw [List.getElem?_eq_getElem inside]
    simpa [slot,atName,visible] using (slots i hi inside).symm
  | none =>
    simp only [hit] at ok
    split at ok
    · rename_i valid
      cases ok
      have equal := List.all_eq_true.mp valid.2.2.2 (some x,i)
        (List.mem_zipIdx_iff_getElem?.mpr declared)
      simp [visible] at equal
      simp [positions,hi,equal]
    · contradiction

end Mettapedia.GSLT.Compilation.Correctness.BinderArguments

#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.distinct
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.shared
