module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeIndexedPremiseScan

/-!
# Posting order preserves multiplicity of legal port choices

Takes choose distinct occurrence identities. Reads may
share an occurrence but cannot read a taken occurrence.
A permutation of any candidate list induces a permutation
of the whole family, including repeated occurrences of
the same value in different positions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.PostingChoiceFamilies

open Derivation.AnswerTable (choices mem_choices)

def family (takes reads : List (List ℕ)) : List (List ℕ × List ℕ) :=
  ((choices id takes).filter fun taken => decide taken.Nodup).flatMap fun taken =>
    (choices (fun candidates => candidates.filter fun i => !taken.contains i) reads).map fun observed => (taken, observed)

private theorem product_perm {A : Type*} (keep : A → Bool) {first second : List (List A)}
    (blocks : List.Forall₂ List.Perm first second) :
    (choices (fun candidates => candidates.filter keep) first).Perm
      (choices (fun candidates => candidates.filter keep) second) := by
  induction blocks with
  | nil => rfl
  | cons head _ ih =>
    exact (head.filter keep).flatMap fun occurrence _ => ih.map (List.cons occurrence)

private theorem take_perm {first second : List (List ℕ)} (blocks : List.Forall₂ List.Perm first second) :
    (choices id first).Perm (choices id second) := by
  induction blocks with
  | nil => rfl
  | cons head _ ih => exact head.flatMap fun occurrence _ => ih.map (List.cons occurrence)

theorem perm {take₁ take₂ read₁ read₂ : List (List ℕ)}
    (takes : List.Forall₂ List.Perm take₁ take₂) (reads : List.Forall₂ List.Perm read₁ read₂) :
    (family take₁ read₁).Perm (family take₂ read₂) := by
  unfold family
  exact ((take_perm takes).filter _).flatMap fun taken _ =>
    (product_perm (fun i => !(taken.contains i)) reads).map (taken, ·)

theorem legal (takes reads : List (List ℕ)) (taken observed : List ℕ) :
    (taken, observed) ∈ family takes reads ↔ taken.Nodup ∧
      List.Forall₂ (fun options id => id ∈ options) takes taken ∧
      List.Forall₂ (fun options id => id ∈ options ∧ id ∉ taken) reads observed := by
  unfold family
  constructor
  · intro result
    obtain ⟨consume, admitted, follows⟩ := List.mem_flatMap.mp result
    obtain ⟨inspect, listed, exact⟩ := List.mem_map.mp follows
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exact
    obtain ⟨ordered, distinct⟩ := List.mem_filter.mp admitted
    refine ⟨of_decide_eq_true distinct, (mem_choices id takes _).mp ordered, ?_⟩
    apply ((mem_choices _ reads _).mp listed).imp
    intro options id found
    simpa only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] using found
  · rintro ⟨distinct, found, available⟩
    refine List.mem_flatMap.mpr ⟨taken, List.mem_filter.mpr ⟨(mem_choices id _ _).mpr found, decide_eq_true distinct⟩, ?_⟩
    refine List.mem_map.mpr ⟨observed, (mem_choices _ _ _).mpr ?_, rfl⟩
    apply available.imp
    intro options id hit
    simpa only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] using hit

theorem from_occurrences {V : Type*} {nativeTakes plainTakes nativeReads plainReads : List (List (ℕ × V))}
    (takes : List.Forall₂ List.Perm nativeTakes plainTakes) (reads : List.Forall₂ List.Perm nativeReads plainReads) :
    (family (nativeTakes.map (List.map Prod.fst)) (nativeReads.map (List.map Prod.fst))).Perm
      (family (plainTakes.map (List.map Prod.fst)) (plainReads.map (List.map Prod.fst))) := by
  have identities {left right : List (List (ℕ × V))} (blocks : List.Forall₂ List.Perm left right) :
      List.Forall₂ List.Perm (left.map (List.map Prod.fst)) (right.map (List.map Prod.fst)) := by
    induction blocks with
    | nil => exact .nil
    | cons head _ ih => exact .cons (head.map Prod.fst) ih
  exact perm (identities takes) (identities reads)

/-- A fixed firing evaluator can reject or transform choices
    after the candidate enumeration without losing this law. -/
theorem evaluated {A : Type*} (evaluate : List ℕ × List ℕ → Option A)
    {take₁ take₂ read₁ read₂ : List (List ℕ)}
    (takes : List.Forall₂ List.Perm take₁ take₂) (reads : List.Forall₂ List.Perm read₁ read₂) :
    ((family take₁ read₁).filterMap evaluate).Perm ((family take₂ read₂).filterMap evaluate) :=
  (perm takes reads).filterMap evaluate

namespace Examples

theorem the_ordered_take_choices_of_two_equal_atoms :
    family [[7, 9], [7, 9]] [] = [([7, 9], []), ([9, 7], [])] := by decide +kernel

theorem one_occurrence_cannot_fill_two_take_ports :
    family [[7], [7]] [] = [] := by decide +kernel

theorem one_occurrence_can_fill_two_read_ports :
    family [] [[7], [7]] = [([], [7, 7])] := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.PostingChoiceFamilies
