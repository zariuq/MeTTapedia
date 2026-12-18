module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
public import Mettapedia.GSLT.Control.TemplateAction

/-!
# Agreement on the positions of operation arguments

For named replacement the declaration reader relocates each explicit
occurrence by its position, while the expression interpreter follows
the unique use of its corresponding variable. They give the same
destination. For binary packing the position lies one level deeper,
inside the new collection field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.ModuleSource
open Control.OperatorTemplates (Visit independent mask position Linear linear linear_iff found lookup)
open ContextSubstitution (substitute)

private theorem separate {i : ℕ} {xs : List Pattern} {n : ℕ}
    (inside : xs ⊆ parameters n) (apart : .bvar i ∉ xs) :
    xs.all (independent i) := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (inside hx)
  have different : j ≠ i := fun same => apart (same ▸ hx)
  simp [independent,mask,substitute,different]

private theorem located {i : ℕ} (left right : List Pattern) (apart : .bvar i ∉ left) :
    (left ++ .bvar i :: right).findIdx? (· == Pattern.bvar i) = some left.length := by
  induction left with
  | nil => simp [List.findIdx?_cons]
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at apart
    rw [List.cons_append,List.findIdx?_cons]
    simp [Ne.symm apart.1,ih apart.2]

private theorem places {xs : List Pattern} {n : ℕ} (perm : xs.Perm (parameters n))
    (i : ℕ) (inside : i < n) (op : String) :
    ∃ j, Visit i (.apply op xs) [j] ∧ xs.findIdx? (· == Pattern.bvar i) = some j := by
  have nodup : xs.Nodup := perm.symm.nodup (List.nodup_range.map (fun _ _ h => Pattern.bvar.inj h))
  have p := perm.mem_iff.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr inside,rfl⟩)
  obtain ⟨left,right,rfl⟩ := List.append_of_mem p
  obtain ⟨_,rest,both⟩ := List.nodup_append.mp nodup
  have apart : .bvar i ∉ left := fun m => both _ m _ List.mem_cons_self rfl
  have rightOnly := (List.nodup_cons.mp rest).1
  refine ⟨left.length,.through ?_ ?_ .here,located left right apart⟩
  · exact separate (n := n) (fun _ h => perm.mem_iff.mp (List.mem_append_left _ h)) apart
  · exact separate (n := n)
      (fun _ h => perm.mem_iff.mp (List.mem_append_right _ (List.mem_cons_of_mem _ h))) rightOnly

namespace Image

variable {old new : GrammarRule} (r : Image old new)

theorem at_parameter (named : namedArguments? old new) (i : Nat) (inside : i < old.params.length) :
    ∃ j, Visit i r.body [j] ∧
      ReplacementOccurrences.child r.assign old.params.length i = some [j] := by
  have perm := planArgAction_named_occurrences (arguments := parameters old.params.length) r named (by simp [parameters])
  obtain ⟨j,visit,atIndex⟩ := places perm i inside new.label
  refine ⟨j,visit,?_⟩
  unfold ReplacementOccurrences.child
  change (match r.assign (parameters old.params.length) with
    | [.collection _ xs _] => do return [0,← xs.findIdx? (· == Pattern.bvar i)]
    | xs => do return [← xs.findIdx? (· == Pattern.bvar i)]) = _
  split
  · rename_i k xs rest eq
    have impossible := perm.mem_iff.mp (eq.symm ▸ (show Pattern.collection k xs rest ∈
      [Pattern.collection k xs rest] from List.mem_cons_self))
    obtain ⟨_,_,bad⟩ := List.mem_map.mp impossible
    contradiction
  · simp [atIndex]

theorem linear_action (named : namedArguments? old new) : Linear r.action := by
  have one : linear r.rule = true := by
    refine (linear_iff _).mpr fun i hi => ?_
    obtain ⟨j,h,_⟩ := r.at_parameter named i hi
    exact ⟨[j],h,by simp⟩
  simpa only [Linear,action,List.all_cons,List.all_nil,Bool.and_true] using one

theorem same_position (named : namedArguments? old new) (i : Nat) (inside : i < old.params.length) :
    ReplacementOccurrences.child r.assign old.params.length i =
      some (position r.action old.label old.params.length i) := by
  obtain ⟨j,h,path⟩ := r.at_parameter named i inside
  have issued : lookup r.action old.label old.params.length = some r.rule := by
    simp [lookup,action,rule]
  rw [position,issued,path]
  change some [j] = some ((Control.OperatorTemplates.find i r.body).getD [])
  rw [found h]
  rfl

theorem pack_position (unnamed : namedArguments? old new = false) (i : Nat)
    (inside : i < old.params.length) :
    ReplacementOccurrences.child r.assign old.params.length i = some [0,i] := by
  obtain ⟨a,t,k,shape,packed⟩ := r.packed unnamed
  have len := (checkReplacementTyping_packed r.typed unnamed shape).2.1
  rw [len] at inside ⊢
  rw [packed]
  interval_cases i <;> rfl

#print axioms linear_action
#print axioms same_position
#print axioms pack_position

end Image
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
