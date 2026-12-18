module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCalls

/-!
# Binding sites under a change of argument order

A named permutation preserves the capture depth of every unknown in
a linear pattern. The fields may have binders of different depths.
The argument uses the disjointness of their free names, so it covers
both schema matching and returned answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {u v : Pattern} (same : Guarded.together u v)

namespace Sites

private theorem captured {x : String} {k d : Nat} {p : Pattern}
    (seen : captureDepth x d p = some k) : x ∈ p.freeFvarNames := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar => contradiction
  | hfvar y =>
    rw [captureDepth] at seen
    split at seen
    · rename_i h
      rw [Pattern.freeFvarNames,beq_iff_eq.mp h]
      exact List.mem_cons_self
    · contradiction
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih seen
  | hsubst a b left right =>
    rw [captureDepth] at seen
    rw [Pattern.freeFvarNames,List.mem_append]
    split at seen
    · rename_i h
      cases seen
      exact .inl (left h)
    · exact .inr (right seen)
  | happly op xs ih =>
    rw [captureDepth] at seen
    obtain ⟨p,hp,atp⟩ := captureDepthList_some_mem seen
    rw [Pattern.freeFvarNames,Pattern.freeFvarNamesList_eq_flatMap]
    exact List.mem_flatMap.mpr ⟨p,hp,ih _ hp atp⟩
  | hcollection kind xs rest ih =>
    rw [Pattern.freeFvarNames,Pattern.freeFvarNamesList_eq_flatMap,List.mem_append]
    cases rest <;> rw [captureDepth] at seen <;> split at seen
    all_goals first
    | rename_i h
      cases seen
      obtain ⟨p,hp,atp⟩ := captureDepthList_some_mem h
      exact .inl (List.mem_flatMap.mpr ⟨p,hp,ih _ hp atp⟩)
    | try contradiction
    split at seen
    · rename_i h
      apply Or.inr
      rw [beq_iff_eq.mp h]
      exact List.mem_cons_self
    · contradiction

private theorem perm_linear {xs ys : List Pattern} (perm : xs.Perm ys)
    (linear : (Pattern.freeFvarNamesList xs).Nodup) : (Pattern.freeFvarNamesList ys).Nodup := by
  rw [Pattern.freeFvarNamesList_eq_flatMap] at linear ⊢
  exact (perm.flatMap_right _).nodup linear

theorem swap (x : String) (d : Nat) {xs ys : List Pattern} (perm : xs.Perm ys)
    (linear : (Pattern.freeFvarNamesList xs).Nodup) :
    captureDepthList x d xs = captureDepthList x d ys := by
  induction perm with
  | nil => rfl
  | cons p _ ih =>
    rw [Pattern.freeFvarNamesList] at linear
    rw [captureDepthList,captureDepthList,ih (List.nodup_append.mp linear).2.1]
  | swap p q ps =>
    rw [Pattern.freeFvarNamesList,Pattern.freeFvarNamesList] at linear
    simp only [captureDepthList]
    cases atP : captureDepth x d p <;> cases atQ : captureDepth x d q <;> try rfl
    exact False.elim ((List.nodup_append.mp linear).2.2 x (captured atQ) x
      (List.mem_append.mpr (.inl (captured atP))) rfl)
  | trans p _ left right => exact (left linear).trans (right (perm_linear p linear))

private theorem mapped (x : String) (d : Nat) {f : Pattern → Pattern} {xs : List Pattern}
    (each : ∀ p ∈ xs, p.freeFvarNames.Nodup → captureDepth x d p = captureDepth x d (f p))
    (linear : (Pattern.freeFvarNamesList xs).Nodup) :
    captureDepthList x d xs = captureDepthList x d (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [Pattern.freeFvarNamesList] at linear
    obtain ⟨one,rest,_⟩ := List.nodup_append.mp linear
    rw [List.map_cons,captureDepthList,captureDepthList,
      each p List.mem_cons_self one,ih (fun t m => each _ (List.mem_cons_of_mem _ m)) rest]

include named in
theorem pattern (p : Pattern) (linear : p.freeFvarNames.Nodup) (x : String) (d : Nat) :
    captureDepth x d p = captureDepth x d (term r.action p) := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar | hfvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih linear _
  | hsubst a b left right =>
    rw [Pattern.freeFvarNames] at linear
    simp only [term,captureDepth,left (List.nodup_append.mp linear).1,
      right (List.nodup_append.mp linear).2.1]
  | happly op xs ih =>
    have order := (reorder.perm (xs := xs) (positions named op xs.length)).symm
    rw [r.acts named,reorder.map,captureDepth,captureDepth]
    apply (swap x d order linear).trans
    exact mapped x d (fun p hp m => ih _ (order.mem_iff.mpr hp) m d) (perm_linear order linear)
  | hcollection k xs rest ih =>
    rw [Pattern.freeFvarNames] at linear
    have body := mapped x d (f := term r.action) (xs := xs)
      (fun p hp m => ih p hp m d) (List.nodup_append.mp linear).1
    cases rest <;> simp only [term,Control.OperatorTemplates.args,captureDepth,body]

include named in
theorem root (p : Pattern) (linear : p.freeFvarNames.Nodup) :
    Guarded.together p (term r.action p) := fun x => pattern r named p linear x 0

#print axioms root

end Sites

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
