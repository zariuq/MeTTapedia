module

public import Mettapedia.OSLF.MeTTaIL.DeterminedRequests

/-!
# A step request with new reply variables

A caller can decompose a structured reply, carrying the original
occurrences through the merge. We give a syntactic criterion for the
case where all the inputs are supplied and the output variables are
new. This proves an equality of the assignments, not just of success.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.NewReplies

open Syntax Match RuleBinding CaptureBindingSpec Substitution

def atOrigin : Passage → Bool
  | .keep => true
  | .blocked => false
  | .move d e => d == e
  | .apply ds d xs e ys _ =>
    d == e && ds.length == d && xs == captureSpine d d && ys == captureSpine d d

theorem atOrigin.act {p : Passage} (ok : atOrigin p) (v : Pattern) : p.act v = some v := by
  cases p with
  | keep => rfl
  | blocked => cases ok
  | move d e =>
    cases beq_iff_eq.mp ok
    simp [Passage.act,moveBVars,liftBVars_zero]
  | apply ds d xs e ys outer =>
    simp only [atOrigin,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨rfl,same⟩,rfl⟩,rfl⟩ := ok
    subst d
    exact Passage.at_spine ds outer v

def returns (f : Frame) (d : Nat) (t : Pattern) : Bool :=
  decide t.freeFvarNames.Nodup &&
    (spineOccurrences (fun _ => 0) .right [] d t).all fun o =>
      atOrigin (f.backward 1 o.occurrence.name o.occurrence.path o.depth)

variable {f : Frame} {bs : Bindings} {d : Nat} {s t : Pattern}

def Unbound (bs : Bindings) (t : Pattern) : Prop :=
  ∀ x ∈ t.freeFvarNames, bs.lookup x = none

theorem outputs (ok : returns f d t) (free : Unbound bs t) (v : Pattern) :
    Inputs.schematic.outputs f d t v (some bs) = matchPattern t v := by
  obtain ⟨linear,ports⟩ := Bool.and_eq_true_iff.mp ok
  have simple (read : OccurrenceReading)
      (here : ReadAlike read identityReading (spineOccurrences (fun _ => 0) .right [] d t)) :
      matchPatternReading Frame.agrees read [] d t v = matchPattern t v := by
    rw [matchPatternReading_congr _ _ _ _ _ _ _ here,
        (LinearReading.term Frame.agrees (· == ·) _ _ _ _ _ (of_decide_eq_true linear)).agree,
        matchPatternReading_identity]
  unfold Inputs.outputs
  cases addr : f.address with
  | none =>
    apply simple
    intro o m t
    have read := atOrigin.act (List.all_eq_true.mp ports o m) t
    simpa [Frame.backward,atUse,addr,Passage.act,Inputs.atBinding,identityReading] using read
  | some _ =>
    apply simple
    intro o m t
    have key := DeclaredInstantiation.mem_freeFvarNames_of_mem_spineOccurrences
      (fun _ => 0) .right [] d _ _ m
    rw [Frame.compareAt,free _ key]
    exact atOrigin.act (List.all_eq_true.mp ports o m) t

theorem join {a : Bindings} (eq : Pattern → Pattern → Bool) (b : Bindings)
    (fresh : ∀ x ∈ b.map Prod.fst, a.lookup x = none) (linear : (b.map Prod.fst).Nodup) :
    mergeBindingsWith eq a b = some (b.reverse ++ a) := by
  induction b generalizing a with
  | nil => rfl
  | cons pair b ih =>
    obtain ⟨x,v⟩ := pair
    obtain ⟨unique,more⟩ := List.nodup_cons.mp linear
    have absent := fresh x List.mem_cons_self
    simp only [Bindings.lookup,Option.map_eq_none_iff] at absent
    have other : ∀ y ∈ b.map Prod.fst, Bindings.lookup ((x,v)::a) y = none := by
      intro y m
      have diff : x ≠ y := by rintro rfl; contradiction
      simpa [Bindings.lookup,diff] using fresh y (List.mem_cons_of_mem _ m)
    simp only [mergeBindingsWith,List.foldlM_cons,absent,Option.bind_eq_bind,Option.bind_some,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih other more

theorem combine (ok : returns f d t) (free : Unbound bs t) {v : Pattern} {m : Bindings}
    (hit : m ∈ matchPattern t v) :
    Inputs.schematic.combine bs m = mergeBindings bs m := by
  have linear := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  rw [← matchPatternReading_identity [] 0] at hit
  have names := (LinearReading.term Frame.agrees (· == ·) _ _ _ _ _ linear).keys m hit
  have fresh : ∀ x ∈ m.map Prod.fst, bs.lookup x = none :=
    fun x h => free x (names.mem_iff.mp h)
  have uniq := names.nodup_iff.mpr linear
  exact (join _ _ fresh uniq).trans (join (· == ·) _ fresh uniq).symm

/-- All tests refer to the current frame. The assignment for a
quantified element may therefore have new local names. -/
theorem call (f : Frame) (supplied : Inputs.missing bs s = [])
    (input : DeterminedRequests.suppliedAt f f.sites d s)
    (ok : returns f d t) (free : Unbound bs t) (result : Bindings) :
    Inputs.schematic.request? f bs d s result = applyBindingsMoved? f.sites bs d s ∧
    (∀ v, Inputs.schematic.outputs f d t v (Inputs.schematic.enter? bs s result) = matchPattern t v) ∧
    ∀ v m, m ∈ matchPattern t v → Inputs.schematic.resolve? bs s m result = mergeBindings bs m := by
  have known := Fixed.supplied supplied result
  refine ⟨?_,fun v => ?_,fun v m hit => ?_⟩
  · rw [Inputs.request?,known]
    exact DeterminedRequests.send bs input
  · rw [known]; exact outputs ok free v
  · rw [Inputs.resolve?,known]; exact combine ok free hit

#print axioms call

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.NewReplies
