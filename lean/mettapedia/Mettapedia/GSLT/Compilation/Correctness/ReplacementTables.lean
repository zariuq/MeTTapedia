module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementPrograms

/-!
# Receiving table answers in a permuted schema

A known field is sent in its actual scope and checked for alpha
agreement. A new field is first moved back to its binding site.
Incoming and outgoing paths may differ, since the argument has
changed position. The enclosing tuple retains its field order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {u v : Pattern} (same : Guarded.together u v)

open Engine DeclaredInstantiation

namespace Assignment

variable {bs cs : Bindings} {f : Control.OperatorTemplates.Action}
  (a : Assignment f bs cs) {b c more : Bindings} (reply : Assignment f b c)

include a reply in
theorem exactMerge (ok : mergeBindings bs b = some more) :
    ∃ out, mergeBindings cs c = some out ∧ Assignment f more out := by
    change mergeBindingsWith (· == ·) bs b = some more at ok
    have allowed : (mergeBindingsWith (· == ·) cs c).isSome := by
      apply mergeBindingsWith_isSome reply.distinct
      intro x p q left right
      rw [a.lookup] at left
      rw [reply.lookup] at right
      obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp left
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp right
      exact beq_iff_eq.mpr (congrArg (term f) (beq_iff_eq.mp (agree_of_mergeBindingsWith_eq_some ok hs ht)))
    obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp allowed
    refine ⟨out,found,of_lookup (mergeBindingsWith_nodup ok a.unique)
      (mergeBindingsWith_nodup found a.distinct) ?_⟩
    intro x
    rw [lookup_of_mergeBindingsWith_eq_some found,lookup_of_mergeBindingsWith_eq_some ok,
      a.lookup,reply.lookup]
    cases bs.lookup x <;> rfl

end Assignment

namespace Tables

variable {bs cs : Bindings} (a : Assignment r.action bs cs)

include named same in
theorem forward (n i d : Nat) (x : String) (src dst : List Nat) (p : Pattern) :
    ((implicitFrame v n).sending cs i x dst d).act (term r.action p) =
      (((implicitFrame u n).sending bs i x src d).act p).map (term r.action) := by
  simp only [Frame.sending,Frame.forward,atUse,implicitFrame,Bool.false_eq_true,↓reduceIte,same x]
  cases captureDepth x 0 v with
  | none => rfl
  | some => exact r.movement named _ _ _

include named same a in
theorem compare (n i : Nat) (x : String) (src dst : List Nat) (d : Nat) (p q : Pattern)
    (read : (implicitFrame u n).compareAt bs i x src d p = some q) :
    (implicitFrame v n).compareAt cs i x dst d (term r.action p) = some (term r.action q) := by
  rw [Frame.compareAt] at read ⊢
  rw [a.lookup]
  cases found : bs.lookup x with
  | none =>
    rw [found] at read
    exact Replies.capture r named same x src dst d p q read
  | some existing =>
    simp only [found,Option.map_some,Option.bind_eq_bind] at read ⊢
    obtain ⟨expected,sent,check⟩ := Option.bind_eq_some_iff.mp read
    split at check
    · rename_i valid
      cases check
      rw [forward r named same n i d x src dst (bs := bs),sent]
      simp only [Option.map_some,Option.bind_some,agrees r named valid,↓reduceIte]
    · contradiction

include named same a in
theorem slot (n i : Nat) (x : String) (p : Pattern) {b : Bindings}
    (read : b ∈ (implicitFrame u n).receive bs i (.fvar x) p) :
    ∃ c ∈ (implicitFrame v n).receive cs i (.fvar x) (term r.action p), Assignment r.action b c := by
  rw [Frame.receive] at read ⊢
  rw [a.lookup]
  cases found : bs.lookup x with
  | none =>
    rw [found] at read
    obtain ⟨keys,out⟩ := Replies.single (Replies.capture r named same) (p := p) (a := []) (d := n) (x := x) read
    obtain ⟨c,matchAt,paired⟩ := out []
    exact ⟨c,matchAt,keys.symm.nodup (by simp),paired⟩
  | some existing =>
    simp only [found,Option.map_some] at read ⊢
    split at read
    · rename_i agreesAt
      obtain rfl := List.mem_singleton.mp read
      rw [forward r named same n i n x [] [] (bs := bs)]
      cases sent : ((implicitFrame u n).sending bs i x [] n).act existing with
      | none => rw [sent] at agreesAt;contradiction
      | some expected =>
        rw [sent] at agreesAt
        have valid : Frame.agrees p expected := agreesAt
        exact ⟨[],by simp [agrees r named valid],by simp,.refl _⟩
    · contradiction

variable {l k : Syntax.LanguageDef.Source} {env other : RelationEnv}

theorem builtin {f : Control.OperatorTemplates.Action} {rel input row}
    (answered : row ∈ builtinRelationTuples l rel input) :
    row.map (term f) ∈ builtinRelationTuples k rel (input.map (term f)) := by
  unfold builtinRelationTuples at answered
  split at answered
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at answered
    rcases answered with rfl | rfl <;> simp [builtinRelationTuples]
  · contradiction

include named same a in
theorem provides (provider : Supplies r.action env other) (n : Nat) {rel args row}
    (found : row ∈ Guard.provided (some (implicitFrame u n)) env l bs rel args) :
    row.map (term r.action) ∈ Guard.provided (some (implicitFrame v n)) other k cs rel
      (args.map (term r.action)) := by
  rw [Guard.provided] at found ⊢
  rw [Assignment.offer r named a (fun x _ => same x)]
  cases offered : Guard.offer (some (implicitFrame u n)) bs args with
  | none => rw [offered] at found;contradiction
  | some request =>
    rw [offered] at found
    exact List.mem_append.mpr ((List.mem_append.mp found).imp builtin (provider rel request row))

#print axioms compare
#print axioms slot
#print axioms provides

end Tables

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
