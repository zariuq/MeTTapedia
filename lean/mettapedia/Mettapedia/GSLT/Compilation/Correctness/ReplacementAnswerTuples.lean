module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementTables

/-!
# Table lookup with a threaded assignment

Each field of an answer is matched against the values known up to
that point. The result of a field is merged into the seed and kept
in the extension returned to the parent. Shared names across
different fields are checked in that order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {u v : Pattern} (same : Guarded.together u v)

open Engine

namespace Tables

variable {bs cs : Bindings} (a : Assignment r.action bs cs)

include named same a

theorem receive (d i : Nat) (p x : Pattern) (linear : p.freeFvarNames.Nodup)
    {b : Bindings} (read : b ∈ (implicitFrame u d).receive bs i p x) :
    ∃ c ∈ (implicitFrame v d).receive cs i (term r.action p) (term r.action x),
      Assignment r.action b c := by
  have act := Replies.read r named (compare r named same a d i) d p x linear (bs := b)
  cases p with
  | fvar => exact slot r named same a _ _ _ _ read
  | apply op xs => rw [r.acts named] at act ⊢; exact act read
  | _ => exact act read

theorem readFields (d i : Nat) (ps xs : List Pattern)
    (linear : ps.all fun p => decide p.freeFvarNames.Nodup)
    {b : Bindings} (read : b ∈ (implicitFrame u d).readFields bs i ps xs) :
    ∃ c ∈ (implicitFrame v d).readFields cs i (ps.map (term r.action)) (xs.map (term r.action)),
      Assignment r.action b c := by
  induction ps generalizing bs cs xs i b with
  | nil =>
    cases xs with
    | nil =>
      rw [Frame.readFields] at read
      obtain rfl := List.mem_singleton.mp read
      rw [List.map_nil,Frame.readFields]
      exact ⟨[],List.mem_cons_self,by simp,.refl _⟩
    | cons => simp [Frame.readFields] at read
  | cons p ps ih =>
    cases xs with
    | nil => simp [Frame.readFields] at read
    | cons x xs =>
      rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at linear
      rw [Frame.readFields] at read
      obtain ⟨left,received,tail⟩ := List.mem_flatMap.mp read
      obtain ⟨first,valid,paired⟩ := receive r named same a d i p x linear.1 received
      cases h : mergeBindings bs left with
      | none => rw [h] at tail;contradiction
      | some mid =>
        obtain ⟨current,accepted,still⟩ := a.exactMerge paired h
        rw [h] at tail
        obtain ⟨last,remainder,done⟩ := List.mem_filterMap.mp tail
        obtain ⟨more,next,pair⟩ := ih still (i+1) xs linear.2 remainder
        obtain ⟨answer,merged,about⟩ := paired.exactMerge pair done
        refine ⟨answer,?_,about⟩
        rw [List.map_cons,List.map_cons,Frame.readFields]
        refine List.mem_flatMap.mpr ⟨first,valid,?_⟩
        rw [accepted]
        exact List.mem_filterMap.mpr ⟨more,next,merged⟩

variable {l k : Syntax.LanguageDef.Source} {env other : RelationEnv} {T U : Setoid Pattern}

theorem presented (provider : Supplies r.action env other) (le : Preserves r.action T U)
    (d : Nat) {rel args out} (good : Sites.linear (.relationQuery rel args))
    (ok : PresentedQuery T env l bs rel args out (some (implicitFrame u d))) :
    ∃ result, Assignment r.action out result ∧
      PresentedQuery U other k cs rel (args.map (term r.action)) result (some (implicitFrame v d)) := by
  obtain ⟨row,present,shown,equivalent,extra,hit,built⟩ := ok
  have aligned : List.Forall₂ U.r (row.map (term r.action)) (shown.map (term r.action)) := by
    clear hit present
    induction equivalent with
    | nil => exact .nil
    | cons h _ ih => exact .cons (le h) ih
  obtain ⟨added,matched,atKeys⟩ := readFields r named same a d 0 args shown good hit
  obtain ⟨result,recovered,done⟩ := a.exactMerge atKeys built
  exact ⟨result,done,_,provides r named same a provider d present,
    _,aligned,added,matched,recovered⟩

#print axioms presented

end Tables

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
