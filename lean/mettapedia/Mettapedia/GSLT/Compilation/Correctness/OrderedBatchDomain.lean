module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchSweep

/-!
# The exact domain of the installed batch witness

The first quantified pass checks every offered member, including
repeated ones. Every other pass succeeds on that domain. Thus the
symbolic family also gives a refusal theorem independent of the
location of the first invalid atom.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Family (Pair Series Whole)
open Substitution (liftBVars liftBVars_zero)

open Native (Mark members)

variable {xs : List Pattern} {x : Pattern} {ms : List Mark} {z : Bindings}
def asking := schematic.localSites (first none) "xs" "x" (ask none "x")

theorem necessary
    (hit : Native.one .rows source input.definition asking (atX xs x)
      (ask none "x") (.base (atX xs x)) = some (ms,z)) : x ∈ eligible none := by
  by_contra no
  have noneSent : Guard.provided (some asking) source input.definition (atX xs x)
      (rel none) [.fvar "x"] = [] :=
    (provided (leg := none) (x := "x") (L := input.definition)
      rfl (viaX none xs x)).trans (ite_eq_right no)
  simp [Native.one,ask,Native.base,Native.query,Native.replies,noneSent,guard] at hit

theorem necessary_members {i : Nat} {ts : List Pattern}
    (hit : members .rows source input.definition asking (initial xs) "x" (ask none "x")
      i ts (ts.map fun x => .base (atX xs x)) = some ms) : Good ts := by
  induction ts generalizing ms i with
  | nil => exact fun _ h => nomatch h
  | cons u us ih =>
    simp only [List.map_cons,members,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨⟨here,z⟩,first,rest,tail,_⟩ := hit
    intro x mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact necessary first
    · exact ih tail x m

theorem necessary_group
    (hit : Native.one .rows source input.definition (first none) (initial xs) (testX none)
      (tested xs) = some (ms,z)) : Good xs := by
  obtain ⟨k,ts,ns,found,seen,_⟩ := (Native.group_iff ..).mp hit
  change some (vec xs) = some (Pattern.collection k ts none) at found
  cases found
  exact necessary_members seen

theorem sample_valid : (sample xs).valid source input.definition ↔ Good xs := by
  constructor
  · intro valid
    obtain ⟨ms,seen,_⟩ := (Native.read_iff .rows source input.definition _).mpr valid
    simp only [Native.read,sample,sweepProof,source_rules.2.2,Option.bind_eq_bind,
      Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at seen
    obtain ⟨_,_,⟨marks,z⟩,read,_⟩ := seen
    change Native.sequence _ _ _ _ _ (testX none :: _) (_ :: _) = _ at read
    simp only [Native.sequence,Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨⟨here,after⟩,hit,_⟩ := read
    exact necessary_group hit
  · intro ok
    exact (sweep_linked .direct ok 0).sound.1

theorem boxed_valid : (boxed xs).valid source input.definition ↔ Good xs :=
  (body.valid source_rules.1 (sweep xs) (finished xs) (sweepProof xs) none).trans sample_valid

theorem checked_iff :
    checkStep source input.definition (boxed xs).start (boxed xs).proof =
      some (boxed xs).finish ↔ Good xs :=
  by rw [checkStep_eq_some_iff]; exact boxed_valid

theorem phase_iff (p : Phase) :
    Native.accepts .rows (image p) source input.definition target output.definition (boxed xs) ↔
      Good xs := by
  rw [Native.accepts_iff]
  exact ⟨fun h => boxed_valid.mp h.sound.1,linked p⟩

theorem no_unmarked (p : Phase) (before after : List Pattern) (bad : x ≠ a) (other : x ≠ b) :
    ¬Native.accepts .rows (image p) source input.definition target output.definition
      (boxed (before ++ x :: after)) := by
  intro valid
  have present := (phase_iff p).mp valid x (by simp)
  exact (atom_cases present).elim bad other

#print axioms checked_iff
#print axioms phase_iff
#print axioms no_unmarked

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform
