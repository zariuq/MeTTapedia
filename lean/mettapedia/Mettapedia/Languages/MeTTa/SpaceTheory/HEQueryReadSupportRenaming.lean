module

public import Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming
public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceOpeningRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawQueryConsumerRenaming

@[expose] public section

/-!
# One protected name map across HE query replies

The opened states retain the coordinates already paired by the map.
A transported read protects the corresponding new names on both sides.
In particular the actual suffix merge preserves the occurrence word
and extends the protected interface by the support of its reached reads.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)
open IndexedQueryTrie (Trie)
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (Request Reply Query ReadRenaming Transports readSupport renameRead
  readSupport_renamed renameWord)

theorem classify_renamed (alphabet : Alphabet) (rename : String → String) (target : Value) :
    classify alphabet (target.rename rename) = classify alphabet target := by
  cases target <;> simp only [Value.rename_symbol, Value.rename_var, Value.rename_grounded, Value.rename_expression,
    classify]

/-- The exact branch either compares a literal fixed by variable
renaming, or opens the children by arity. The variable case goes
through the unifying branch instead. -/
theorem equalBranches_renamed (alphabet : Alphabet) (trie : Trie) (rename : String → String) (target : Value)
    (exactBranch : classify alphabet target ≠ .unifying) :
    equalBranches alphabet trie (target.rename rename) = equalBranches alphabet trie target := by
  cases target with
  | var name => exact (exactBranch rfl).elim
  | symbol head => rw [Value.rename_symbol]
  | grounded token => rw [Value.rename_grounded]
  | expression status children => simp only [Value.rename_expression, equalBranches, List.length_map]

theorem afterEqual_renamed (rename : String → String) (target : Value) (tail : List Value) :
    afterEqual (target.rename rename) (tail.map (Value.rename rename)) =
      (afterEqual target tail).map (Value.rename rename) := by
  cases target <;> simp only [Value.rename_symbol, Value.rename_var, Value.rename_grounded, Value.rename_expression,
    afterEqual, List.map_append]

theorem reserveRead_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    (related : RelatedOpening p live first second) (event : Request × Reply) :
    RelatedOpening p (live ++ readSupport event) (reserveRead first event.1 event.2)
      (reserveRead second (renameRead p event).1 (renameRead p event).2) := by
  change RelatedOpening p (live ++ readSupport event) (reserve first (readSupport event))
    (reserve second (readSupport (renameRead p event)))
  rw [readSupport_renamed]
  exact reserve_related related (readSupport event)

theorem reserveTrace_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    (related : RelatedOpening p live first second) (reads : Reads Request Reply) :
    RelatedOpening p (live ++ reads.flatMap readSupport)
      (reads.foldl (fun state event => reserveRead state event.1 event.2) first)
      ((reads.map (renameRead p)).foldl (fun state event => reserveRead state event.1 event.2) second) := by
  induction reads generalizing live first second with
  | nil => simpa only [List.flatMap_nil, List.append_nil, List.foldl_nil, List.map_nil] using related
  | cons event rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.foldl_cons, ← List.append_assoc]
    exact ih (reserveRead_related related event)

theorem reserveReads_related {A B : Type} {p : Equiv.Perm String} {live : List String} {first second : Opening}
    {readFirst readSecond : Request → Reply} {left : Query (Option A)} {right : Query (Option B)}
    (related : RelatedOpening p live first second) (rename : A → B)
    (transported : Transports p readFirst readSecond (Option.map rename) left right)
    {result : A} (available : (run readFirst left).answer = some result) :
    ∃ a b,
      (run readFirst (reserveReads left first)).answer = some (result,a) ∧
      (run readSecond (reserveReads right second)).answer = some (rename result,b) ∧
      RelatedOpening p (live ++ (run readFirst left).reads.flatMap readSupport) a b := by
  have also : (run readSecond right).answer = some (rename result) := by
    rw [← transported.result, available, Option.map_some]
  simp only [run_reserveReads, available, also, Option.map_some]
  refine ⟨_,_,rfl,rfl,?_⟩
  rw [← transported.trace]
  exact reserveTrace_related related _

theorem reserve_suffix_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    {readFirst readSecond : Request → Reply}
    (related : RelatedOpening p live first second) (reads : ReadRenaming p readFirst readSecond)
    (front : List Frame) (suffix : List Candidate) {result : List Candidate}
    (available : (run readFirst (mergeSuffix front suffix)).answer = some result) :
    ∃ a b,
      (run readFirst (reserveReads (mergeSuffix front suffix) first)).answer = some (result,a) ∧
      (run readSecond (reserveReads (mergeSuffix (renameWord p front) (suffix.map (renameCandidate p))) second)).answer =
        some (result.map (renameCandidate p),b) ∧
      RelatedOpening p (live ++ (run readFirst (mergeSuffix front suffix)).reads.flatMap readSupport) a b :=
  reserveReads_related related (List.map (renameCandidate p)) (mergeSuffix_transports reads front suffix) available

#print axioms reserveRead_related
#print axioms reserveTrace_related
#print axioms reserveReads_related
#print axioms reserve_suffix_related
#print axioms equalBranches_renamed

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

end
