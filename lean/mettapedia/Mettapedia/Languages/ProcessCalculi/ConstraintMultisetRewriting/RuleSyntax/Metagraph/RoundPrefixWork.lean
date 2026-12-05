module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReplay

/-! # The exact saving in candidate predicate calls
This ledger prices only calls to the predicate, not hashing, allocation,
tombstone lookups, building the entry index or runtime instructions. An
unselective key can save zero calls. A missing key falls back to the scan. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixWork
open RoundPrefixView
variable {I A : Type} [DecidableEq I]

def fullCalls (base : Entries I A) (d : Delta I A) := (keep d.gone base).length + d.made.length

def indexedCalls (table : Array (List (I × A))) (k : Fin n) (d : Delta I A) :=
  (keep d.gone (bucket table (k.val+1) ++ bucket table 0)).length + d.made.length

def excluded (key : A → Option (Fin n)) (k : Fin n) (d : Delta I A) (base : Entries I A) :=
  (keep d.gone base).countP (fun x => slot key x != k.val+1 && slot key x != 0)

theorem calls_exact (key : A → Option (Fin n)) (k : Fin n) (d : Delta I A) (base : Entries I A) :
    indexedCalls (prepare key base) k d + excluded key k d base = fullCalls base d := by
  unfold indexedCalls excluded fullCalls
  rw [bucket_exact key base ⟨k.val+1,by omega⟩,bucket_exact key base ⟨0,by omega⟩]
  simp only [keep,List.filter_append,List.length_append]
  induction base with
  | nil => simp
  | cons x xs ih =>
    by_cases erased : x.1 ∈ d.gone <;> by_cases zero : slot key x = 0 <;> by_cases asked : slot key x = k.val+1 <;>
      simp_all <;> omega

theorem no_extra_predicate_calls (key : A → Option (Fin n)) (k : Fin n) (d : Delta I A) (base : Entries I A) :
    indexedCalls (prepare key base) k d ≤ fullCalls base d := by have := calls_exact key k d base; omega

/-- A new entry membership provider need not scan for previously selected
IDs, but it must answer membership, including misses, for the same entry. -/
theorem reuse_membership (base : Entries I A) (member : I → Bool)
    (exact_ : ∀ i, member i = true ↔ i ∈ base.map Prod.fst) (d : Delta I A) :
    (fun i => member i && decide (i ∉ d.gone)) = prefixPresent base d := by
  funext i; cases h : member i with
  | true => simp [prefixPresent,(exact_ i).mp h]
  | false =>
    have missing : i ∉ base.map Prod.fst := fun hi => by have := (exact_ i).mpr hi; rw [h] at this; cases this
    simp [prefixPresent,missing]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixWork
