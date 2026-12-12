module

public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceRemoval
public import Mettapedia.Languages.MeTTa.PeTTa.Effects
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceComparison

/-! # Index checks at two different source removal boundaries
HE's local removal can decline to compare. PeTTa's structural source
erasure filters all matching occurrences. Even with the same index keys
these two consumers must not be identified. -/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.ContextualTransform.ComparisonAdmission
open HE.IndexedSpaceEdits
open HE (IndexedQueryTrie.Trie)
open OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceComparison

theorem he_local_prune {trie : HE.IndexedQueryTrie.Trie}
    (edges : List (HE.Spec.Eval.Entry.Value × HE.IndexedQueryTrie.Below trie))
    (keep : HE.Spec.Eval.Entry.Value → Bool) (same : HE.Spec.Eval.Entry.Value → Option Bool)
    (read : HE.IndexedQueryTrie.Below trie → Selection)
    (reject : ∀ a, keep a = false → same a = some false) :
    localRemoval (edges.filter fun e => keep e.1) same read = localRemoval edges same read := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    cases ok : keep edge.1 with
    | false =>
      simpa [localRemoval,ok,List.findSomeM?_cons,reject _ ok] using ih
    | true =>
      simp only [List.filter_cons,ok,ite_true,localRemoval,List.findSomeM?_cons] at ih ⊢
      rw [ih]

/-- An open comparison at the head is not a negative answer. A later
matching edge may be reached by an unsound index that discards it. -/
theorem he_open_not_negative {trie : HE.IndexedQueryTrie.Trie}
    (unresolved match_ : HE.Spec.Eval.Entry.Value) (child : HE.IndexedQueryTrie.Below trie)
    (same : HE.Spec.Eval.Entry.Value → Option Bool) (open_ : same unresolved = none)
    (hit : same match_ = some true) (n : Nat) :
    localRemoval [(unresolved,child),(match_,child)] same (fun _ => some (some n)) = none ∧
    localRemoval [(match_,child)] same (fun _ => some (some n)) = some (some n) := by
  simp [localRemoval,List.findSomeM?_cons,open_,hit]

open PeTTa.Effects (removalMatches)
variable {K : Type} [DecidableEq K]
/-- Indexing tests the *removal pattern*, not equality of atom handles.
Surviving unmatched occurrences retain their multiplicities and order. -/
theorem petta_survivors (qk ak : Atom → Option K)
    (keyLaw : ∀ p v i j, removalMatches p v = true → qk p = some i → ak v = some j → i = j)
    (p : Atom) (xs : List Atom) :
    xs.filter (fun v => !(candidate qk ak p v && removalMatches p v)) =
      xs.filter (fun v => !removalMatches p v) := by
  apply List.filter_congr
  intro v _
  cases hit : removalMatches p v with
  | false => simp
  | true =>
    have kept : candidate qk ak p v = true := by
      cases qi : qk p <;> cases vj : ak v <;> simp [candidate,qi,vj]
      exact keyLaw _ _ _ _ hit qi vj
    simp [kept]

theorem petta_erase (qk ak : Atom → Option K)
    (law : ∀ p v i j, removalMatches p v = true → qk p = some i → ak v = some j → i = j)
    (before : PeTTa.Effects.State) (handle : PeTTa.NamedSpaces.Handle) (p : Atom) :
    ((before.read handle).bind fun xs =>
      before.write handle (xs.filter fun v => !(candidate qk ak p v && removalMatches p v))) =
      PeTTa.Effects.erase before handle p := by
  simp only [PeTTa.Effects.erase,Option.bind_eq_bind,petta_survivors qk ak law]

end Mettapedia.Languages.MeTTa.ContextualTransform.ComparisonAdmission
