module

public import Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorVisibility
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedAliasGuards

/-!
# Alias lookup returns occurrences, not their equivalence classes

For literal named heads, normalization filters a composed physical word.
The rank of a result is its index *after* filtering, not the local
position that supplied it. The composed alias scan starts with the
root's physical order; the ordinary cursor can instead read its own
suffix before its imported prefix.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.RankedAliasOccurrences

open EquationCursorVisibility (Slice word visit word_exact itinerary)
open EquationMemberVisits (tag)
open PeTTaRetainedAliasGuards (offers retry retry_is_pair_key)
open Mettapedia.GSLT.Contracts.ScopedAliasDispatch (index lookup lookup_index)

variable {Member Entry Key : Type}

def slices (store : Member → List Entry) (imported : Member → Nat) (root : Member)
    (dependencies : List Member) : List (Slice Member) :=
  ⟨root, 0, (store root).length⟩ ::
    dependencies.map fun m => ⟨m, imported m, (store m).length⟩

private theorem filter_slice (xs : List (Entry × Nat)) (lo hi : Nat) (select : Entry → Bool) :
    List.filter (fun (p : Nat × Entry) => select p.2)
      (xs.filterMap (fun (item,i) => if lo ≤ i ∧ i < hi then some (i,item) else none)) =
      xs.filterMap (fun (item,i) =>
        if lo ≤ i ∧ i < hi ∧ select item = true then some (i,item) else none) := by
  induction xs with
  | nil => rfl
  | cons first tail ih =>
    rcases first with ⟨item, i⟩
    by_cases lower : lo ≤ i <;> by_cases upper : i < hi <;>
      cases chosen : select item <;> simp [lower, upper, chosen, ih]

theorem filter_physical_word (store : Member → List Entry) (plan : List (Slice Member))
    (select : Entry → Bool) :
    (word store (fun _ => true) plan).filter (fun p => select p.2.2) = word store select plan := by
  induction plan with
  | nil => rfl
  | cons sl later ih =>
    change List.filter (fun p => select p.2.2)
      (tag sl.member (visit store (fun _ => true) sl) ++ word store (fun _ => true) later) =
      tag sl.member (visit store select sl) ++ word store select later
    rw [List.filter_append, ih]
    simp only [tag, List.filter_map, Function.comp_def, visit, and_true]
    rw [filter_slice]

variable [DecidableEq Key]

theorem alias_lookup_is_tagged_scan (store : Member → List Entry) (plan : List (Slice Member))
    (head : Entry → Key) (normalize : Key → Key) (query : Key) :
    offers normalize (fun p => head p.2.2) query (word store (fun _ => true) plan) =
      word store (fun e => decide (normalize (head e) = normalize query)) plan := by
  rw [offers, lookup_index]
  exact filter_physical_word store plan (fun e => decide (normalize (head e) = normalize query))

/-- Every delivered rank authenticates a member-local position in the
entry view. The rank need not equal that position. -/
theorem alias_rank_locates_original (store : Member → List Entry) (plan : List (Slice Member))
    (head : Entry → Key) (normalize : Key → Key) (query : Key)
    (rank : Nat) (member : Member) (slot : Nat) (entry : Entry)
    (reached : (offers normalize (fun p => head p.2.2) query
      (word store (fun _ => true) plan))[rank]? = some (member, slot, entry)) :
    ∃ sl ∈ plan, sl.member = member ∧ sl.lower ≤ slot ∧ slot < sl.upper ∧
      normalize (head entry) = normalize query ∧ (store member)[slot]? = some entry := by
  rw [alias_lookup_is_tagged_scan] at reached
  simpa only [decide_eq_true_eq] using (word_exact ..).mp (List.mem_of_getElem? reached)

/-- Choice of the printed representative does not affect the tagged
ordered word, provided it induces the same equivalence on keys. -/
theorem changing_representatives_preserves_source_word
    (store : Member → List Entry) (plan : List (Slice Member))
    (head : Entry → Key) (first next : Key → Key) (query : Key)
    (same : ∀ a b, first a = first b ↔ next a = next b) :
    offers first (fun p => head p.2.2) query (word store (fun _ => true) plan) =
      offers next (fun p => head p.2.2) query (word store (fun _ => true) plan) := by
  simp only [offers, lookup_index]
  apply List.filter_congr
  intro p _
  simp only [decide_eq_decide]
  exact same _ _

theorem retry_keeps_tagged_entry_sources (store : Member → List Entry) (plan : List (Slice Member))
    (head : Entry → Key) (entryEq liveEq : Key → Key) (query : Key) :
    retry entryEq liveEq (fun p => head p.2.2) query (word store (fun _ => true) plan) =
      word store (fun e => decide (entryEq (head e) = entryEq query ∧
                                   liveEq (head e) = liveEq query)) plan := by
  rw [retry_is_pair_key, lookup_index]
  simp only [id_eq, Prod.mk.injEq]
  exact filter_physical_word store plan (fun e =>
    decide (entryEq (head e) = entryEq query ∧ liveEq (head e) = liveEq query))

section Controls

def store (m : Nat) : List (Bool × Nat) :=
  if m = 0 then [(false, 31), (true, 32)] else [(false, 99), (true, 42)]
def sameClass : Bool → Bool := fun _ => false
def composed := slices store (fun _ => 1) 0 [1,2]

theorem equal_text_and_local_slot_keep_distinct_members :
    let selected := offers sameClass (fun p => p.2.2.1) false (word store (fun _ => true) composed)
    selected[2]? = some (1,1,(true,42)) ∧ selected[3]? = some (2,1,(true,42)) := by
  decide_cbv

theorem composed_alias_scan_is_not_suffix_first :
    word store (fun _ => true) composed ≠
      word store (fun _ => true) (itinerary store (fun _ => 1) 0 [1,2]) := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.RankedAliasOccurrences
