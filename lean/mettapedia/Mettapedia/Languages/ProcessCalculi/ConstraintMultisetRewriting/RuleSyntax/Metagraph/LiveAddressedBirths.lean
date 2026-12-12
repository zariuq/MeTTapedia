module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedClasses

/-!
# Optional historical freshness for checked words

The store permits reuse of an unoccupied physical root slot. A
client that uses the root name as a birth identity can reserve all
previously issued names and check the new allocations for a word.
The check does not change ordinary slot allocation. Exchanging
certified actions preserves the allocation multiset and the
reserved names, even though allocation order can change.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Checked.Births

open Publication RuleDomains
variable {I : Type} {ds : Rules Unit} {Profile : I → Type}
variable (choices : (i : I) → Item ds (Profile i))

def minted (es : List (Write Nat)) : List Nat :=
  es.filterMap (fun w => match w with | .insert o _ => some o | _ => none)

def allocations (word : List I) : List Nat :=
  word.flatMap (fun i => minted (choices i).plan.edits)

def mark (seen : Finset Nat) (ids : List Nat) := seen ∪ ids.toFinset

def FreshAgainst (seen : Finset Nat) (ids : List Nat) : Prop :=
  ids.Nodup ∧ ∀ i ∈ ids, i ∉ seen

def reserve? (seen : Finset Nat) (ids : List Nat) : Bool :=
  decide ids.Nodup && ids.all (fun o => decide (o ∉ seen))

theorem reserve_exact (seen : Finset Nat) (ids : List Nat) :
    reserve? seen ids = true ↔ FreshAgainst seen ids := by
  simp [reserve?,FreshAgainst,Bool.and_eq_true,List.all_eq_true]

theorem split (seen : Finset Nat) (first next : List Nat) :
    FreshAgainst seen (first++next) ↔
      FreshAgainst seen first ∧ FreshAgainst (mark seen first) next := by
  constructor
  · rintro ⟨nodup,old⟩
    obtain ⟨left,right,apart⟩ := List.nodup_append.mp nodup
    refine ⟨⟨left,fun i hi => old i (List.mem_append_left _ hi)⟩,right,?_⟩
    intro i hi member
    rcases Finset.mem_union.mp member with seenBefore | claimed
    · exact old i (List.mem_append_right _ hi) seenBefore
    · exact apart i (List.mem_toFinset.mp claimed) i hi rfl
  · rintro ⟨⟨left,old⟩,right,new⟩
    refine ⟨List.nodup_append.mpr ⟨left,right,?_⟩,?_⟩
    · intro a ha b hb eq
      exact new b hb (Finset.mem_union_right _ (List.mem_toFinset.mpr (eq ▸ ha)))
    · intro i hi member
      rcases List.mem_append.mp hi with a | b
      · exact old i a member
      · exact new i b (Finset.mem_union_left _ member)

private theorem mark_append (seen : Finset Nat) (a b : List Nat) :
    mark (mark seen a) b = mark seen (a++b) := by
  simp [mark,List.toFinset_append,Finset.union_assoc]

private theorem records_write {s t : Store Nat} {e : Write Nat}
    (write : One s e t) {seen : Finset Nat} (enrolled : s.live ⊆ seen) :
    t.live ⊆ mark seen (minted [e]) := by
  cases write with
  | erase _ => simpa [mark,minted] using (Finset.erase_subset ..).trans enrolled
  | @insert o v fresh =>
    intro i member
    change i ∈ seen ∪ ({o} : Finset Nat)
    rcases Finset.mem_insert.mp member with rfl | earlier
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (enrolled earlier)
  | put _ _ => simpa [mark,minted] using enrolled

theorem records_batch {s t : Store Nat} {can : Write Nat → Bool} {es : List (Write Nat)}
    (batch : Batch can s es t) {seen : Finset Nat} (enrolled : s.live ⊆ seen) :
    t.live ⊆ mark seen (minted es) := by
  induction batch generalizing seen with
  | nil => simpa [mark,minted] using enrolled
  | cons _ first _ ih =>
    have next := ih (records_write first enrolled)
    rw [mark_append] at next
    simpa only [minted,← List.filterMap_append,List.singleton_append] using next

theorem records_run {s t : World I} {w : List I} (run : Issued choices s w t)
    {seen : Finset Nat} (enrolled : s.storage.live ⊆ seen) :
    t.storage.live ⊆ mark seen (allocations choices w) := by
  induction run generalizing seen with
  | nil => simpa [allocations,mark] using enrolled
  | cons first _ ih =>
    have next := ih (records_batch first.commit.writes enrolled)
    rw [mark_append] at next
    exact next

structure HistoricalRun (seen : Finset Nat) (entry : World I) (word : List I) (result : World I) : Prop where
  issued : Issued choices entry word result
  enrolled : entry.storage.live ⊆ seen
  fresh : FreshAgainst seen (allocations choices word)

/-- Any reached prefix accounts for the live identities before the
next action. That action reserves names absent from the whole
account, not just from the currently live store. -/
theorem at_action {seen : Finset Nat} {s t : World I} {pre tail : List I} {i : I}
    (run : HistoricalRun choices seen s (pre++i::tail) t) :
    ∃ entered emitted, Issued choices s pre entered ∧ Transition (choices i) i entered emitted ∧
      entered.storage.live ⊆ mark seen (allocations choices pre) ∧
      FreshAgainst (mark seen (allocations choices pre)) (minted (choices i).plan.edits) := by
  have reached := (run_exact ..).mpr run.issued
  rw [JointRound.run_append] at reached
  obtain ⟨entered,first,remain⟩ := Option.bind_eq_some_iff.mp reached
  obtain ⟨emitted,second,_⟩ := Option.bind_eq_some_iff.mp remain
  have firstIssued := (run_exact ..).mp first
  have fresh := run.fresh
  change FreshAgainst seen ((pre++i::tail).flatMap (fun j => minted (choices j).plan.edits)) at fresh
  rw [List.flatMap_append,List.flatMap_cons] at fresh
  exact ⟨entered,emitted,firstIssued,(fire_exact ..).mp second,
    records_run choices firstIssued run.enrolled,((split ..).mp ((split ..).mp fresh).2).1⟩

private theorem reach_perm {test : PrefixExchange.Oracle I} {l r : List I}
    (path : PrefixExchange.Reach test l r) : l.Perm r := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih => exact ih.trans edge.perm

variable [LinearOrder I]

theorem representative_history {seen : Finset Nat} {s t : World I} {word : List I}
    (run : HistoricalRun choices seen s word t) :
    ∃ next, HistoricalRun choices seen s (representative choices s word) next ∧
      mark seen (allocations choices word) = mark seen (allocations choices (representative choices s word)) ∧
      observation t = observation next := by
  obtain ⟨next,issued,data,know,log⟩ := representative_issued choices run.issued
  let oracle := prefixOracle choices s
  have inside : word ∈ PrefixExchange.orbit oracle word := (PrefixExchange.orbit_exact ..).mpr .refl
  have path : PrefixExchange.Reach oracle word (representative choices s word) :=
    (PrefixExchange.orbit_exact ..).mp (Finset.min'_mem _ ⟨word,inside⟩)
  have alloc := (reach_perm path).flatMap_right (fun i => minted (choices i).plan.edits)
  have seenEq : mark seen (allocations choices word) =
      mark seen (allocations choices (representative choices s word)) := by
    unfold mark allocations
    rw [List.toFinset_eq_of_perm _ _ alloc]
  exact ⟨next,⟨issued,run.enrolled,alloc.nodup_iff.mp run.fresh.1,
      fun i member => run.fresh.2 i (alloc.mem_iff.mpr member)⟩,
    seenEq,(observation_iff ..).mpr ⟨data,know,log⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Checked.Births
