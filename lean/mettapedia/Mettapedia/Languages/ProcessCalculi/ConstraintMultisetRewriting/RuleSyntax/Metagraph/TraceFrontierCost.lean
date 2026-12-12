module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceCoverage
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionCost
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Nodup

/-! # Exact frontier sizes for independent, single-use occurrences
For n individually consumable occurrences the reference has (n)_k
selections at depth k. The representative explorer has one history for
each k-element subset, even when the occurrence payloads are equal. We
count retained prefixes, not machine instructions, membership probes, or
the memory needed by a particular index. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontierCost
open TraceProjections TraceFrontiers JointRound
variable {I : Type} [DecidableEq I]

def apart (I : Type) [DecidableEq I] : Independence I where
  swap a b := decide (a ≠ b)
  symmetric a b := by simp [ne_comm]
  diagonal _ := by simp

theorem swaps_iff (l r : List I) : Related (apart I) l r ↔ l.Perm r := by
  constructor
  · intro p; induction p with
    | refl => exact .refl _
    | head a _ ih => exact .cons a ih
    | exchange a b w _ => exact .swap b a w
    | trans _ _ l r => exact l.trans r
  · intro p; induction p with
    | nil => exact .refl _
    | cons a _ ih => exact .head a ih
    | swap a b w =>
      by_cases same : a = b
      · subst b; exact .refl _
      · exact .exchange _ _ _ (decide_eq_true (Ne.symm same))
    | trans _ _ l r => exact .trans l r

def consume (s : Finset I) (i : I) := if i ∈ s then some (s.erase i) else none
theorem licence (u : Finset I) : Licence (apart I) consume id (· ⊆ u) where
  closed := by intro s i t sub step; unfold consume at step; split at step
               · cases step; exact (Finset.erase_subset ..).trans sub
               · contradiction
  predicts := by rintro x y _ _ rfl i; rfl
  square := by
    intro s _ a b ok; have ne : a ≠ b := of_decide_eq_true ok
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
      simp [run,consume,ha,hb,ne,Ne.symm ne,Finset.erase_right_comm]

theorem executable (s : Finset I) (w : List I) :
    (run consume s w).isSome ↔ w.Nodup ∧ w.toFinset ⊆ s := by
  induction w generalizing s with
  | nil => simp [run]
  | cons i w ih =>
    by_cases avail : i ∈ s
    · simp only [run,consume,avail,ite_true,Option.bind_some,ih,List.nodup_cons,List.toFinset_cons,
        Finset.insert_subset_iff,Finset.subset_erase,List.mem_toFinset, true_and]
      tauto
    · simp [run,consume,Finset.insert_subset_iff,avail]

variable [Hashable I] [LawfulHashable I]
def frontier (alphabet : List I) (k : Nat) :=
  levels consume alphabet (pairs (apart I) alphabet) alphabet.toFinset k

omit [LawfulHashable I] in
private theorem traced {alphabet : List I} {k} {n : Node I (Finset I)} (h : n ∈ frontier alphabet k) :
    n.history.Nodup ∧ n.history.toFinset ⊆ alphabet.toFinset := by
  have ran := (well_formed consume h).2.1
  have live := (executable _ _).mp (Option.isSome_iff_exists.mpr ⟨_,ran⟩)
  simpa using live

theorem subsets_exact (alphabet : List I) (k : Nat) :
    ((frontier alphabet k).map (fun n => n.history.toFinset)).toFinset = alphabet.toFinset.powersetCard k := by
  ext t; rw [List.mem_toFinset,List.mem_map,Finset.mem_powersetCard]
  constructor
  · rintro ⟨n,h,rfl⟩; obtain ⟨nd,sub⟩ := traced h
    exact ⟨sub,(List.toFinset_card_of_nodup nd).trans (well_formed consume h).1⟩
  · rintro ⟨sub,len⟩
    classical
    let word := t.toList
    have nd : word.Nodup := Finset.nodup_toList _
    have live : word.toFinset ⊆ alphabet.toFinset := by simpa [word] using sub
    obtain ⟨last,h⟩ := Option.isSome_iff_exists.mp ((executable _ word).mpr ⟨nd,live⟩)
    have offered : ∀ i ∈ word, i ∈ alphabet := fun i hi => List.mem_toFinset.mp (live (List.mem_toFinset.mpr hi))
    obtain ⟨n,⟨kept,eq,_⟩,_⟩ := exactly_one (licence alphabet.toFinset) alphabet alphabet.toFinset
      (Finset.Subset.refl _) word offered h
    have per := (swaps_iff ..).mp eq
    exact ⟨n,by simpa [frontier,word,len] using kept,by ext i; simpa [word] using (per.mem_iff (a := i))⟩

theorem subsets_nodup (alphabet : List I) (k : Nat) :
    ((frontier alphabet k).map (fun n => n.history.toFinset)).Nodup := by
  let ns := frontier alphabet k
  have keys : (ns.map Node.signature).Nodup := nonredundant consume alphabet _ _ _
  apply List.Nodup.map_on _ (keys.of_map _)
  intro x hx y hy same
  have sameWords : x.history.Perm y.history := List.perm_of_nodup_nodup_toFinset_eq (traced hx).1 (traced hy).1 same
  have code := (key_exact_on alphabet x.history y.history (from_catalogue hx) (from_catalogue hy)).mpr
    ((swaps_iff ..).mpr sameWords)
  have sx := (well_formed consume hx).2.2
  have sy := (well_formed consume hy).2.2
  exact List.inj_on_of_nodup_map keys hx hy (sx.trans (code.trans sy.symm))

theorem sizes (alphabet : List I) (distinct : alphabet.Nodup) (k : Nat) :
    (CollectionMembers.search k alphabet).length = alphabet.length.descFactorial k ∧
    (frontier alphabet k).length = alphabet.length.choose k := by
  refine ⟨CollectionCost.candidates _ _,?_⟩
  have count := congrArg Finset.card (subsets_exact alphabet k)
  simpa [List.toFinset_card_of_nodup (subsets_nodup alphabet k),Finset.card_powersetCard,
    List.toFinset_card_of_nodup distinct] using count

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontierCost
