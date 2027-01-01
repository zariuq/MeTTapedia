module

public import Mettapedia.Machines.BindingRepresentativeAssembly

/-!
# Demand before and after packing a binding tree

The finite opening operation assigns values inside its width and
lowers surrounding variables. A dense environment must retain those
lowered variables too. The read order may reflect traversal order,
so the exact list of positions is characterized up to permutation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns
open SharedTerms (freeAt fieldsFreeAt)
open Mettapedia.Machines.Places

variable {H : Type}

variable {d n i : Nat} {xs : List Nat} {t : Term H}

mutual
  theorem free_eq_uses : ∀ (t : Term H) (i : Nat), freeAt t i = uses i t
    | .idx k,i => by
      rw [Bool.eq_iff_iff,SharedTerms.freeAt_idx,decide_eq_true_eq,uses,beq_iff_eq]
      exact eq_comm
    | .node _ fs,i => by rw [SharedTerms.freeAt_node,uses,free_fields fs i]
  theorem free_fields : ∀ (fs : Fields H) (i : Nat), fieldsFreeAt fs i = usesFields i fs
    | .nil,_ => rfl
    | .cons n body rest,i => by
      rw [SharedTerms.fieldsFreeAt_cons,usesFields,free_eq_uses body (i+n),free_fields rest i]
end

theorem Exact.uses (live : Exact d t xs) (i : Nat) :
    i ∈ xs ↔ BindingTrees.uses (d+i) t = true := by
  rw [live.2,free_eq_uses,Nat.add_comm]

/-- Every variable of a dense body corresponds to an actual read
whenever the assignment reaches it. -/
theorem dense_keys (live : Exact d t xs) (width j : Nat) :
    j ∈ Plans.keys width (Plans.prepare d (compress xs d t)) ↔ j < min width xs.length := by
  rw [Plans.reads_slot,← live.dense.2,List.mem_range,lt_min_iff]

theorem original_reads (live : Exact d t xs) (width : Nat) (σ : Nat → Term H) :
    ((ReadOnlyQuery.run σ (Plans.query width (Plans.prepare d t))).reads.map Prod.fst).Perm
      (xs.filter (· < width)) := by
  rw [Plans.reads]
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (live.nodup.filter _)).mpr
  intro j
  simp only [List.mem_dedup,Plans.reads_slot,List.mem_filter,decide_eq_true_eq,live.2,and_comm]

theorem packed_reads (live : Exact d t xs) (width : Nat) (τ : Nat → Term H) :
    ((ReadOnlyQuery.run τ
      (Plans.query width (Plans.prepare d (compress xs d t)))).reads.map Prod.fst).Perm
      (List.range (min width xs.length)) := by
  rw [Plans.reads]
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) List.nodup_range).mpr
  intro j
  rw [List.mem_dedup,dense_keys live,List.mem_range]

theorem finite_iff (live : Exact d t xs) (width actual : Nat) (σ τ : Nat → Term H) :
    Plans.image width (Plans.prepare d t) σ =
      Plans.image actual (Plans.prepare d (compress xs d t)) τ ↔
      ∀ i ∈ xs, Plans.atWidth width σ i = Plans.atWidth actual τ (xs.idxOf i) := by
  rw [Plans.image,Plans.image,Plans.correct,Plans.correct]
  exact readback_iff live _ _

/-- This map can be used when the compact frame is read by rank.
Positions beyond the original assignment are still live variables. -/
def store (xs : List Nat) (width : Nat) (σ : Nat → Term H) (j : Nat) :=
  Plans.atWidth width σ (select xs j)

theorem finite (live : Exact d t xs) (width : Nat) (σ : Nat → Term H) :
    Plans.image xs.length (Plans.prepare d (compress xs d t)) (store xs width σ) =
      Plans.image width (Plans.prepare d t) σ := by
  symm
  apply (finite_iff live _ _ _ _).mpr
  intro i used
  rw [show Plans.atWidth xs.length (store xs width σ) (xs.idxOf i) =
    store xs width σ (xs.idxOf i) from ite_eq_left (List.idxOf_lt_length_iff.mpr used),
    store,select_rank used]

theorem query_answer (live : Exact d t xs) (width : Nat) (σ : Nat → Term H) :
    (ReadOnlyQuery.run (store xs width σ)
      (Plans.query xs.length (Plans.prepare d (compress xs d t)))).answer =
    (ReadOnlyQuery.run σ (Plans.query width (Plans.prepare d t))).answer := by
  rw [Plans.query_answer,Plans.query_answer,finite live]

theorem supplied_list (live : Exact d t xs) (args : List (Term H)) :
    (ReadOnlyQuery.run (slots (xs.map (slots args)))
      (Plans.query xs.length (Plans.prepare d (compress xs d t)))).answer = fill args d t := by
  have observed := Plans.from_body (xs.map (slots args)) d (compress xs d t)
  rw [List.length_map] at observed
  exact observed.trans (compact live (slots args))

end Mettapedia.Machines.Delayed.BindingTrees.Representative
