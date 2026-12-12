module

public import Mettapedia.GSLT.Compilation.EvaluationCaptureCuts
public import Mettapedia.GSLT.LanguageDef.TypedSupportSubstitution

/-! # Exact dependency test for descending scope cuts

The restriction concerns the outer variables that actually occur in the
captured object. Variables bound by a nested lambda or substitution are
accounted for at their own depth. All ambient variables above the captured
prefix remain available.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationCaptureCuts
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Substitution (lowerBVars? lowerBVarsList? liftBVars lowerBVars?_eq_some_iff)
open LanguageDef.WellSorted (UsesOuterBound)

private theorem at_var (n j : Nat) : UsesOuterBound (.bvar n) j ↔ n = j := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .bvar _
private theorem at_free (x : String) (j : Nat) : ¬ UsesOuterBound (.fvar x) j := by intro h; cases h
private theorem at_apply (h : String) (xs : List Pattern) (j : Nat) :
    UsesOuterBound (.apply h xs) j ↔ ∃ x ∈ xs, UsesOuterBound x j := by
  constructor
  · intro u; cases u with | apply m a => exact ⟨_,m,a⟩
  · rintro ⟨_,m,a⟩; exact .apply m a
private theorem at_collection (c xs rest j) :
    UsesOuterBound (.collection c xs rest) j ↔ ∃ x ∈ xs, UsesOuterBound x j := by
  constructor
  · intro u; cases u with | collection m a => exact ⟨_,m,a⟩
  · rintro ⟨_,m,a⟩; exact .collection m a
private theorem at_lam (n p j) : UsesOuterBound (.lambda n p) j ↔ UsesOuterBound p (j+1) := by
  constructor
  · intro h; cases h; assumption
  · exact .lambda
private theorem at_multi (k ns p j) : UsesOuterBound (.multiLambda k ns p) j ↔ UsesOuterBound p (j+k) := by
  constructor
  · intro h; cases h; assumption
  · exact .multiLambda
private theorem at_subst (p v j) : UsesOuterBound (.subst p v) j ↔ UsesOuterBound p (j+1) ∨ UsesOuterBound v j := by
  constructor
  · intro h; cases h with | substBody u => exact Or.inl u | substReplacement u => exact Or.inr u
  · rintro (u|u); exact .substBody u; exact .substReplacement u

private theorem list_lower {cap : Nat} (xs : List Pattern) :
    (lowerBVarsList? cap 1 xs).isSome = true ↔ ∀ x ∈ xs, (lowerBVars? cap 1 x).isSome = true := by
  induction xs with
  | nil => simp [lowerBVarsList?]
  | cons x xs ih =>
    rw [List.forall_mem_cons,←ih]
    cases a : lowerBVars? cap 1 x <;> cases b : lowerBVarsList? cap 1 xs <;> simp [lowerBVarsList?,a,b]

theorem single_defined (p : Pattern) (cap : Nat) : (lowerBVars? cap 1 p).isSome = true ↔ ¬UsesOuterBound p cap := by
  induction p using Pattern.inductionOn generalizing cap with
  | hbvar i =>
    simp only [lowerBVars?,at_var]
    by_cases small : i < cap
    · simp [small,Ne.symm (Nat.ne_of_gt small)]
    · by_cases inside : i < cap + 1 <;> simp [small,inside] <;> omega
  | hfvar x => simp [lowerBVars?,at_free]
  | happly h xs ih =>
    simp [lowerBVars?,list_lower,at_apply]
    exact ⟨fun h x m => (ih x m _).mp (h x m),fun h x m => (ih x m _).mpr (h x m)⟩
  | hlambda n p ih => simp [lowerBVars?,at_lam,ih]
  | hmultiLambda k ns p ih => simp [lowerBVars?,at_multi,ih]
  | hsubst p v ih₁ ih₂ =>
    rw [at_subst,not_or,←ih₁,←ih₂]
    cases a : lowerBVars? (cap+1) 1 p <;> cases b : lowerBVars? cap 1 v <;> simp [lowerBVars?,a,b]
  | hcollection c xs rest ih =>
    simp [lowerBVars?,list_lower,at_collection]
    exact ⟨fun h x m => (ih x m _).mp (h x m),fun h x m => (ih x m _).mpr (h x m)⟩

theorem earlier_unchanged (p : Pattern) {j cap : Nat} (lt : j < cap) :
    UsesOuterBound (liftBVars cap 1 p) j ↔ UsesOuterBound p j := by
  induction p using Pattern.inductionOn generalizing j cap with
  | hbvar i =>
    simp only [liftBVars]
    split <;> simp_all [at_var]; omega
  | hfvar => rfl
  | happly h xs ih =>
    simp [liftBVars,at_apply]
    exact ⟨fun ⟨x,m,u⟩ => ⟨x,m,(ih x m lt).mp u⟩,fun ⟨x,m,u⟩ => ⟨x,m,(ih x m lt).mpr u⟩⟩
  | hlambda n p ih => simpa only [liftBVars,at_lam] using ih (Nat.add_lt_add_right lt 1)
  | hmultiLambda k ns p ih => simpa only [liftBVars,at_multi] using ih (Nat.add_lt_add_right lt k)
  | hsubst p v ih₁ ih₂ => simp only [liftBVars,at_subst,ih₁ (Nat.add_lt_add_right lt 1),ih₂ lt]
  | hcollection c xs rest ih =>
    simp [liftBVars,at_collection]
    exact ⟨fun ⟨x,m,u⟩ => ⟨x,m,(ih x m lt).mp u⟩,fun ⟨x,m,u⟩ => ⟨x,m,(ih x m lt).mpr u⟩⟩

theorem mask_defined (kept : List Nat) (size : Nat) (p : Pattern) :
    (strengthen (cuts kept size) p).isSome = true ↔ ∀ j < size, UsesOuterBound p j → j ∈ kept := by
  induction size generalizing p with
  | zero => simp [cuts,strengthen]
  | succ n ih =>
    by_cases keep : n ∈ kept
    · simp only [cuts,ite_eq_left keep,ih]
      constructor
      · intro prev j bound used; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with small|rfl
        · exact prev _ small used
        · exact keep
      · exact fun all j lt => all j (by omega)
    · simp only [cuts,ite_eq_right keep,strengthen]
      cases at_ : lowerBVars? n 1 p with
      | none =>
        have bad : UsesOuterBound p n := by
          by_contra absent
          have present := (single_defined p n).mpr absent
          simp [at_] at present
        simp only [Option.bind_none,Option.isSome_none,Bool.false_eq_true,false_iff]
        exact fun h => keep (h n (by omega) bad)
      | some q =>
        have eq := (lowerBVars?_eq_some_iff.mp at_)
        have good := (single_defined p n).mp (show (lowerBVars? n 1 p).isSome = true by simp [at_])
        simp only [Option.bind_some,ih]
        constructor
        · intro prev j below used
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ below) with small|rfl
          · exact prev j small ((earlier_unchanged q small).mp (eq.symm ▸ used))
          · exact (good used).elim
        · intro all j below used
          exact all j (by omega) (eq ▸ (earlier_unchanged q below).mpr used)

#print axioms mask_defined
end Mettapedia.GSLT.Compilation.EvaluationCaptureCuts
