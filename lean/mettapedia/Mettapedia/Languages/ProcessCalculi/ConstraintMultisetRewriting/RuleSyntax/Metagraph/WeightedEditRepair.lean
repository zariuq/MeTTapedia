module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEditStages

/-! # Reusing bounded stages after an edit

The test below uses edited seeds, edited rule coefficients, and the
read/produce incidence, not equality of the old and new final answers.
A clean cell can reuse its scalar cache. A marked cell is recomputed;
marking is conservative when other inputs block a rule. The bound is
derivation depth, not the number of machine instructions. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits.Repair
open Mettapedia.GSLT.Causality.ResourceInteraction
section
variable {R K : Type*} [DecidableEq R] [CommSemiring K] [DecidableEq K]

def changed (x : Change K) := decide (x.lost ≠ 0 ∨ x.gained ≠ 0)

private theorem quiet (x : Change K) (h : changed x ≠ true) :
    x = Change.stable (Change.total false x) := by
  obtain ⟨k,l,g⟩ := x
  simp [changed] at h
  obtain ⟨rfl,rfl⟩ := h
  simp [Change.stable]

variable (S : System R) (rules : List S.Entry) (seed : R → Change K) (coeff : S.Entry → Change K)

def dirty : Nat → R → Bool
  | 0,_ => false
  | n+1,r => changed (seed r) || rules.any (fun e => decide (r ∈ S.produce e.2 ∧
      (changed (coeff e) = true ∨ (coeff e ≠ 0 ∧ ∃ a ∈ (S.read e.2).toFinset, dirty n a = true))))

theorem clean (n : Nat) (r : R) (ok : dirty S rules seed coeff n r = false) :
    S.kStage rules seed coeff n r =
      Change.stable (S.kStage rules (Change.total false ∘ seed) (Change.total false ∘ coeff) n r) := by
  induction n generalizing r with
  | zero => simp [System.kStage_zero]
  | succ n ih =>
    have none : ¬(changed (seed r) = true ∨ ∃ e ∈ rules, r ∈ S.produce e.2 ∧
        (changed (coeff e) = true ∨ (coeff e ≠ 0 ∧ ∃ a ∈ S.read e.2, dirty S rules seed coeff n a = true))) := by
      intro possible
      have hit : dirty S rules seed coeff (n+1) r = true := by
        simpa only [dirty,Bool.or_eq_true_iff,List.any_eq_true,decide_eq_true_eq,Multiset.mem_toFinset] using possible
      simp [ok] at hit
    let f := S.kStage rules seed coeff n
    let old := S.kStage rules (Change.total false ∘ seed) (Change.total false ∘ coeff) n
    simp only [System.kStage_succ,System.kStep,map_add,map_list_sum,List.map_map]
    congr 1
    · exact quiet _ (fun h => none (Or.inl h))
    apply congrArg List.sum
    apply List.map_congr_left
    intro e mem
    by_cases makes : r ∈ S.produce e.2
    · have off : ¬(changed (coeff e) = true ∨
          (coeff e ≠ 0 ∧ ∃ a ∈ S.read e.2, dirty S rules seed coeff n a = true)) :=
        fun h => none (Or.inr ⟨e,mem,makes,h⟩)
      by_cases zero : coeff e = 0
      · simp only [System.firingValue,Function.comp_apply,zero,map_zero,zero_mul,mul_zero]
      have rc := quiet _ (fun h => off (Or.inl h))
      have rd : (S.read e.2).map f = (S.read e.2).map (Change.stable ∘ old) := by
        apply Multiset.map_congr rfl
        intro a ha
        apply ih
        cases h : dirty S rules seed coeff n a
        · rfl
        · exact False.elim (off (Or.inr ⟨zero,a,ha,h⟩))
      change _ * (coeff e * ((S.read e.2).map f).prod) = Change.stable (_ * (_ * ((S.read e.2).map old).prod))
      rw [rd,map_mul,map_mul,map_multiset_prod,Multiset.map_map]
      simp only [Function.comp_apply,map_natCast]
      conv_lhs => rw [rc]
    · simp [Function.comp_def,Multiset.count_eq_zero.mpr makes]

/-- A production implementation may precompute the finite dependency mask.
The only cached data used here are ordinary *pre-edit* scalar stages. -/
def repair (cache : Nat → R → K) : Nat → R → Change K
  | 0,_ => 0
  | n+1,r => if dirty S rules seed coeff (n+1) r then
      S.kStep rules seed coeff (repair cache n) r
    else Change.stable (cache (n+1) r)

theorem repair_exact (n : Nat) :
    repair S rules seed coeff
      (S.kStage rules (Change.total false ∘ seed) (Change.total false ∘ coeff)) n =
        S.kStage rules seed coeff n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext r
    cases h : dirty S rules seed coeff (n+1) r with
    | false => simpa [repair,h] using (clean S rules seed coeff (n+1) r h).symm
    | true => simp [repair,h,ih,System.kStage_succ]

end

namespace Controls

def system : System Nat where
  Site := Unit
  Instance := fun _ => Bool
  consume := fun _ => 0
  read := fun cross => if cross then {0,2} else {0}
  produce := fun cross => if cross then {3} else {1}
def rules : List system.Entry := [⟨(),false⟩,⟨(),true⟩]
def seed : Nat → Change Nat | 0 => ⟨0,4,4⟩ | 7 => ⟨2,0,0⟩ | _ => 0
def weight : system.Entry → Change Nat := fun _ => 1

/-- Two equal counts at atom 1 conceal complete replacement of its support;
atom 7 stays reusable. The effect reaches the read result only at depth 2. -/
theorem replacement_is_not_clean :
    dirty system rules seed weight 1 1 = false ∧ dirty system rules seed weight 2 1 = true ∧
    dirty system rules seed weight 4 7 = false ∧
    system.kStage rules seed weight 2 1 = ⟨0,4,4⟩ ∧
    system.kStage rules seed weight 4 7 = ⟨2,0,0⟩ := by decide +kernel

/-- A missing second premise blocks the actual proof, although the
syntactic dependency check marks the head. A zero coefficient, in
contrast, removes the entire rule from dependency propagation. -/
theorem mark_is_not_necessity :
    dirty system rules seed weight 2 3 = true ∧ system.kStage rules seed weight 2 3 = 0 ∧
    dirty system rules seed (fun _ => 0) 2 3 = false := by decide +kernel

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits.Repair
