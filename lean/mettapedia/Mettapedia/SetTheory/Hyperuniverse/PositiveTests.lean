module

public import Mettapedia.SetTheory.Hyperuniverse.Partition
public import Mettapedia.SetTheory.Hyperuniverse.Continuum

/-!
# Finite experiments for unary positive comprehension

Parameters are interpreted points, not necessarily finite. The test
at one stage is an upper approximation; for an intersection its
success can be witnessed by incompatible extensions. Failing any such
test rules out membership, and failure of membership is always
visible at some finite stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveTests

open Set TopologicalSpace

universe u

inductive Query (P : Type u) where
  | all
  | self
  | equal (p : P)
  | inside (p : P)
  | contains (p : P)
  | both (a b : Query P)
  | either (a b : Query P)
  deriving Repr

variable {P : Type u}

/-- The logical reading is already a formula in the positive
membership theory of the compact space. -/
def formula (v : P → N) : Query P → Pos 1
  | .all => .varEq 0 0
  | .self => .varMem 0 0
  | .equal p => .eqParam 0 (v p)
  | .inside p => .memParam 0 (v p)
  | .contains p => .paramMem (v p) 0
  | .both a b => .conj (formula v a) (formula v b)
  | .either a b => .disj (formula v a) (formula v b)

def test (v : P → N) (n : ℕ) (x : N) : Query P → Prop
  | .all => True
  | .self => proj n x ∈ (proj (n+1) x : Set (Stage n))
  | .equal p => proj (n+1) x = proj (n+1) (v p)
  | .inside p => proj n x ∈ (proj (n+1) (v p) : Set (Stage n))
  | .contains p => proj n (v p) ∈ (proj (n+1) x : Set (Stage n))
  | .both a b => test v n x a ∧ test v n x b
  | .either a b => test v n x a ∨ test v n x b

theorem member_iff (x y : N) :
    member x y ↔ ∀ n : ℕ, proj n x ∈ (proj (n+1) y : Set (Stage n)) :=
  member_iff_mem_decode _ _

theorem eq_iff (x y : N) : x = y ↔ ∀ n : ℕ, proj (n+1) x = proj (n+1) y := by
  refine ⟨fun h _ => congrArg _ h,fun h => N.ext (funext fun n => ?_)⟩
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n => exact h n

private theorem lower_mem (x y : N) {m n : ℕ} (le : m ≤ n)
    (yes : proj n x ∈ (proj (n+1) y : Set (Stage n))) :
    proj m x ∈ (proj (m+1) y : Set (Stage m)) := by
  rw [← proj_below x n m le]
  exact below_mem y n _ yes _ le

variable (v : P → N) (x : N)

theorem lower (q : Query P) {m n : ℕ} (le : m ≤ n) :
    test v n x q → test v m x q := by
  induction q with
  | all => exact id
  | self => exact lower_mem x x le
  | inside p => exact lower_mem x (v p) le
  | contains p => exact lower_mem (v p) x le
  | equal p =>
    rw [test,test]
    intro eq
    rw [← proj_below _ (n+1) _ (Nat.succ_le_succ le),eq,proj_below]
  | both _ _ a b => exact fun h => ⟨a h.1,b h.2⟩
  | either _ _ a b => exact Or.imp a b

theorem all_tests (q : Query P) :
    member x (setOfFormula (formula v q)) ↔ ∀ n : ℕ, test v n x q := by
  induction q with
  | all => simp [member_setOfFormula,formula,realize,test]
  | self => exact (member_setOfFormula _ _).trans (member_iff x x)
  | equal p => exact (member_setOfFormula _ _).trans (eq_iff x (v p))
  | inside p => exact (member_setOfFormula _ _).trans (member_iff x (v p))
  | contains p => exact (member_setOfFormula _ _).trans (member_iff (v p) x)
  | both a b left right =>
    simp only [member_setOfFormula,formula,realize,test] at *
    rw [left,right,forall_and]
  | either a b left right =>
    simp only [member_setOfFormula,formula,realize,test] at *
    rw [left,right]
    constructor
    · exact fun h k => h.imp (· k) (· k)
    · intro h
      by_cases good : ∀ i, test v i x a
      · exact Or.inl good
      push Not at good
      obtain ⟨i,no⟩ := good
      exact Or.inr fun j => lower v x b (le_max_right i j)
        ((h (max i j)).resolve_left fun w => no (lower v x a (le_max_left i j) w))

theorem refutation (q : Query P) :
    ¬ member x (setOfFormula (formula v q)) ↔ ∃ n : ℕ, ¬ test v n x q := by
  rw [all_tests,not_forall]

/-- At every prescribed finite depth a positive conjunction can
pass there but have *no* common witness at any depth-complete point. -/
theorem incompatible (k : ℕ) :
    ∃ (v : Bool → N) (x : N),
      test v k x (.both (.equal false) (.equal true)) ∧
      ∀ y, ¬ member y (setOfFormula (formula v (.both (.equal false) (.equal true)))) := by
  let a := almostFull k
  have old : proj (k+1) a = proj (k+1) fullThread := by
    rw [show a = almostFull k from rfl,proj_almostFull_top k _ (le_refl _)]
    simp [proj,fullThread,topStage,fullStage]
  have different : a ≠ fullThread := almostFull_ne_full k
  refine ⟨fun b => if b then fullThread else a,a,⟨rfl,old⟩,?_⟩
  intro y h
  rw [member_setOfFormula] at h
  exact different (h.1.symm.trans h.2)

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open Mettapedia.TypeTheory.MaterialSets.Hypersets

noncomputable def point (p : Checked) := shadow (material p)

theorem same_point (p q : Checked) : equality p q = true ↔ point p = point q := by
  rw [equality_eq_true]
  constructor
  · exact congrArg shadow
  intro h
  unfold point material at h
  rw [shadow_decorate, shadow_decorate] at h
  exact HSet.bisimilar_iff_decorate_eq.mp (bisimilar_of_approxAt fun k => congrArg (proj k) h)

def decideAt (p : Checked) : Query Checked → Bool
  | .all => true
  | .self => membership p p
  | .equal t => equality p t
  | .inside t => membership p t
  | .contains t => membership t p
  | .both a b => decideAt p a && decideAt p b
  | .either a b => decideAt p a || decideAt p b

/-- For *finite presentations* of the argument and parameters, the
independent pair-removal algorithm decides membership in the named
class. The class itself need not have a finite presentation. -/
theorem decides (p : Checked) (q : Query Checked) :
    decideAt p q = true ↔ member (point p) (setOfFormula (formula point q)) := by
  induction q with
  | all => simp [decideAt,member_setOfFormula,realize,formula]
  | self => rw [member_setOfFormula]; exact Partition.finite_test p p
  | equal a => rw [member_setOfFormula]; exact same_point p a
  | inside a => rw [member_setOfFormula]; exact Partition.finite_test p a
  | contains a => rw [member_setOfFormula]; exact Partition.finite_test a p
  | both _ _ a b => simp only [decideAt,Bool.and_eq_true,a,b,member_setOfFormula,formula,realize]
  | either _ _ a b => simp only [decideAt,Bool.or_eq_true,a,b,member_setOfFormula,formula,realize]

end Mettapedia.SetTheory.Hyperuniverse.PositiveTests
