module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortSubstitution

/-!
# The natural recursor preserves tests at each finite shape

When both majors are silent the whole application has no
answer, whatever further arguments follow. The positive
cases follow the finite output derivation. A successor step
tests the two predecessors and the two recursive answers
before passing either to the step function.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open NatWeakHead (natRecName)
open Lean4Lean (VLevel)

namespace SortObservation

open NatWeakHead
variable {n : Nat} {x y M M' z z' s s' a b : Expr}
  {l l' : VLevel} {f i j k r : TShape}

theorem Silent.natural (silent : Silent x) (l : VLevel) (M z s : Expr) :
    Blocked (SortObservation.natural l M z s x) := by
  intro xs out report
  rw [SortObservation.natural,spine] at report
  generalize natRecName = name at report
  cases report with
  | initial seen | step seen => exact silent _ seen

theorem Related.recursion (result : NatRecOut i j k r)
    (base : Related i z z') (step : Related j s s') (major : Related k x y) :
    Related r (natural l M z s x) (natural l' M' z' s' y) := by
  induction result generalizing x y with
  | bot low => exact Related.bottom low
  | zero input low =>
    rcases Related.zero.mp (Related.lower input major) with ⟨a,b⟩ | ⟨a,b⟩
    · exact Test.blocked (a.natural _ _ _ _) (b.natural _ _ _ _)
    exact (Related.lower low base).change (Same.initial _ _ _ _ _ a).symm
      (Same.initial _ _ _ _ _ b).symm
  | succ input _ low ih =>
    rcases Related.succ.mp (Related.lower input major) with ⟨a,b⟩ | ⟨p,q,a,b,prior⟩
    · exact Test.blocked (a.natural _ _ _ _) (b.natural _ _ _ _)
    exact (Related.lower low ((step.app prior).app (ih prior))).change
      (Same.step _ _ _ _ _ p a).symm (Same.step _ _ _ _ _ q b).symm

private theorem partial_nat (xs : List Expr) (small : xs.length < 4) :
    Silent ((Expr.const natRecName [l]).appN xs) := by
  intro out report
  rw [spine,List.append_nil] at report
  generalize natRecName = name at report
  cases report <;> simp at small <;> omega

theorem Related.recursor (fn : NatRecFun f) :
    Related f (.const natRecName [l]) (.const natRecName [l']) := by
  apply Related.pending ⟨partial_nat [] (by decide),partial_nat [] (by decide)⟩
  intro p M M' _
  apply Related.pending ⟨partial_nat [M] (by simp),partial_nat [M'] (by simp)⟩
  intro i z z' base
  apply Related.pending ⟨partial_nat [M,z] (by simp),partial_nat [M',z'] (by simp)⟩
  intro j s s' step
  apply Related.pending ⟨partial_nat [M,z,s] (by simp),partial_nat [M',z',s'] (by simp)⟩
  intro k x y major
  exact Related.recursion (l := l) (l' := l') (M := M) (M' := M') (fn p i j k) base step major

theorem Related.successor {g : WShapeFun n}
    (rows : ∀ i o : WShape n, (i.1,o.1) ∈ g.1 → o.T ≤ TShape.succ i.T) :
    Related (WShape.lam' g).T (.const natSuccName []) (.const natSuccName []) := by
  unfold WShape.lam'
  split
  · apply Test.lam.mpr
    intro i o row a b argument
    let x : WShape n := ⟨i,(g.2.2 (i,o) row).1⟩
    let y : WShape n := ⟨o,(g.2.2 (i,o) row).2⟩
    exact Related.lower (rows x y row)
      (Related.succ.mpr (.inr ⟨a,b,.apply .succ,.apply .succ,argument⟩))
  · exact Test.bot

theorem supports_natural {RecTy : VLevel → TShape → Prop} : Supports (NatConstPred RecTy) := by
  intro f c ls entry ks size
  cases entry with
  | natConst low => exact Related.lower low Test.nat
  | natZero low =>
    cases List.length_eq_zero_iff.mp size
    exact Related.lower low (Related.zero.mpr (.inr ⟨.zero,.zero⟩))
  | natSucc _ rows low =>
    cases List.length_eq_zero_iff.mp size
    exact Related.lower low (Related.successor rows)
  | natRec low _ _ fn =>
    rcases ks with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> cases size
    exact Related.lower low (Related.recursor fn)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
