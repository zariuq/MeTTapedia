module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalEntailment
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SchedulePaired

/-!
# Comparing natural inputs through an equivalence projection

The conversion changes a natural literal to its constructor form
while reducing a projection under a lambda. The result type depends
on the original input. Changing the field ordinal to any index past
the two actual fields prevents every proposed answer.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open SelectedSpine (Host)
open Execution (Checks)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open NatLitArith (litE)
open NaturalEntailment (function answer result)
open ReadbackTerms (Entered)
open NameCoverage (Active)

variable {xs : List Command} {large : Bool} {U i : Nat} {Γ : List LocalDecl} {P : Name → Prop}
    {x y T : Expr} {N : Type} {D : Index N} {f : Key → N}

theorem bad_under_binder (good : ordered [] xs = true)
    (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ)
    (outside : 2 ≤ i) :
    ¬ Revision.Derives (finalTheory large xs) U .safe Γ (.app (function i) x) y T := by
  intro wrong
  have ok := generation large good
  obtain ⟨_,_,fn,_,_⟩ := ok.application ctx wrong
  obtain ⟨_,shape,_⟩ := (ok.recover ctx fn).1
  cases shape with
  | lambda dom body => exact invalid_field large good (.formed ctx dom) (.inr outside) body

variable [DecidableEq N] (M : Places N) (assigned : Labels D f xs)
include assigned

theorem dependent_question (large : Bool) (good : ordered [] xs = true)
    (record : Entry.standard .equivalence ∈ published xs)
    (numbers : Entry.standard .natural ∈ published xs)
    (U n : Nat) (F : Host N) :
    Question M D f large xs U (.app (function 1) (litE n))
      (.app answer (natLitToConstructor n)) (result (litE n)) F := by
  have given := installed large good numbers
  exact question_of_comparison M D assigned large good F
    (NaturalEntailment.compare given (library large good).2.1.valid.revision
      (iff_installed large good record) (grants large good record).1 (given.basis.constructor n))

theorem paired_test (large : Bool) (good : ordered [] xs = true) (pair : (published xs).Perm (published iffThenNat))
    (U n : Nat) (F : Host N) :
    let query := fun i y T => Question M D f large xs U (.app (function i) (litE n)) y T F
    Checks F .open [] (article f large xs) ∧
    query 1 (.app answer (natLitToConstructor n)) (result (litE n)) ∧
    ∀ i, 2 ≤ i → ∀ y T, ¬ query i y T := by
  refine ⟨(criterion M assigned.distinct large F).mpr good,
    dependent_question M assigned large good (pair.mem_iff.mpr List.mem_cons_self)
      (pair.mem_iff.mpr (.tail _ List.mem_cons_self)) U n F,?_⟩
  intro i outside y T seen
  exact bad_under_binder good (P := Active (finalTheory large xs)) .initial outside
    ((question M D assigned large good (paired_conditions large good pair U) _ _ _ F).mp seen)

omit assigned [DecidableEq N] in
theorem paired_reordered (large : Bool) (U : Nat) (x y T : Expr)
    (F : Host (Alphabet iffThenNat)) (G : Host (Alphabet natThenIff)) :
    Question (Places.fin ((vocabulary iffThenNat).length + 1)) (alphabet_index iffThenNat)
      (addressesOf iffThenNat) large iffThenNat U x y T F ↔
    Question (Places.fin ((vocabulary natThenIff).length + 1)) (alphabet_index natThenIff)
      (addressesOf natThenIff) large natThenIff U x y T G :=
  same_question _ _ (labels iffThenNat) _ _ (labels natThenIff) large paired_order.1 paired_order.2.1
    paired_permutation.symm (paired_conditions large paired_order.1 (.refl _) U) x y T F G

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
