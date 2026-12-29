module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingTransfer
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleInversion

/-!
# Distinct literal answers and the two selector equations

The Peano interpretation distinguishes all natural literals in an
introduced context, even when the comparison is asked at a different
type. The small recursor translates to the large one at level zero.
Consequently a Boolean selector for natural answers cannot have a
proposition as its test type in either natural theory.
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
open Revision (Theory)
open SelectedSpine (Host)
open TypeGeneration (Proposition)
open Revision.BinaryDigits (choose)
open _root_.Lean (Name)
open NatShapeLattice
open NatWeakHead (natTheory)
open InversionTransfer (SortMorphism smallToLarge)
open NatLitArith (litE natE)
open ReadbackTerms (Entered)
open EliminationInversion (naturalElimTheory naturalElimination_regular)
open TypeGeneration (Identifies ShapeLaws)

namespace NaturalSeparation

variable {U n m : Nat} {ρ : Valuation} {Γ : List LocalDecl} {P : Name → Prop} {t : Theory}
    {τ : Expr → Expr} {A R no yes c : Expr} {large : Bool}

def amount : Nat → TShape
  | 0 => TShape.zero
  | n+1 => TShape.succ (amount n)

theorem represents (n : Nat) :
    LE_Interp ρ (amount n) (natToPeano n) ∧ (amount n).HasType TShape.nat := by
  induction n with
  | zero => exact ⟨.natZero (TShape.le_refl _),TShape.HasType.zero_nat⟩
  | succ _ ih => exact ⟨LE_InterpGen.natSucc_app_of ih.1 ih.2,TShape.HasType.succ_nat ih.2⟩

theorem determines (seen : LE_Interp ρ (amount n) (natToPeano m)) : n = m := by
  induction m generalizing n with
  | zero =>
    have bound := LE_InterpGen.natZero_le seen
    cases n with
    | zero => rfl
    | succ => exact (TShape.succ_le_zero_false _ bound).elim
  | succ m ih =>
    rcases LE_InterpGen.natSucc_app_inv seen with bad | ⟨a,prior,bound⟩
    · have impossible := TShape.le_bot.mp bad
      cases n <;> cases impossible
    · cases n with
      | zero => exact (TShape.zero_le_succ_false _ bound).elim
      | succ n => exact congrArg Nat.succ (ih (prior.mono (TShape.succ_le_succ_iff.mp bound)))

theorem reflection (ctx : Entered .introduced U P natTheory .safe Γ)
    (comparison : Revision.Derives natTheory U .safe Γ (litE n) (litE m) A) : n = m := by
  have fit := (EliminationInversion.largeNat_entered_to_natCtx ctx).fits
  have observed := (LE_Interp.sound comparison fit).1 (m := amount n)
  rw [litE,litE,stripExpr_natLit,stripExpr_natLit] at observed
  exact determines (observed.mp (represents n).1)

theorem translation (mor : SortMorphism t natTheory U τ) (fixed : ∀ i, τ (litE i) = litE i)
    (ctx : Entered .introduced U P t .safe Γ)
    (comparison : Revision.Derives t U .safe Γ (litE n) (litE m) A) : n = m := by
  have terms := mor.map_derives comparison
  rw [fixed,fixed] at terms
  exact reflection (P := P) (TypeGeneration.translated mor ctx) terms

theorem agreement (ctx : Entered .introduced U P (naturalElimTheory large) .safe Γ)
    (comparison : Revision.Derives (naturalElimTheory large) U .safe Γ (litE n) (litE m) A) : n = m := by
  cases large
  · exact translation (smallToLarge U) (fun _ => rfl) ctx comparison
  · exact reflection ctx comparison

theorem installed (large : Bool) : NumericImport.Installed (naturalElimTheory large) := by
  rw [← BranchSchedule.natural_theory]
  exact BranchSchedule.installed large rfl List.mem_cons_self

theorem nontrivial (ctx : Entered .introduced U P (naturalElimTheory large) .safe Γ) :
    ¬ Identifies (naturalElimTheory large) U .safe Γ natE := by
  intro all
  have basis := (installed large).basis (U := U) (s := .safe) (Γ := Γ)
  exact Nat.zero_ne_one (agreement ctx (all (basis.numeral 0) (basis.numeral 1)))

theorem selector_data (ctx : Entered .introduced U P (naturalElimTheory large) .safe Γ)
    (typed : Revision.Derives (naturalElimTheory large) U .safe Γ no no R)
    (first : ∀ {x y}, Revision.Derives (naturalElimTheory large) U .safe Γ x x natE →
      Revision.Derives (naturalElimTheory large) U .safe Γ y y natE →
      Revision.Derives (naturalElimTheory large) U .safe Γ (choose c yes x y) x natE)
    (second : ∀ {x y}, Revision.Derives (naturalElimTheory large) U .safe Γ x x natE →
      Revision.Derives (naturalElimTheory large) U .safe Γ y y natE →
      Revision.Derives (naturalElimTheory large) U .safe Γ (choose c no x y) y natE) :
    ¬ Proposition (naturalElimTheory large) U .safe Γ R := by
  intro small
  have ok := naturalElimination_regular large
  exact nontrivial ctx ((ShapeLaws.natural large U P).selector ok.generation ctx
    (.inactive ok.quiet) small typed first second)

open BranchSchedule

theorem question_iff {N : Type} [DecidableEq N] {D : Index N} {f : Key → N}
    (M : Places N) (assigned : Labels D f natural)
    (large : Bool) (U n m : Nat) (F : Host N) :
    Question M D f large natural U (litE n) (litE m) natE F ↔ n = m := by
  rw [natural_question M assigned]
  refine ⟨agreement (P := exportedNames natural) .initial,?_⟩
  rintro rfl
  exact (installed large).basis.numeral n

end NaturalSeparation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
