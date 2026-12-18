module

public import Mettapedia.Languages.MeTTa.Relay.ReturnedEquations

/-!
# A numerical answer with its dependent witness

The live and recursive readings reduce to a common function. This
suffices to construct a dependent pair *before* choosing the remaining
argument. Projection can use a separate numerical implementation;
the pair and its path still come from the original terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LinkedEquations

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativeNaturalVectorFamilies
open CumulativePiSigmaId.NativePrimitiveRecursion
open EquationRecursion (Represents arrow)

namespace Evidence

variable {h n : ℕ}

private theorem conversion {a b : Tower.Tm n} (steps : Computes a b) :
    Conv rules.headEq a b rules.computation := by
  induction steps with
  | refl => exact .refl _
  | tail _ step ih =>
    refine .trans _ _ _ ih (.rel _ _ ?_)
    simpa only [Tm.mapHead_id] using step.mapHead (targetEq := rules.headEq)
      (targetRoot := rules.computation) (fun h => h) (fun h => False.elim h)
      (fun h => by simpa only [Tm.mapHead_id] using h)

/-- An open application in the scope of the last operand. -/
def use (g : Tower.Tm 0) : Tower.Tm 1 := .app (rename wk g) (.var 0)

def result (g : Tower.Tm 0) : Tower.Tm 0 :=
  .pi natTm (.sigma natTm (.id natTm (.var 0) (rename wk (use g))))

def carry (f : Tower.Tm 0) : Tower.Tm 0 :=
  .lam (.pair (use f) (.refl (use f)))

variable {f g common : Tower.Tm 0}

theorem use_reduces (path : Computes f common) : Computes (use f) (use common) :=
  Computes.appFun (path.lift (rename wk) fun _ _ e => e.renameTerms wk) _

theorem formed (hg : HasType rules .nil g arrow) :
    HasType rules .nil (result g) (sortTm motiveLevel) := by
  have act : HasType rules (.snoc .nil natTm) (use g) natTm :=
    .appElim (hg.weaken (extension := natTm)) (.var 0)
  refine .cumul (.piForm natTm_hasType (.sort _)
    (.sigmaForm natTm_hasType (.sort _)
      (.idForm natTm_hasType (.sort _) (.var 0) act.weaken)
      (.sort _) (.sorts _ _)) (.sort _) (.sorts _ _)) ?_
  intro valuation
  exact Nat.zero_le _

theorem typed (hf : HasType rules .nil f arrow) (left : Computes f common)
    (right : Computes g common) :
    HasType rules .nil (carry f) (result g) := by
  have act : HasType rules (.snoc .nil natTm) (use f) natTm :=
    .appElim (hf.weaken (extension := natTm)) (.var 0)
  refine .lamIntro (.pairIntro act ?_)
  change HasType rules _ _ (.id natTm (use f) (inst0 (use f) (rename wk (use g))))
  rw [inst0_rename_wk]
  exact .conv (.reflIntro act) (Conv.congId (.refl _) (.refl _)
    (.trans _ _ _ (conversion (use_reduces left)) (conversion (use_reduces right)).symm))

theorem applies (x : Tower.Tm 0) :
    Computes (.app (carry f) x) (.pair (.app f x) (.refl (.app f x))) := by
  refine (Computes.beta _ _).trans ?_
  have step : inst0 x (use f) = .app f x :=
    congrArg (fun u => Tm.app u x) (inst0_rename_wk x f)
  change Computes (.pair (inst0 x (use f)) (.refl (inst0 x (use f)))) _
  rw [step]

theorem computes {x y : Tower.Tm 0} (run : Computes (.app f x) y) :
    Computes (.app (carry f) x) (.pair y (.refl y)) := by
  refine (applies _).trans ?_
  exact (run.lift (fun t => Tm.pair t (.refl (.app f x)))
    (fun _ _ edge => .congPairFst edge)).trans
      (run.lift (fun t => Tm.pair y (.refl t))
        (fun _ _ edge => .congPairSnd (.congRefl edge)))

theorem project (x : Tower.Tm 0) :
    Computes (.fst (.app (carry f) x)) (.app f x) :=
  ((applies x).lift Tm.fst (fun _ _ edge => .congFst edge)).tail (.betaSigmaFst _ _)

/-- The selected depth is known. The numerical input and result are not
yet known. The signature in the identity type mentions the induction
program, while the value is computed by the live returned body. -/
theorem linked (lib : Library h) (p : Clauses h) (k : ℕ) :
    let f := p.returned lib.compiled k
    let g := Tm.app (p.compile lib.compiled) (numeral k)
    HasType rules .nil (result g) (sortTm motiveLevel) ∧
    HasType rules .nil (carry f) (result g) ∧
    ∀ x : ℕ, let y := numeral (n := 0) (p.run lib.meaning k x)
      Computes (.app (carry f) (numeral x)) (.pair y (.refl y)) ∧
      Computes (.fst (.app (carry f) (numeral x))) y := by
  obtain ⟨hf, hg, ⟨_, a, b⟩, run, _⟩ := lib.return_agreement p k
  exact ⟨formed hg, typed hf a b, fun x =>
    ⟨computes (run x), (project _).trans (run x)⟩⟩

namespace Neutral

/-- Under the lambda, no amount of computing inside the three
parameters can turn the variable being eliminated into a constructor. -/
def Blocked (f : Tower.Tm 0) : Prop :=
  ∃ m z s : Tower.Tm 1, f = .lam (natEliminateApp m z s (.var 0))

theorem Blocked.step {u v : Tower.Tm 0} (start : Blocked u)
    (edge : StepCore rules.computation (fun _ _ => False) u v) : Blocked v := by
  obtain ⟨m, z, s, rfl⟩ := start
  unfold natEliminateApp at edge
  repeat' first
    | exact ⟨_, _, _, rfl⟩
    | casesm StepCore _ _ _ _
    | rename_i h
      obtain ⟨fire⟩ := root_step_iff.mp h
      cases fire

theorem Blocked.reduces {u v : Tower.Tm 0} (start : Blocked u)
    (path : Computes u v) : Blocked v := by
  induction path with
  | refl => exact start
  | tail _ edge ih => exact ih.step edge

def direct : Tower.Tm 0 := .lam (.var 0)

theorem direct_stays (out : Tower.Tm 0) (path : Computes direct out) : out = direct := by
  induction path with
  | refl => rfl
  | tail _ edge ih =>
    subst ih
    unfold direct at edge
    cases edge with
    | root step => obtain ⟨fire⟩ := root_step_iff.mp step; cases fire
    | congLam step =>
      cases step with
      | root inner => obtain ⟨fire⟩ := root_step_iff.mp inner; cases fire

/-- This excludes a common directed reduct. It does not assert
that two programs cannot be proved pointwise equal by induction. -/
theorem apart (m z s : Tower.Tm 0) :
    ¬ ∃ t, Computes (program m z s) t ∧ Computes direct t := by
  rintro ⟨t, left, right⟩
  have blocked : Blocked (program m z s) := ⟨_,_,_,rfl⟩
  rw [direct_stays _ right] at left
  obtain ⟨_,_,_,bad⟩ := blocked.reduces left
  cases bad

def copy : Tower.Tm 0 :=
  program (constantMotive natTm) zeroTm (.lam (.lam (succApp (.var 0))))

theorem copy_typed : HasType rules .nil copy arrow := by
  refine program_typed (.cumul natTm_hasType ?_) zeroTm_hasType
    (.lamIntro (.lamIntro (succApp_hasType (.var 0))))
  intro valuation
  exact Nat.zero_le _

theorem copy_value (x : ℕ) :
    Computes (.app copy (numeral x)) (numeral x) := by
  refine (program_applies ..).trans ?_
  induction x with
  | zero => exact run_zero ..
  | succ x ih =>
    refine (run_succ ..).trans (((Computes.beta _ _).appFun _).trans ?_)
    exact (Computes.beta _ _).trans (Computes.appArg ih (.const succName))

theorem same_numbers :
    HasType rules .nil direct arrow ∧ HasType rules .nil copy arrow ∧
    Represents direct id ∧ Represents copy id ∧
    ¬ ∃ t, Computes copy t ∧ Computes direct t :=
  ⟨.lamIntro (.var 0), copy_typed, EquationRecursion.identity, copy_value, apart _ _ _⟩

end Neutral

end Evidence

end Mettapedia.Languages.MeTTa.Relay.LinkedEquations
