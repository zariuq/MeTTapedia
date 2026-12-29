module

import all Init.Prelude
public import Mettapedia.Validation.MeTTa.Relay.InductionPrinciple
public import Mettapedia.Languages.MeTTa.Relay.DelayedPath

/-!
# An interpretation of a one-parameter, one-index path family
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.BasedPaths

open Mettapedia.Languages.MeTTa.Relay
open InductionArticle (Article)
open InductionClient (Request Supply)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open TowerNumbersModel (num)
open Mettapedia.Validation.MeTTa.Relay.InductionPrinciple

open DelayedPath

def op : Located [.family family] := ⟨⟨family,0⟩,.head _⟩

def config : SignatureFormation.ReviewOptions := ⟨64,.mk (.const 1) (.const 0) (.const 0)⟩

def provide (f : ATm Tower.Head 0) : Supply :=
  [(`Reach,.lamBare (.lamBare (.id (.const num) (.var 1) (.var 0)))),
   (`here,.lamBare (.refl (.var 0))), (op.val.key,f)]

theorem admitted : accepts config [op] (provide pathInduction) [] = true := by
  decide +kernel

theorem same_type : (prepare config [op] (provide delayed)).toOption.isSome := by
  decide +kernel

theorem delayed_refused : accepts config [op] (provide delayed) [] = false := by
  decide +kernel

open NumbersWithIdentity

def localPoint : Ctx Tower.Head 1 := .snoc .nil (.const num)
def constantNat : Term 1 := .lam (.lam (.const num))
def atPoint (f : ATm Tower.Head 0) : Term 1 :=
  call f (.var 0) constantNat (.const TowerNumbersModel.zero) (.var 0) (.refl (.var 0))

local notation "R" => rules config.levels
local notation "S₀" => setting config.levels

private theorem tested {t T : Term 1} (h : ExecutableChecking.accepts (S₀).R
    (ExecutableNumbersWithIdentity.choices config.levels)
    (ExecutableNumbersWithIdentity.reducer config.levels) 64 localPoint t T) :
    Typed R localPoint t T :=
  ExecutableChecking.accepts_sound (S := S₀)
    (facts _) (roots _) (heads _) (algebra _) (formed _)
    (ExecutableNumbersWithIdentity.choices config.levels)
    (ExecutableNumbersWithIdentity.reducer config.levels) h

def methodType : Term 1 :=
  .pi (.const num)
    (.pi (.pi (.const num) (.pi (.id (.const num) (.var 1) (.var 0)) (.head TowerNumbersModel.u)))
      (.pi (.app (.app (.var 0) (.var 1)) (.refl (.var 1)))
        (.pi (.const num) (.pi (.id (.const num) (.var 3) (.var 0))
          (.app (.app (.var 3) (.var 1)) (.var 0))))))

private theorem applied (wf : CtxFormed R localPoint) {f : ATm Tower.Head 0}
    (typed : Typed R localPoint (liftClosed f.erase) methodType) :
    Typed R localPoint (atPoint f) (.const num) := by
  have x : Typed R localPoint (.var 0) (.const num) := tested (by decide +kernel)
  have p := Derivable.appElim typed x
  have d := Derivable.appElim p (tested (t := constantNat) (by decide +kernel))
  have red : Reduces R (.app (.app constantNat (.var 0)) (.refl (.var 0))) (.const num) :=
    Relation.ReflTransGen.head (.congAppFun (.betaPi _ _))
      (Relation.ReflTransGen.single (.betaPi _ _))
  have domain := (IsType.pi_parts (Typed.isType (S := S₀) d wf)).1
  have conv := Reduces.typeEq (S := S₀) (facts _) (roots _) (heads _) wf red domain
  have z : Typed R localPoint (.const TowerNumbersModel.zero) (.const num) :=
    tested (by decide +kernel)
  have g := Derivable.appElim d (Typed.convType z conv.symm)
  have last := Derivable.appElim (Derivable.appElim g x)
    (tested (t := .refl (.var 0)) (by decide +kernel))
  exact Typed.convType last conv

private theorem localFormed : CtxFormed R localPoint := by
  refine .snoc .nil ⟨TowerNumbersModel.u, ?_, ?_⟩
  · exact LevelTower.IsUniverse.sort _
  · apply ExecutableChecking.accepts_sound (S := setting config.levels)
      (facts _) (roots _) (heads _) (algebra _) (formed _)
      (ExecutableNumbersWithIdentity.choices config.levels)
      (ExecutableNumbersWithIdentity.reducer config.levels) (fuel := 64)
    decide +kernel

/-- Neither a malformed comparison nor incomplete conversion search
explains this failure: both sides type, but cannot be equal. -/
theorem separated :
    Typed R localPoint (atPoint pathInduction) (.const num) ∧
    Typed R localPoint (atPoint delayed) (.const num) ∧
    ¬ Equal R localPoint (atPoint delayed) (atPoint pathInduction) (.const num) := by
  have wf := localFormed
  have good := applied wf (f := pathInduction) (tested (by decide +kernel))
  refine ⟨good,applied wf (tested (by decide +kernel)),?_⟩
  intro eq
  exact variable_start wf 0 constantNat
    (eq.trans (preservation config.levels wf (direct _ _ _) good).2)

def conclusion : Term 1 :=
  .id (.const num) (atPoint delayed) (atPoint pathInduction)

def evidence : Term 1 :=
  let motive : Term 1 :=
    .lam (.id (.const num)
      (inspect (.lam (.const num)) (.const TowerNumbersModel.zero) (.var 0))
      (.const TowerNumbersModel.zero))
  inspect motive (.refl (.const TowerNumbersModel.zero)) (.var 0)

/-- At the same open point the identity type does have an inhabitant:
perform induction, keeping the previous proof at successor. -/
theorem by_induction : Typed R localPoint evidence conclusion := by
  have ty : Typed R localPoint (.const num) (.head TowerNumbersModel.u) :=
    tested (by decide +kernel)
  have goal : IsType R localPoint conclusion :=
    ⟨_,LevelTower.IsUniverse.sort _,.idForm ty (LevelTower.IsUniverse.sort _)
      separated.2.1 separated.1⟩
  let trial := ExecutableChecking.check R (ExecutableNumbersWithIdentity.choices config.levels)
    (ExecutableNumbersWithIdentity.reducer config.levels) 96 localPoint evidence conclusion
  have found : trial.isSome := by decide +kernel
  exact CheckingAlgorithm.sound (S := S₀) (facts _) (roots _) (heads _) (algebra _)
    (formed _) (trial.get found).down localFormed goal

end Mettapedia.Validation.MeTTa.Relay.BasedPaths
