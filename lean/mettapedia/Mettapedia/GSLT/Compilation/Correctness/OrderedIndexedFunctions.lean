module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedInput
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Reindexing the function-valued provider reply

An actual response λi.Tag Zero is typed at the observed fixed
header. To use it at the raw row's own specialization, reverse the
chosen Down path and transport the entire function. The outer
index sits at coordinate one below the function binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Motion
open ModuleGrammar

open Identity (Has U Down)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel

set_option maxHeartbeats 0
set_option maxRecDepth 70000

def higher : Section (theory false) .nil nat :=
  ⟨.pi nat (value (.var 1)),.lam (tag (.var 1)),typed_field false (by kernel_reflexivity)⟩

def lifted : higher.Receipt [] zero (succ zero) :=
  ⟨(link false).reverse,.lam (tag zero),.lam (tag (succ zero)),rfl,rfl⟩

theorem at_header :
    forward raw.values = [succ zero,lifted.before] ∧
    higher.visit (link false).reverse lifted.before = some lifted ∧
    At (theory false) .nil lifted.before (.pi nat (value zero)) ∧
    At (theory false) .nil lifted.after (.pi nat (value (succ zero))) :=
  ⟨rfl,(Section.visit_iff ..).mpr ⟨rfl,rfl⟩,lifted.typed⟩

def specialized : Call (sig false) 0 :=
  ⟨⟨0,Nat.zero_lt_succ _⟩,Fin.cases lifted.after (Fin.cases (succ zero) Fin.elim0)⟩

theorem revised_row :
    forward specialized.values = [succ zero,lifted.after] ∧
    (∃ h, DependentJudgments.replay entry (specialized.requirements .nil) h) ∧
    send.call specialized = projectedCall ∧ specialized ≠ raw := by
  refine ⟨rfl,(replay_iff ..).mpr (good ?_),?_,?_⟩
  · kernel_reflexivity
  · apply congrArg (Call.mk _)
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  · intro eq
    have wrong := congrArg (fun r : Call (sig false) 0 => forward r.values) eq
    change [succ zero,lifted.after] = [succ zero,lifted.before] at wrong
    cases wrong

variable {m : Nat} {Δ : Context m} {d : Term m}

theorem pi_type :
    Has (Δ.snoc nat) (.pi nat (value (.var 1))) (.head U) := by
  have product : Has (Δ.snoc nat) (.pi nat (value (.var 1)))
      (.head (.sort (.max Tower.zero Tower.zero))) :=
    .piForm Identity.natural (.sort _) (Identity.family (.var 1)) (.sort _) (.sorts _ _)
  exact TypedEquality.Derivable.cumul product
    (fun _ => by simp [LevelExpr.eval,LevelTower.zero])

theorem pi_member :
    Has (Δ.snoc nat) (.lam (tag (.var 1))) (.pi nat (value (.var 1))) :=
  .lamIntro pi_type (.sort _) (Identity.section_typed (.var 1))

def upward (d : Term m) := Identity.Family.reverse nat (succ zero) zero d

theorem pi_response (given : Has Δ d Down) :
    Has Δ (lifted.result (closedAt m) (upward d)) (.pi nat (value (succ zero))) ∧
    Has Δ (lifted.witness (closedAt m) (upward d)) (.id (.pi nat (value (succ zero)))
      (lifted.result (closedAt m) (upward d)) (.lam (tag (succ zero)))) := by
  have ok : lifted.path.Supported Δ (supply false (some d)) (closedAt m) :=
    support_link false given
  have action : lifted.path.interpret (supply false (some d)) (closedAt m) =
      some (upward d) := rfl
  exact lifted.realizes ok action pi_type pi_member

theorem lambda_abstraction :
    Has .nil (.lam (lifted.result (closedAt 1) (upward (.var 0))))
      (.pi Down (.pi nat (value (succ zero)))) := by
  have product : Has Identity.context (.pi nat (value (succ zero))) (.head Identity.Binder.Join) :=
    .piForm Identity.natural (.sort _) (Identity.family (Identity.successor Identity.origin))
      (.sort _) (.sorts _ _)
  exact .lamIntro (.piForm Identity.down_type (.sort _) product (.sort _) (.sorts _ _))
    (.sort _) (pi_response (Δ := Identity.context) (d := .var 0) (.var 0)).1

#print axioms at_header
#print axioms revised_row
#print axioms pi_response
#print axioms lambda_abstraction

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
