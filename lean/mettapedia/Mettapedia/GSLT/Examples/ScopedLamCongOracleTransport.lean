module

public import Mettapedia.OSLF.MeTTaIL.OraclePremiseTransport
public import Mettapedia.GSLT.Examples.ScopedLamCongExecution
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
public import Mettapedia.GSLT.LanguageDef.NamedFreeContext
import Mathlib.Data.List.MinMax
import Std.Data.String.ToNat

/-!
# An authored binder premise under an occurrence-preserving oracle extension

Duplicating the real beta answers gives two individual oracle occurrences at
the lambda body's open redex. The old beta answer embeds as the second copy.
The generic ordered-rule transport carries that selected occurrence through
LamCong without closing over its bound variable or merging the two histories.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Examples.ScopedLamCongOracleTransport

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedPremiseExecution
open Mettapedia.OSLF.MeTTaIL.OracleOccurrenceEmbedding
open Mettapedia.OSLF.MeTTaIL.OraclePremiseTransport
open Mettapedia.GSLT.Examples.ScopedLamCongExecution

/-- Retain each actual beta result twice, with distinct oracle ordinals. -/
def duplicatedBetaOracle : StepOracle Unit := fun depth source =>
  betaOracle depth source ++ betaOracle depth source

/-- The old beta result is the second copy in the extended oracle list.
This embedding is defined for every context and source, not only the example
redex, so it can interpret all ordered premise calls. -/
def betaOccurrenceEmbedding (depth : Nat) (source : Pattern) :
    Embedding
      (fun oldValue newValue =>
        oldValue.2 = newValue.2 ∧ oldValue.1 = newValue.1)
      (betaOracle depth source)
      (duplicatedBetaOracle depth source) where
  position :=
    (Embedding.afterPrefix (betaOracle depth source)
      (betaOracle depth source)).position
  relates := by
    intro i
    have same :=
      (Embedding.afterPrefix (betaOracle depth source)
        (betaOracle depth source)).relates i
    exact ⟨congrArg Prod.snd same, congrArg Prod.fst same⟩

theorem beta_occurrence_reindexed :
    ((betaOccurrenceEmbedding 1 openRedex).position
      ⟨0, by simp [inner_beta_open]⟩).val = 1 := by
  exact (Embedding.afterPrefix_position
    (betaOracle 1 openRedex) (betaOracle 1 openRedex)
    ⟨0, by simp [inner_beta_open]⟩).trans (by simp [inner_beta_open])

/-- A full firing of the actual authored LamCong rule transports through the
generic rule theorem. It preserves the open result and captures, and its
history certificate includes the exact oracle position of its beta child. -/
theorem authored_lamCong_firing_transports :
    ∃ spec oldFiring newFiring,
      lamCongRule.bindings = some spec ∧
      oldFiring ∈ applyRuleWithOracle betaOracle RelationEnv.empty
        language 0 lamCongRule wrappedRedex ∧
      newFiring ∈ applyRuleWithOracle duplicatedBetaOracle
        RelationEnv.empty language 0 lamCongRule wrappedRedex ∧
      oldFiring.target = wrappedTarget ∧
      newFiring.target = wrappedTarget ∧
      newFiring.captured = oldFiring.captured ∧
      newFiring.completed = oldFiring.completed ∧
      RunTransport Eq betaOracle duplicatedBetaOracle
        betaOccurrenceEmbedding RelationEnv.empty language language
        lamCongRule spec 0 0
        lamCongRule.premises oldFiring.captured oldFiring.completed
        oldFiring.history newFiring.history := by
  obtain ⟨oldFiring, oldSelected, targetEq, _⟩ := lamCong_executes_open
  obtain ⟨spec, newFiring, binding, newSelected,
    capturedEq, completedEq, targetTransport, historyTransport⟩ :=
      applyRuleWithOracle_transport Eq betaOracle duplicatedBetaOracle
        betaOccurrenceEmbedding RelationEnv.empty language language 0
        lamCongRule wrappedRedex oldFiring oldSelected
  exact ⟨spec, oldFiring, newFiring, binding, oldSelected,
    newSelected, targetEq, targetTransport.trans targetEq,
    capturedEq, completedEq, historyTransport⟩

/-- At the actual open redex, duplicating beta's answer makes two equal
answers at different positions; the old selected one is position one. -/
theorem duplicated_beta_answers :
    duplicatedBetaOracle 1 openRedex =
      [((), .bvar 0), ((), .bvar 0)] := by
  simp [duplicatedBetaOracle, inner_beta_open]

/-- Both LamCong firings have the same result, yet retain distinct premise
histories. In particular, a literal history comparison would not express
which duplicate is selected by the embedding. -/
theorem duplicated_lamCong_histories :
    (applyRuleWithOracle duplicatedBetaOracle RelationEnv.empty language
      0 lamCongRule wrappedRedex).map
        (fun firing => (firing.history, firing.target)) =
      [([.step 0 0 ()], wrappedTarget),
       ([.step 0 1 ()], wrappedTarget)] := by
  decide +kernel

theorem old_lamCong_has_no_second_occurrence :
    ¬ ∃ firing ∈ applyRuleWithOracle betaOracle RelationEnv.empty
        language 0 lamCongRule wrappedRedex,
      firing.history = [.step 0 1 ()] := by
  decide +kernel

#print axioms beta_occurrence_reindexed
#print axioms authored_lamCong_firing_transports
#print axioms duplicated_beta_answers
#print axioms duplicated_lamCong_histories
#print axioms old_lamCong_has_no_second_occurrence

/-! ## Abstracted replies -/

open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (closeNames closeNames_openNames openNames)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)

/-- Read a locally nameless reply in the opening of the premise's binder. -/
def openReply (closed : Pattern) (name : Nat) : Pattern :=
  openNames 0 [toString name] closed

/-- The selected source rule occurrence supplies the result of the local call. -/
def localReduction : Program (Nat × Pattern) Pattern Empty RuleHistory where
  entry request occurrence body :=
    ∃ target, (occurrence, target) ∈ rewriteAt RelationEnv.empty language 1 1 request.2 ∧
      body = .yield (openReply target request.1)
  holds := Empty.elim
  opensNames := true

private theorem opened_beta_reply_iff (name : Nat) (reply : Pattern) :
    (∃ trace, Evaluation localReduction (.call (name, openRedex)) reply trace) ↔
      reply = openReply (.bvar 0) name := by
  constructor
  · rintro ⟨_, run⟩
    cases run with
    | enter selected continues =>
      obtain ⟨target, actual, rfl⟩ := selected
      have found : target ∈ (rewriteAt RelationEnv.empty language 1 1 openRedex).map Prod.snd :=
        List.mem_map.mpr ⟨_, actual, rfl⟩
      rw [inner_beta_targets] at found
      obtain rfl : target = .bvar 0 := List.mem_singleton.mp found
      cases continues
      rfl
  · rintro rfl
    have found : (Pattern.bvar 0) ∈ (rewriteAt RelationEnv.empty language 1 1 openRedex).map Prod.snd := by
      rw [inner_beta_targets]
      simp
    obtain ⟨⟨occurrence, target⟩, actual, same⟩ := List.mem_map.mp found
    change target = .bvar 0 at same
    subst target
    exact ⟨_, .enter ⟨.bvar 0, actual, rfl⟩ (.yield _)⟩

/-- The authored Beta rule supplies the same abstracted reply at all fresh
openings. Its local reference cannot be replaced by an ambient reference. -/
theorem abstracted_beta_reply_iff (closed : Pattern) :
    (abstractedPremise (fun name => (name, openRedex)) openReply closed (.bvar 0)).holdsIn
      localReduction.holds (fun request reply => ∃ trace, Evaluation localReduction (.call request) reply trace) ↔
      closed = .bvar 0 := by
  change (∃ avoid : List Nat, ∀ name ∉ avoid,
    ∃ trace, Evaluation localReduction (.call (name, openRedex)) (openReply closed name) trace) ↔
      closed = .bvar 0
  constructor
  · rintro ⟨avoid, all⟩
    let excluded := avoid ++ (freeVars closed).filterMap String.toNat?
    let name := excluded.foldr max 0 + 1
    have outside : name ∉ excluded := fun member =>
      Nat.not_succ_le_self _ (List.le_max_of_le' 0 member le_rfl)
    have fresh : toString name ∉ freeVars closed := fun member =>
      outside (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, member, Nat.toNat?_repr name⟩))
    have same := (opened_beta_reply_iff name _).mp
      (all name (fun member => outside (List.mem_append_left _ member)))
    have close := closeNames_openNames 0 [toString name] closed (by simp) (by simpa using fresh)
    change closeNames 0 [toString name] (openReply closed name) = closed at close
    rw [same] at close
    exact close.symm.trans (by simp [openReply, openNames, closeNames,
      Mettapedia.OSLF.MeTTaIL.Substitution.openBVar,
      Mettapedia.OSLF.MeTTaIL.Substitution.closeFVar])
  · rintro rfl
    exact ⟨[], fun name _ => (opened_beta_reply_iff name _).mpr rfl⟩

/-- The selected reply determines the enclosing lambda returned by the
    continuation. The target agrees with the authored LamCong firing. -/
theorem abstracted_beta_result_iff (result : Pattern) :
    (∃ closed trace, Evaluation localReduction
      (.run (requireOne (.yield (.apply "Lam" [.lambda none closed]))
        (abstractedPremise (fun name => (name, openRedex)) openReply closed (.bvar 0))))
      result trace) ↔ result = wrappedTarget := by
  rw [abstracted_reply_iff localReduction rfl (fun name => (name, openRedex)) openReply
    (fun closed => .yield (.apply "Lam" [.lambda none closed])) (.bvar 0) result]
  constructor
  · rintro ⟨closed, asked, _, returned⟩
    obtain rfl : closed = .bvar 0 := (abstracted_beta_reply_iff closed).mp asked
    cases returned
    rfl
  · rintro rfl
    exact ⟨.bvar 0, (abstracted_beta_reply_iff _).mpr rfl, ⟨_, .yield _⟩⟩

/-- An ambient name does not equal the abstracted local reference. -/
theorem abstracted_beta_refuses_ambient (name : String) :
    ¬ (abstractedPremise (fun opened => (opened, openRedex)) openReply (.fvar name) (.bvar 0)).holdsIn
      localReduction.holds (fun request reply => ∃ trace, Evaluation localReduction (.call request) reply trace) := by
  rw [abstracted_beta_reply_iff]
  intro same
  cases same

#print axioms abstracted_beta_reply_iff
#print axioms abstracted_beta_result_iff
#print axioms abstracted_beta_refuses_ambient

end Mettapedia.GSLT.Examples.ScopedLamCongOracleTransport
