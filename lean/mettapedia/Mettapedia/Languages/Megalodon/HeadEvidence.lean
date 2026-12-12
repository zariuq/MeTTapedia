module

public import Mettapedia.Languages.Megalodon.ConversionEvidence

/-! A weak-head receipt is a finite list of selected forward firings. The
deterministic locator checks the next rule and its address in the function
spine. Completion requires that the terminal term has no further head step. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.HeadEvidence

open ConversionEvidence (MegRule MegDir MegPos fireRoot fireAt megalodonComp megalodonComp_eqvGen_iff)
open RuleModuleBindings (Name)
open RuleModuleLazyConv (ETm)
open PlainConversion (BetaEtaDeltaConv)

structure Step where
  rule : MegRule
  depth : Nat
  deriving DecidableEq

def spinePath : Nat → ETm → Option MegPos
  | 0, _ => some []
  | depth + 1, .app f _ => (spinePath depth f).map (MegDir.appL :: ·)
  | depth + 1, .typeApp f _ => (spinePath depth f).map (MegDir.typeApp :: ·)
  | _ + 1, _ => none

def next (defs : Name → Option ETm) : ETm → Option (Step × ETm)
  | .app f a =>
    match fireRoot defs .beta (.app f a) with
    | some value => some (⟨.beta, 0⟩, value)
    | none => (next defs f).map fun (step, value) => (⟨step.rule, step.depth + 1⟩, .app value a)
  | .typeApp f a =>
    match fireRoot defs .tbeta (.typeApp f a) with
    | some value => some (⟨.tbeta, 0⟩, value)
    | none => (next defs f).map fun (step, value) => (⟨step.rule, step.depth + 1⟩, .typeApp value a)
  | .atom a => (fireRoot defs .unfold (.atom a)).map (fun value => (⟨.unfold, 0⟩, value))
  | _ => none

theorem next_fires {defs : Name → Option ETm} {term result : ETm} {step : Step}
    (selected : next defs term = some (step, result)) :
    ∃ path, spinePath step.depth term = some path ∧ fireAt defs step.rule path term = some result := by
  induction term generalizing step result with
  | app f a ih _ =>
    unfold next at selected
    split at selected
    · rename_i value fired
      cases selected
      exact ⟨[], rfl, fired⟩
    · obtain ⟨⟨child, value⟩, chosen, formed⟩ := Option.map_eq_some_iff.mp selected
      cases formed
      obtain ⟨path, atSpine, fires⟩ := ih chosen
      exact ⟨.appL :: path, by simp [spinePath, atSpine], by simp [fireAt, fires]⟩
  | typeApp f a ih =>
    unfold next at selected
    split at selected
    · rename_i value fired
      cases selected
      exact ⟨[], rfl, fired⟩
    · obtain ⟨⟨child, value⟩, chosen, formed⟩ := Option.map_eq_some_iff.mp selected
      cases formed
      obtain ⟨path, atSpine, fires⟩ := ih chosen
      exact ⟨.typeApp :: path, by simp [spinePath, atSpine], by simp [fireAt, fires]⟩
  | atom a =>
    obtain ⟨value, fired, formed⟩ := Option.map_eq_some_iff.mp selected
    cases formed
    exact ⟨[], rfl, fired⟩
  | _ => simp [next] at selected

def replay (defs : Name → Option ETm) : List Step → ETm → Option ETm
  | [], term => if (next defs term).isNone then some term else none
  | step :: steps, term => do
    let (selected, result) ← next defs term
    if step = selected then replay defs steps result else none

inductive Finished (defs : Name → Option ETm) : ETm → ETm → Prop where
  | stop {term} : next defs term = none → Finished defs term term
  | step {term middle result step} : next defs term = some (step, middle) →
      Finished defs middle result → Finished defs term result

theorem replay_iff_finished (defs : Name → Option ETm) (term result : ETm) :
    (∃ steps, replay defs steps term = some result) ↔ Finished defs term result := by
  constructor
  · rintro ⟨steps, accepted⟩
    induction steps generalizing term with
    | nil =>
      cases stop : next defs term with
      | none =>
        simp [replay, stop] at accepted
        subst result
        exact .stop stop
      | some _ => simp [replay, stop] at accepted
    | cons step steps ih =>
      cases advance : next defs term with
      | none => simp [replay, advance] at accepted
      | some data =>
        rcases data with ⟨chosen, middle⟩
        by_cases h : step = chosen
        · exact .step advance (ih middle (by simpa [replay, advance, h] using accepted))
        · simp [replay, advance, h] at accepted
  · intro finished
    induction finished with
    | stop h => exact ⟨[], by simp [replay, h]⟩
    | @step _ _ _ step h _ ih =>
      obtain ⟨steps, accepted⟩ := ih
      exact ⟨step :: steps, by simp [replay, h, accepted]⟩

theorem Finished.convertible {defs : Name → Option ETm} {term result : ETm}
    (finished : Finished defs term result) : BetaEtaDeltaConv defs term result := by
  apply (megalodonComp_eqvGen_iff defs term result).mp
  induction finished with
  | stop _ => exact .refl _
  | step selected _ ih =>
    obtain ⟨path, _, fires⟩ := next_fires selected
    exact .trans _ _ _ (.rel _ _ ⟨_, path, fires⟩) ih

theorem Finished.unique {defs : Name → Option ETm} {term left right : ETm}
    (first : Finished defs term left) (second : Finished defs term right) : left = right := by
  induction first generalizing right with
  | stop terminal =>
    cases second with
    | stop _ => rfl
    | step selected _ => simp [terminal] at selected
  | step selected _ ih =>
    cases second with
    | stop terminal => simp [terminal] at selected
    | step other rest =>
      rw [selected] at other
      cases other
      exact ih rest

namespace Controls

def term : ETm := .app (.lam (.db 0)) (.db 4)

theorem complete_beta : replay (fun _ => none) [⟨.beta, 0⟩] term = some (.db 4) := rfl

theorem exhausted_prefix_has_no_head_result : replay (fun _ => none) [] term = none := rfl

theorem wrong_spine_address_is_refused : replay (fun _ => none) [⟨.beta, 1⟩] term = none := by
  decide +kernel

end Controls

end Mettapedia.Languages.Megalodon.HeadEvidence
