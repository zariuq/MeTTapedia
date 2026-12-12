module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableReduction

/-!
# Checkpoints for executable normalization

A checkpoint identifies the next term of the selected strategy. The checker
does not accept an arbitrary reduction path. It checks every next term and
requires the last term to have no selected step. Inspecting the terminal term
also spends one unit of the original normalizer's fuel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace TypedEquality.Normalization.ExecutableReduction

variable {Head : Type}

def stepTerm (R : Rules Head) (root : RootEvaluator R) {n : Nat}
    (term : Tm Head n) : Option (Tm Head n) :=
  (step R root term).map Subtype.val

theorem normalizeTerm_succ_stepTerm (R : Rules Head) (root : RootEvaluator R)
    (fuel : Nat) {n : Nat} (term : Tm Head n) :
    normalizeTerm R root (fuel + 1) term =
      match stepTerm R root term with
      | none => some term
      | some next => normalizeTerm R root fuel next := by
  unfold normalizeTerm stepTerm
  simp only [normalize]
  cases step R root term with
  | none => rfl
  | some next =>
      simp only [Option.map_some]
      cases normalize R root fuel next.val <;> rfl

/-- Check a complete trace of the deterministic step selector. -/
def replay [DecidableEq Head] (R : Rules Head) (root : RootEvaluator R) {n : Nat} :
    Tm Head n → List (Tm Head n) → Option (Tm Head n)
  | term, [] => if (stepTerm R root term).isNone then some term else none
  | term, next :: rest =>
      if stepTerm R root term = some next then replay R root next rest else none

theorem normalizeTerm_of_replay [DecidableEq Head] {R : Rules Head} {root : RootEvaluator R}
    {n fuel : Nat} {term target : Tm Head n} {checkpoints : List (Tm Head n)}
    (accepted : replay R root term checkpoints = some target) (budget : checkpoints.length < fuel) :
    normalizeTerm R root fuel term = some target := by
  induction checkpoints generalizing fuel term with
  | nil =>
      cases fuel with
      | zero => simp at budget
      | succ fuel =>
          rw [normalizeTerm_succ_stepTerm]
          cases next : stepTerm R root term with
          | none => simpa only [replay, next, Option.isNone_none, ite_true] using accepted
          | some nextTerm => simp [replay, next] at accepted
  | cons next rest ih =>
      cases fuel with
      | zero => simp at budget
      | succ fuel =>
          by_cases selected : stepTerm R root term = some next
          · rw [normalizeTerm_succ_stepTerm, selected]
            exact ih (by simpa only [replay, ite_eq_left selected] using accepted)
              (Nat.lt_of_succ_lt_succ budget)
          · simp [replay, selected] at accepted

theorem exists_replay_of_normalizeTerm [DecidableEq Head] {R : Rules Head} {root : RootEvaluator R}
    {n fuel : Nat} {term target : Tm Head n}
    (normalized : normalizeTerm R root fuel term = some target) :
    ∃ checkpoints, replay R root term checkpoints = some target ∧ checkpoints.length < fuel := by
  induction fuel generalizing term with
  | zero => simp [normalizeTerm, normalize] at normalized
  | succ fuel ih =>
      rw [normalizeTerm_succ_stepTerm] at normalized
      cases selected : stepTerm R root term with
      | none =>
          simp only [selected] at normalized
          exact ⟨[], by simpa only [replay, selected, Option.isNone_none, ite_true] using normalized,
            Nat.zero_lt_succ fuel⟩
      | some next =>
          simp only [selected] at normalized
          obtain ⟨rest, replayed, budget⟩ := ih (term := next) normalized
          exact ⟨next :: rest, by simpa only [replay, ite_eq_left selected] using replayed,
            Nat.succ_lt_succ budget⟩

theorem normalizeTerm_eq_some_iff_replay [DecidableEq Head] {R : Rules Head}
    {root : RootEvaluator R} {n fuel : Nat} {term target : Tm Head n} :
    normalizeTerm R root fuel term = some target ↔
      ∃ checkpoints, replay R root term checkpoints = some target ∧ checkpoints.length < fuel :=
  ⟨exists_replay_of_normalizeTerm, fun ⟨_, accepted, budget⟩ => normalizeTerm_of_replay accepted budget⟩

/-- Reuse an accepted run at any larger budget, with no change to its result. -/
theorem normalizeTerm_extend [DecidableEq Head] {R : Rules Head} {root : RootEvaluator R}
    {n fuel larger : Nat} {term target : Tm Head n}
    (normalized : normalizeTerm R root fuel term = some target) (budget : fuel ≤ larger) :
    normalizeTerm R root larger term = some target := by
  obtain ⟨_, accepted, sufficient⟩ := exists_replay_of_normalizeTerm normalized
  exact normalizeTerm_of_replay accepted (Nat.lt_of_lt_of_le sufficient budget)

section Controls

private def betaProbe : Tm Nat 0 := .app (.lam (.var 0)) (.const `checkpoint)

example (R : Rules Nat) :
    replay R (fun _ => none) betaProbe [.const `checkpoint] = some (.const `checkpoint) := by
  have selected : stepTerm R (fun _ => none) betaProbe = some (.const `checkpoint) := rfl
  have terminal : stepTerm R (fun _ => none) (.const `checkpoint : Tm Nat 0) = none := rfl
  simp [replay, selected, terminal]

example (R : Rules Nat) :
    replay R (fun _ => none) betaProbe [.const `other] = none := by
  have selected : stepTerm R (fun _ => none) betaProbe = some (.const `checkpoint) := rfl
  simp [replay, selected]

example (R : Rules Nat) :
    replay R (fun _ => none) betaProbe [] = none := rfl

example (R : Rules Nat) :
    normalizeTerm R (fun _ => none) 1 betaProbe = none := rfl

example (R : Rules Nat) :
    normalizeTerm R (fun _ => none) 40 betaProbe = some (.const `checkpoint) :=
  normalizeTerm_extend (fuel := 2) rfl (by decide)

end Controls

end TypedEquality.Normalization.ExecutableReduction
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
