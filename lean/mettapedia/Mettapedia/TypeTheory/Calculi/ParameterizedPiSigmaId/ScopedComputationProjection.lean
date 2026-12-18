module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationInterpretation

/-!
# When the answers of a scoped computation can observe state

A query may have effects and still be state-independent at a particular
observation. Compare the ordered list of native answers, erasing branch
paths, intents and the resulting state, but retaining multiplicity.
The exposed input environment is fixed. No typing or purity of the
primitives is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

variable {H O : Type} {S I : Type*} {m n : ℕ}

abbrev Worlds (H O : Type) (S I : Type*) (m : ℕ) :=
  O → Tm H m → S → BranchTrace → List (WorldResult S (Tm H m) I)

variable (primitive : Worlds H O S I m)

def AnswersOnly : Prop :=
  ∀ op x s p t q, (primitive op x s p).map (·.answer) =
    (primitive op x t q).map (·.answer)

def results (σ : Sub H n m) (program : Code H O n) (s : S) (p : BranchTrace) :=
  (program.worlds primitive σ s p).map (·.answer)

private theorem flatMap_answers {α : Type*}
    (xs ys : List (WorldResult S (Tm H m) I)) (k : Tm H m → S → BranchTrace → List α)
    (same : xs.map (·.answer) = ys.map (·.answer))
    (blind : ∀ a s p t q, k a s p = k a t q) (s : S) (p : BranchTrace) :
    xs.flatMap (fun x => k x.answer x.state x.branch) =
      ys.flatMap (fun x => k x.answer x.state x.branch) := by
  have cmp (ws : List (WorldResult S (Tm H m) I)) :
      ws.flatMap (fun x => k x.answer x.state x.branch) =
        (ws.map (·.answer)).flatMap (fun a => k a s p) := by
    rw [List.flatMap_map]
    congr 1
    funext x
    exact blind ..
  rw [cmp, cmp ys, same]

theorem answers_congr (indep : AnswersOnly primitive)
    (σ : Sub H n m) (program : Code H O n) (s : S) (p : BranchTrace) (t : S) (q : BranchTrace) :
    results primitive σ program s p = results primitive σ program t q := by
  induction program generalizing s p t q with
  | returnValue => rfl
  | call => exact indep ..
  | choose a b left right =>
    simp only [results, Code.worlds, List.map_append]
    exact congrArg₂ List.append (left σ _ _ _ _) (right σ _ _ _ _)
  | sequence a b left right =>
    simp only [results, Code.worlds, List.map_flatMap, List.map_map, Function.comp_def]
    exact flatMap_answers _ _ (fun x u path => results primitive (consSub x σ) b u path)
      (left σ s p t q) (fun _ => right _) s p
  | sequenceSigma a b left right =>
    simp only [results, Code.worlds, List.map_flatMap, List.map_map, Function.comp_def]
    apply flatMap_answers _ _
      (fun x u path => (Code.worlds primitive (consSub x σ) b u path).map
        (fun y => Tm.pair x y.answer)) (left σ s p t q) _ s p
    intro x u path z trail
    simpa only [results, List.map_map, Function.comp_def] using
      congrArg (List.map (Tm.pair x)) (right (consSub x σ) u path z trail)

/-- Includes the identity environment and a one-call client; hence this
is a necessary condition as well as a sufficient one on the raw language. -/
theorem answers_iff :
    AnswersOnly primitive ↔
      ∀ (program : Code H O m) s p t q,
        results primitive ids program s p = results primitive ids program t q := by
  constructor
  · intro indep program s p t q
    exact answers_congr primitive indep _ _ _ _ _ _
  · intro all op x s p t q
    simpa only [results, Code.worlds, subst_ids] using all (.call op x) s p t q

/- Continuations can observe more than a final answer. A control
where a stateful primitive returns the state is enough to break the law. -/
namespace Controls

def marks (readState : Bool) : Worlds Bool Bool Bool Bool 0 :=
  fun op x s p => [⟨p, if readState then .head s else x, op, [s]⟩]

theorem write_and_emit : AnswersOnly (marks false) := by
  intro _ _ _ _ _ _
  rfl

theorem event_visible :
    (marks false true (.head true) true []).map (·.intents) ≠
      (marks false true (.head true) false []).map (·.intents) := by decide

theorem read_separates : ¬ AnswersOnly (marks true) := by
  intro blind
  have wrong := blind true (.head true) true [] false []
  cases wrong

end Controls

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation
