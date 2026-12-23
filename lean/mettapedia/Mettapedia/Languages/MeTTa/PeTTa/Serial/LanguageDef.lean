module

public import Mettapedia.Languages.MeTTa.PeTTa.ExecutableOnTheStep
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Qualification
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Batch

/-!
# Serial PeTTa programs in the authored evaluator language

The configuration rules apply to a loaded program. They use its data
operations for matching, substitution and primitives. Their finite
Transform compilation preserves each bounded observation, including
faults and exhaustion. For serial calls, successful executions also
agree with the depth-first scheduler, allowing different fuel costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open ConfigurationEncoding (encode decode)
open ConfigurationLanguageDef (language relationEnv)
open Mettapedia.OSLF.Framework.TypeSynthesis (langGSLTUsing)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (SState)

namespace Presentation

variable {p : Program} {s t : State} {e : Atom} {answers : List Atom}

/-- A successful observation through the rules of the language, with
no assumptions on the number, order or multiplicity of answers. -/
def Reaches (p : Program) (s : State) (cells : List String) (e : Atom)
    (t : State) (answers : List Atom) : Prop :=
  ∃ row, (langGSLTUsing (relationEnv p) language).MultiStep (encode (Eval.start s e) cells) row ∧
    decode row = some (Eval.finished t answers [] [])

def fires (p : Program) (s : State) (cells : List String) (e : Atom) (fuel : Nat) :=
  ExecutableOnTheStep.run p fuel (encode (Eval.start s e) cells)

theorem exact_result {cells : List String} (vacant : NamedSpaces.Store.EmptyTail s [])
    (covers : ∀ n, n ∉ cells → s.cells n = none) :
    Reaches p s cells e t answers ↔
      DeclarativeSpec.Runs p (Eval.start s e) (.complete t answers [] []) :=
  (ConfigurationLanguageDef.completed_derivation_iff_generated_path p
    (Eval.start s e) cells vacant covers t answers [] []).symm

theorem finite_iff {cells : List String} (vacant : NamedSpaces.Store.EmptyTail s [])
    (covers : ∀ n, n ∉ cells → s.cells n = none) :
    Reaches p s cells e t answers ↔
      ∃ fuel, fires p s cells e fuel = some (.complete t answers [] []) := by
  rw [exact_result vacant covers, ← Eval.completed_run_iff_derivation]
  exact exists_congr fun n => by
    rw [fires, ExecutableOnTheStep.run_eq p n (Eval.start s e) cells vacant covers,Option.some.injEq]

theorem relational_iff {cells : List String} (vacant : NamedSpaces.Store.EmptyTail s [])
    (covers : ∀ n, n ∉ cells → s.cells n = none) {O : Type} [DecidableEq O] [Infinite O]
    {start : SState O} (shown : EvalOnTheStep.Shows (Eval.start s e) start) :
    Reaches p s cells e t answers ↔
      ∃ final, (EvalOnTheStep.stepSystem O p).MultiStep start final ∧
        EvalOnTheStep.Shows (Eval.finished t answers [] []) final :=
  (exact_result vacant covers).trans
    ((Eval.completed_derivation_iff_path p _ t answers [] []).trans
      (EvalOnTheStep.returns_on_the_step p [] s t e answers shown))

theorem scalar_iff (ready : Ready p) (inside : Safe p .collect e)
    {cells : List String} (vacant : NamedSpaces.Store.EmptyTail s [])
    (covers : ∀ n, n ∉ cells → s.cells n = none) :
    Reaches p s cells e t answers ↔
      ∃ fuel, EagerDFS.run p fuel (EagerDFS.start s e) =
        .complete (EagerDFS.closed (world t) answers) :=
  (exact_result vacant covers).trans (agreement_iff ready.stable (.expr inside))

theorem loaded (p : Program) (e : Atom) (fuel : Nat) :
    fires p (Effects.loaded p) [] e fuel = some (Eval.evaluate p fuel (Effects.loaded p) e) :=
  ExecutableOnTheStep.run_eq p fuel (Eval.start (Effects.loaded p) e) []
    (Effects.loaded_empty_tail p) (fun _ _ => rfl)

end Presentation

end Mettapedia.Languages.MeTTa.PeTTa.Serial
