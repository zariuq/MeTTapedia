module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Selection
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Cases
public import Mettapedia.Validation.Lean.PeTTa.DataProgram

/-!
# Authority of the witness source

Each successful call of the driver's witness handler comes from exactly one
of six message forms. The handler forwards the actual message unchanged.
For a proof line or arithmetic license it preserves the question. Otherwise
it passes on the kernel's reply. In particular the witness source cannot
submit an export record or end the file.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)

inductive Response where
  | keep
  | use
  deriving DecidableEq

def Response.next : Response → Atom → Atom → Atom
  | .keep, goal, _ => goal
  | .use, _, answer => answer

def kind : String → Nat → Option Response
  | "Step", 1 | "Laws", 2 => some .keep
  | "Types", 1 | "Fields", 2 | "Proof", 3 | "Apart", 2 => some .use
  | _, _ => none

def route : Atom → Option Response
  | .expression (.symbol tag :: args) => kind tag args.length
  | _ => none

def forward := form "kernel:hear-with" [.var "policy", .var "witness"]

def checksArm : Atom × Atom → Bool
  | (.expression (.symbol tag :: args), .expression [.symbol "let",
        .expression [.symbol "cons",.var _,.expression []],
        .expression [.symbol "collapse",call], .var "goal"]) =>
    call == forward && decide (kind tag args.length = some .keep)
  | (.expression (.symbol tag :: args), call) =>
    call == forward && decide (kind tag args.length = some .use)
  | _ => false

def handlerArgs := [Atom.var "policy", .var "witness", .var "goal"]

/-- A structural check on the source equation of `check:after`. -/
def checksHandler (p : Program) : Bool :=
  match Serial.equation? p "check:after" handlerArgs with
  | some (.expression [.symbol "case", .var "witness", .expression rows]) =>
    (Eval.readCases rows).any (List.all · checksArm)
  | _ => false

variable {p : Program} {s t : State} {b : Subst} {w goal ans policy : Atom}

theorem checked_handler {p : Program} (valid : checksHandler p = true) :
    ∃ (rows : List Atom) (arms : Cases),
      Definition p "check:after" handlerArgs
        (form "case" [.var "witness", .expression rows]) ∧
      Eval.readCases rows = some arms ∧ (∀ arm ∈ arms, checksArm arm = true) := by
  unfold checksHandler at valid
  split at valid
  · rename_i rows found
    cases parsed : Eval.readCases rows with
    | none => simp [parsed] at valid
    | some arms =>
      simp only [parsed, Option.any_some] at valid
      exact ⟨_, arms, Serial.equation_found found, parsed, List.all_eq_true.mp valid⟩
  · contradiction

private theorem from_pattern {tag : String} {args : List Atom} {bound : Subst} {mode : Response}
    (pattern : matchValue b (form tag args) w = some bound)
    (accepted : kind tag args.length = some mode) : route w = some mode := by
  have ordinary : tag ≠ "cons" := by
    intro eq
    subst tag
    cases args.length <;> contradiction
  obtain ⟨fields, rfl, size⟩ := Serial.matched_form ordinary pattern
  change kind tag fields.length = _
  rwa [size]

/-- Every route preserves both the input message and the policy.
Intermediate steps must yield one answer before the old goal
can be resumed. -/
theorem witness_forwarded (valid : checksHandler p = true)
    (entry : FunctionAt p "kernel:hear-with" 2)
    (run : Invokes p s "check:after" [policy,w,goal] t [ans]) :
    ∃ mode reply, route w = some mode ∧ Invokes p s "kernel:hear-with" [policy,w] t [reply] ∧
      ans = mode.next goal reply := by
  obtain ⟨rows, arms, source, parsed, good⟩ := checked_handler valid
  have use := source.ternary_vars (by decide) (by decide) (by decide) run
  obtain ⟨u, which, bound, code, value, selected, executed⟩ := Gives.select use parsed
  obtain ⟨stateEq, exprEq⟩ := value.lookup (v := w) rfl
  subst u which
  obtain ⟨pat, chosen, matched⟩ := Serial.selected_row selected
  have captured := SpaceSemantics.matchValue_lookup_extends matched
  have original := captured "witness" w rfl
  have authority := captured "policy" policy rfl
  have prior := captured "goal" goal rfl
  have ok := good (pat, code) chosen
  unfold checksArm at ok
  split at ok
  · rename_i tag args name call shape
    cases shape
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨rfl, permitted⟩ := ok
    obtain ⟨middle, r, localEnv, delegated, extended, out⟩ := Gives.bind executed
    have old := Serial.binding_preserves extended "goal" goal prior
    obtain ⟨rfl, final⟩ := out.lookup old
    obtain ⟨values,rfl,answers⟩ := Computes.collect delegated
    change matchBinding _ (Serial.singletonPattern (.var name)) _ = _ at extended
    rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro e h; simp [Serial.singletonPattern,form] at h)] at extended
    obtain ⟨reply,rfl,_⟩ := Serial.singleton_match extended
    exact ⟨.keep,reply,from_pattern matched permitted,
      Gives.arguments answers entry rfl authority original,final⟩
  · rename_i tag args call _ shape
    cases shape
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨rfl, permitted⟩ := ok
    exact ⟨.use,ans,from_pattern matched permitted,
      Gives.arguments executed entry rfl authority original,rfl⟩
  · contradiction

theorem no_record_from_witness (valid : checksHandler p = true)
    (entry : FunctionAt p "kernel:hear-with" 2) (r : Atom) :
    ¬ Invokes p s "check:after" [policy,form "Record" [r],goal] t [ans] := by
  intro run
  obtain ⟨_, _, allowed, _⟩ := witness_forwarded valid entry run
  contradiction

theorem no_end_from_witness (valid : checksHandler p = true)
    (entry : FunctionAt p "kernel:hear-with" 2) :
    ¬ Invokes p s "check:after" [policy,.symbol "End",goal] t [ans] := by
  intro run
  obtain ⟨_, _, allowed, _⟩ := witness_forwarded valid entry run
  contradiction

theorem no_policy_from_witness (valid : checksHandler p = true)
    (entry : FunctionAt p "kernel:hear-with" 2) (claim : Atom) :
    ¬ Invokes p s "check:after" [policy,form "Policy" [claim],goal] t [ans] := by
  intro run
  obtain ⟨_, _, allowed, _⟩ := witness_forwarded valid entry run
  contradiction

end Mettapedia.Validation.Lean.PeTTa
