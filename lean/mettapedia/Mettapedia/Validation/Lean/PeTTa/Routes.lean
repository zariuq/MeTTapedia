module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Inspection
public import Mettapedia.Validation.Lean.PeTTa.DataProgram

/-!
# Authority of the witness source

Each successful call of the driver's witness handler comes from exactly one
of five message forms. The handler forwards the actual message unchanged.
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
  | "Types", 1 | "Fields", 2 | "Proof", 3 => some .use
  | _, _ => none

def route : Atom → Option Response
  | .expression (.symbol tag :: args) => kind tag args.length
  | _ => none

def forward := form "kernel:hear" [.var "witness"]

def checksArm : Atom × Atom → Bool
  | (.expression (.symbol tag :: args), .expression [.symbol "let", .var _, call, .var "goal"]) =>
    call == forward && decide (kind tag args.length = some .keep)
  | (.expression (.symbol tag :: args), call) =>
    call == forward && decide (kind tag args.length = some .use)
  | _ => false

/-- A structural check on the source equation of `check:after`. -/
def checksHandler (p : Program) : Bool :=
  match Serial.equation? p "check:after" [.var "witness", .var "goal"] with
  | some (.expression [.symbol "case", .var "witness", .expression rows]) =>
    (Eval.readCases rows).any (List.all · checksArm)
  | _ => false

variable {p : Program} {s t : State} {b : Subst} {w goal ans : Atom}

theorem checked_handler {p : Program} (valid : checksHandler p = true) :
    ∃ (rows : List Atom) (arms : Cases),
      Definition p "check:after" [.var "witness", .var "goal"]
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

private theorem forwarded (entry : FunctionAt p "kernel:hear" 1)
    (owns : b.lookup "witness" = some w) (run : Gives p s b forward t ans) :
    Invokes p s "kernel:hear" [w] t [ans] := by
  obtain ⟨u, v, arg, call⟩ := entry.unary_inv (by with_unfolding_all rfl) run
  obtain ⟨rfl, rfl⟩ := arg.lookup owns
  exact call

/-- The state after the handler is precisely the state after the kernel
call. The order and identity of the input message never change. -/
theorem witness_forwarded (valid : checksHandler p = true)
    (entry : FunctionAt p "kernel:hear" 1)
    (run : Invokes p s "check:after" [w, goal] t [ans]) :
    ∃ mode reply, route w = some mode ∧ Invokes p s "kernel:hear" [w] t [reply] ∧
      ans = mode.next goal reply := by
  obtain ⟨rows, arms, source, parsed, good⟩ := checked_handler valid
  have use := source.binary_vars (by decide) run
  obtain ⟨u, which, bound, code, value, selected, executed⟩ := Gives.select use parsed
  obtain ⟨stateEq, exprEq⟩ := value.lookup (v := w) rfl
  subst u which
  obtain ⟨pat, chosen, matched⟩ := Serial.selected_row selected
  have captured := SpaceSemantics.matchValue_lookup_extends matched
  have original := captured "witness" w rfl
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
    exact ⟨.keep, r, from_pattern matched permitted, forwarded entry original delegated, final⟩
  · rename_i tag args call _ shape
    cases shape
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨rfl, permitted⟩ := ok
    exact ⟨.use, ans, from_pattern matched permitted, forwarded entry original executed, rfl⟩
  · contradiction

theorem no_record_from_witness (valid : checksHandler p = true)
    (entry : FunctionAt p "kernel:hear" 1) (r : Atom) :
    ¬ Invokes p s "check:after" [form "Record" [r], goal] t [ans] := by
  intro run
  obtain ⟨_, _, allowed, _⟩ := witness_forwarded valid entry run
  contradiction

theorem no_end_from_witness (valid : checksHandler p = true)
    (entry : FunctionAt p "kernel:hear" 1) :
    ¬ Invokes p s "check:after" [.symbol "End", goal] t [ans] := by
  intro run
  obtain ⟨_, _, allowed, _⟩ := witness_forwarded valid entry run
  contradiction

end Mettapedia.Validation.Lean.PeTTa
