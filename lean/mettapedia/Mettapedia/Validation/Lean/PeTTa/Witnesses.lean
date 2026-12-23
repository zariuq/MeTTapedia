module

public import Mettapedia.Validation.Lean.PeTTa.Routes
public import Mettapedia.Validation.Lean.PeTTa.Lookup
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Selection

/-!
# Consuming a list of proof witnesses

A successful `check:proof` can consume only an initial segment of the given
list. Every consumed message goes through the kernel and receives an answer.
The only successful stopping point is the goal `Accepted`. The tail of the
list goes to the next declaration.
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

def supplied (ws : List Atom) := form "Says" [.expression ws]
def accepted : Atom := .symbol "Accepted"
def proved (rest : List Atom) := form "Proved" [supplied rest]

namespace WitnessSyntax

def provider := [form "Says" [form "cons" [.var "witness", .var "more"]], Atom.var "_goal"]
def supply := form "Next" [.var "witness", form "Says" [.var "more"]]
def request := form "kernel:only"
  [form "collapse" [form "witness:next" [.var "source", .var "goal"]]]
def pattern := form "Next" [.var "witness", .var "rest"]
def handle := form "check:after" [.var "witness", .var "goal"]
def loop := form "check:proof" [.var "left", .var "rest"]
def bindings := [Atom.expression [pattern, request], Atom.expression [.var "left", handle]]
def body := form "if" [form "==" [.var "goal", accepted], form "Proved" [.var "source"],
  form "let*" [.expression bindings, loop]]

end WitnessSyntax

/-- Syntactic facts to check on a proposed source. -/
structure WitnessCode (p : Program) : Prop where
  lookup : LookupSource p
  routing : checksHandler p = true
  hear : FunctionAt p "kernel:hear" 1
  handler : FunctionAt p "check:after" 2
  provider : Definition p "witness:next" WitnessSyntax.provider WitnessSyntax.supply
  loop : Definition p "check:proof" [.var "goal", .var "source"] WitnessSyntax.body
  nextData : Serial.callable p "Next" = false
  suppliedData : Serial.callable p "Says" = false
  provedData : Serial.callable p "Proved" = false

variable {p : Program} {s t : State} {ws : List Atom} {w goal ans : Atom}

theorem WitnessCode.next (code : WitnessCode p)
    (run : Invokes p s "witness:next" [supplied ws, goal] t [ans]) :
    ∃ w rest, ws = w :: rest ∧ ans = form "Next" [w, supplied rest] ∧ t = s := by
  cases ws with
  | nil =>
    have miss : Serial.Applies p s "witness:next" [supplied [], goal] s [] :=
      code.provider.miss rfl (by with_unfolding_all rfl)
    exact (List.cons_ne_nil _ _ (run.identify miss).2).elim
  | cons w rest =>
    let env : Subst := [("_goal", goal), ("more", .expression rest), ("witness", w)]
    have selected := code.provider.invoked (b := env) (by with_unfolding_all rfl) run
    obtain ⟨mid, value, tail, first, last, result⟩ :=
      Gives.binary (by rfl) code.nextData selected
    obtain ⟨_, restArg, next⟩ := Gives.unary (by rfl) code.suppliedData last
    obtain ⟨rfl, termEq⟩ := first.lookup (v := w) rfl
    obtain ⟨rfl, restEq⟩ := restArg.lookup (v := .expression rest) rfl
    exact ⟨_, _, rfl, by rw [result, termEq, next, restEq]; rfl, rfl⟩

private def goals (goal : Atom) (ws : List Atom) : Subst :=
  [("source", supplied ws), ("goal", goal)]

private theorem WitnessCode.read (code : WitnessCode p)
    (run : Gives p s (goals goal ws) WitnessSyntax.request t ans) :
    ∃ w rest, ws = w :: rest ∧ ans = form "Next" [w, supplied rest] ∧ t = s := by
  obtain ⟨u, payload, captured, one⟩ := code.lookup.unique.dispatch.unary_inv (by rfl) run
  obtain ⟨raw, shape, inner⟩ := Computes.collect captured
  subst payload
  obtain ⟨stateEq, result⟩ := one.identify (code.lookup.only raw)
  have size := only_one.mp result.symm
  subst t raw
  have invocation := Gives.arguments inner code.provider.dispatch (by rfl)
    (u := supplied ws) (v := goal) rfl rfl
  exact code.next invocation

/-- The state in this relation is the actual PeTTa store. Each transition
records the reply of the loaded `kernel:hear` equation on the given data. -/
inductive Settles (p : Program) : State → Atom → List Atom → State → Prop
  | done (s : State) : Settles p s accepted [] s
  | forward {s u t : State} {goal w reply : Atom} {mode : Response} {rest : List Atom} :
    goal ≠ accepted → route w = some mode → Invokes p s "kernel:hear" [w] u [reply] →
    Settles p u (mode.next goal reply) rest t → Settles p s goal (w :: rest) t

theorem Settles.only_witnesses (steps : Settles p s goal ws t) :
    ∀ x ∈ ws, (route x).isSome := by
  induction steps with
  | done => simp
  | forward _ allowed _ _ ih => exact List.forall_mem_cons.mpr ⟨by simp [allowed], ih⟩

open WitnessSyntax in
private theorem next_call (code : WitnessCode p)
    (run : Gives p s (goals goal ws) (form "let*" [.expression bindings, loop]) t ans) :
    ∃ w rest u mode reply, ws = w :: rest ∧ route w = some mode ∧
      Invokes p s "kernel:hear" [w] u [reply] ∧
      Invokes p u "check:proof" [mode.next goal reply, supplied rest] t [ans] := by
  have expanded := Gives.lets (e := form "let" [pattern, request,
    form "let" [.var "left", handle, loop]]) run rfl
  obtain ⟨s', item, b, read, bound, next⟩ := Gives.bind expanded
  obtain ⟨w, rest, list, eq, unchanged⟩ := code.read read
  subst s' item
  let env : Subst := [("rest", supplied rest), ("witness", w)] ++ goals goal ws
  have bEq : b = env := Option.some.inj (bound.symm.trans (by with_unfolding_all rfl))
  subst b
  obtain ⟨u, left, b', handleRun, bindLeft, tail⟩ := Gives.bind next
  have invocation := Gives.arguments handleRun code.handler (by rfl) (u := w) (v := goal) rfl rfl
  obtain ⟨mode, reply, allowed, heard, eq⟩ :=
    witness_forwarded code.routing code.hear invocation
  subst left
  have b'Eq : b' = ("left", mode.next goal reply) :: env :=
    Option.some.inj (bindLeft.symm.trans (by with_unfolding_all rfl))
  subst b'
  exact ⟨w, rest, u, mode, reply, list, allowed, heard,
    Gives.arguments tail code.loop.dispatch (by rfl) rfl rfl⟩

namespace WitnessCode

theorem settles (code : WitnessCode p)
    (run : Invokes p s "check:proof" [goal, supplied ws] t [ans]) :
    ∃ used rest, ws = used ++ rest ∧ ans = proved rest ∧ Settles p s goal used t := by
  induction ws using WellFounded.induction (measure List.length).wf generalizing s goal with
  | h ws ih =>
    have body := code.loop.binary_vars (by decide) run
    obtain ⟨u, cond, test, chosen⟩ := Gives.branch body
    obtain ⟨middle, lhs, rhs, left, right, comparison⟩ := Gives.equal test
    obtain ⟨same, lhsEq⟩ := left.lookup (v := goal) rfl
    subst middle lhs
    obtain ⟨same, rhsEq⟩ := right.symbol
    subst u rhs cond
    by_cases solved : goal = accepted
    · subst goal
      rw [ite_eq_left (by rfl)] at chosen
      obtain ⟨result, value, resultEq⟩ := Gives.unary (by rfl) code.provedData chosen
      obtain ⟨stateEq, resultValue⟩ := value.variable
      subst t
      exact ⟨[], _, rfl, by rw [resultEq, resultValue]; rfl, .done _⟩
    · have diff : (Effects.boolean (goal == accepted) == Effects.boolean true) ≠ true := by
        simp [Effects.boolean, solved]
      unfold accepted at diff
      rw [ite_eq_right diff] at chosen
      obtain ⟨w, rest, u, mode, reply, list, allowed, heard, recursion⟩ := next_call code chosen
      subst ws
      obtain ⟨used, remainder, rfl, result, steps⟩ := ih rest (Nat.lt_succ_self _) recursion
      exact ⟨w :: used, remainder, rfl, result, .forward solved allowed heard steps⟩

end WitnessCode

end Mettapedia.Validation.Lean.PeTTa
