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
def handle := form "check:after" [.var "policy", .var "witness", .var "goal"]
def recur := form "check:proof" [.var "policy", .var "left", .var "rest"]
def barred := form "Barred" [.var "c"]
def loop (wild : Atom) := Serial.casesOn (.var "left")
  [(.symbol "Refuted",.symbol "Refuted"),(barred,barred),(wild,recur)]
def bindings := [Atom.expression [pattern, request], Atom.expression [.var "left", handle]]
def body (wild : Atom) := form "if" [form "==" [.var "goal", accepted], form "Proved" [.var "source"],
  form "let*" [.expression bindings, loop wild]]

end WitnessSyntax

/-- Syntactic facts to check on a proposed source. -/
structure WitnessCode (p : Program) : Prop where
  lookup : LookupSource p
  routing : checksHandler p = true
  hear : FunctionAt p "kernel:hear" 1
  submitted : FunctionAt p "kernel:hear-with" 2
  handler : FunctionAt p "check:after" 3
  provider : Definition p "witness:next" WitnessSyntax.provider WitnessSyntax.supply
  loop : ∃ wild, Definition p "check:proof" [.var "policy", .var "goal", .var "source"]
    (WitnessSyntax.body wild)
  barredData : Serial.callable p "Barred" = false
  nextData : Serial.callable p "Next" = false
  suppliedData : Serial.callable p "Says" = false
  provedData : Serial.callable p "Proved" = false

variable {p : Program} {s t : State} {ws : List Atom} {w goal ans policy : Atom}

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

private def goals (policy goal : Atom) (ws : List Atom) : Subst :=
  [("source", supplied ws), ("goal", goal), ("policy", policy)]

private theorem WitnessCode.read (code : WitnessCode p)
    (run : Gives p s (goals policy goal ws) WitnessSyntax.request t ans) :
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
records the reply under the same policy for the whole declaration. -/
inductive Settles (p : Program) (policy : Atom) : State → Atom → List Atom → State → Prop
  | done (s : State) : Settles p policy s accepted [] s
  | forward {s u t : State} {goal w reply : Atom} {mode : Response} {rest : List Atom} :
    goal ≠ accepted → route w = some mode → Invokes p s "kernel:hear-with" [policy,w] u [reply] →
    Settles p policy u (mode.next goal reply) rest t → Settles p policy s goal (w :: rest) t

theorem Settles.only_witnesses (steps : Settles p policy s goal ws t) :
    ∀ x ∈ ws, (route x).isSome := by
  induction steps with
  | done => simp
  | forward _ allowed _ _ ih => exact List.forall_mem_cons.mpr ⟨by simp [allowed], ih⟩

theorem WitnessCode.function (code : WitnessCode p) : FunctionAt p "check:proof" 3 := by
  obtain ⟨_,source⟩ := code.loop
  exact source.dispatch

theorem three_arguments {b : Subst} {head a₁ a₂ a₃ : String} {x y z : Atom}
    (entry : FunctionAt p head 3)
    (plain : DeclarativeSpec.controlForm (form head [.var a₁,.var a₂,.var a₃]) = false)
    (run : Gives p s b (form head [.var a₁,.var a₂,.var a₃]) t ans)
    (first : b.lookup a₁ = some x) (second : b.lookup a₂ = some y) (third : b.lookup a₃ = some z) :
    Invokes p s head [x,y,z] t [ans] := by
  obtain ⟨_,_,_,_,_,_,a,b,c,call⟩ := entry.ternary_inv plain run
  obtain ⟨rfl,rfl⟩ := a.lookup first
  obtain ⟨rfl,rfl⟩ := b.lookup second
  obtain ⟨rfl,rfl⟩ := c.lookup third
  exact call

open WitnessSyntax in
private theorem continued {wild remaining : Atom} {b : Subst} {left : Atom}
    (code : WitnessCode p) (mode : b.lookup "policy" = some policy)
    (result : b.lookup "left" = some left) (proposals : b.lookup "rest" = some remaining)
    (run : Gives p s b (loop wild) t (form "Proved" [ans])) :
    Invokes p s "check:proof" [policy,left,remaining] t [form "Proved" [ans]] := by
  obtain ⟨_,_,_,_,arg,selected,act⟩ := Gives.casesOn run
  obtain ⟨rfl,rfl⟩ := arg.lookup result
  rcases Serial.select_cons selected with ⟨_,rfl⟩ | ⟨_,next⟩
  · cases act.symbol.2
  rcases Serial.select_cons next with ⟨_,rfl⟩ | ⟨_,last⟩
  · obtain ⟨_,_,eq⟩ := Gives.unary rfl code.barredData act
    simp [form] at eq
  · obtain ⟨matched,rfl⟩ := Serial.select_single last
    have old := SpaceSemantics.matchValue_lookup_extends matched
    exact three_arguments code.function rfl act (old _ _ mode) (old _ _ result) (old _ _ proposals)

open WitnessSyntax in
private theorem next_call {wild : Atom} (code : WitnessCode p)
    (run : Gives p s (goals policy goal ws) (form "let*" [.expression bindings, loop wild]) t (form "Proved" [ans])) :
    ∃ w rest u mode reply, ws = w :: rest ∧ route w = some mode ∧
      Invokes p s "kernel:hear-with" [policy,w] u [reply] ∧
      Invokes p u "check:proof" [policy,mode.next goal reply, supplied rest] t [form "Proved" [ans]] := by
  have expanded := Gives.lets (e := form "let" [pattern, request,
    form "let" [.var "left", handle, loop wild]]) run rfl
  obtain ⟨s', item, b, read, bound, next⟩ := Gives.bind expanded
  obtain ⟨w, rest, list, eq, unchanged⟩ := code.read read
  subst s' item
  let env : Subst := [("rest", supplied rest), ("witness", w)] ++ goals policy goal ws
  have bEq : b = env := Option.some.inj (bound.symm.trans (by with_unfolding_all rfl))
  subst b
  obtain ⟨u, left, b', handleRun, bindLeft, tail⟩ := Gives.bind next
  have invocation := three_arguments (x := policy) (y := w) (z := goal) code.handler
    (by rfl) handleRun rfl rfl rfl
  obtain ⟨mode, reply, allowed, heard, eq⟩ :=
    witness_forwarded code.routing code.submitted invocation
  subst left
  have b'Eq : b' = ("left", mode.next goal reply) :: env :=
    Option.some.inj (bindLeft.symm.trans (by with_unfolding_all rfl))
  subst b'
  exact ⟨w, rest, u, mode, reply, list, allowed, heard,
    continued code rfl rfl rfl tail⟩

namespace WitnessCode

theorem settles (code : WitnessCode p)
    (run : Invokes p s "check:proof" [policy,goal, supplied ws] t [form "Proved" [ans]]) :
    ∃ used rest, ws = used ++ rest ∧ ans = supplied rest ∧ Settles p policy s goal used t := by
  induction ws using WellFounded.induction (measure List.length).wf generalizing s goal with
  | h ws ih =>
    obtain ⟨wild,loop⟩ := code.loop
    have body := loop.ternary_vars (by decide) (by decide) (by decide) run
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
      have exactTail : result = supplied ws := resultValue
      rw [exactTail] at resultEq
      exact ⟨[], _, rfl, (List.cons.inj (List.cons.inj (Atom.expression.inj resultEq)).2).1, .done _⟩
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
