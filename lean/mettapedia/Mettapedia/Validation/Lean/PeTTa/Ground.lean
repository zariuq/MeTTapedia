module

public import Mettapedia.Validation.Lean.PeTTa.Startup

/-!
# Ground messages

A successful `kernel:hear` first establishes that the entire proposed
message contains no open variable. This includes fields ignored by the
rule that eventually handles the message. The test leaves the store
unchanged and the handler receives precisely the original data.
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
open Serial (casesOn singletonPattern)

open Serial (Clause)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)

namespace GroundSyntax

def ground : Atom := .symbol "Ground"
def test (e : Atom) := form "kernel:do" [ground, e]
def hearing := form "let" [Effects.boolean true, test (.var "message"),
    form "kernel:answer" [.var "message",.var "policy"]]
def recursion := form "kernel:every" [ground, .var "x"]
def numberTest := form "==" [form "get-type" [.var "x"], .symbol "Number"]
def testZero (wild : Atom) := casesOn (form "integer:xor" [.var "x", .var "x"])
    [(number 0, Effects.boolean true), (wild, Effects.boolean false)]
def numberCheck (wild : Atom) := form "if" [numberTest, testZero wild, Effects.boolean true]
def arms (wild other : Atom) : Cases := [
  (.symbol "Variable", Effects.boolean false),
  (.symbol "Expression", recursion),
  (.symbol "Grounded", numberCheck wild),
  (other, Effects.boolean true)]
def body (wild other : Atom) := casesOn (form "get-metatype" [.var "x"]) (arms wild other)

def more := form "if" [form "kernel:do" [.var "test", .var "x"],
  form "kernel:every" [.var "test", .var "more"], Effects.boolean false]
def every := casesOn (.var "xs") [
  (.expression [], Effects.boolean true),
  (form "cons" [.var "x", .var "more"], more)]

end GroundSyntax

open GroundSyntax

structure GroundCode (p : Program) : Prop where
  hear : Definition p "kernel:hear" [.var "message"]
    (form "kernel:hear-with" [FileSyntax.mode,.var "message"])
  withPolicy : Definition p "kernel:hear-with" [.var "policy",.var "message"] hearing
  answer : FunctionAt p "kernel:answer" 2
  every : Definition p "kernel:every" [.var "test", .var "xs"] GroundSyntax.every
  check : ∃ wild other, Clause p "kernel:do" [ground, .var "x"] (body wild other)

variable {p : Program} {s t : State} {x a test policy : Atom} {xs : List Atom} {b : Subst}

theorem GroundCode.action (code : GroundCode p) : FunctionAt p "kernel:do" 2 := by
  obtain ⟨_, _, check⟩ := code.check
  exact check.dispatch

theorem GroundCode.every_cons (code : GroundCode p)
    (run : Invokes p s "kernel:every" [test, .expression (x :: xs)] t [Effects.boolean true]) :
    ∃ u, Invokes p s "kernel:do" [test, x] u [Effects.boolean true] ∧
      Invokes p u "kernel:every" [test, .expression xs] t [Effects.boolean true] := by
  have reached := code.every.binary_vars (by decide) run
  obtain ⟨u, v, bound, expr, arg, chosen, act⟩ := Gives.casesOn reached
  obtain ⟨same, input⟩ := arg.lookup (v := .expression (x :: xs)) rfl
  subst u v
  let env : Subst := [("more", .expression xs), ("x", x),
    ("xs", .expression (x :: xs)), ("test", test)]
  have found : (bound, expr) = (env, more) :=
    Option.some.inj (chosen.symm.trans (by with_unfolding_all rfl))
  obtain ⟨envEq, exprEq⟩ := Prod.mk.inj found
  subst bound expr
  obtain ⟨u, cond, first, rest⟩ := Gives.branch act
  have applied := Gives.arguments first code.action rfl (u := test) (v := x) rfl rfl
  split at rest
  · rename_i guard
    rw [beq_iff_eq.mp guard] at applied
    exact ⟨_, applied, Gives.arguments rest code.every.dispatch rfl rfl rfl⟩
  · have := rest.grounded.2
    contradiction

theorem GroundCode.every_empty (code : GroundCode p)
    (run : Invokes p s "kernel:every" [test, .expression []] t [Effects.boolean true]) :
    t = s := by
  have reached := code.every.binary_vars (by decide) run
  obtain ⟨u, v, bound, expr, arg, chosen, act⟩ := Gives.casesOn reached
  obtain ⟨same, input⟩ := arg.lookup (v := .expression []) rfl
  subst u v
  have found : (bound, expr) =
      ([("xs", .expression []), ("test", test)], Effects.boolean true) :=
    Option.some.inj (chosen.symm.trans (by with_unfolding_all rfl))
  cases found
  exact act.grounded.1

theorem GroundCode.every_true (code : GroundCode p)
    (run : Invokes p s "kernel:every" [test, .expression xs] t [Effects.boolean true]) :
    ∀ x ∈ xs, ∃ u v, Invokes p u "kernel:do" [test, x] v [Effects.boolean true] := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u, first, more⟩ := code.every_cons run
    exact List.forall_mem_cons.mpr ⟨⟨_, _, first⟩, ih more⟩

private theorem type_test_unchanged
    (run : Gives p s b numberTest t a) : t = s := by
  obtain ⟨u, v, w, left, right, _⟩ := Gives.equal run
  obtain ⟨mid, value, arg, call⟩ := left.unary_builtin rfl rfl rfl rfl
  have one := arg.variable.1
  have two := StdLib.successful_apply_state (by decide) (by decide) (by decide) (by decide) call
  exact right.symbol.1.trans (two.trans one)

private theorem number_unchanged {wild : Atom}
    (run : Gives p s b (numberCheck wild) t a) : t = s := by
  obtain ⟨u, cond, test, chosen⟩ := Gives.branch run
  have same := type_test_unchanged test
  subst u
  split at chosen
  · obtain ⟨mid, _, _, _, diff, selected, response⟩ := Gives.casesOn chosen
    obtain ⟨v, _, u, _, l, r, call⟩ := diff.binary_builtin rfl rfl rfl rfl rfl
    have unchanged := StdLib.successful_apply_state (by decide) (by decide) (by decide) (by decide) call
    have noEffect : mid = s := unchanged.trans (r.variable.1.trans l.variable.1)
    rw [noEffect] at response
    rcases Serial.select_cons selected with ⟨_, rfl⟩ | ⟨_, second⟩
    · exact response.grounded.1
    · obtain ⟨_, rfl⟩ := Serial.select_single second
      exact response.grounded.1
  · exact chosen.grounded.1

private theorem leaf {wild other tag : Atom} {env : Subst} {action : Atom}
    (different : tag ≠ .symbol "Expression")
    (choice : SpaceSemantics.selectCase b tag (arms wild other) = some (env, action))
    (run : Gives p s env action t a) : t = s := by
  unfold arms at choice
  rcases Serial.select_cons choice with ⟨_, rfl⟩ | ⟨_, second⟩
  · exact run.grounded.1
  rcases Serial.select_cons second with ⟨kind, _⟩ | ⟨_, third⟩
  · exact (different (Serial.match_symbol kind).1).elim
  rcases Serial.select_cons third with ⟨_, rfl⟩ | ⟨_, last⟩
  · exact number_unchanged run
  · obtain ⟨_, rfl⟩ := Serial.select_single last
    exact run.grounded.1

private theorem list_ground (code : GroundCode p)
    (test : Invokes p s "kernel:every" [ground, .expression xs] t [Effects.boolean true])
    (smaller : ∀ a ∈ xs, ∀ {s t : State},
      Invokes p s "kernel:do" [ground, a] t [Effects.boolean true] →
        isGroundAtom a = true ∧ t = s) :
    isGroundAtom.isGroundList xs = true ∧ t = s := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, code.every_empty test⟩
  | cons x xs ih =>
    obtain ⟨u, head, tail⟩ := code.every_cons test
    obtain ⟨one, same⟩ := smaller x List.mem_cons_self head
    obtain ⟨rest, later⟩ := ih tail fun a ha => smaller a (List.mem_cons_of_mem _ ha)
    exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨one, rest⟩, later.trans same⟩

theorem GroundCode.checked (code : GroundCode p)
    (run : Invokes p s "kernel:do" [ground, x] t [Effects.boolean true]) :
    isGroundAtom x = true ∧ t = s := by
  induction x using WellFounded.induction (measure (fun a : Atom => sizeOf a)).wf generalizing s t with
  | h x ih =>
    obtain ⟨wild, other, clause⟩ := code.check
    have enter := clause.invoked (b := [("x", x)]) (by with_unfolding_all rfl) run
    obtain ⟨u, tag, env, action, kind, choice, result⟩ := Gives.casesOn enter
    obtain ⟨v, valued, found⟩ := kind.metatype
    obtain ⟨same, input⟩ := valued.lookup (v := x) rfl
    subst u v tag
    cases x with
    | var n =>
      have selected : (env, action) = ([("x", .var n)], Effects.boolean false) :=
        Option.some.inj (choice.symm.trans (by with_unfolding_all rfl))
      cases selected
      have impossible := result.grounded.2
      contradiction
    | expression es =>
      have selected : (env, action) = ([("x", .expression es)], recursion) :=
        Option.some.inj (choice.symm.trans (by with_unfolding_all rfl))
      cases selected
      obtain ⟨a, k, z, v, head, arg, call⟩ := code.every.dispatch.binary_inv rfl result
      obtain ⟨rfl, rfl⟩ := head.symbol
      obtain ⟨rfl, rfl⟩ := arg.lookup (v := .expression es) rfl
      refine list_ground code call ?_
      intro x member s t
      exact ih x (by
        change sizeOf x < sizeOf (Atom.expression es)
        exact Nat.lt_trans (List.sizeOf_lt_of_mem member) (by simp))
    | grounded v => exact ⟨rfl, leaf (by simp [StdLib.metatype]) choice result⟩
    | symbol n =>
      have diff : StdLib.metatype s (.symbol n) ≠ .symbol "Expression" := by
        rw [StdLib.metatype]
        split <;> simp
      exact ⟨rfl, leaf diff choice result⟩

/-- No effect precedes the selected rule. The rule is given the entire
original message and all its fields are ground. -/
theorem GroundCode.under (code : GroundCode p)
    (run : Invokes p s "kernel:hear-with" [policy,x] t [a]) :
    isGroundAtom x = true ∧ Invokes p s "kernel:answer" [x,policy] t [a] := by
  obtain ⟨u, truth, env, checked, bound, forwarded⟩ :=
    Gives.bind (code.withPolicy.binary_vars (by decide) run)
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro e h; cases h)] at bound
  obtain ⟨rfl, rfl⟩ := Serial.match_literal (.grounded _) bound
  obtain ⟨mid, tag, after, value, arg1, arg2, call⟩ := code.action.binary_inv rfl checked
  obtain ⟨rfl, rfl⟩ := arg1.symbol
  obtain ⟨rfl, rfl⟩ := arg2.lookup (v := x) rfl
  obtain ⟨grounded, rfl⟩ := code.checked call
  exact ⟨grounded, Gives.arguments forwarded code.answer rfl rfl rfl⟩

theorem GroundCode.heard (code : GroundCode p)
    (run : Invokes p s "kernel:hear" [x] t [a]) :
    isGroundAtom x = true ∧ Invokes p s "kernel:answer" [x,FileSyntax.mode] t [a] := by
  have wrapper := code.hear.unary_var run
  obtain ⟨_,_,_,_,arg1,arg2,call⟩ := code.withPolicy.dispatch.binary_inv rfl wrapper
  obtain ⟨rfl,rfl⟩ := arg1.grounded
  obtain ⟨rfl,rfl⟩ := arg2.lookup (v := x) rfl
  exact code.under call

theorem GroundCode.no_open (code : GroundCode p) (free : isGroundAtom x = false) :
    ¬ Invokes p s "kernel:hear" [x] t [a] := by
  intro run
  exact Bool.false_ne_true (free.symm.trans (code.heard run).1)

theorem Settles.ground_witnesses {goal : Atom} (checked : GroundCode p)
    (steps : Settles p policy s goal xs t) : ∀ a ∈ xs, isGroundAtom a = true := by
  induction steps with
  | done => simp
  | forward _ _ heard _ ih => exact List.forall_mem_cons.mpr ⟨(checked.under heard).1, ih⟩

theorem Reads.ground_inputs {rs ws : List Atom} {n : Nat}
    (checked : GroundCode p) (run : Reads p policy s rs ws n t) :
    (∀ a ∈ rs, isGroundAtom a = true) ∧ (∀ a ∈ ws, isGroundAtom a = true) := by
  induction run with
  | endFile => simp
  | store heard _ ih =>
    have ground := (checked.heard heard).1
    simp [record, form, isGroundAtom, isGroundAtom.isGroundList] at ground
    exact ⟨List.forall_mem_cons.mpr ⟨ground, ih.1⟩, ih.2⟩
  | declare heard _ settled _ ih =>
    have ground := (checked.heard heard).1
    simp [record, form, isGroundAtom, isGroundAtom.isGroundList] at ground
    exact ⟨List.forall_mem_cons.mpr ⟨ground, ih.1⟩,
      fun a mem => (List.mem_append.mp mem).elim (settled.ground_witnesses checked a) (ih.2 a)⟩

end Mettapedia.Validation.Lean.PeTTa
