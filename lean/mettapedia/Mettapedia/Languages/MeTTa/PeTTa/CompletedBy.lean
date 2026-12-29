module

public import Mettapedia.Languages.MeTTa.PeTTa.CompletedCalls

/-!
# Descending into a completed PeTTa run

The fuel of a particular completion bounds each computation that
contributes to it. In particular crossing a call boundary strictly
reduces the bound. This permits induction on finite executions without
any well-foundedness requirement on the source call graph.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst applySubst_nil matchAtom)
open SpaceSemantics (Program Equation)
open Eval
open DeclarativeSpec (Transition Runs)
open BetaInlining
open BetaInliningSuperpose

variable {p : Program} {c d : Control} {w u z : World} {xs ys : Answers}
  {cs ds : List Control} {env : Subst}
variable {n : Nat}

/-- One existing run with an explicit upper bound on its transitions. -/
def By (p : Program) (n : Nat) (c : Control) (w : World) (xs : Answers) (z : World) : Prop :=
  run p n (w.start c) = z.done xs

theorem By.completes (h : By p n c w xs z) : Completes p c w xs z :=
  completes_iff_run.mpr ⟨n, h⟩

private theorem next_smaller {a b : Configuration}
    (transition : Transition p a b) (done : run p n a = z.done xs) :
    ∃ k, n = k + 1 ∧ run p k b = z.done xs := by
  cases n with
  | zero =>
    have moving := not_terminal_of_transition transition
    cases a with
    | mk state control frames input output =>
      cases control <;> cases frames <;> simp [run, World.done] at done
      exact absurd (.inr ⟨_, rfl, rfl⟩) moving
  | succ k =>
    rw [run_succ_of_step p k a b (transition_step transition)] at done
    exact ⟨k, rfl, done⟩

private theorem add_fuel {a : Configuration} (done : run p n a = z.done xs) :
    run p (n+1) a = z.done xs :=
  completed_run_more_fuel p n 1 a _ _ _ _ done

theorem By.smaller (h : By p n c w xs z) (step : Transition p (w.start c) (u.start d)) :
    ∃ k < n, By p k d u xs z := by
  obtain ⟨k, rfl, rest⟩ := next_smaller step h
  exact ⟨k, Nat.lt_succ_self _, rest⟩

theorem By.next (h : By p n c w xs z) (step : Transition p (w.start c) (u.start d)) :
    By p n d u xs z := by
  obtain ⟨k, rfl, rest⟩ := next_smaller step h
  exact add_fuel rest

/-- Both the local computation and the resumption finish within the
original bound. The split preserves the actual intermediate world. -/
private theorem split_caller (frames : List Frame) (a : Configuration)
    (done : run p n (withFrames a frames) = z.done xs) :
    ∃ (mid : World) (ys : Answers), run p n a = mid.done ys ∧
      run p n (mid.start (.returned ys) frames) = z.done xs := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases stop : Terminal a
    · rcases stop with ⟨reason, bad⟩ | ⟨ys, response, terminal⟩
      · cases a with
        | mk st ctrl fs i o =>
          change ctrl = .fault reason at bad
          subst ctrl
          cases n <;> simp [withFrames, run, World.done] at done
      · cases a with
        | mk st ctrl fs i o =>
          change ctrl = .returned ys at response
          change fs = [] at terminal
          subst ctrl fs
          exact ⟨⟨st, i, o⟩, ys, run_finished p n st ys i o, done⟩
    · obtain ⟨b, moved⟩ := step_some_of_not_terminal p a stop
      have lifted := step_with_caller_frames p a b frames moved
      obtain ⟨k, rfl, tail⟩ := next_smaller (step_transition lifted) done
      obtain ⟨mid, ys, inner, outer⟩ := ih k (Nat.lt_succ_self _) b tail
      exact ⟨mid, ys, (run_succ_of_step p k a b moved).trans inner, add_fuel outer⟩

theorem By.push (h : By p n c w xs z) (frame : Frame) (next : Answers → Control)
    (enter : Transition p (w.start c) (w.start d [frame]))
    (resume : ∀ (u : World) (values : Answers),
      Transition p (u.start (.returned values) [frame]) (u.start (next values))) :
    ∃ u values, By p n d w values u ∧ By p n (next values) u xs z := by
  obtain ⟨k, rfl, step⟩ := next_smaller enter h
  obtain ⟨u, values, inner, outer⟩ := split_caller [frame] (w.start d) step
  obtain ⟨j, rfl, rest⟩ := next_smaller (resume u values) outer
  exact ⟨u, values, add_fuel inner, add_fuel (add_fuel rest)⟩

/-- Every branch has a bound. Summing these bounds would overestimate
the run and is unnecessary for induction. -/
inductive BatchBy (p : Program) (n : Nat) : List Control → World → Answers → World → Prop where
  | nil (w : World) : BatchBy p n [] w [] w
  | cons {c : Control} {cs : List Control} {w u z : World} {xs ys : Answers}
      (first : By p n c w xs u) (rest : BatchBy p n cs u ys z) :
      BatchBy p n (c :: cs) w (xs ++ ys) z

theorem BatchBy.forget (h : BatchBy p n cs w xs z) : Batch p cs w xs z := by
  induction h with
  | nil => exact .nil _
  | cons first _ ih => exact .cons first.completes ih

theorem BatchBy.cons_cases (h : BatchBy p n (c :: cs) w xs z) :
    ∃ u ys zs, By p n c w ys u ∧ BatchBy p n cs u zs z ∧ xs = ys ++ zs := by
  cases h with
  | cons first rest => exact ⟨_, _, _, first, rest, rfl⟩

theorem BatchBy.split (h : BatchBy p n (cs ++ ds) w xs z) :
    ∃ u ys zs, BatchBy p n cs w ys u ∧ BatchBy p n ds u zs z ∧ xs = ys ++ zs := by
  induction cs generalizing w xs with
  | nil => exact ⟨_, _, _, .nil _, h, rfl⟩
  | cons c cs ih =>
    obtain ⟨u, ys, zs, head, tail, rfl⟩ := h.cons_cases
    obtain ⟨v, as, bs, left, right, rfl⟩ := ih tail
    exact ⟨v, _, _, .cons head left, right, (List.append_assoc _ _ _).symm⟩

theorem BatchBy.only (h : BatchBy p n [c] w xs z) : By p n c w xs z := by
  obtain ⟨mid, ys, zs, head, tail, rfl⟩ := h.cons_cases
  cases tail
  simpa using head

theorem By.batch_acc {acc : Answers} (h : By p n (.sequence cs acc) w xs z) :
    ∃ ys, BatchBy p n cs w ys z ∧ xs = acc ++ ys := by
  induction cs generalizing acc w with
  | nil =>
    have finish := h.next (u := w) (d := .returned acc) (.sequence_done rfl)
    obtain ⟨rfl, rfl⟩ := completes_returned_iff.mp finish.completes
    exact ⟨[], .nil w, by simp⟩
  | cons c cs ih =>
    obtain ⟨u, vs, head, tail⟩ := h.push (d := c) (.sequence cs acc)
      (fun ys => .sequence cs (acc ++ ys)) (.sequence_enter rfl)
      (fun _ _ => .sequence_return rfl rfl)
    obtain ⟨zs, rest, eq⟩ := ih tail
    exact ⟨_, .cons head rest, by rw [eq, List.append_assoc]⟩

theorem By.batch (h : By p n (.sequence cs []) w xs z) :
    BatchBy p n cs w xs z := by
  obtain ⟨ys, done, rfl⟩ := h.batch_acc
  exact done

theorem By.bind {producer body : Atom} {name : String} (fresh : env.lookup name = none)
    (h : By p n (.evaluate env (.expression [.symbol "let", .var name, producer, body])) w xs z) :
    ∃ u ys, By p n (.evaluate env producer) w ys u ∧
      BatchBy p n (ys.map fun value => .evaluate ((name, value) :: env) body) u xs z := by
  obtain ⟨u, ys, source, after⟩ := h.push (d := .evaluate env producer) (.bind env (.var name) body)
    (fun vs => .sequence (vs.filterMap (boundBody env (.var name) body)) [])
    (.let_enter rfl) (fun _ _ => .binding_return rfl rfl)
  have binds : boundBody env (.var name) body =
      some ∘ fun v => Control.evaluate ((name, v) :: env) body :=
    funext (fresh_binding name body fresh)
  refine ⟨u, ys, source, ?_⟩
  simpa [binds] using after.batch

theorem By.collapse {producer : Atom}
    (h : By p n (.evaluate env (.expression [.symbol "collapse", producer])) w xs z) :
    ∃ ys, By p n (.evaluate env producer) w ys z ∧ xs = [.expression ys] := by
  obtain ⟨u, ys, source, after⟩ := h.push (d := .evaluate env producer) .collect
    (fun vs => .returned [.expression vs]) (.collapse_enter rfl)
    (fun _ _ => .collapse_return rfl rfl)
  obtain ⟨rfl, rfl⟩ := completes_returned_iff.mp after.completes
  exact ⟨ys, source, rfl⟩

/-! ## Structural call sites -/

/-- At a declared raw input the original syntax is substituted directly.
At an evaluated input a quotation, bound variable or literal passes a
single value. No assumption on the success of the call occurs here. -/
inductive Operand (p : Program) (env : Subst) (f : String) (i : Nat) :
    Atom → Atom → Prop where
  | held (x : Atom) (raw : argumentIsRaw p f i = true) :
      Operand p env f i x (applySubst env x)
  | quoted (x : Atom) (evaluated : argumentIsRaw p f i = false) :
      Operand p env f i (.expression [.symbol "quote", x]) (applySubst env x)
  | bound (name : String) (value : Atom) (found : env.lookup name = some value) :
      Operand p env f i (.var name) value
  | symbol (name : String) : Operand p env f i (.symbol name) (.symbol name)
  | grounded (v) : Operand p env f i (.grounded v) (.grounded v)

theorem Operand.yields {f : String} {i : Nat} {x value : Atom} (h : Operand p env f i x value) :
    Yields p (demanded p env f i x) [value] := by
  cases h with
  | held x raw => simp only [demanded, raw, ↓reduceIte]; exact .returned p _
  | quoted x evaluated => simp only [demanded, evaluated, Bool.false_eq_true, ↓reduceIte]; exact .quote p _ _
  | bound name value found =>
    unfold demanded
    split
    · simpa [applySubst, found] using Yields.returned p [applySubst env (.var name)]
    · exact .bound found
  | symbol name =>
    unfold demanded
    split
    · exact .returned p _
    · exact .symbol p _ name
  | grounded v =>
    unfold demanded
    split
    · exact .returned p _
    · exact fun _ => .next (.grounded rfl) (.completed rfl rfl)

inductive Inputs (p : Program) (env : Subst) (f : String) :
    Nat → List Atom → List Atom → Prop where
  | nil (i : Nat) : Inputs p env f i [] []
  | cons {i : Nat} {x v : Atom} {as vs : List Atom}
      (head : Operand p env f i x v) (tail : Inputs p env f (i+1) as vs) :
      Inputs p env f i (x :: as) (v :: vs)

variable {f : String} {i : Nat} {as vs : List Atom}

theorem supply_inputs (p : Program) (f : String) (i : Nat) (args : List Atom) :
    Inputs p [] f i (supplyAll p f i args) args := by
  induction args generalizing i with
  | nil => exact .nil _
  | cons a rest ih =>
    rw [supplyAll]
    refine .cons ?_ (ih _)
    cases h : argumentIsRaw p f i with
    | true => simpa [supply, h, applySubst_nil] using Operand.held (env := []) a h
    | false => simpa [supply, h, applySubst_nil] using Operand.quoted (env := []) a h

theorem Inputs.complete (given : Inputs p env f i as vs) (prev : List Atom) :
    Completes p (.arguments env (.function f) as prev i) w xs z ↔
      Completes p (.arguments env (.function f) [] (prev ++ vs) (i + vs.length)) w xs z := by
  induction given generalizing prev with
  | nil => simp
  | @cons i x v as vs head tail ih =>
    rw [arguments_iff]
    simp only [head.yields.completes_iff]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, rest⟩
      have folded := (ih (prev ++ [v])).mp (batch_singleton_iff.mp rest)
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using folded
    · intro folded
      refine ⟨w, [v], ⟨rfl, rfl⟩, batch_singleton_iff.mpr ?_⟩
      apply (ih (prev ++ [v])).mpr
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using folded

theorem Inputs.by_bound (given : Inputs p env f i as vs) (prev : List Atom)
    (h : By p n (.arguments env (.function f) as prev i) w xs z) :
    By p n (.arguments env (.function f) [] (prev ++ vs) (i + vs.length)) w xs z := by
  induction given generalizing prev with
  | nil => simpa using h
  | @cons i x v as vs head tail ih =>
    have enter : Transition p (w.start (.arguments env (.function f) (x :: as) prev i))
        (w.start (demanded p env f i x) [.argument env (.function f) as prev i]) := by
      unfold demanded
      split
      · exact .raw_argument rfl (by assumption)
      · exact .evaluated_argument rfl (by simpa using Bool.eq_false_iff.mpr (by assumption))
    obtain ⟨u, values, computed, after⟩ := h.push (.argument env (.function f) as prev i)
      (fun ys => .sequence (ys.map fun a =>
        .arguments env (.function f) as (prev ++ [a]) (i+1)) []) enter
      (fun _ _ => .argument_return rfl rfl)
    obtain ⟨rfl, same⟩ := head.yields.completes_iff.mp computed.completes
    subst u
    have result := ih (prev ++ [v]) after.batch.only
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using result

structure Invocation (p : Program) (env : Subst) (f : String) (as vs : List Atom) : Prop where
  head : OrdinaryCall p f vs
  shape : DeclarativeSpec.controlForm (.expression (.symbol f :: as)) = false
  inputs : Inputs p env f 0 as vs

theorem OrdinaryCall.supplied (h : OrdinaryCall p f vs) :
    Invocation p [] f (supplyAll p f 0 vs) vs :=
  ⟨h, h.shape, supply_inputs _ _ _ _⟩

theorem Invocation.enter (site : Invocation p env f as vs) (w : World) :
    Transition p (w.start (.evaluate env (.expression (.symbol f :: as))))
      (w.start (.arguments env (.function f) as [] 0)) := by
  refine .call_enter rfl site.shape ?_
  obtain ⟨equation, member, _⟩ := List.mem_map.mp site.head.arity
  rw [Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨equation, List.mem_filter.mp member⟩

theorem Invocation.complete (site : Invocation p env f as vs) :
    Completes p (.evaluate env (.expression (.symbol f :: as))) w xs z ↔
      Completes p (.sequence (clauses p f vs) []) w xs z := by
  rw [next_iff (site.enter w), site.inputs.complete, List.nil_append,
    dispatch_iff f _ _ site.head.notIO site.head.user site.head.arity, sequence_iff]

/-- Every recursive invocation of an equation has spent at least one
transition before the first matching body runs. -/
theorem Invocation.smaller (site : Invocation p env f as vs)
    (h : By p n (.evaluate env (.expression (.symbol f :: as))) w xs z) :
    ∃ k < n, By p k (.sequence (clauses p f vs) []) w xs z := by
  obtain ⟨k, lt, entered⟩ := h.smaller (site.enter w)
  have established := site.inputs.by_bound [] entered
  rw [List.nil_append] at established
  have reached := established.next (d := application p f vs) (u := w)
    (.equations rfl site.head.notIO site.head.user)
  rw [application_saturated site.head.arity] at reached
  exact ⟨k, lt, reached⟩

end Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations
