module

public import Mettapedia.Languages.MeTTa.PeTTa.CompletedCalls

/-!
# Unfolding PeTTa equations and substituting pure producers

The unfolding statements compute the result of the call by a batch of
bodies in the caller's environment. They retain the world between bodies.
The bag law for substituting a producer applies when both producers and
the reached continuations have world-independent answers. Equality of
bags alone does not justify replacing an operand of ordered collection.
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
open Mettapedia.Languages.MeTTa.TypeSchemeActivation (rename)

theorem completes_iff_of_equivalent (h : Equivalent p c d) :
    Completes p c w xs z ↔ Completes p d w xs z :=
  (h w.state [] w.input w.output).1 z.state xs z.input z.output

/-- A call and its unfolded branches. The indexed order of the equations
is preserved. A repeated equation runs twice, including any effects. -/
theorem unfolded_equations_iff (f : String) (equations : List (List String × Atom))
    (args : List String) (names : List String × Atom → String → String)
    (all : p.equations.filter (fun equation => equation.head == f) =
      equations.map fun e => ⟨f, e.1.map .var, e.2⟩)
    (nonempty : equations ≠ [])
    (shapes : ∀ e ∈ equations, e.1.Nodup ∧ Within e.1 e.2 ∧ e.1.length = args.length ∧
      ∀ i (h₁ : i < e.1.length) (h₂ : i < args.length), names e e.1[i] = args[i])
    (notPrimitive : StdLib.known f = false) (notIO : ioHead f = false)
    (ordinary : f ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
    (bound : ∀ a ∈ args, ∃ value, env.lookup a = some value) :
    Completes p (.evaluate env (.expression (.symbol f :: args.map .var))) w xs z ↔
      Batch p (equations.map fun e => .evaluate env (rename (names e) e.2)) w xs z := by
  have inline := beta_superpose p f equations args names env all nonempty shapes
    notPrimitive notIO ordinary bound
  rw [completes_iff_of_equivalent inline, superpose_iff, List.map_map]
  rfl

/-- One producer may have many results. Evaluate it exactly once, binding
the parameter anew for each answer. Substituting the expression at every
occurrence of the parameter would instead repeat the search. -/
theorem unfolded_binding_iff (f x fresh : String) (body argument : Atom)
    (single : p.equations.filter (fun equation => equation.head == f) =
      [⟨f, [.var x], body⟩])
    (closed : Within [x] body)
    (notPrimitive : StdLib.known f = false) (notIO : ioHead f = false)
    (ordinary : f ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
    (evaluated : argumentIsRaw p f 0 = false) (unbound : env.lookup fresh = none) :
    Completes p (.evaluate env (.expression [.symbol f, argument])) w xs z ↔
      ∃ u vs, Completes p (.evaluate env argument) w vs u ∧
        Batch p (vs.map fun v => .evaluate ((fresh, v) :: env) (rename (fun _ => fresh) body))
          u xs z := by
  rw [completes_iff_of_equivalent
    (beta_let p f x fresh body argument single closed notPrimitive notIO ordinary
      evaluated env unbound), let_var_iff fresh _ _ unbound]

/-- An unchanged continuation may be run against the same occurrences
in a different order. A continuation on an unreachable value need not
even terminate. Both the program and the input code may be replaced. -/
theorem replace_producer {q : Program} {env' : Subst}
    {producer producer' body body' : Atom} {x x' : String} {m : Multiset Atom}
    (fresh : env.lookup x = none) (fresh' : env'.lookup x' = none)
    (left : YieldsBag p (.evaluate env producer) m)
    (right : YieldsBag q (.evaluate env' producer') m)
    (answer : Atom → Multiset Atom)
    (used : ∀ a ∈ m,
      YieldsBag p (.evaluate ((x, a) :: env) body) (answer a) ∧
      YieldsBag q (.evaluate ((x', a) :: env') body') (answer a))
    (b : Multiset Atom) :
    (∃ ys : Answers,
      Completes p (.evaluate env (.expression [.symbol "let", .var x, producer, body])) w ys z ∧
      (ys : Multiset Atom) = b) ↔
    (∃ ys : Answers,
      Completes q (.evaluate env' (.expression [.symbol "let", .var x', producer', body'])) w ys z ∧
      (ys : Multiset Atom) = b) := by
  have h := left.bind (body := body) fresh answer (fun a ha => (used a ha).1)
  have k := right.bind (body := body') fresh' answer (fun a ha => (used a ha).2)
  exact h.completes_iff.trans k.completes_iff.symm

/-- On the same argument tuple, two lists of equations may differ in
their order and grouping. It suffices that the selected bodies return
the same **total** bag at the boundary, with no change to the world.
The two lists may have different lengths and different patterns. -/
theorem replace_equations {q : Program} {f g : String} {args : List Atom}
    (left : OrdinaryCall p f args) (right : OrdinaryCall q g args)
    (answer answer' : Equation → Multiset Atom)
    (each : ∀ eq ∈ p.equations, YieldsRow p f args eq (answer eq))
    (each' : ∀ eq ∈ q.equations, YieldsRow q g args eq (answer' eq))
    (same : (p.equations : Multiset Equation).bind answer =
      (q.equations : Multiset Equation).bind answer')
    (m : Multiset Atom) :
    (∃ ys : Answers, Completes p (call p f args) w ys z ∧ (ys : Multiset Atom) = m) ↔
    (∃ ys : Answers, Completes q (call q g args) w ys z ∧ (ys : Multiset Atom) = m) := by
  rw [completed_call_bag_iff left answer each,
    completed_call_bag_iff right answer' each', same]

/-- A primitive with a successful operation reports its exact values and
new store. It cannot consume input or produce output under this rule. -/
theorem primitive_iff {f : String} {args : List Atom} {after : Effects.State}
    (notControl : DeclarativeSpec.controlForm (.expression (.symbol f :: supplyAll p f 0 args)) = false)
    (notIO : ioHead f = false) (native : StdLib.known f = true)
    (effect : StdLib.apply w.state f args = .ok (after, ys)) :
    Completes p (call p f args) w xs z ↔ ys = xs ∧ { w with state := after } = z := by
  have found : (ioHead f || StdLib.known f || p.equations.any (·.head == f)) = true := by
    simp [native]
  unfold call
  rw [next_iff (d := .arguments [] (.function f) (supplyAll p f 0 args) [] 0) (u := w)
    (.call_enter rfl notControl found), supplied_arguments_iff, List.nil_append,
    next_iff (d := .returned ys) (u := { w with state := after })
      (.primitive rfl notIO native effect), completes_returned_iff]

end Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations
