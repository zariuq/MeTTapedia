module

public import Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations

/-!
# Argument demand and occurrence counts at a PeTTa call

An argument holding syntax is supplied raw at a declared raw port and by
quoting at an evaluated port. Both give exactly the value that was supplied.
The selection theorem counts each matched equation separately, including
equations returning the same list. No value or row is deduplicated.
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

theorem batch_singleton_iff : Batch p [c] w xs z ↔ Completes p c w xs z := by
  constructor
  · intro h
    obtain ⟨mid, ys, zs, head, tail, rfl⟩ := batch_cons_iff.mp h
    cases tail
    simpa using head
  · intro h
    simpa using Batch.cons h (.nil z)

/-- The demand is read from the actual declaration at this index. -/
def demanded (p : Program) (env : Subst) (f : String) (i : Nat) (x : Atom) : Control :=
  if argumentIsRaw p f i then .returned [applySubst env x] else .evaluate env x

/-- All results of the next argument resume this call. No results mean
the rest of the arguments are not demanded. -/
theorem arguments_iff (f : String) (i : Nat) (x : Atom) (args values : List Atom) :
    Completes p (.arguments env (.function f) (x :: args) values i) w xs z ↔
      ∃ u vs, Completes p (demanded p env f i x) w vs u ∧
        Batch p (vs.map fun v => .arguments env (.function f) args (values ++ [v]) (i+1)) u xs z := by
  have enter : Transition p (w.start (.arguments env (.function f) (x :: args) values i))
      (w.start (demanded p env f i x) [.argument env (.function f) args values i]) := by
    unfold demanded
    split
    · exact .raw_argument rfl (by assumption)
    · exact .evaluated_argument rfl (by simpa using Bool.eq_false_iff.mpr (by assumption))
  rw [push_iff _ (fun vs => .sequence (vs.map fun v =>
    .arguments env (.function f) args (values ++ [v]) (i+1)) [])
    enter (fun _ _ => .argument_return rfl rfl)]
  simp only [sequence_iff]

/-- Supply a value without executing any of the syntax it might contain. -/
def supply (p : Program) (f : String) (i : Nat) (value : Atom) : Atom :=
  if argumentIsRaw p f i then value else .expression [.symbol "quote", value]

theorem supply_yields (p : Program) (f : String) (i : Nat) (value : Atom) :
    Yields p (demanded p [] f i (supply p f i value)) [value] := by
  cases h : argumentIsRaw p f i with
  | true =>
    simp only [demanded, supply, h, ↓reduceIte, applySubst_nil]
    exact .returned p _
  | false =>
    simpa [demanded, supply, h, applySubst_nil] using Yields.quote p [] value

def supplyAll (p : Program) (f : String) : Nat → List Atom → List Atom
  | _, [] => []
  | i, a :: as => supply p f i a :: supplyAll p f (i+1) as

theorem supplied_arguments_iff (f : String) (i : Nat) (args values : List Atom) :
    Completes p (.arguments [] (.function f) (supplyAll p f i args) values i) w xs z ↔
      Completes p (.arguments [] (.function f) [] (values ++ args) (i + args.length)) w xs z := by
  induction args generalizing i values with
  | nil => simp [supplyAll]
  | cons a as ih =>
    rw [supplyAll, arguments_iff]
    simp only [(supply_yields p f i a).completes_iff]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, tail⟩
      have folded := (ih (i+1) (values ++ [a])).mp (batch_singleton_iff.mp tail)
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using folded
    · intro folded
      refine ⟨w, [a], ⟨rfl, rfl⟩, batch_singleton_iff.mpr ?_⟩
      apply (ih (i+1) (values ++ [a])).mpr
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using folded

/-- This predicate excludes exactly the special control shapes, I/O and
native heads, and requires at least one equation recording this arity.
An equation need not match the given arguments. -/
structure OrdinaryCall (p : Program) (f : String) (args : List Atom) : Prop where
  shape : DeclarativeSpec.controlForm (.expression (.symbol f :: supplyAll p f 0 args)) = false
  user : StdLib.known f = false
  notIO : ioHead f = false
  arity : args.length ∈ arities p f

def call (p : Program) (f : String) (args : List Atom) : Control :=
  .evaluate [] (.expression (.symbol f :: supplyAll p f 0 args))

theorem supplied_call_iff {f : String} {args : List Atom} (ordinary : OrdinaryCall p f args) :
    Completes p (call p f args) w xs z ↔ Batch p (clauses p f args) w xs z := by
  have callable : (ioHead f || StdLib.known f || p.equations.any (·.head == f)) = true := by
    obtain ⟨equation, member, _⟩ := List.mem_map.mp ordinary.arity
    rw [Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨equation, List.mem_filter.mp member⟩
  unfold call
  rw [next_iff (d := .arguments [] (.function f) (supplyAll p f 0 args) [] 0) (u := w)
    (.call_enter rfl ordinary.shape callable), supplied_arguments_iff, List.nil_append,
    dispatch_iff f _ _ ordinary.notIO ordinary.user ordinary.arity]

/-- A nonmatching clause contributes the empty bag. Each matched clause
runs its own body under the actual bindings induced by its argument patterns. -/
def YieldsRow (p : Program) (f : String) (args : List Atom)
    (eq : Equation) (bag : Multiset Atom) : Prop :=
  if eq.head = f then
    match SpaceSemantics.matchValue.matchValues [] eq.arguments args with
    | none => bag = 0
    | some names => YieldsBag p (.evaluate names eq.body) bag
  else bag = 0

def selected (f : String) (args : List Atom) (eq : Equation) : Option Control :=
  if eq.head = f then
    (SpaceSemantics.matchValue.matchValues [] eq.arguments args).map
      fun names => .evaluate names eq.body
  else none

/-- One bag for each equation occurrence, including the zero bags of
failed head matches. The resulting list still follows the program order. -/
theorem yield_rows {f : String} {args : List Atom} {eqs : List Equation}
    (answer : Equation → Multiset Atom)
    (each : ∀ eq ∈ eqs, YieldsRow p f args eq (answer eq)) :
    ∃ xs : Answers, (∀ w, Batch p (eqs.filterMap (selected f args)) w xs w) ∧
      (xs : Multiset Atom) = (eqs : Multiset Equation).bind answer := by
  induction eqs with
  | nil => exact ⟨[], fun w => .nil w, by simp⟩
  | cons e es ih =>
    obtain ⟨rest, tail, eq⟩ := ih fun e he => each e (List.mem_cons_of_mem _ he)
    have first := each e List.mem_cons_self
    have missed (unmatched : selected f args e = none) (empty : answer e = 0) :
        ∃ xs : Answers, (∀ w, Batch p ((e :: es).filterMap (selected f args)) w xs w) ∧
          (xs : Multiset Atom) = ((e :: es : List Equation) : Multiset Equation).bind answer := by
      refine ⟨rest, ?_, ?_⟩
      · simpa only [List.filterMap_cons, unmatched] using tail
      · rw [← Multiset.cons_coe, Multiset.cons_bind, empty, zero_add, eq]
    by_cases same : e.head = f
    · cases matched : SpaceSemantics.matchValue.matchValues [] e.arguments args with
      | none =>
        apply missed (by simp [selected, same, matched])
        simpa [YieldsRow, same, matched] using first
      | some names =>
        have yes : YieldsBag p (.evaluate names e.body) (answer e) := by
          simpa [YieldsRow, same, matched] using first
        obtain ⟨as, head, eqHead⟩ := yes
        refine ⟨as ++ rest, ?_, ?_⟩
        · intro w
          rw [List.filterMap_cons, show selected f args e = some (.evaluate names e.body) by
            simp [selected, same, matched]]
          exact .cons (head w) (tail w)
        · rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.cons_bind, eqHead, eq]
    · apply missed (by simp [selected, same])
      simpa [YieldsRow, same] using first

theorem YieldsBag.call_rows {f : String} {args : List Atom} (ordinary : OrdinaryCall p f args)
    (answer : Equation → Multiset Atom)
    (each : ∀ eq ∈ p.equations, YieldsRow p f args eq (answer eq)) :
    YieldsBag p (call p f args) ((p.equations : Multiset Equation).bind answer) := by
  obtain ⟨xs, all, eq⟩ := yield_rows answer each
  exact ⟨xs, fun w => (supplied_call_iff ordinary).mpr (all w), eq⟩

/-- Two-sided statement for the actual machine, with an arbitrary initial
store and I/O. Any completion has exactly the declared multiplicities. -/
theorem completed_call_bag_iff {f : String} {args : List Atom} (ordinary : OrdinaryCall p f args)
    (answer : Equation → Multiset Atom)
    (each : ∀ eq ∈ p.equations, YieldsRow p f args eq (answer eq)) (m : Multiset Atom) :
    (∃ ys : Answers, Completes p (call p f args) w ys z ∧ (ys : Multiset Atom) = m) ↔
      (p.equations : Multiset Equation).bind answer = m ∧ w = z :=
  (YieldsBag.call_rows ordinary answer each).completes_iff

end Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations
