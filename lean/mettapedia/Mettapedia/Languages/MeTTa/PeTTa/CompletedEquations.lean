module

public import Mettapedia.Languages.MeTTa.PeTTa.BetaInliningSuperpose
public import Mathlib.Data.Multiset.Bind

/-!
# Completed PeTTa equation calls

This file decomposes the whole-program judgment into the operations used
by an equation translator. A branch returns an ordered list of occurrences
and leaves an observable store and input/output. Even an empty list carries
a new store. The multiset reading below requires a separate independence
condition before forgetting branch order.

The underlying PeTTa judgment first finishes a producer, then visits its
answers. It has no short-circuiting `once` operation. Its `collapse` returns
an expression containing a list and can expose order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst matchAtom)
open SpaceSemantics (Program)
open Eval
open DeclarativeSpec (Transition Runs)
open BetaInlining
open BetaInliningSuperpose

/-- All mutable observations of a PeTTa computation. -/
structure World where
  state : Effects.State
  input : List Atom := []
  output : List Atom := []

def World.start (w : World) (c : Control) (frames : List Frame := []) : Configuration :=
  ⟨w.state, c, frames, w.input, w.output⟩

def World.done (w : World) (xs : Answers) : Outcome :=
  .complete w.state xs w.input w.output

/-- A completed run, cut at the boundary of the current computation. -/
def Completes (p : Program) (c : Control) (w : World) (xs : Answers) (z : World) : Prop :=
  Runs p (w.start c) (z.done xs)

variable {p : Program} {c d : Control} {w u z : World} {xs ys : Answers}
  {cs ds : List Control} {env : Subst}

/-- In particular, completion is witnessed by a finite execution. -/
theorem completes_iff_run :
    Completes p c w xs z ↔ ∃ fuel, run p fuel (w.start c) = z.done xs :=
  (completed_run_iff_derivation p _ _ _ _ _).symm

theorem Completes.unique (first : Completes p c w xs u) (second : Completes p c w ys z) :
    xs = ys ∧ u = z := by
  obtain ⟨m, hm⟩ := completes_iff_run.mp first
  obtain ⟨n, hn⟩ := completes_iff_run.mp second
  obtain ⟨s, a, i, o⟩ := completed_result_unique p m n _ _ _ _ _ _ _ _ _ hm hn
  cases u
  cases z
  exact ⟨a, by congr⟩

theorem completes_returned_iff :
    Completes p (.returned xs) w ys z ↔ xs = ys ∧ w = z := by
  have stop : Completes p (.returned xs) w xs w := .completed rfl rfl
  constructor
  · exact stop.unique
  · rintro ⟨rfl, rfl⟩
    exact stop

theorem no_completion_fault (reason : Effects.Fault) :
    ¬ Completes p (.fault reason) w xs z := by
  intro h
  obtain ⟨fuel, he⟩ := completes_iff_run.mp h
  cases fuel <;> simp [run, World.start, World.done] at he

/-- Split and join at a continuation. A fault cannot supply an empty input
to a caller waiting for the producer. -/
theorem frames_iff (frames : List Frame) :
    Runs p (w.start c frames) (z.done xs) ↔
      ∃ (mid : World) (values : Answers), Completes p c w values mid ∧
        Runs p (mid.start (.returned values) frames) (z.done xs) := by
  constructor
  · intro h
    rcases runs_split_frames frames h (w.start c) rfl with
      ⟨st, answers, input, output, first, rest⟩ | ⟨_, _, _, bad⟩
    · exact ⟨⟨st, input, output⟩, answers, first, rest⟩
    · cases bad
  · rintro ⟨mid, answers, first, rest⟩
    exact runs_join_frames frames (w.start c) first rest

/-- Visit each control once per occurrence, retaining the state left by
the previous control even if that control returned no answers. -/
inductive Batch (p : Program) : List Control → World → Answers → World → Prop where
  | nil (w : World) : Batch p [] w [] w
  | cons {c : Control} {cs : List Control} {w u z : World} {xs ys : Answers}
      (first : Completes p c w xs u) (rest : Batch p cs u ys z) :
      Batch p (c :: cs) w (xs ++ ys) z

theorem batch_cons_iff :
    Batch p (c :: cs) w xs z ↔
      ∃ (u : World) (ys zs : Answers), Completes p c w ys u ∧ Batch p cs u zs z ∧ xs = ys ++ zs := by
  constructor
  · intro h
    cases h with
    | cons first rest => exact ⟨_, _, _, first, rest, rfl⟩
  · rintro ⟨u, ys, zs, head, tail, rfl⟩
    exact .cons head tail

theorem sequence_acc_iff (acc : Answers) :
    Completes p (.sequence cs acc) w xs z ↔
      ∃ ys, Batch p cs w ys z ∧ xs = acc ++ ys := by
  induction cs generalizing acc w with
  | nil =>
    have step : Transition p (w.start (.sequence [] acc)) (w.start (.returned acc)) :=
      .sequence_done rfl
    change Runs _ _ _ ↔ _
    rw [runs_step_iff step]
    change Completes p (.returned acc) w xs z ↔ _
    rw [completes_returned_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], .nil w, by simp⟩
    · rintro ⟨ys, seq, eq⟩
      cases seq
      exact ⟨by simpa using eq.symm, rfl⟩
  | cons c cs ih =>
    have enter : Transition p (w.start (.sequence (c :: cs) acc))
        (w.start c [.sequence cs acc]) := .sequence_enter rfl
    have leave (u : World) (ys : Answers) :
        Transition p (u.start (.returned ys) [.sequence cs acc])
          (u.start (.sequence cs (acc ++ ys))) := .sequence_return rfl rfl
    change Runs _ _ _ ↔ _
    rw [runs_step_iff enter, frames_iff]
    constructor
    · rintro ⟨u, ys, head, tail⟩
      obtain ⟨zs, done, eq⟩ := (ih (acc ++ ys) (w := u)).mp ((runs_step_iff (leave u ys)).mp tail)
      exact ⟨_, .cons head done, by rw [eq, List.append_assoc]⟩
    · rintro ⟨answers, all, eq⟩
      obtain ⟨u, ys, zs, head, tail, rfl⟩ := batch_cons_iff.mp all
      exact ⟨u, ys, head, (runs_step_iff (leave u ys)).mpr
        ((ih (acc ++ ys) (w := u)).mpr ⟨zs, tail, by rw [eq, List.append_assoc]⟩)⟩

theorem sequence_iff : Completes p (.sequence cs []) w xs z ↔ Batch p cs w xs z := by
  rw [sequence_acc_iff]
  simp

theorem Batch.unique (a : Batch p cs w xs u) (b : Batch p cs w ys z) :
    xs = ys ∧ u = z :=
  (sequence_iff.mpr a).unique (sequence_iff.mpr b)

/-- Splitting a concatenated list respects both worlds and all answers. -/
theorem batch_append_iff :
    Batch p (cs ++ ds) w xs z ↔
      ∃ u ys zs, Batch p cs w ys u ∧ Batch p ds u zs z ∧ xs = ys ++ zs := by
  induction cs generalizing w xs with
  | nil =>
    constructor
    · intro h
      exact ⟨w, [], xs, .nil _, h, rfl⟩
    · rintro ⟨_, _, _, left, right, eq⟩
      cases left
      simpa [eq] using right
  | cons c cs ih =>
    constructor
    · intro h
      obtain ⟨u, ys, zs, head, tail, rfl⟩ := batch_cons_iff.mp h
      obtain ⟨v, as, bs, left, right, rfl⟩ := ih.mp tail
      exact ⟨v, _, _, .cons head left, right, (List.append_assoc _ _ _).symm⟩
    · rintro ⟨u, ys, zs, left, right, rfl⟩
      obtain ⟨v, as, bs, head, tail, rfl⟩ := batch_cons_iff.mp left
      rw [List.append_assoc]
      exact .cons head (ih.mpr ⟨u, _, _, tail, right, rfl⟩)

/-! ## Control forms -/

theorem next_iff (step : Transition p (w.start c) (u.start d)) :
    Completes p c w xs z ↔ Completes p d u xs z := runs_step_iff step

/-- A form which first gets a list, then evaluates a continuation on
that whole list. This also accounts for a producer with no answers. -/
theorem push_iff (frame : Frame) (next : Answers → Control)
    (enter : Transition p (w.start c) (w.start d [frame]))
    (resume : ∀ (u : World) (values : Answers),
      Transition p (u.start (.returned values) [frame]) (u.start (next values))) :
    Completes p c w xs z ↔
      ∃ u values, Completes p d w values u ∧ Completes p (next values) u xs z := by
  unfold Completes
  rw [runs_step_iff enter, frames_iff]
  exact exists_congr fun u => exists_congr fun values =>
    and_congr_right' (runs_step_iff (resume u values))

theorem empty_iff :
    Completes p (.evaluate env (.expression [.symbol "empty"])) w xs z ↔
      [] = xs ∧ w = z :=
  (next_iff (d := .returned []) (u := w) (.empty_enter rfl)).trans completes_returned_iff

theorem quote_iff (value : Atom) :
    Completes p (.evaluate env (.expression [.symbol "quote", value])) w xs z ↔
      [applySubst env value] = xs ∧ w = z :=
  (next_iff (d := .returned [applySubst env value]) (u := w)
    (.quote_enter rfl)).trans completes_returned_iff

theorem variable_iff (name : String) :
    Completes p (.evaluate env (.var name)) w xs z ↔
      [applySubst env (.var name)] = xs ∧ w = z :=
  (next_iff (d := .returned [applySubst env (.var name)]) (u := w)
    (.value_variable rfl)).trans completes_returned_iff

theorem symbol_iff (name : String) :
    Completes p (.evaluate env (.symbol name)) w xs z ↔
      [.symbol name] = xs ∧ w = z :=
  (next_iff (d := .returned [.symbol name]) (u := w)
    (.symbol rfl)).trans completes_returned_iff

theorem superpose_iff (bodies : List Atom) :
    Completes p (.evaluate env (.expression [.symbol "superpose", .expression bodies])) w xs z ↔
      Batch p (bodies.map (.evaluate env)) w xs z :=
  (next_iff (d := .sequence (bodies.map (.evaluate env)) []) (u := w)
    (.superpose_enter rfl)).trans sequence_iff

theorem collapse_iff (producer : Atom) :
    Completes p (.evaluate env (.expression [.symbol "collapse", producer])) w xs z ↔
      ∃ ys, Completes p (.evaluate env producer) w ys z ∧ xs = [.expression ys] := by
  rw [push_iff (d := .evaluate env producer) .collect (fun ys => .returned [.expression ys])
    (.collapse_enter rfl) (fun _ _ => .collapse_return rfl rfl)]
  simp only [completes_returned_iff]
  constructor
  · rintro ⟨_, ys, h, rfl, rfl⟩
    exact ⟨ys, h, rfl⟩
  · rintro ⟨ys, h, rfl⟩
    exact ⟨z, ys, h, rfl, rfl⟩

/-- The selected body stays under the substitution supplied by the matcher.
A failed pattern produces no body. -/
def boundBody (env : Subst) (pattern body value : Atom) : Option Control :=
  (SpaceSemantics.matchBinding env pattern value).map fun bound => .evaluate bound body

theorem let_iff (pattern producer body : Atom) :
    Completes p (.evaluate env (.expression [.symbol "let", pattern, producer, body])) w xs z ↔
      ∃ u ys, Completes p (.evaluate env producer) w ys u ∧
        Batch p (ys.filterMap (boundBody env pattern body)) u xs z := by
  rw [push_iff (d := .evaluate env producer) (.bind env pattern body)
    (fun ys => .sequence (ys.filterMap (boundBody env pattern body)) [])
    (.let_enter rfl) (fun _ _ => .binding_return rfl rfl)]
  simp only [sequence_iff]

theorem fresh_binding (name : String) (body : Atom) (fresh : env.lookup name = none)
    (value : Atom) :
    boundBody env (.var name) body value = some (.evaluate ((name, value) :: env) body) := by
  unfold boundBody
  rw [SpaceSemantics.matchBinding_var, matchValue_atomic _ _ _ (by simp)]
  simp [matchAtom, fresh]

theorem let_var_iff (name : String) (producer body : Atom) (fresh : env.lookup name = none) :
    Completes p (.evaluate env (.expression [.symbol "let", .var name, producer, body])) w xs z ↔
      ∃ u ys, Completes p (.evaluate env producer) w ys u ∧
        Batch p (ys.map fun value => .evaluate ((name, value) :: env) body) u xs z := by
  rw [let_iff]
  have binds : boundBody env (.var name) body =
      some ∘ fun v => Control.evaluate ((name, v) :: env) body :=
    funext (fresh_binding name body fresh)
  simp [binds]

def selectedBody (env : Subst) (yes no value : Atom) : Control :=
  .evaluate env (if value == Effects.boolean true then yes else no)

theorem if_iff (condition yes no : Atom) :
    Completes p (.evaluate env (.expression [.symbol "if", condition, yes, no])) w xs z ↔
      ∃ u ys, Completes p (.evaluate env condition) w ys u ∧
        Batch p (ys.map (selectedBody env yes no)) u xs z := by
  rw [push_iff (d := .evaluate env condition) (.branch env yes no)
    (fun ys => .sequence (ys.map (selectedBody env yes no)) [])
    (.if_enter rfl) (fun _ _ => .if_return rfl rfl)]
  simp only [sequence_iff]

theorem case_iff (producer : Atom) (rows : List Atom) (cases : SpaceSemantics.Cases)
    (parsed : readCases rows = some cases) :
    Completes p (.evaluate env (.expression [.symbol "case", producer, .expression rows])) w xs z ↔
      ∃ u ys, Completes p (.evaluate env producer) w ys u ∧
        Batch p (ys.filterMap fun v => (SpaceSemantics.selectCase env v cases).map
          fun (bound, body) => .evaluate bound body) u xs z := by
  rw [push_iff (d := .evaluate env producer) (.select env cases)
    (fun ys => .sequence (ys.filterMap fun v => (SpaceSemantics.selectCase env v cases).map
      fun (bound, body) => .evaluate bound body) [])
    (.case_enter rfl parsed) (fun _ _ => .case_return rfl rfl)]
  simp only [sequence_iff]

/-! ## Saturated calls and actual equation selection -/

/-- The dispatch point is reached only after argument demand. All matching
equations run, including overlapping matches and duplicate equations. -/
theorem dispatch_iff (f : String) (args : List Atom) (i : Nat)
    (ordinary : ioHead f = false) (user : StdLib.known f = false)
    (arity : args.length ∈ arities p f) :
    Completes p (.arguments env (.function f) [] args i) w xs z ↔
      Batch p (clauses p f args) w xs z := by
  rw [next_iff (d := application p f args) (u := w)
    (.equations rfl ordinary user), application_saturated arity, sequence_iff]

/-- Variables supplied by a caller can hold arbitrary values. These include
quoted code and binders, which are passed unchanged on lookup. -/
theorem call_iff (f : String) (args : List String)
    (ordinary : f ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
    (notIO : ioHead f = false) (user : StdLib.known f = false)
    (arity : args.length ∈ arities p f) :
    Completes p (.evaluate env (.expression (.symbol f :: args.map .var))) w xs z ↔
      Batch p (clauses p f (args.map fun a => applySubst env (.var a))) w xs z := by
  have callable : (ioHead f || StdLib.known f || p.equations.any (·.head == f)) = true := by
    obtain ⟨equation, member, _⟩ := List.mem_map.mp arity
    rw [Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨equation, List.mem_filter.mp member⟩
  have path := call_reaches_clauses p f args callable user notIO ordinary arity
    env w.state [] w.input w.output
  exact (sameObservations_of_path path).trans
    (transparent_sequences p args.length [] w.state _ w.input w.output) |>.1
      z.state xs z.input z.output |>.trans sequence_iff

/-! ## Pure observations -/

/-- The code has these ordered answers from every world and leaves that
world unchanged. This is stronger than returning the same list from an
empty initial store. -/
def Yields (p : Program) (c : Control) (answers : Answers) : Prop :=
  ∀ w, Completes p c w answers w

/-- Only the outer answer order is forgotten. Each occurrence, including
duplicates returned by the same clause, remains in the bag. -/
def YieldsBag (p : Program) (c : Control) (answers : Multiset Atom) : Prop :=
  ∃ xs : Answers, Yields p c xs ∧ (xs : Multiset Atom) = answers

theorem Yields.completes_iff (h : Yields p c xs) :
    Completes p c w ys z ↔ xs = ys ∧ w = z := by
  constructor
  · exact (h w).unique
  · rintro ⟨rfl, rfl⟩
    exact h w

theorem Yields.unique (a : Yields p c xs) (b : Yields p c ys) : xs = ys :=
  ((a ⟨Effects.empty, [], []⟩).unique (b _)).1

theorem Yields.bag (h : Yields p c xs) : YieldsBag p c xs :=
  ⟨xs, h, rfl⟩

theorem YieldsBag.unique {m n : Multiset Atom} (a : YieldsBag p c m) (b : YieldsBag p c n) :
    m = n := by
  obtain ⟨xs, hx, rfl⟩ := a
  obtain ⟨ys, hy, rfl⟩ := b
  rw [hx.unique hy]

theorem YieldsBag.completes_iff {m n : Multiset Atom} (a : YieldsBag p c m) :
    (∃ ys : Answers, Completes p c w ys z ∧ (ys : Multiset Atom) = n) ↔
      m = n ∧ w = z := by
  obtain ⟨xs, h, rfl⟩ := a
  constructor
  · rintro ⟨ys, completed, eq⟩
    obtain ⟨rfl, rfl⟩ := h.completes_iff.mp completed
    exact ⟨eq, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨xs, h w, rfl⟩

theorem yields_iff_of_equivalent (h : Equivalent p c d) :
    Yields p c xs ↔ Yields p d xs :=
  forall_congr' fun w => (h w.state [] w.input w.output).1 w.state xs w.input w.output

theorem yieldsBag_iff_of_equivalent {m : Multiset Atom} (h : Equivalent p c d) :
    YieldsBag p c m ↔ YieldsBag p d m :=
  exists_congr fun _ => and_congr_left' (yields_iff_of_equivalent h)

theorem Yields.returned (p : Program) (xs : Answers) : Yields p (.returned xs) xs :=
  fun _ => .completed rfl rfl

theorem Yields.empty (p : Program) (env : Subst) :
    Yields p (.evaluate env (.expression [.symbol "empty"])) [] :=
  fun _ => empty_iff.mpr ⟨rfl, rfl⟩

theorem Yields.quote (p : Program) (env : Subst) (value : Atom) :
    Yields p (.evaluate env (.expression [.symbol "quote", value])) [applySubst env value] :=
  fun _ => (quote_iff value).mpr ⟨rfl, rfl⟩

theorem Yields.bound {name : String} {value : Atom} (h : env.lookup name = some value) :
    Yields p (.evaluate env (.var name)) [value] :=
  fun _ => (variable_iff name).mpr ⟨by simp [applySubst, h], rfl⟩

theorem Yields.symbol (p : Program) (env : Subst) (name : String) :
    Yields p (.evaluate env (.symbol name)) [.symbol name] :=
  fun _ => (symbol_iff name).mpr ⟨rfl, rfl⟩

theorem Yields.collapse {producer : Atom} (h : Yields p (.evaluate env producer) xs) :
    Yields p (.evaluate env (.expression [.symbol "collapse", producer])) [.expression xs] :=
  fun w => (collapse_iff producer).mpr ⟨_, h w, rfl⟩

/-- Read the contents of the single collected expression as a bag. This
observation, unlike equality of those expressions, respects permutations. -/
theorem yieldsBag_iff_collapse {m : Multiset Atom} {producer : Atom} :
    YieldsBag p (.evaluate env producer) m ↔
      ∃ xs : Answers, Yields p (.evaluate env (.expression [.symbol "collapse", producer]))
        [.expression xs] ∧ (xs : Multiset Atom) = m := by
  refine exists_congr fun xs => and_congr_left' ⟨Yields.collapse, ?_⟩
  intro h w
  obtain ⟨ys, done, eq⟩ := (collapse_iff producer).mp (h w)
  simp only [List.cons.injEq, Atom.expression.injEq, and_true] at eq
  exact eq.symm ▸ done

/-- Multiplicity from an arbitrary number of pure alternatives. A result for
an unreachable alternative is not required. -/
theorem Yields.batch_map {α : Type*} (rows : List α) (code : α → Control)
    (answer : α → Answers) (each : ∀ a ∈ rows, Yields p (code a) (answer a)) (w : World) :
    Batch p (rows.map code) w (rows.flatMap answer) w := by
  induction rows with
  | nil => exact .nil _
  | cons a rows ih =>
    rw [List.map_cons, List.flatMap_cons]
    exact .cons (each a List.mem_cons_self w)
      (ih fun b hb => each b (List.mem_cons_of_mem _ hb))

theorem Yields.superpose {bodies : List Atom} (answer : Atom → Answers)
    (each : ∀ a ∈ bodies, Yields p (.evaluate env a) (answer a)) :
    Yields p (.evaluate env (.expression [.symbol "superpose", .expression bodies]))
      (bodies.flatMap answer) :=
  fun w => (superpose_iff bodies).mpr (batch_map bodies (.evaluate env) answer each w)

theorem Yields.bind {producer body : Atom} {name : String} (fresh : env.lookup name = none)
    (h : Yields p (.evaluate env producer) xs) (answer : Atom → Answers)
    (each : ∀ a ∈ xs, Yields p (.evaluate ((name, a) :: env) body) (answer a)) :
    Yields p (.evaluate env (.expression [.symbol "let", .var name, producer, body]))
      (xs.flatMap answer) :=
  fun w => (let_var_iff name producer body fresh).mpr
    ⟨_, _, h w, batch_map xs (fun a => .evaluate ((name, a) :: env) body) answer each w⟩

theorem Yields.branch {condition yes no : Atom} (h : Yields p (.evaluate env condition) xs)
    (answer : Atom → Answers)
    (each : ∀ a ∈ xs, Yields p (selectedBody env yes no a) (answer a)) :
    Yields p (.evaluate env (.expression [.symbol "if", condition, yes, no]))
      (xs.flatMap answer) :=
  fun w => (if_iff condition yes no).mpr
    ⟨_, _, h w, batch_map xs (selectedBody env yes no) answer each w⟩

/-- The factor indexed by the answer bag is a multiset bind, including
multiple visits to the very same body. No choice of list representatives
for an infinite family is required. -/
theorem YieldsBag.batch_map {α : Type*} (rows : List α) (code : α → Control)
    (answer : α → Multiset Atom) (each : ∀ a ∈ rows, YieldsBag p (code a) (answer a)) :
    ∃ xs : Answers, (∀ w, Batch p (rows.map code) w xs w) ∧
      (xs : Multiset Atom) = (rows : Multiset α).bind answer := by
  induction rows with
  | nil => exact ⟨[], fun w => .nil w, by simp⟩
  | cons a rows ih =>
    obtain ⟨h, first, hEq⟩ := each a List.mem_cons_self
    obtain ⟨t, more, tEq⟩ := ih fun b hb => each b (List.mem_cons_of_mem _ hb)
    refine ⟨h ++ t, fun w => .cons (first w) (more w), ?_⟩
    rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.cons_bind, hEq, tEq]

theorem YieldsBag.sequence {α : Type*} (rows : List α) (code : α → Control)
    (answer : α → Multiset Atom) (each : ∀ a ∈ rows, YieldsBag p (code a) (answer a)) :
    YieldsBag p (.sequence (rows.map code) []) ((rows : Multiset α).bind answer) := by
  obtain ⟨xs, h, eq⟩ := batch_map rows code answer each
  exact ⟨xs, fun w => sequence_iff.mpr (h w), eq⟩

theorem YieldsBag.superpose {bodies : List Atom} (answer : Atom → Multiset Atom)
    (each : ∀ a ∈ bodies, YieldsBag p (.evaluate env a) (answer a)) :
    YieldsBag p (.evaluate env (.expression [.symbol "superpose", .expression bodies]))
      ((bodies : Multiset Atom).bind answer) := by
  obtain ⟨xs, h, eq⟩ := batch_map bodies (.evaluate env) answer each
  exact ⟨xs, fun w => (superpose_iff bodies).mpr (h w), eq⟩

theorem YieldsBag.bind {producer body : Atom} {name : String} {m : Multiset Atom}
    (fresh : env.lookup name = none) (h : YieldsBag p (.evaluate env producer) m)
    (answer : Atom → Multiset Atom)
    (each : ∀ a ∈ m, YieldsBag p (.evaluate ((name, a) :: env) body) (answer a)) :
    YieldsBag p (.evaluate env (.expression [.symbol "let", .var name, producer, body]))
      (m.bind answer) := by
  obtain ⟨xs, given, rfl⟩ := h
  obtain ⟨ys, used, eq⟩ := batch_map xs (fun a => .evaluate ((name, a) :: env) body) answer each
  exact ⟨ys, fun w => (let_var_iff name producer body fresh).mpr ⟨_, _, given w, used w⟩, eq⟩

theorem YieldsBag.branch {condition yes no : Atom} {m : Multiset Atom}
    (h : YieldsBag p (.evaluate env condition) m) (answer : Atom → Multiset Atom)
    (each : ∀ a ∈ m, YieldsBag p (selectedBody env yes no a) (answer a)) :
    YieldsBag p (.evaluate env (.expression [.symbol "if", condition, yes, no]))
      (m.bind answer) := by
  obtain ⟨xs, given, rfl⟩ := h
  obtain ⟨ys, used, eq⟩ := batch_map xs (selectedBody env yes no) answer each
  exact ⟨ys, fun w => (if_iff condition yes no).mpr ⟨_, _, given w, used w⟩, eq⟩

end Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations
