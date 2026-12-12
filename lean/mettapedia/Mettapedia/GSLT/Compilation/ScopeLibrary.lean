module

public import Mettapedia.GSLT.Compilation.ClauseText

/-!
# Lifting and instantiating, as a library of a program text

A program that moves terms between scopes carries 25 clauses for it: two of numbers, and one for each kind of term for
lifting (`liftBVars`) and for instantiating (`instantiateBVarAt`). Terms are written as atoms (`Payload.raw`).

In any program that contains their rules, whatever else it contains:

* a question about written terms gets the written answer, and no other (`clauses_sound`);
* every such question is answered (`lifts`, `instantiates`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scope

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList instantiateBVarAt)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.Payload (raw args nat opt collection raw_injective)
open EvaluationLocalWords.PortRules (str cells)

/-! ## The clauses -/

/-- The names of the variables, as they are written in a text. -/
def name : ℕ → String
  | 0 => "v0" | 1 => "v1" | 2 => "v2" | 3 => "v3" | 4 => "v4" | 5 => "v5" | _ => "v6"
def v (i : ℕ) : Atom := .var (name i)
/-- The number zero. -/
def zero : Atom := .symbol "z"
/-- The next number. -/
def succ (n : Atom) : Atom := form "s" [n]
/-- The answer of a check. -/
def unit : Atom := .symbol "unit"
/-- A pair. -/
def two (a b : Atom) : Atom := form "," [a, b]
/-- A triple. -/
def three (a b c : Atom) : Atom := form "," [a, b, c]

/-- A clause by its place in the library. A program may number the clauses as it likes. -/
def clause (number : ℕ → ℕ) (place : ℕ) (relation : String) (input : Atom) (goals : List Goal) (output : Atom) : Clause :=
  ⟨relation ++ "." ++ toString (number place), relation, input, goals, output⟩

/-- **The library.** -/
def clauses (number : ℕ → ℕ) : List Clause :=
  [clause number 0 "atMost" (two zero (v 0)) [] unit,
    clause number 1 "atMost" (two (succ (v 0)) (succ (v 1))) [⟨"atMost", two (v 0) (v 1), unit⟩] unit,
    clause number 2 "add" (two zero (v 0)) [] (v 0),
    clause number 3 "add" (two (succ (v 0)) (v 1)) [⟨"add", two (v 0) (v 1), v 2⟩] (succ (v 2)),
    clause number 4 "lift" (three (v 0) (v 1) (form "bv" [v 2])) [⟨"atMost", two (succ (v 2)) (v 0), unit⟩] (form "bv" [v 2]),
    clause number 5 "lift" (three (v 0) (v 1) (form "bv" [v 2]))
      [⟨"atMost", two (v 0) (v 2), unit⟩, ⟨"add", two (v 2) (v 1), v 3⟩] (form "bv" [v 3]),
    clause number 6 "lift" (three (v 0) (v 1) (form "fv" [v 2])) [] (form "fv" [v 2]),
    clause number 7 "lift" (three (v 0) (v 1) (form "ap" [v 2, v 3])) [⟨"liftList", three (v 0) (v 1) (v 3), v 4⟩]
      (form "ap" [v 2, v 4]),
    clause number 8 "lift" (three (v 0) (v 1) (form "lam" [v 2, v 3])) [⟨"lift", three (succ (v 0)) (v 1) (v 3), v 4⟩]
      (form "lam" [v 2, v 4]),
    clause number 9 "lift" (three (v 0) (v 1) (form "mlam" [v 2, v 3, v 4]))
      [⟨"add", two (v 0) (v 2), v 5⟩, ⟨"lift", three (v 5) (v 1) (v 4), v 6⟩] (form "mlam" [v 2, v 3, v 6]),
    clause number 10 "lift" (three (v 0) (v 1) (form "sub" [v 2, v 3]))
      [⟨"lift", three (succ (v 0)) (v 1) (v 2), v 4⟩, ⟨"lift", three (v 0) (v 1) (v 3), v 5⟩] (form "sub" [v 4, v 5]),
    clause number 11 "lift" (three (v 0) (v 1) (form "coll" [v 2, v 3, v 4])) [⟨"liftList", three (v 0) (v 1) (v 3), v 5⟩]
      (form "coll" [v 2, v 5, v 4]),
    clause number 12 "liftList" (three (v 0) (v 1) (.symbol "nil")) [] (.symbol "nil"),
    clause number 13 "liftList" (three (v 0) (v 1) (form "cell" [v 2, v 3]))
      [⟨"lift", three (v 0) (v 1) (v 2), v 4⟩, ⟨"liftList", three (v 0) (v 1) (v 3), v 5⟩] (form "cell" [v 4, v 5]),
    clause number 14 "instantiate" (three (v 0) (v 1) (form "bv" [v 2])) [⟨"atMost", two (succ (v 2)) (v 0), unit⟩]
      (form "bv" [v 2]),
    clause number 15 "instantiate" (three (v 0) (v 1) (form "bv" [v 0])) [⟨"lift", three zero (v 0) (v 1), v 2⟩] (v 2),
    clause number 16 "instantiate" (three (v 0) (v 1) (form "bv" [succ (v 2)])) [⟨"atMost", two (v 0) (v 2), unit⟩]
      (form "bv" [v 2]),
    clause number 17 "instantiate" (three (v 0) (v 1) (form "fv" [v 2])) [] (form "fv" [v 2]),
    clause number 18 "instantiate" (three (v 0) (v 1) (form "ap" [v 2, v 3]))
      [⟨"instantiateList", three (v 0) (v 1) (v 3), v 4⟩] (form "ap" [v 2, v 4]),
    clause number 19 "instantiate" (three (v 0) (v 1) (form "lam" [v 2, v 3]))
      [⟨"instantiate", three (succ (v 0)) (v 1) (v 3), v 4⟩] (form "lam" [v 2, v 4]),
    clause number 20 "instantiate" (three (v 0) (v 1) (form "mlam" [v 2, v 3, v 4]))
      [⟨"add", two (v 0) (v 2), v 5⟩, ⟨"instantiate", three (v 5) (v 1) (v 4), v 6⟩] (form "mlam" [v 2, v 3, v 6]),
    clause number 21 "instantiate" (three (v 0) (v 1) (form "sub" [v 2, v 3]))
      [⟨"instantiate", three (succ (v 0)) (v 1) (v 2), v 4⟩, ⟨"instantiate", three (v 0) (v 1) (v 3), v 5⟩]
      (form "sub" [v 4, v 5]),
    clause number 22 "instantiate" (three (v 0) (v 1) (form "coll" [v 2, v 3, v 4]))
      [⟨"instantiateList", three (v 0) (v 1) (v 3), v 5⟩] (form "coll" [v 2, v 5, v 4]),
    clause number 23 "instantiateList" (three (v 0) (v 1) (.symbol "nil")) [] (.symbol "nil"),
    clause number 24 "instantiateList" (three (v 0) (v 1) (form "cell" [v 2, v 3]))
      [⟨"instantiate", three (v 0) (v 1) (v 2), v 4⟩, ⟨"instantiateList", three (v 0) (v 1) (v 3), v 5⟩]
      (form "cell" [v 4, v 5])]

/-! ## What fits as a question, and what is a right answer -/

/-- A question the library answers: about two numbers, or about a term or some terms. -/
inductive Question where
  /-- Is a number at most another? -/
  | atMost (m n : ℕ)
  /-- The sum of two numbers. -/
  | add (m n : ℕ)
  /-- A term lifted past some binders. -/
  | lift (cutoff shift : ℕ) (t : Pattern)
  /-- Some terms lifted. -/
  | liftList (cutoff shift : ℕ) (ts : List Pattern)
  /-- A term with one variable instantiated. -/
  | instantiate (depth : ℕ) (replacement t : Pattern)
  /-- Some terms with one variable instantiated. -/
  | instantiateList (depth : ℕ) (replacement : Pattern) (ts : List Pattern)

namespace Question

/-- The relation asked. -/
def relation : Question → String
  | atMost .. => "atMost"
  | add .. => "add"
  | lift .. => "lift"
  | liftList .. => "liftList"
  | instantiate .. => "instantiate"
  | instantiateList .. => "instantiateList"

/-- The question as an atom. -/
def input : Question → Atom
  | atMost m n | add m n => two (nat m) (nat n)
  | lift c k t => three (nat c) (nat k) (raw t)
  | liftList c k ts => three (nat c) (nat k) (args ts)
  | instantiate d r t => three (nat d) (raw r) (raw t)
  | instantiateList d r ts => three (nat d) (raw r) (args ts)

/-- **Its answers.** -/
def Answer : Question → Atom → Prop
  | atMost m n, y => m ≤ n ∧ y = unit
  | add m n, y => y = nat (m + n)
  | lift c k t, y => y = raw (liftBVars c k t)
  | liftList c k ts, y => y = args (ts.map (liftBVars c k))
  | instantiate d r t, y => y = raw (instantiateBVarAt d r t)
  | instantiateList d r ts, y => y = args (ts.map (instantiateBVarAt d r))

end Question

/-- A question that fits: one about written numbers and terms. -/
def Fits (relation : String) (input : Atom) : Prop := ∃ q : Question, q.relation = relation ∧ input = q.input

/-- A right answer. -/
def Right (relation : String) (input output : Atom) : Prop :=
  ∃ q : Question, q.relation = relation ∧ input = q.input ∧ q.Answer output

/-! ## Reading written numbers and terms -/

theorem nat_injective : Function.Injective nat := by
  intro m
  induction m with
  | zero => intro n same; cases n <;> simp_all [nat, form]
  | succ m ih =>
    intro n same
    cases n with
    | zero => simp [nat, form] at same
    | succ n =>
      simp only [nat, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at same
      rw [ih same]

theorem args_injective : ∀ {ts us : List Pattern}, args ts = args us → ts = us
  | [], [], _ => rfl
  | [], _ :: _, same => by simp [args, form] at same
  | _ :: _, [], same => by simp [args, form] at same
  | t :: ts, u :: us, same => by
      simp only [args, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at same
      rw [raw_injective same.1, args_injective same.2]

/-- **A question is known by its relation and its atom.** -/
theorem Question.unique {q r : Question} (related : q.relation = r.relation) (same : q.input = r.input) : q = r := by
  cases q <;> cases r <;> simp [Question.relation] at related <;>
    simp [Question.input, two, three, form] at same
  · rw [nat_injective same.1, nat_injective same.2]
  · rw [nat_injective same.1, nat_injective same.2]
  · rw [nat_injective same.1, nat_injective same.2.1, raw_injective same.2.2]
  · rw [nat_injective same.1, nat_injective same.2.1, args_injective same.2.2]
  · rw [nat_injective same.1, raw_injective same.2.1, raw_injective same.2.2]
  · rw [nat_injective same.1, raw_injective same.2.1, args_injective same.2.2]

/-! ## The clauses are right -/

/-- The questions of a clause on a fitting question, and that their answers make its own right. -/
def Asks (value : String → Atom) (answer : Prop) : List Goal → Prop
  | [] => answer
  | g :: goals => ∃ q : Question, q.relation = g.relation ∧ substitute value g.input = q.input ∧
      (q.Answer (substitute value g.output) → Asks value answer goals)

theorem asks_fits {value : String → Atom} {answer : Prop} : ∀ {goals : List Goal}, Asks value answer goals →
    (∀ i (inside : i < goals.length), (∀ j (earlier : j < i), Right goals[j].relation (substitute value goals[j].input)
      (substitute value goals[j].output)) → Fits goals[i].relation (substitute value goals[i].input)) ∧
    ((∀ g ∈ goals, Right g.relation (substitute value g.input) (substitute value g.output)) → answer)
  | [], holds => ⟨fun i inside => absurd inside (by simp), fun _ => holds⟩
  | g :: goals, ⟨q, related, same, rest⟩ => by
      have first : Right g.relation (substitute value g.input) (substitute value g.output) →
          q.Answer (substitute value g.output) := by
        rintro ⟨r, alike, input, answered⟩
        rwa [Question.unique (related.trans alike.symm) (same.symm.trans input)]
      refine ⟨fun i inside earlier => ?_, fun right => ?_⟩
      · cases i with
        | zero => exact ⟨q, related, same⟩
        | succ i =>
          exact (asks_fits (rest (first (earlier 0 (Nat.succ_pos i))))).1 i (by simpa using inside) fun j before =>
            earlier (j + 1) (Nat.succ_lt_succ before)
      · exact (asks_fits (rest (first (right g (by simp))))).2 fun h member => right h (by simp [member])

/-- A clause is right when on every question that fits it asks what it should. -/
theorem sound_of_asks {c : Clause} (asks : ∀ (value : String → Atom) (q : Question), q.relation = c.relation →
    substitute value c.input = q.input → Asks value (q.Answer (substitute value c.output)) c.goals) :
    Sound Fits Right c where
  asks value fits i inside earlier := by
    obtain ⟨q, related, same⟩ := fits
    exact (asks_fits (asks value q related same)).1 i inside earlier
  answers value fits right := by
    obtain ⟨q, related, same⟩ := fits
    exact ⟨q, related, same, (asks_fits (asks value q related same)).2 right⟩

section Clauses

attribute [local simp] clause substitute_expression v name zero succ unit two three form Question.input Question.relation
  Question.Answer nat raw args Asks liftBVars instantiateBVarAt Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map

theorem clauses_sound (number : ℕ → ℕ) : ∀ c ∈ clauses number, Sound Fits Right c := by
  simp only [clauses, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine sound_of_asks fun value q related same => ?_ <;>
    cases q <;> simp only [Question.relation, clause, String.reduceEq] at related
  · rename_i m n
    cases m <;> simp at same ⊢
  · rename_i m n
    cases m <;> cases n <;> simp at same
    rename_i m n
    exact ⟨.atMost m n, rfl, by simp [same], fun answer => by simpa using answer.1⟩
  · rename_i m n
    cases m <;> simp at same
    simp [same]
  · rename_i m n
    cases m <;> simp at same
    rename_i m
    exact ⟨.add m n, rfl, by simp [same], fun answer => by
      simp only [Question.Answer, v, name, EvaluationLocalWords.Frames.substitute_var] at answer
      simp [Asks, answer, Nat.succ_add]⟩
  · rename_i c k t
    cases t <;> simp at same
    rename_i i
    exact ⟨.atMost (i + 1) c, rfl, by simp [same], fun answer => by
      have below : ¬ i ≥ c := by simpa using answer.1
      simp [same, below]⟩
  -- the variable is at or beyond the cutoff
  · rename_i c k t
    cases t <;> simp at same
    rename_i i
    refine ⟨.atMost c i, rfl, by simp [same], fun answer => ⟨.add i k, rfl, by simp [same], fun sum => ?_⟩⟩
    have above : c ≤ i := by simpa using answer.1
    simp at sum
    simp [sum, above]
  · rename_i c k t
    cases t <;> simp at same
    simp [same]
  · rename_i c k t
    cases t <;> simp at same
    rename_i h ts
    refine ⟨.liftList c k ts, rfl, by simp [same], fun answer => ?_⟩
    simp at answer
    simp [same, answer]
  · rename_i c k t
    cases t <;> simp at same
    rename_i d b
    refine ⟨.lift (c + 1) k b, rfl, by simp [same], fun answer => ?_⟩
    simp at answer
    simp [same, answer]
  · rename_i c k t
    cases t <;> simp at same
    rename_i n ds b
    refine ⟨.add c n, rfl, by simp [same], fun sum => ?_⟩
    simp at sum
    refine ⟨.lift (c + n) k b, rfl, by simp [same, sum], fun answer => ?_⟩
    simp at answer
    simp [same, answer]
  · rename_i c k t
    cases t <;> simp at same
    rename_i b x
    refine ⟨.lift (c + 1) k b, rfl, by simp [same], fun first => ⟨.lift c k x, rfl, by simp [same], fun second => ?_⟩⟩
    simp at first second
    simp [first, second]
  · rename_i c k t
    cases t <;> simp at same
    rename_i kind ts rest
    refine ⟨.liftList c k ts, rfl, by simp [same], fun answer => ?_⟩
    simp at answer
    simp [same, answer]
  · rename_i c k ts
    cases ts <;> simp at same
    simp
  · rename_i c k ts
    cases ts <;> simp at same
    rename_i t ts
    refine ⟨.lift c k t, rfl, by simp [same], fun first => ⟨.liftList c k ts, rfl, by simp [same], fun second => ?_⟩⟩
    simp at first second
    simp [first, second]
  -- the variable is below the binder
  · rename_i d r t
    cases t <;> simp at same
    rename_i i
    refine ⟨.atMost (i + 1) d, rfl, by simp [same], fun answer => ?_⟩
    have below : i < d := by simpa using answer.1
    simp [same, below]
  -- it is the binder's
  · rename_i d r t
    cases t <;> simp at same
    rename_i i
    obtain rfl : d = i := nat_injective (same.1.symm.trans same.2.2)
    refine ⟨.lift 0 d r, rfl, by simp [same], fun answer => ?_⟩
    simp at answer
    simp [answer]
  -- it is beyond the binder
  · rename_i d r t
    cases t <;> simp at same
    rename_i i
    cases i <;> simp at same
    rename_i i
    refine ⟨.atMost d i, rfl, by simp [same], fun answer => ?_⟩
    have beyond : d ≤ i := by simpa using answer.1
    simp [same, show ¬ i + 1 < d by omega, show i + 1 ≠ d by omega]
  · rename_i d r t
    cases t <;> simp at same
    simp [same]
  · rename_i d r t
    cases t <;> simp at same
    rename_i h ts
    refine ⟨.instantiateList d r ts, rfl, by simp [same], fun answer => ?_⟩
    simp at answer
    simp [same, answer]
  · rename_i d r t
    cases t <;> simp at same
    rename_i x b
    refine ⟨.instantiate (d + 1) r b, rfl, by simp [same], fun answer => ?_⟩
    simp at answer
    simp [same, answer]
  · rename_i d r t
    cases t <;> simp at same
    rename_i n ds b
    refine ⟨.add d n, rfl, by simp [same], fun sum => ?_⟩
    simp at sum
    refine ⟨.instantiate (d + n) r b, rfl, by simp [same, sum], fun answer => ?_⟩
    simp at answer
    simp [same, answer]
  · rename_i d r t
    cases t <;> simp at same
    rename_i b x
    refine ⟨.instantiate (d + 1) r b, rfl, by simp [same], fun first =>
      ⟨.instantiate d r x, rfl, by simp [same], fun second => ?_⟩⟩
    simp at first second
    simp [first, second]
  · rename_i d r t
    cases t <;> simp at same
    rename_i kind ts rest
    refine ⟨.instantiateList d r ts, rfl, by simp [same], fun answer => ?_⟩
    simp at answer
    simp [same, answer]
  · rename_i d r ts
    cases ts <;> simp at same
    simp
  · rename_i d r ts
    cases ts <;> simp at same
    rename_i t ts
    refine ⟨.instantiate d r t, rfl, by simp [same], fun first =>
      ⟨.instantiateList d r ts, rfl, by simp [same], fun second => ?_⟩⟩
    simp at first second
    simp [first, second]

/-! ## Every question is answered -/

variable {number : ℕ → ℕ} {rules : List Rule} {start : Finset Atom}

/-- Once it is asked, a question gets an answer. -/
def Answers (rules : List Rule) (start : Finset Atom) (q : Question) (y : Atom) : Prop :=
  ask q.relation q.input ∈ store rules start → reply q.relation q.input y ∈ store rules start

/-- The values of the variables of a clause. -/
private def put (a b c d e f g : Atom) : String → Atom
  | "v0" => a | "v1" => b | "v2" => c | "v3" => d | "v4" => e | "v5" => f | _ => g

attribute [local simp] put

/-- A question that a clause matches is answered when those of the clause are. -/
theorem answers_of {c : Clause} (installed : ∀ r ∈ c.rules, r ∈ rules) (value : String → Atom) {q : Question} {y : Atom}
    (related : c.relation = q.relation) (input : substitute value c.input = q.input) (output : substitute value c.output = y)
    (goals : ∀ g ∈ c.goals, ∃ r : Question, g.relation = r.relation ∧ substitute value g.input = r.input ∧
      Answers rules start r (substitute value g.output)) : Answers rules start q y := by
  intro asked
  have := answered (start := start) installed value (by rw [related, input]; exact asked) fun g member askedGoal => by
    obtain ⟨r, relatedGoal, inputGoal, answers⟩ := goals g member
    rw [relatedGoal, inputGoal] at askedGoal ⊢
    exact answers askedGoal
  rwa [related, input, output] at this

section

variable (installed : ∀ c ∈ clauses number, ∀ r ∈ c.rules, r ∈ rules)
include installed

theorem installed_at (k : ℕ) (small : k < 25) : ∀ r ∈ ((clauses number)[k]'small).rules, r ∈ rules :=
  installed _ (List.getElem_mem small)

theorem answers_atMost : ∀ {m n : ℕ}, m ≤ n → Answers rules start (.atMost m n) unit
  | 0, n, _ => answers_of (installed_at installed 0 (by decide)) (put (nat n) zero zero zero zero zero zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by simp [clauses])
  | m + 1, 0, le => absurd le (by omega)
  | m + 1, n + 1, le => answers_of (installed_at installed 1 (by decide)) (put (nat m) (nat n) zero zero zero zero zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by
        simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
        exact ⟨.atMost m n, rfl, by simp, by simpa using answers_atMost (Nat.le_of_succ_le_succ le)⟩)

theorem answers_add : ∀ m n : ℕ, Answers rules start (.add m n) (nat (m + n))
  | 0, n => answers_of (installed_at installed 2 (by decide)) (put (nat n) zero zero zero zero zero zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by simp [clauses])
  | m + 1, n => answers_of (installed_at installed 3 (by decide)) (put (nat m) (nat n) (nat (m + n)) zero zero zero zero) rfl
      (by simp [clauses]) (by simp [clauses, Nat.succ_add]) (by
        simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
        exact ⟨.add m n, rfl, by simp, by simpa using answers_add m n⟩)

/-- Some terms are lifted when each is. -/
theorem answers_liftList : ∀ {ts : List Pattern}, (∀ t ∈ ts, ∀ c k, Answers rules start (.lift c k t) (raw (liftBVars c k t))) →
    ∀ c k, Answers rules start (.liftList c k ts) (args (ts.map (liftBVars c k)))
  | [], _, c, k => answers_of (installed_at installed 12 (by decide)) (put (nat c) (nat k) zero zero zero zero zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by simp [clauses])
  | t :: ts, each, c, k => answers_of (installed_at installed 13 (by decide))
      (put (nat c) (nat k) (raw t) (args ts) (raw (liftBVars c k t)) (args (ts.map (liftBVars c k))) zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by
        simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_cons, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨⟨.lift c k t, rfl, by simp, by simpa using each t (by simp) c k⟩,
          .liftList c k ts, rfl, by simp, by
            simpa using answers_liftList (fun u inside => each u (by simp [inside])) c k⟩)

/-- **Every term is lifted.** -/
theorem answers_lift (t : Pattern) : ∀ c k, Answers rules start (.lift c k t) (raw (liftBVars c k t)) := by
  induction t using Pattern.inductionOn with
  | hbvar i =>
    intro c k
    by_cases below : i < c
    · refine answers_of (installed_at installed 4 (by decide)) (put (nat c) (nat k) (nat i) zero zero zero zero) rfl (by simp [clauses])
        (by simp [clauses, show ¬ i ≥ c by omega]) ?_
      simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
      exact ⟨.atMost (i + 1) c, rfl, by simp, by simpa using answers_atMost installed (show i + 1 ≤ c from below)⟩
    · refine answers_of (installed_at installed 5 (by decide)) (put (nat c) (nat k) (nat i) (nat (i + k)) zero zero zero) rfl
        (by simp [clauses]) (by simp [clauses, show i ≥ c by omega]) ?_
      simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨.atMost c i, rfl, by simp, by simpa using answers_atMost installed (show c ≤ i by omega)⟩,
        .add i k, rfl, by simp, by simpa using answers_add installed i k⟩
  | hfvar x =>
    exact fun c k => answers_of (installed_at installed 6 (by decide)) (put (nat c) (nat k) (str x) zero zero zero zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by simp [clauses])
  | happly h ts each =>
    intro c k
    refine answers_of (installed_at installed 7 (by decide))
      (put (nat c) (nat k) (str h) (args ts) (args (ts.map (liftBVars c k))) zero zero) rfl (by simp [clauses]) (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
    exact ⟨.liftList c k ts, rfl, by simp, by simpa using answers_liftList installed each c k⟩
  | hlambda d b inner =>
    intro c k
    refine answers_of (installed_at installed 8 (by decide))
      (put (nat c) (nat k) (opt d) (raw b) (raw (liftBVars (c + 1) k b)) zero zero) rfl (by simp [clauses]) (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
    exact ⟨.lift (c + 1) k b, rfl, by simp, by simpa using inner (c + 1) k⟩
  | hmultiLambda n ds b inner =>
    intro c k
    refine answers_of (installed_at installed 9 (by decide))
      (put (nat c) (nat k) (nat n) (cells (ds.map str)) (raw b) (nat (c + n)) (raw (liftBVars (c + n) k b))) rfl
      (by simp [clauses]) (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨.add c n, rfl, by simp, by simpa using answers_add installed c n⟩,
      .lift (c + n) k b, rfl, by simp, by simpa using inner (c + n) k⟩
  | hsubst b x innerBody innerTerm =>
    intro c k
    refine answers_of (installed_at installed 10 (by decide))
      (put (nat c) (nat k) (raw b) (raw x) (raw (liftBVars (c + 1) k b)) (raw (liftBVars c k x)) zero) rfl
      (by simp [clauses]) (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨.lift (c + 1) k b, rfl, by simp, by simpa using innerBody (c + 1) k⟩,
      .lift c k x, rfl, by simp, by simpa using innerTerm c k⟩
  | hcollection kind ts rest each =>
    intro c k
    refine answers_of (installed_at installed 11 (by decide))
      (put (nat c) (nat k) (collection kind) (args ts) (opt rest) (args (ts.map (liftBVars c k))) zero) rfl
      (by simp [clauses]) (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
    exact ⟨.liftList c k ts, rfl, by simp, by simpa using answers_liftList installed each c k⟩

/-- Some terms are instantiated when each is. -/
theorem answers_instantiateList {r : Pattern} : ∀ {ts : List Pattern},
    (∀ t ∈ ts, ∀ d, Answers rules start (.instantiate d r t) (raw (instantiateBVarAt d r t))) →
      ∀ d, Answers rules start (.instantiateList d r ts) (args (ts.map (instantiateBVarAt d r)))
  | [], _, d => answers_of (installed_at installed 23 (by decide)) (put (nat d) (raw r) zero zero zero zero zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by simp [clauses])
  | t :: ts, each, d => answers_of (installed_at installed 24 (by decide))
      (put (nat d) (raw r) (raw t) (args ts) (raw (instantiateBVarAt d r t)) (args (ts.map (instantiateBVarAt d r))) zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by
        simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_cons, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨⟨.instantiate d r t, rfl, by simp, by simpa using each t (by simp) d⟩,
          .instantiateList d r ts, rfl, by simp, by
            simpa using answers_instantiateList (fun u inside => each u (by simp [inside])) d⟩)

/-- **Every term is instantiated.** -/
theorem answers_instantiate (r t : Pattern) :
    ∀ d, Answers rules start (.instantiate d r t) (raw (instantiateBVarAt d r t)) := by
  induction t using Pattern.inductionOn with
  | hbvar i =>
    intro d
    rcases Nat.lt_trichotomy i d with below | rfl | beyond
    · refine answers_of (installed_at installed 14 (by decide)) (put (nat d) (raw r) (nat i) zero zero zero zero) rfl (by simp [clauses])
        (by simp [clauses, below]) ?_
      simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
      exact ⟨.atMost (i + 1) d, rfl, by simp, by simpa using answers_atMost installed (show i + 1 ≤ d from below)⟩
    · refine answers_of (installed_at installed 15 (by decide)) (put (nat i) (raw r) (raw (liftBVars 0 i r)) zero zero zero zero) rfl
        (by simp [clauses]) (by simp [clauses]) ?_
      simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
      exact ⟨.lift 0 i r, rfl, by simp, by simpa using answers_lift installed r 0 i⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      refine answers_of (installed_at installed 16 (by decide)) (put (nat d) (raw r) (nat j) zero zero zero zero) rfl (by simp [clauses])
        (by simp [clauses, show ¬ j + 1 < d by omega, show j + 1 ≠ d by omega]) ?_
      simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
      exact ⟨.atMost d j, rfl, by simp, by simpa using answers_atMost installed (show d ≤ j by omega)⟩
  | hfvar x =>
    exact fun d => answers_of (installed_at installed 17 (by decide)) (put (nat d) (raw r) (str x) zero zero zero zero) rfl
      (by simp [clauses]) (by simp [clauses]) (by simp [clauses])
  | happly h ts each =>
    intro d
    refine answers_of (installed_at installed 18 (by decide))
      (put (nat d) (raw r) (str h) (args ts) (args (ts.map (instantiateBVarAt d r))) zero zero) rfl (by simp [clauses])
      (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
    exact ⟨.instantiateList d r ts, rfl, by simp, by simpa using answers_instantiateList installed each d⟩
  | hlambda x b inner =>
    intro d
    refine answers_of (installed_at installed 19 (by decide))
      (put (nat d) (raw r) (opt x) (raw b) (raw (instantiateBVarAt (d + 1) r b)) zero zero) rfl (by simp [clauses])
      (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
    exact ⟨.instantiate (d + 1) r b, rfl, by simp, by simpa using inner (d + 1)⟩
  | hmultiLambda n ds b inner =>
    intro d
    refine answers_of (installed_at installed 20 (by decide))
      (put (nat d) (raw r) (nat n) (cells (ds.map str)) (raw b) (nat (d + n)) (raw (instantiateBVarAt (d + n) r b))) rfl
      (by simp [clauses]) (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨.add d n, rfl, by simp, by simpa using answers_add installed d n⟩,
      .instantiate (d + n) r b, rfl, by simp, by simpa using inner (d + n)⟩
  | hsubst b x innerBody innerTerm =>
    intro d
    refine answers_of (installed_at installed 21 (by decide))
      (put (nat d) (raw r) (raw b) (raw x) (raw (instantiateBVarAt (d + 1) r b)) (raw (instantiateBVarAt d r x)) zero) rfl
      (by simp [clauses]) (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨.instantiate (d + 1) r b, rfl, by simp, by simpa using innerBody (d + 1)⟩,
      .instantiate d r x, rfl, by simp, by simpa using innerTerm d⟩
  | hcollection kind ts rest each =>
    intro d
    refine answers_of (installed_at installed 22 (by decide))
      (put (nat d) (raw r) (collection kind) (args ts) (opt rest) (args (ts.map (instantiateBVarAt d r))) zero) rfl
      (by simp [clauses]) (by simp [clauses]) ?_
    simp only [clauses, List.getElem_cons_succ, List.getElem_cons_zero, clause, List.forall_mem_singleton]
    exact ⟨.instantiateList d r ts, rfl, by simp, by simpa using answers_instantiateList installed each d⟩

end

end Clauses

end Mettapedia.GSLT.Compilation.ProgramText.Scope
