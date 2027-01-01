module

public import Mettapedia.Languages.MeTTa.HE.ModuleSpace
public import Mettapedia.Languages.MeTTa.SpaceTheory.Renaming
public import Mettapedia.Languages.ProcessCalculi.MORK.MatchSpec
public import Mathlib.Data.ENat.Lattice

/-!
# Modules of a nondeterministic equational language

A program is a list of equations `(= left right)`. A call is evaluated by evaluating its parts and
matching the result against every equation: each equation that fits gives answers, and a call that
fits none is itself the value. The head of a right side can be a variable, as in `($f $x)`; then
whatever the variable holds is called. Matching is one-way: a variable that occurs in the call is
matched like a constant. Binding forms such as `let` and `case`, `collapse`, state, and the
evaluation of quoted terms are not part of the model.

A module owns the names it defines. Its bodies may also write plain words that nothing in its scope
defines, such as the tag `box` in `(box 5)`. When the module is read, every name outside its scope
is *closed* (`Module.read`): it builds the term and is never looked up. Can the rest of a program
still change the answers of the module?

* `Program.answers_congr`: answers depend only on the equations that fit the calls that are made.
* `Module.noninterference_of_firstOrder`: if every head in the module is a written name, closing is
  enough. The program may define all names outside the scope, and the arguments are arbitrary.
* `Module.noninterference`: a module that calls variables has the same answers in every program that
  defines none of the words the module writes as data (`Module.words`) and none of the names in the
  arguments, as long as its patterns and operations do not take the head off an expression and its
  operations make no new names.
* `Program.answers_eq_of_reaches`: in general the answers depend on the equations for the names
  that a call reaches. The arguments may be functions of the program.

**Closing is not enough for a module that calls variables**
(`Controls.not_noninterference_of_closed`). With `(= (apply $f $x) ($f $x))` and
`(= (wrap $x) (apply box $x))` the word `box` is closed where it is written, but `apply` calls it:
a program that defines `box` changes the answer `(box 5)` of `(wrap 5)`. A pattern `($f $y)`, which
takes `box` off the term `(box 5)`, has the same effect (`Controls.not_noninterference_of_pattern`).
Without closed names, already `(= (wrap $x) (box $x))` fails
(`Controls.not_noninterference_of_open`).

An injective renaming of the names renames the answers (`Program.answers_rename`). Two copies of a
module at least double the answers of its equations (`Program.multiplicity_copies`), whereas a
program in which every module is linked once contains each of them, in whatever order they are
linked (`Program.Contains.of_parts`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ModuleNoninterference

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.MORK
  (Subst applySubst matchAtom MatchAtomRel matchAtom_iff)
open Atoms (literalHead definition?)

/-! ## Programs and their answers -/

/-- The right side of an equation. A name in evaluated position is a call, whether it stands alone
or at the head of an expression, and it carries a mark: a *closed* name is never looked up, it
builds the term. A head that is not a written name has no mark, and whatever it evaluates to is
called. -/
inductive Code where
  /-- A variable gives the value it holds, which is not evaluated again. One that holds nothing
  stays as it is. -/
  | var (x : String)
  | grounded (value : GroundedValue)
  /-- `(quote t)` gives `t` with the values of its variables filled in. -/
  | quote (term : Atom)
  /-- A name standing alone. -/
  | name (closed : Bool) (s : String)
  /-- An expression with a written name at its head. -/
  | call (closed : Bool) (s : String) (args : List Code)
  /-- An expression with a variable or a compound expression at its head. -/
  | apply (head : Code) (args : List Code)

structure Equation where
  left : Atom
  body : Code

abbrev Program := List Equation

/-- The built-in operations: the results of the calls they handle, `none` for all others. An
operation makes no calls itself; one that takes a function and calls it is written as equations. -/
abbrev Operations := Atom → Option (List Atom)

mutual
/-- The values of a body, with multiplicity, when its variables hold `σ` and calls have the
answers `answer`. -/
def Code.eval (answer : Atom → List Atom) (σ : Subst) : Code → List Atom
  | .var x => [(σ.lookup x).getD (.var x)]
  | .grounded value => [.grounded value]
  | .quote term => [applySubst σ term]
  | .name closed s => if closed then [.symbol s] else answer (.symbol s)
  | .call closed s args =>
      let built := (Code.evalAll answer σ args).map fun values => .expression (.symbol s :: values)
      if closed then built else built.flatMap answer
  | .apply head args =>
      (Code.eval answer σ head).flatMap fun f =>
        (Code.evalAll answer σ args).flatMap fun values => answer (.expression (f :: values))

/-- Every choice of one value for each argument. -/
def Code.evalAll (answer : Atom → List Atom) (σ : Subst) : List Code → List (List Atom)
  | [] => [[]]
  | first :: rest =>
      (Code.eval answer σ first).flatMap fun value =>
        (Code.evalAll answer σ rest).map (value :: ·)
end

/-- The equations that fit a call, each with the values that its variables take. -/
def Program.uses (P : Program) (c : Atom) : List (Subst × Code) :=
  P.filterMap fun e => (matchAtom [] e.left c).map fun σ => (σ, e.body)

/-- The answers to a call that need calls nested at most `n` deep, with multiplicity. A built-in
operation comes first. Otherwise every equation that fits the call gives answers, and a call that
fits no equation is itself the value. -/
def Program.answers (ops : Operations) (P : Program) : ℕ → Atom → List Atom
  | 0, _ => []
  | n + 1, c =>
      match ops c with
      | some results => results
      | none =>
          match P.uses c with
          | [] => [c]
          | use :: more => (use :: more).flatMap fun u => u.2.eval (P.answers ops n) u.1

mutual
/-- A body can have a value when its variables hold `σ`. -/
inductive Program.Evaluates (ops : Operations) (P : Program) : Subst → Code → Atom → Prop
  | var (σ : Subst) (x : String) :
      Program.Evaluates ops P σ (.var x) ((σ.lookup x).getD (.var x))
  | grounded (σ : Subst) (value : GroundedValue) :
      Program.Evaluates ops P σ (.grounded value) (.grounded value)
  | quote (σ : Subst) (term : Atom) :
      Program.Evaluates ops P σ (.quote term) (applySubst σ term)
  | closedName (σ : Subst) (s : String) :
      Program.Evaluates ops P σ (.name true s) (.symbol s)
  | openName {σ : Subst} {s : String} {v : Atom} :
      Program.Answers ops P (.symbol s) v → Program.Evaluates ops P σ (.name false s) v
  | closedCall {σ : Subst} {s : String} {args : List Code} {values : List Atom} :
      Program.EvaluatesAll ops P σ args values →
      Program.Evaluates ops P σ (.call true s args) (.expression (.symbol s :: values))
  | openCall {σ : Subst} {s : String} {args : List Code} {values : List Atom} {v : Atom} :
      Program.EvaluatesAll ops P σ args values →
      Program.Answers ops P (.expression (.symbol s :: values)) v →
      Program.Evaluates ops P σ (.call false s args) v
  | apply {σ : Subst} {head : Code} {args : List Code} {f : Atom} {values : List Atom} {v : Atom} :
      Program.Evaluates ops P σ head f → Program.EvaluatesAll ops P σ args values →
      Program.Answers ops P (.expression (f :: values)) v →
      Program.Evaluates ops P σ (.apply head args) v

/-- The arguments can have these values, one for each. -/
inductive Program.EvaluatesAll (ops : Operations) (P : Program) :
    Subst → List Code → List Atom → Prop
  | nil (σ : Subst) : Program.EvaluatesAll ops P σ [] []
  | cons {σ : Subst} {first : Code} {rest : List Code} {value : Atom} {values : List Atom} :
      Program.Evaluates ops P σ first value → Program.EvaluatesAll ops P σ rest values →
      Program.EvaluatesAll ops P σ (first :: rest) (value :: values)

/-- A call can have an answer. -/
inductive Program.Answers (ops : Operations) (P : Program) : Atom → Atom → Prop
  | operation {c v : Atom} {results : List Atom} :
      ops c = some results → v ∈ results → Program.Answers ops P c v
  | equation {c v : Atom} {e : Equation} {σ : Subst} :
      ops c = none → e ∈ P → matchAtom [] e.left c = some σ →
      Program.Evaluates ops P σ e.body v → Program.Answers ops P c v
  | value {c : Atom} :
      ops c = none → (∀ e ∈ P, matchAtom [] e.left c = none) → Program.Answers ops P c c
end

/-- How often a call has an answer: once for every way to reach it, `⊤` if there are infinitely
many. -/
noncomputable def Program.multiplicity (ops : Operations) (P : Program) (c v : Atom) : ℕ∞ :=
  ⨆ n, ((P.answers ops n c).count v : ℕ∞)

/-! ## The relation and the lists agree -/

section Agreement

variable {ops : Operations} {P : Program}

theorem Program.mem_uses {c : Atom} {σ : Subst} {body : Code} :
    (σ, body) ∈ P.uses c ↔ ∃ e ∈ P, matchAtom [] e.left c = some σ ∧ e.body = body := by
  simp [Program.uses]

theorem Program.uses_eq_nil {c : Atom} :
    P.uses c = [] ↔ ∀ e ∈ P, matchAtom [] e.left c = none := by
  simp [Program.uses, List.filterMap_eq_nil_iff]

theorem Program.answers_of_uses {c : Atom} (declined : ops c = none) (fits : P.uses c ≠ [])
    (n : ℕ) :
    P.answers ops (n + 1) c = (P.uses c).flatMap fun u => u.2.eval (P.answers ops n) u.1 := by
  obtain ⟨use, more, fitting⟩ := List.exists_cons_of_ne_nil fits
  simp only [Program.answers, declined, fitting]

/-- The three cases of a call. -/
theorem Program.mem_answers_succ {n : ℕ} {c v : Atom} :
    v ∈ P.answers ops (n + 1) c ↔
      (∃ results, ops c = some results ∧ v ∈ results) ∨
      (ops c = none ∧ ∃ u ∈ P.uses c, v ∈ u.2.eval (P.answers ops n) u.1) ∨
      (ops c = none ∧ P.uses c = [] ∧ v = c) := by
  cases handled : ops c with
  | some results => simp [Program.answers, handled]
  | none =>
    by_cases fits : P.uses c = []
    · simp [Program.answers, handled, fits]
    · simp [Program.answers_of_uses handled fits, fits, List.mem_flatMap]

mutual
theorem Code.eval_sublist {a b : Atom → List Atom} (le : ∀ c, (a c).Sublist (b c)) (σ : Subst) :
    ∀ body : Code, (body.eval a σ).Sublist (body.eval b σ)
  | .var _ | .grounded _ | .quote _ | .name true _ => .refl _
  | .name false s => le (.symbol s)
  | .call true _ args => (Code.evalAll_sublist le σ args).map _
  | .call false _ args =>
      (((Code.evalAll_sublist le σ args).map _).flatMap a).trans (.flatMap_right _ fun c _ => le c)
  | .apply head args =>
      ((Code.eval_sublist le σ head).flatMap _).trans <| .flatMap_right _ fun _ _ =>
        ((Code.evalAll_sublist le σ args).flatMap _).trans <| .flatMap_right _ fun _ _ => le _

theorem Code.evalAll_sublist {a b : Atom → List Atom} (le : ∀ c, (a c).Sublist (b c))
    (σ : Subst) : ∀ args : List Code, (Code.evalAll a σ args).Sublist (Code.evalAll b σ args)
  | [] => .refl _
  | first :: rest =>
      ((Code.eval_sublist le σ first).flatMap _).trans <| .flatMap_right _ fun _ _ =>
        (Code.evalAll_sublist le σ rest).map _
end

/-- More depth only adds answers. -/
theorem Program.answers_sublist {n m : ℕ} (le : n ≤ m) (c : Atom) :
    (P.answers ops n c).Sublist (P.answers ops m c) := by
  have step : ∀ n c, (P.answers ops n c).Sublist (P.answers ops (n + 1) c) := by
    intro n
    induction n with
    | zero => exact fun c => List.nil_sublist _
    | succ n deeper =>
      intro c
      rw [Program.answers, Program.answers]
      cases ops c with
      | some results => exact .refl _
      | none =>
        cases P.uses c with
        | nil => exact .refl _
        | cons use more => exact .flatMap_right _ fun u _ => Code.eval_sublist deeper u.1 u.2
  induction le with
  | refl => exact .refl _
  | step _ earlier => exact earlier.trans (step _ c)

mutual
theorem Code.eval_sound {answer : Atom → List Atom}
    (sound : ∀ c, ∀ v ∈ answer c, P.Answers ops c v) (σ : Subst) :
    ∀ body : Code, ∀ v ∈ body.eval answer σ, P.Evaluates ops σ body v
  | .var _ | .grounded _ | .quote _ | .name _ _ => by grind [Code.eval, Program.Evaluates]
  | .call _ _ args => by
      have := Code.evalAll_sound sound σ args
      grind [Code.eval, Program.Evaluates]
  | .apply head args => by
      have := Code.eval_sound sound σ head
      have := Code.evalAll_sound sound σ args
      grind [Code.eval, Program.Evaluates]

theorem Code.evalAll_sound {answer : Atom → List Atom}
    (sound : ∀ c, ∀ v ∈ answer c, P.Answers ops c v) (σ : Subst) :
    ∀ args : List Code, ∀ values ∈ Code.evalAll answer σ args, P.EvaluatesAll ops σ args values
  | [] => by grind [Code.evalAll, Program.EvaluatesAll]
  | first :: rest => by
      have := Code.eval_sound sound σ first
      have := Code.evalAll_sound sound σ rest
      grind [Code.evalAll, Program.EvaluatesAll]
end

theorem Program.answers_sound (n : ℕ) : ∀ c, ∀ v ∈ P.answers ops n c, P.Answers ops c v := by
  induction n with
  | zero => simp [Program.answers]
  | succ n deeper =>
    intro c v found
    rcases Program.mem_answers_succ.mp found with ⟨results, handled, found⟩ |
      ⟨declined, ⟨σ, body⟩, fits, found⟩ | ⟨declined, unfit, rfl⟩
    · exact .operation handled found
    · obtain ⟨e, member, matched, rfl⟩ := Program.mem_uses.mp fits
      exact .equation declined member matched (Code.eval_sound deeper σ _ v found)
    · exact .value declined (Program.uses_eq_nil.mp unfit)

/-- The answers of the relation are those found at some depth. -/
theorem Program.answers_iff {c v : Atom} :
    P.Answers ops c v ↔ ∃ n, v ∈ P.answers ops n c := by
  refine ⟨fun derivation => ?_, fun ⟨n, found⟩ => Program.answers_sound n c v found⟩
  have eval {n m : ℕ} {σ : Subst} {v : Atom} (le : n ≤ m) (body : Code)
      (found : v ∈ body.eval (P.answers ops n) σ) : v ∈ body.eval (P.answers ops m) σ :=
    (Code.eval_sublist (Program.answers_sublist le) σ body).subset found
  have all {n m : ℕ} {σ : Subst} {values : List Atom} (le : n ≤ m) (args : List Code)
      (found : values ∈ Code.evalAll (P.answers ops n) σ args) :
      values ∈ Code.evalAll (P.answers ops m) σ args :=
    (Code.evalAll_sublist (Program.answers_sublist le) σ args).subset found
  have call {n m : ℕ} {c v : Atom} (le : n ≤ m) (found : v ∈ P.answers ops n c) :
      v ∈ P.answers ops m c := (Program.answers_sublist le c).subset found
  refine Program.Answers.rec
    (motive_1 := fun σ body v _ => ∃ n, v ∈ body.eval (P.answers ops n) σ)
    (motive_2 := fun σ args values _ => ∃ n, values ∈ Code.evalAll (P.answers ops n) σ args)
    (motive_3 := fun c v _ => ∃ n, v ∈ P.answers ops n c)
    ?var ?grounded ?quote ?closedName ?openName ?closedCall ?openCall ?apply ?nil ?cons
    ?operation ?equation ?value derivation
  case var | grounded | quote | closedName => exact fun _ _ => ⟨0, List.mem_singleton_self _⟩
  case openName => exact fun _ found => found
  case closedCall => exact fun _ ⟨n, chosen⟩ => ⟨n, List.mem_map_of_mem chosen⟩
  case openCall =>
    exact fun _ _ ⟨n, chosen⟩ ⟨m, found⟩ => ⟨max n m, List.mem_flatMap.mpr
      ⟨_, List.mem_map_of_mem (all (le_max_left _ _) _ chosen), call (le_max_right _ _) found⟩⟩
  case apply =>
    exact fun _ _ _ ⟨k, first⟩ ⟨n, chosen⟩ ⟨m, found⟩ => ⟨max k (max n m), List.mem_flatMap.mpr
      ⟨_, eval (by omega) _ first, List.mem_flatMap.mpr
        ⟨_, all (by omega) _ chosen, call (by omega) found⟩⟩⟩
  case nil => exact fun _ => ⟨0, List.mem_singleton_self _⟩
  case cons =>
    exact fun _ _ ⟨n, head⟩ ⟨m, tail⟩ => ⟨max n m, List.mem_flatMap.mpr
      ⟨_, eval (le_max_left _ _) _ head, List.mem_map_of_mem (all (le_max_right _ _) _ tail)⟩⟩
  case operation =>
    exact fun handled found => ⟨1, Program.mem_answers_succ.mpr (.inl ⟨_, handled, found⟩)⟩
  case equation =>
    exact fun declined member matched _ ⟨n, found⟩ => ⟨n + 1, Program.mem_answers_succ.mpr
      (.inr (.inl ⟨declined, _, Program.mem_uses.mpr ⟨_, member, matched, rfl⟩, found⟩))⟩
  case value =>
    exact fun declined unfit => ⟨1, Program.mem_answers_succ.mpr
      (.inr (.inr ⟨declined, Program.uses_eq_nil.mpr unfit, rfl⟩))⟩

theorem Program.multiplicity_ne_zero {c v : Atom} :
    P.multiplicity ops c v ≠ 0 ↔ P.Answers ops c v := by
  simp [Program.multiplicity, Program.answers_iff, List.count_eq_zero]

/-- Once more depth adds no answers, the multiplicities can be read off. -/
theorem Program.multiplicity_of_stable {c : Atom} {answers : List Atom} (k : ℕ)
    (stable : ∀ n, P.answers ops (n + k) c = answers) (v : Atom) :
    P.multiplicity ops c v = answers.count v := by
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le (0 + k) (by rw [stable]))
  have more := (Program.answers_sublist (ops := ops) (P := P) (Nat.le_add_right n k) c).count_le v
  rw [stable] at more
  exact_mod_cast more

/-- Equal answers at every depth are equal answers in both readings. -/
theorem Program.same_of_answers_eq {Q : Program} {c : Atom}
    (same : ∀ n, P.answers ops n c = Q.answers ops n c) (v : Atom) :
    (P.Answers ops c v ↔ Q.Answers ops c v) ∧ P.multiplicity ops c v = Q.multiplicity ops c v := by
  simp only [Program.answers_iff, Program.multiplicity, same, and_self]

end Agreement

/-! ## The answers depend only on the calls that are made -/

mutual
/-- The calls that evaluating a body can make. Those of every argument count, also when an earlier
argument has no value. -/
def Code.calls (answer : Atom → List Atom) (σ : Subst) : Code → List Atom
  | .var _ | .grounded _ | .quote _ => []
  | .name closed s => if closed then [] else [.symbol s]
  | .call closed s args =>
      Code.callsAll answer σ args ++
        if closed then [] else
          (Code.evalAll answer σ args).map fun values => .expression (.symbol s :: values)
  | .apply head args =>
      Code.calls answer σ head ++ (Code.callsAll answer σ args ++
        (Code.eval answer σ head).flatMap fun f =>
          (Code.evalAll answer σ args).map fun values => .expression (f :: values))

/-- The calls that evaluating the arguments can make. -/
def Code.callsAll (answer : Atom → List Atom) (σ : Subst) : List Code → List Atom
  | [] => []
  | first :: rest => Code.calls answer σ first ++ Code.callsAll answer σ rest
end

/-- The calls made in answering a call, itself included, down to `n` nested calls. -/
def Program.callsMade (ops : Operations) (P : Program) : ℕ → Atom → List Atom
  | 0, _ => []
  | n + 1, c => c ::
      match ops c with
      | some _ => []
      | none => (P.uses c).flatMap fun u =>
          (u.2.calls (P.answers ops n) u.1).flatMap (P.callsMade ops n)

section Congruence

variable {ops : Operations} {P : Program}

mutual
theorem Code.eval_congr {a b : Atom → List Atom} {σ : Subst} :
    ∀ body : Code, (∀ c ∈ body.calls a σ, b c = a c) → body.eval b σ = body.eval a σ
  | .var _ | .grounded _ | .quote _ | .name _ _ => by grind [Code.eval, Code.calls]
  | .call closed s args => fun same => by
      have parts := Code.evalAll_congr (a := a) (b := b) (σ := σ) args fun c made =>
        same c (List.mem_append_left _ made)
      cases closed with
      | true => simp [Code.eval, parts]
      | false =>
        simp only [Code.eval, parts]
        exact List.flatMap_congr fun c built => same c (List.mem_append_right _ built)
  | .apply head args => fun same => by
      simp only [Code.calls, List.mem_append] at same
      simp only [Code.eval, Code.eval_congr head fun c made => same c (.inl made),
        Code.evalAll_congr args fun c made => same c (.inr (.inl made))]
      refine List.flatMap_congr fun f first => List.flatMap_congr fun values chosen => ?_
      exact same _ (.inr (.inr (List.mem_flatMap.mpr ⟨f, first, List.mem_map_of_mem chosen⟩)))

theorem Code.evalAll_congr {a b : Atom → List Atom} {σ : Subst} :
    ∀ args : List Code, (∀ c ∈ Code.callsAll a σ args, b c = a c) →
      Code.evalAll b σ args = Code.evalAll a σ args
  | [] => fun _ => rfl
  | first :: rest => fun same => by
      simp only [Code.callsAll, List.mem_append] at same
      simp only [Code.evalAll, Code.eval_congr first fun c made => same c (.inl made),
        Code.evalAll_congr rest fun c made => same c (.inr made)]
end

/-- If the same equations of `Q` as of `P` fit every call that `P` makes, then `Q` gives the answers
of `P`, whatever else is in `Q`. -/
theorem Program.answers_congr {Q : Program} {n : ℕ} {c : Atom}
    (same : ∀ made ∈ P.callsMade ops n c, ops made = none → Q.uses made = P.uses made) :
    Q.answers ops n c = P.answers ops n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n deeper =>
    simp only [Program.callsMade, List.mem_cons] at same
    rw [Program.answers, Program.answers]
    cases handled : ops c with
    | some results => rfl
    | none =>
      have here := same c (.inl rfl) handled
      simp only [handled, here] at same ⊢
      cases fitting : P.uses c with
      | nil => rfl
      | cons use more =>
        refine List.flatMap_congr fun u fits => Code.eval_congr u.2 fun inner made => deeper ?_
        exact fun nested reached => same nested (.inr (List.mem_flatMap.mpr
          ⟨u, fitting ▸ fits, List.mem_flatMap.mpr ⟨inner, made, reached⟩⟩))

/-- A property that is handed on from a call to the calls in the bodies that fit it holds for all
calls made. -/
theorem Program.forall_callsMade {holds : Atom → Prop}
    (step : ∀ n c, holds c → ∀ u ∈ P.uses c,
      ∀ made ∈ u.2.calls (P.answers ops n) u.1, holds made)
    (n : ℕ) {c : Atom} (first : holds c) : ∀ made ∈ P.callsMade ops n c, holds made := by
  induction n generalizing c with
  | zero => exact fun _ no => nomatch no
  | succ n deeper =>
    intro made reached
    rcases List.mem_cons.mp reached with rfl | reached
    · exact first
    · cases handled : ops c with
      | some results => simp [handled] at reached
      | none =>
        simp only [handled] at reached
        obtain ⟨u, fits, nested⟩ := List.mem_flatMap.mp reached
        obtain ⟨inner, next, last⟩ := List.mem_flatMap.mp nested
        exact deeper (step n c first u fits inner next) made last

end Congruence

/-! ## The names that equations define -/

/-- The name an equation defines, at the root of its left side: `f` for `(= f _)` and for
`(= (f _ _) _)`. A left side with a variable or a compound expression at its root defines none. -/
def Equation.defines (e : Equation) : Option String := literalHead e.left

/-- The equations that define a name, in order. -/
def Program.equationsFor (P : Program) (s : String) : Program :=
  P.filter fun e => e.defines = some s

def Program.DefinesName (P : Program) (s : String) : Prop := ∃ e ∈ P, e.defines = some s

/-- Every equation defines a name. One with a variable at its root would fit the calls of every
module. -/
def Program.Named (P : Program) : Prop := ∀ e ∈ P, ∃ s, e.defines = some s

section Heads

variable {P Q : Program} {c : Atom} {s : String}

theorem Program.equationsFor_eq_nil : P.equationsFor s = [] ↔ ¬ P.DefinesName s := by
  simp [Program.equationsFor, Program.DefinesName, List.filter_eq_nil_iff]

theorem Program.definesName_append :
    Program.DefinesName (P ++ Q) s ↔ P.DefinesName s ∨ Q.DefinesName s := by
  simp [Program.DefinesName, or_and_right, exists_or]

/-- An equation that defines a name fits only calls with that name at their root. -/
theorem literalHead_of_match {σ σ' : Subst} {pattern : Atom}
    (fits : MatchAtomRel σ pattern c σ') (head : literalHead pattern = some s) :
    literalHead c = some s := by
  cases fits with
  | var_fresh | var_bound => simp [literalHead, Atoms.applicationHead] at head
  | symbol | grounded | expr_nil => exact head
  | expr_cons first _ =>
    cases first <;> simp_all [literalHead, Atoms.applicationHead]

/-- Use one subsequence so that named and unnamed equations keep
their interleaving. The head is read from the value of the call. -/
def Program.forCall (P : Program) (c : Atom) : Program :=
  P.filter fun e => e.defines = none ∨ e.defines = literalHead c

/-- All matches, with their substitutions, including repeated uses.
The program may mix variable, literal and computed heads. -/
theorem Program.uses_forCall (P : Program) (c : Atom) :
    (P.forCall c).uses c = P.uses c := by
  rw [Program.uses, Program.uses, Program.forCall, List.filterMap_filter]
  refine List.filterMap_congr fun e _ => ?_
  cases fits : matchAtom [] e.left c with
  | none => simp
  | some σ =>
    cases key : e.defines with
    | none => simp
    | some name => simp [literalHead_of_match (matchAtom_iff.mp fits) key]

/-- At a grounded operator only unnamed patterns can contribute. -/
theorem Program.uses_grounded (P : Program) (v : GroundedValue) (args : List Atom) :
    let call := Atom.expression (.grounded v :: args)
    Program.uses (P.filter fun e => e.defines = none) call = P.uses call := by
  simpa [Program.forCall, literalHead, Atoms.applicationHead] using
    P.uses_forCall (.expression (.grounded v :: args))

/-- The selected subsequences need agree only on reached, non-builtin calls.
A change farther down a computed application can therefore matter. -/
theorem Program.answers_of_forCall {ops : Operations} {n : ℕ}
    (same : ∀ made ∈ P.callsMade ops n c, ops made = none → Q.forCall made = P.forCall made) :
    Q.answers ops n c = P.answers ops n c := by
  refine Program.answers_congr fun made reached ordinary => ?_
  rw [← Q.uses_forCall made, same made reached ordinary, P.uses_forCall]

theorem Program.Named.defines_of_fits (named : P.Named) {e : Equation} (member : e ∈ P) {σ : Subst}
    (fits : matchAtom [] e.left c = some σ) : e.defines = literalHead c := by
  obtain ⟨t, defines⟩ := named e member
  rw [defines, literalHead_of_match (matchAtom_iff.mp fits) defines]

theorem Program.uses_equationsFor (named : P.Named) (head : literalHead c = some s) :
    (P.equationsFor s).uses c = P.uses c := by
  rw [Program.uses, Program.uses, Program.equationsFor, List.filterMap_filter]
  refine List.filterMap_congr fun e member => ?_
  cases fits : matchAtom [] e.left c with
  | none => simp
  | some σ => simp [named.defines_of_fits member fits, head]

theorem Program.uses_eq_nil_of_no_head (named : P.Named) (head : literalHead c = none) :
    P.uses c = [] := by
  refine Program.uses_eq_nil.mpr fun e member => ?_
  cases fits : matchAtom [] e.left c with
  | none => rfl
  | some σ =>
    obtain ⟨t, defines⟩ := named e member
    exact absurd ((named.defines_of_fits member fits).symm.trans defines) (by simp [head])

/-- Which equations fit a call depends only on the equations for the name at its root. -/
theorem Program.uses_eq (namedP : P.Named) (namedQ : Q.Named)
    (same : ∀ s, literalHead c = some s → Q.equationsFor s = P.equationsFor s) :
    Q.uses c = P.uses c := by
  cases head : literalHead c with
  | none =>
    rw [Program.uses_eq_nil_of_no_head namedP head, Program.uses_eq_nil_of_no_head namedQ head]
  | some s =>
    rw [← Program.uses_equationsFor namedP head, ← Program.uses_equationsFor namedQ head,
      same s head]

end Heads

/-! ## The names in a term -/

mutual
/-- The names in a term. With `heads := false` a name at the head of an expression is left out: a
body can call it only after a pattern or an operation has taken it off the expression. -/
def names (heads : Bool) : Atom → List String
  | .symbol s => [s]
  | .var _ | .grounded _ | .expression [] => []
  | .expression (.symbol s :: rest) => (if heads then [s] else []) ++ namesAll heads rest
  | .expression (first :: rest) => names heads first ++ namesAll heads rest

def namesAll (heads : Bool) : List Atom → List String
  | [] => []
  | first :: rest => names heads first ++ namesAll heads rest
end

mutual
/-- No expression inside the pattern has a variable at its head, so that matching never takes the
head off an expression. -/
def fixedHeads : Atom → Bool
  | .symbol _ | .var _ | .grounded _ | .expression [] => true
  | .expression (.var _ :: _) => false
  | .expression (first :: rest) => fixedHeads first && fixedHeadsAll rest

def fixedHeadsAll : List Atom → Bool
  | [] => true
  | first :: rest => fixedHeads first && fixedHeadsAll rest
end

section Names

variable {heads : Bool} {S : Set String}

/-- The names of an expression are those of its parts, except that a name at its head counts only
with `heads := true`. -/
theorem mem_names_expression {s : String} {first : Atom} {rest : List Atom} :
    s ∈ names heads (.expression (first :: rest)) ↔
      (s ∈ names heads first ∧ (heads = true ∨ ∀ t, first ≠ .symbol t)) ∨
        s ∈ namesAll heads rest := by
  cases first <;> cases heads <;> simp [names]

theorem names_subset_all : ∀ (a : Atom) (s : String), s ∈ names heads a → s ∈ names true a
  | .symbol _, _, h => h
  | .expression (first :: rest), s, h => by
      rcases mem_names_expression.mp h with ⟨inHead, _⟩ | inTail
      · exact mem_names_expression.mpr (.inl ⟨names_subset_all first s inHead, .inl rfl⟩)
      · exact mem_names_expression.mpr (.inr (list rest s inTail))
where
  list : ∀ (terms : List Atom) (s : String), s ∈ namesAll heads terms → s ∈ namesAll true terms
    | first :: rest, s, h => (List.mem_append.mp h).elim
        (fun h => List.mem_append_left _ (names_subset_all first s h))
        (fun h => List.mem_append_right _ (list rest s h))

theorem names_applySubst {σ : Subst} (known : ∀ b ∈ σ, ∀ s ∈ names heads b.2, s ∈ S) :
    ∀ t : Atom, (∀ s ∈ names heads t, s ∈ S) → ∀ s ∈ names heads (applySubst σ t), s ∈ S
  | .symbol _, inS => inS
  | .grounded _, inS => inS
  | .var x, inS => by
      cases found : σ.lookup x with
      | none => simpa only [applySubst, found, Option.getD_none] using inS
      | some a =>
        obtain ⟨b, member, rfl⟩ := Option.map_eq_some_iff.mp found
        simpa only [applySubst, found, Option.getD_some]
          using known b (List.mem_of_find?_eq_some member)
  | .expression [], inS => inS
  | .expression (first :: rest), inS => by
      intro s present
      simp only [applySubst, applySubst.applySubstList] at present
      have tail : ∀ s ∈ namesAll heads rest, s ∈ S := fun s h =>
        inS s (mem_names_expression.mpr (.inr h))
      rcases mem_names_expression.mp present with ⟨inHead, counted⟩ | inTail
      · by_cases symbol : ∃ t, first = .symbol t
        · obtain ⟨t, rfl⟩ := symbol
          refine inS s (mem_names_expression.mpr (.inl ⟨inHead, ?_⟩))
          exact counted.imp_right fun differs => absurd rfl (differs t)
        · refine names_applySubst known first (fun s h => ?_) s inHead
          exact inS s (mem_names_expression.mpr (.inl ⟨h, .inr fun t same => symbol ⟨t, same⟩⟩))
      · exact namesAll_applySubstList rest tail s inTail
where
  namesAll_applySubstList : ∀ terms : List Atom, (∀ s ∈ namesAll heads terms, s ∈ S) →
      ∀ s ∈ namesAll heads (applySubst.applySubstList σ terms), s ∈ S
    | [], inS => inS
    | first :: rest, inS => by
        intro s present
        simp only [applySubst.applySubstList, namesAll, List.mem_append] at present inS
        rcases present with inFirst | inRest
        · exact names_applySubst known first (fun s h => inS s (.inl h)) s inFirst
        · exact namesAll_applySubstList rest (fun s h => inS s (.inr h)) s inRest

theorem fixedHeads_expression {first : Atom} {rest : List Atom}
    (fixed : fixedHeads (.expression (first :: rest)) = true) :
    (∀ x, first ≠ .var x) ∧ fixedHeads first = true ∧ fixedHeadsAll rest = true := by
  cases first <;> simp_all [fixedHeads]

/-- The variables of a pattern take only names of the call. A pattern with a variable at the head
of an expression can also take a head. -/
theorem names_of_match {σ σ' : Subst} {pattern c : Atom} (fits : MatchAtomRel σ pattern c σ')
    (fixed : heads = true ∨ fixedHeads pattern = true)
    (known : ∀ b ∈ σ, ∀ s ∈ names heads b.2, s ∈ S) (inS : ∀ s ∈ names heads c, s ∈ S) :
    ∀ b ∈ σ', ∀ s ∈ names heads b.2, s ∈ S := by
  -- An expression is matched part by part, so the claim is needed for a tail of its parts as well.
  have both : ((heads = true ∨ fixedHeads pattern = true) → (∀ s ∈ names heads c, s ∈ S) →
        ∀ b ∈ σ', ∀ s ∈ names heads b.2, s ∈ S) ∧
      ∀ ps cs, pattern = .expression ps → c = .expression cs →
        (heads = true ∨ fixedHeadsAll ps = true) → (∀ s ∈ namesAll heads cs, s ∈ S) →
        ∀ b ∈ σ', ∀ s ∈ names heads b.2, s ∈ S := by
    clear fixed inS
    induction fits with
    | var_fresh _ =>
      refine ⟨fun _ inS b member => ?_, fun _ _ no => nomatch no⟩
      rcases List.mem_cons.mp member with rfl | old
      · exact inS
      · exact known b old
    | var_bound _ | symbol | grounded => exact ⟨fun _ _ => known, fun _ _ no => nomatch no⟩
    | expr_nil => exact ⟨fun _ _ => known, fun _ _ _ _ _ _ => known⟩
    | @expr_cons σ σ₁ σ₂ p c ps cs first _ headFits tailFits =>
      constructor
      · intro fixed inS
        have rest : ∀ s ∈ namesAll heads cs, s ∈ S := fun s h =>
          inS s (mem_names_expression.mpr (.inr h))
        have taken : ∀ b ∈ σ₁, ∀ s ∈ names heads b.2, s ∈ S := by
          by_cases literal : heads = false ∧ ∃ t, c = .symbol t
          · obtain ⟨rfl, t, rfl⟩ := literal
            have rigid := fixedHeads_expression (fixed.resolve_left (by simp))
            cases first with
            | var_fresh _ | var_bound _ => exact absurd rfl (rigid.1 _)
            | symbol => exact known
          · refine (headFits known).1 (fixed.imp_right fun h => (fixedHeads_expression h).2.1)
              fun s h => inS s (mem_names_expression.mpr (.inl ⟨h, ?_⟩))
            cases heads
            · exact .inr fun t same => literal ⟨rfl, t, same⟩
            · exact .inl rfl
        exact (tailFits taken).2 ps cs rfl rfl
          (fixed.imp_right fun h => (fixedHeads_expression h).2.2) rest
      · rintro _ _ ⟨⟩ ⟨⟩ fixed inS
        simp only [namesAll, List.mem_append] at inS
        simp only [fixedHeadsAll, Bool.and_eq_true] at fixed
        exact (tailFits ((headFits known).1 (fixed.imp_right And.left) fun s h => inS s (.inl h))).2
          ps cs rfl rfl (fixed.imp_right And.right) fun s h => inS s (.inr h)
  exact both.1 fixed inS

end Names

/-! ## The names in a body -/

mutual
/-- The names that a body writes open: evaluating them looks up equations. -/
def Code.openNames : Code → List String
  | .var _ | .grounded _ | .quote _ => []
  | .name closed s => if closed then [] else [s]
  | .call closed s args => (if closed then [] else [s]) ++ Code.openNamesAll args
  | .apply head args => Code.openNames head ++ Code.openNamesAll args

def Code.openNamesAll : List Code → List String
  | [] => []
  | first :: rest => Code.openNames first ++ Code.openNamesAll rest
end

mutual
/-- The names that a body writes as data: those of its quotations and the closed ones. With
`heads := false` the names at the head of an expression are left out. -/
def Code.dataNames (heads : Bool) : Code → List String
  | .var _ | .grounded _ => []
  | .quote term => names heads term
  | .name closed s => if closed then [s] else []
  | .call closed s args => (if closed && heads then [s] else []) ++ Code.dataNamesAll heads args
  | .apply head args => Code.dataNames heads head ++ Code.dataNamesAll heads args

def Code.dataNamesAll (heads : Bool) : List Code → List String
  | [] => []
  | first :: rest => Code.dataNames heads first ++ Code.dataNamesAll heads rest
end

mutual
/-- Every head in the body is a written name. -/
def Code.firstOrder : Code → Bool
  | .var _ | .grounded _ | .quote _ | .name _ _ => true
  | .call _ _ args => Code.firstOrderAll args
  | .apply _ _ => false

def Code.firstOrderAll : List Code → Bool
  | [] => true
  | first :: rest => Code.firstOrder first && Code.firstOrderAll rest
end

section Bodies

mutual
/-- A first-order body calls only names that it writes open. -/
theorem Code.head_of_calls {answer : Atom → List Atom} {σ : Subst} :
    ∀ body : Code, body.firstOrder = true → ∀ c ∈ body.calls answer σ,
      ∃ s ∈ body.openNames, literalHead c = some s
  | .var _ | .grounded _ | .quote _ => fun _ _ made => nomatch made
  | .name closed s => by cases closed <;> simp [Code.calls, Code.openNames, literalHead]
  | .call closed s args => fun first c made => by
      rcases List.mem_append.mp made with inner | outer
      · obtain ⟨t, written, head⟩ := Code.head_of_callsAll args first c inner
        exact ⟨t, List.mem_append_right _ written, head⟩
      · cases closed with
        | true => exact nomatch outer
        | false =>
          obtain ⟨values, _, rfl⟩ := List.mem_map.mp outer
          exact ⟨s, List.mem_append_left _ (List.mem_singleton_self s), rfl⟩
  | .apply _ _ => fun first => nomatch first

theorem Code.head_of_callsAll {answer : Atom → List Atom} {σ : Subst} :
    ∀ args : List Code, Code.firstOrderAll args = true → ∀ c ∈ Code.callsAll answer σ args,
      ∃ s ∈ Code.openNamesAll args, literalHead c = some s
  | [] => fun _ _ made => nomatch made
  | first :: rest => by
      have := Code.head_of_calls (answer := answer) (σ := σ) first
      have := Code.head_of_callsAll (answer := answer) (σ := σ) rest
      grind [Code.callsAll, Code.openNamesAll, Code.firstOrderAll]
end

variable {heads : Bool} {S : Set String}

/-- A call all of whose names lie in `S`, the one at its root included. -/
def CallIn (S : Set String) (heads : Bool) (c : Atom) : Prop :=
  (∀ s, literalHead c = some s → s ∈ S) ∧ ∀ s ∈ names heads c, s ∈ S

theorem CallIn.of_parts {f : Atom} {args : List Atom} (head : ∀ s ∈ names heads f, s ∈ S)
    (tail : ∀ s ∈ namesAll heads args, s ∈ S) : CallIn S heads (.expression (f :: args)) := by
  refine ⟨fun s root => ?_, fun s h => (mem_names_expression.mp h).elim (head s ·.1) (tail s)⟩
  cases f with
  | symbol t => exact head s (List.mem_singleton.mpr (Option.some.inj root).symm)
  | _ => exact nomatch root

mutual
/-- If a body and the values of its variables have only names of `S`, so have the calls it makes and
its values. -/
theorem Code.names_of_eval {answer : Atom → List Atom} {σ : Subst}
    (answers : ∀ c, CallIn S heads c → ∀ v ∈ answer c, ∀ s ∈ names heads v, s ∈ S)
    (known : ∀ b ∈ σ, ∀ s ∈ names heads b.2, s ∈ S) :
    ∀ body : Code, (∀ s ∈ body.openNames, s ∈ S) → (∀ s ∈ body.dataNames heads, s ∈ S) →
      (∀ v ∈ body.eval answer σ, ∀ s ∈ names heads v, s ∈ S) ∧
        ∀ c ∈ body.calls answer σ, CallIn S heads c
  | .var x => by
      have := names_applySubst known (.var x)
      grind [Code.eval, Code.calls, names, applySubst]
  | .quote term => by
      have := names_applySubst known term
      grind [Code.eval, Code.calls, Code.dataNames]
  | .grounded _ => by grind [Code.eval, Code.calls, names]
  | .name closed s => by
      have : names heads (.symbol s) = [s] := rfl
      cases closed <;>
        grind [Code.eval, Code.calls, Code.openNames, Code.dataNames, CallIn, literalHead]
  | .call closed s args => fun called written => by
      have parts := Code.names_of_evalAll answers known args
        (fun t h => called t (List.mem_append_right _ h))
        (fun t h => written t (List.mem_append_right _ h))
      cases closed with
      | true =>
        refine ⟨fun v value t h => ?_, by simpa [Code.calls] using parts.2⟩
        obtain ⟨values, chosen, rfl⟩ := List.mem_map.mp value
        rcases mem_names_expression.mp h with ⟨here, counted⟩ | inside
        · obtain rfl : heads = true := counted.resolve_right fun differs => differs _ rfl
          exact written t (List.mem_append_left _ here)
        · exact parts.1 values chosen t inside
      | false =>
        have calls := fun values chosen => CallIn.of_parts (f := .symbol s)
          (fun t h => called t (List.mem_append_left _ h)) (parts.1 values chosen)
        grind [Code.eval, Code.calls]
  | .apply head args => fun called written => by
      have first := Code.names_of_eval answers known head
        (fun t h => called t (List.mem_append_left _ h))
        (fun t h => written t (List.mem_append_left _ h))
      have parts := Code.names_of_evalAll answers known args
        (fun t h => called t (List.mem_append_right _ h))
        (fun t h => written t (List.mem_append_right _ h))
      have calls := fun f value values chosen =>
        CallIn.of_parts (first.1 f value) (parts.1 values chosen)
      grind [Code.eval, Code.calls]

theorem Code.names_of_evalAll {answer : Atom → List Atom} {σ : Subst}
    (answers : ∀ c, CallIn S heads c → ∀ v ∈ answer c, ∀ s ∈ names heads v, s ∈ S)
    (known : ∀ b ∈ σ, ∀ s ∈ names heads b.2, s ∈ S) :
    ∀ args : List Code, (∀ s ∈ Code.openNamesAll args, s ∈ S) →
      (∀ s ∈ Code.dataNamesAll heads args, s ∈ S) →
      (∀ values ∈ Code.evalAll answer σ args, ∀ s ∈ namesAll heads values, s ∈ S) ∧
        ∀ c ∈ Code.callsAll answer σ args, CallIn S heads c
  | [] => by grind [Code.evalAll, Code.callsAll, namesAll]
  | first :: rest => by
      have := Code.names_of_eval answers known first
      have := Code.names_of_evalAll answers known rest
      grind [Code.evalAll, Code.callsAll, Code.openNamesAll, Code.dataNamesAll, namesAll]
end

end Bodies

/-! ## Which equations the answers depend on -/

/-- On calls with names in `S` the operations give only names in `S`. With `heads := false` this
excludes an operation of `S` that takes the head off an expression, such as `car-atom`. An operation
that makes names, for instance out of strings, needs them in `S` in both cases. -/
def Operations.StayIn (ops : Operations) (S : Set String) (heads : Bool) : Prop :=
  ∀ c results, CallIn S heads c → ops c = some results →
    ∀ v ∈ results, ∀ s ∈ names heads v, s ∈ S

/-- The equations for names in `S` write only names in `S`. With `heads := false` their patterns
must not take the head off an expression. -/
def Program.StayIn (P : Program) (S : Set String) (heads : Bool) : Prop :=
  ∀ e ∈ P, ∀ s ∈ S, e.defines = some s →
    (∀ t ∈ e.body.openNames, t ∈ S) ∧ (∀ t ∈ e.body.dataNames heads, t ∈ S) ∧
      (heads = true ∨ fixedHeads e.left = true)

/-- The names that a call can bring to the head of a call: its own, and those that the equations
for such names write, except that with `heads := false` the closed heads do not count. -/
inductive Program.Reaches (P : Program) (heads : Bool) (c : Atom) : String → Prop
  | head {s : String} : literalHead c = some s → P.Reaches heads c s
  | argument {s : String} : s ∈ names heads c → P.Reaches heads c s
  | written {s t : String} {e : Equation} :
      P.Reaches heads c s → e ∈ P → e.defines = some s →
      t ∈ e.body.openNames ∨ t ∈ e.body.dataNames heads → P.Reaches heads c t

section Dependence

variable {ops : Operations} {heads : Bool} {S : Set String} {P Q : Program}

/-- An equation that fits a call with names in `S` makes only such calls and has only values with
names in `S`. -/
theorem Program.names_of_use (named : P.Named) (equations : P.StayIn S heads)
    {answer : Atom → List Atom}
    (answers : ∀ c, CallIn S heads c → ∀ v ∈ answer c, ∀ s ∈ names heads v, s ∈ S)
    {c : Atom} (inS : CallIn S heads c) {u : Subst × Code} (fits : u ∈ P.uses c) :
    (∀ v ∈ u.2.eval answer u.1, ∀ s ∈ names heads v, s ∈ S) ∧
      ∀ made ∈ u.2.calls answer u.1, CallIn S heads made := by
  obtain ⟨σ, body⟩ := u
  obtain ⟨e, member, matched, rfl⟩ := Program.mem_uses.mp fits
  have matched := matchAtom_iff.mp matched
  obtain ⟨s, defines⟩ := named e member
  obtain ⟨called, written, patterns⟩ :=
    equations e member s (inS.1 s (literalHead_of_match matched defines)) defines
  exact Code.names_of_eval answers
    (names_of_match matched patterns (fun _ no => nomatch no) inS.2) e.body called written

theorem Program.names_of_answers (named : P.Named) (equations : P.StayIn S heads)
    (operations : ops.StayIn S heads) (n : ℕ) :
    ∀ c, CallIn S heads c → ∀ v ∈ P.answers ops n c, ∀ s ∈ names heads v, s ∈ S := by
  induction n with
  | zero => simp [Program.answers]
  | succ n deeper =>
    intro c inS v found
    rcases Program.mem_answers_succ.mp found with ⟨results, handled, found⟩ |
      ⟨_, u, fits, found⟩ | ⟨_, _, rfl⟩
    · exact operations c results inS handled v found
    · exact (Program.names_of_use named equations deeper inS fits).1 v found
    · exact inS.2

/-- If the equations of `P` for the names in `S` write only names in `S`, the answers to a call with
names in `S` depend only on these equations. -/
theorem Program.answers_eq_of_stayIn (namedP : P.Named) (namedQ : Q.Named)
    (same : ∀ s ∈ S, Q.equationsFor s = P.equationsFor s) (equations : P.StayIn S heads)
    (operations : ops.StayIn S heads) {c : Atom} (inS : CallIn S heads c) (n : ℕ) :
    Q.answers ops n c = P.answers ops n c := by
  refine Program.answers_congr fun made reached _ => Program.uses_eq namedP namedQ fun s head => ?_
  have madeIn : CallIn S heads made := Program.forall_callsMade (fun n _ inS _ fits =>
    (Program.names_of_use namedP equations
      (Program.names_of_answers namedP equations operations n) inS fits).2) n inS made reached
  exact same s (madeIn.1 s head)

/-- **The answers depend only on the equations for the names that a call reaches.** The arguments
may be functions of the program: their equations, and those for the names they write, are then
among the equations that count. -/
theorem Program.answers_eq_of_reaches (namedP : P.Named) (namedQ : Q.Named) {c : Atom}
    (same : ∀ s, P.Reaches heads c s → Q.equationsFor s = P.equationsFor s)
    (patterns : heads = true ∨ ∀ e ∈ P, ∀ s, P.Reaches heads c s → e.defines = some s →
      fixedHeads e.left = true)
    (operations : ops.StayIn {s | P.Reaches heads c s} heads) (n : ℕ) :
    Q.answers ops n c = P.answers ops n c :=
  Program.answers_eq_of_stayIn (S := {s | P.Reaches heads c s}) namedP namedQ same
    (fun e member s reached defines =>
      ⟨fun _ here => Program.Reaches.written reached member defines (.inl here),
        fun _ here => Program.Reaches.written reached member defines (.inr here),
        patterns.imp_right fun fixed => fixed e member s reached defines⟩)
    operations ⟨fun _ => Program.Reaches.head, fun _ => Program.Reaches.argument⟩ n

end Dependence

/-! ## Modules -/

/-- A module with everything it imports. The scope has the names of the module, those of its imports
and the built-in ones; the equations are those of the module and of its imports. Every equation
defines a name in the scope, and every name that is written open is in the scope. -/
structure Module where
  scope : List String
  equations : Program
  defines : ∀ e ∈ equations, ∃ s ∈ scope, e.defines = some s
  opens : ∀ e ∈ equations, ∀ s ∈ e.body.openNames, s ∈ scope

/-- The plain words that the module writes as data: names standing alone and names in quotations.
With `heads := true` also the tags of the terms it builds. -/
def Module.words (M : Module) (heads : Bool) : List String :=
  M.equations.flatMap fun e => e.body.dataNames heads

/-- A module together with a module that it imports. The scope of `M` already has the imported names
that `M` uses. -/
def Module.withImport (M N : Module) : Module where
  scope := M.scope ++ N.scope
  equations := M.equations ++ N.equations
  defines e member := (List.mem_append.mp member).elim
    (fun h => (M.defines e h).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩)
    (fun h => (N.defines e h).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩)
  opens e member s written := (List.mem_append.mp member).elim
    (fun h => List.mem_append_left _ (M.opens e h s written))
    (fun h => List.mem_append_right _ (N.opens e h s written))

/-- The program contains the module, and its other equations define names outside the scope of the
module. -/
structure Program.Contains (P : Program) (M : Module) : Prop where
  named : P.Named
  own : ∀ s ∈ M.scope, P.equationsFor s = M.equations.equationsFor s

section Noninterference

variable {ops : Operations} {M : Module} {P : Program}

theorem Module.named (M : Module) : M.equations.Named :=
  fun e member => (M.defines e member).imp fun _ h => h.2

theorem Module.mem_scope (M : Module) {s : String} (defined : M.equations.DefinesName s) :
    s ∈ M.scope := by
  obtain ⟨e, member, defines⟩ := defined
  obtain ⟨t, inScope, same⟩ := M.defines e member
  exact Option.some.inj (same.symm.trans defines) ▸ inScope

/-- Equations before and after a module leave it as it is if they define names outside its scope. -/
theorem Program.Contains.of_append {before after : Program}
    (others : ∀ e ∈ before ++ after, ∃ s, e.defines = some s ∧ s ∉ M.scope) :
    Program.Contains (before ++ M.equations ++ after) M := by
  refine ⟨fun e member => ?_, fun s inScope => ?_⟩
  · by_cases own : e ∈ M.equations
    · exact M.named e own
    · exact (others e (by simpa [own] using member)).imp fun _ h => h.1
  · have foreign : Program.equationsFor (before ++ after) s = [] := by
      refine Program.equationsFor_eq_nil.mpr fun ⟨e, member, defines⟩ => ?_
      obtain ⟨t, same, outside⟩ := others e member
      exact outside (Option.some.inj (defines.symm.trans same) ▸ inScope)
    simp only [Program.equationsFor, List.filter_append, List.append_eq_nil_iff] at foreign ⊢
    rw [foreign.1, foreign.2, List.nil_append, List.append_nil]

/-- If every head in the bodies of the module is a written name, closing the names outside the
scope is enough: a call to a name of the module has the same answers in every program that contains
the module, at every depth, whatever its arguments are. -/
theorem Module.answers_eq_of_firstOrder (contains : P.Contains M)
    (firstOrder : ∀ e ∈ M.equations, e.body.firstOrder = true)
    {c : Atom} (own : ∃ s ∈ M.scope, literalHead c = some s) (n : ℕ) :
    P.answers ops n c = M.equations.answers ops n c := by
  have step : ∀ n c, (∃ s ∈ M.scope, literalHead c = some s) → ∀ u ∈ M.equations.uses c,
      ∀ made ∈ u.2.calls (M.equations.answers ops n) u.1,
        ∃ s ∈ M.scope, literalHead made = some s := by
    rintro n c _ ⟨σ, body⟩ fits made inner
    obtain ⟨e, member, _, rfl⟩ := Program.mem_uses.mp fits
    obtain ⟨s, written, head⟩ := Code.head_of_calls _ (firstOrder e member) made inner
    exact ⟨s, M.opens e member s written, head⟩
  refine Program.answers_congr fun made reached _ => ?_
  obtain ⟨s, known, head⟩ := Program.forall_callsMade step n own made reached
  exact Program.uses_eq M.named contains.named fun t same =>
    contains.own t (Option.some.inj (head.symm.trans same) ▸ known)

/-- A module that calls variables is safe if, moreover, the program defines none of the words that
the module writes as data, and nothing takes the tag off a term: no pattern has a variable at the
head of an expression, and no operation in reach gives the head of an expression. With
`heads := true` patterns and operations may take tags off, and the tags count as words. -/
theorem Module.answers_eq (contains : P.Contains M) (heads : Bool)
    {c : Atom} (own : ∃ s ∈ M.scope, literalHead c = some s)
    (arguments : ∀ s ∈ names heads c, P.DefinesName s → s ∈ M.scope)
    (words : ∀ s ∈ M.words heads, P.DefinesName s → s ∈ M.scope)
    (patterns : heads = true ∨ ∀ e ∈ M.equations, fixedHeads e.left = true)
    (operations : ops.StayIn {s | s ∈ M.scope ∨ s ∈ M.words heads ∨ s ∈ names heads c} heads)
    (n : ℕ) : P.answers ops n c = M.equations.answers ops n c := by
  refine Program.answers_eq_of_stayIn M.named contains.named (fun s inReach => ?_)
    (fun e member _ _ _ => ⟨fun t written => Or.inl (M.opens e member t written),
      fun t written => Or.inr (Or.inl (List.mem_flatMap.mpr ⟨e, member, written⟩)),
      patterns.imp_right fun fixed => fixed e member⟩)
    operations ⟨fun t same => ?_, fun t present => Or.inr (Or.inr present)⟩ n
  · by_cases known : s ∈ M.scope
    · exact contains.own s known
    · have undefined : ¬ P.DefinesName s := fun defined => by
        rcases inReach with h | h | h
        · exact known h
        · exact known (words s h defined)
        · exact known (arguments s h defined)
      rw [Program.equationsFor_eq_nil.mpr undefined,
        Program.equationsFor_eq_nil.mpr fun defined => known (M.mem_scope defined)]
  · obtain ⟨s, known, head⟩ := own
    exact Or.inl (Option.some.inj (head.symm.trans same) ▸ known)

/-- **Non-interference for first-order modules.** If every head that the module writes is a name,
the rest of the program changes neither the answers of the module nor their multiplicities, even if
it defines the words that the module writes. -/
theorem Module.noninterference_of_firstOrder (contains : P.Contains M)
    (firstOrder : ∀ e ∈ M.equations, e.body.firstOrder = true)
    {c : Atom} (own : ∃ s ∈ M.scope, literalHead c = some s) (v : Atom) :
    (P.Answers ops c v ↔ M.equations.Answers ops c v) ∧
      P.multiplicity ops c v = M.equations.multiplicity ops c v :=
  Program.same_of_answers_eq (Module.answers_eq_of_firstOrder contains firstOrder own) v

/-- **Non-interference.** A module that calls variables has the answers it has alone, with their
multiplicities, in every program that defines neither the words that the module writes as data nor
names in the arguments. The program may define the tags of the terms that the module builds
(`heads := false`) if no pattern and no operation takes a tag off its term; otherwise the tags count
as words (`heads := true`). -/
theorem Module.noninterference (contains : P.Contains M) (heads : Bool)
    {c : Atom} (own : ∃ s ∈ M.scope, literalHead c = some s)
    (arguments : ∀ s ∈ names heads c, P.DefinesName s → s ∈ M.scope)
    (words : ∀ s ∈ M.words heads, P.DefinesName s → s ∈ M.scope)
    (patterns : heads = true ∨ ∀ e ∈ M.equations, fixedHeads e.left = true)
    (operations : ops.StayIn {s | s ∈ M.scope ∨ s ∈ M.words heads ∨ s ∈ names heads c} heads)
    (v : Atom) :
    (P.Answers ops c v ↔ M.equations.Answers ops c v) ∧
      P.multiplicity ops c v = M.equations.multiplicity ops c v :=
  Program.same_of_answers_eq
    (Module.answers_eq contains heads own arguments words patterns operations) v

end Noninterference

/-! ## Reading equations -/

mutual
/-- Reads a right side; `closed` says which of the names written there are closed. -/
def Code.read (closed : String → Bool) : Atom → Code
  | .var x => .var x
  | .grounded value => .grounded value
  | .symbol s => .name (closed s) s
  | .expression [] => .quote (.expression [])
  | .expression [.symbol "quote", term] => .quote term
  | .expression (.symbol s :: args) => .call (closed s) s (Code.readAll closed args)
  | .expression (head :: args) => .apply (Code.read closed head) (Code.readAll closed args)

def Code.readAll (closed : String → Bool) : List Atom → List Code
  | [] => []
  | first :: rest => Code.read closed first :: Code.readAll closed rest
end

/-- The equations among the atoms of a space. -/
def Program.read (closed : String → Bool) (atoms : List Atom) : Program :=
  atoms.filterMap fun a => (definition? a).map fun e => ⟨e.1, Code.read closed e.2⟩

theorem Code.read_call (closed : String → Bool) {s : String} {args : List Atom}
    (notQuote : ¬ (s = "quote" ∧ ∃ t, args = [t])) :
    Code.read closed (.expression (.symbol s :: args)) =
      .call (closed s) s (Code.readAll closed args) := by
  unfold Code.read
  split
  case h_5 same => cases same; exact absurd ⟨rfl, _, rfl⟩ notQuote
  case h_6 same => cases same; rfl
  case h_7 compound same => cases same; exact absurd rfl (compound s)
  all_goals simp_all

mutual
theorem Code.openNames_read (closed : String → Bool) :
    ∀ t : Atom, ∀ s ∈ (Code.read closed t).openNames, closed s = false
  | .var _ | .grounded _ | .expression [] => fun _ written => nomatch written
  | .symbol s => by cases h : closed s <;> simp [Code.read, Code.openNames, h]
  | .expression (.symbol s :: args) => by
      by_cases special : s = "quote" ∧ ∃ t, args = [t]
      · obtain ⟨rfl, t, rfl⟩ := special
        exact fun _ written => nomatch written
      · have rest := Code.openNames_readAll closed args
        rw [Code.read_call closed special]
        cases h : closed s <;> simpa [Code.openNames, h] using rest
  | .expression (.var _ :: args) | .expression (.grounded _ :: args) =>
      Code.openNames_readAll closed args
  | .expression (.expression first :: args) => fun s written =>
      (List.mem_append.mp written).elim (Code.openNames_read closed (.expression first) s)
        (Code.openNames_readAll closed args s)

theorem Code.openNames_readAll (closed : String → Bool) :
    ∀ terms : List Atom, ∀ s ∈ Code.openNamesAll (Code.readAll closed terms), closed s = false
  | [] => fun _ written => nomatch written
  | first :: rest => fun s written =>
      (List.mem_append.mp written).elim (Code.openNames_read closed first s)
        (Code.openNames_readAll closed rest s)
end

/-- The module that a scope and the atoms of a space give, when every name outside the scope is
closed. -/
def Module.read (scope : List String) (atoms : List Atom)
    (defines : ∀ e ∈ Program.read (fun s => s ∉ scope) atoms, ∃ s ∈ scope, e.defines = some s) :
    Module where
  scope := scope
  equations := Program.read (fun s => s ∉ scope) atoms
  defines := defines
  opens e member s written := by
    obtain ⟨a, _, parsed⟩ := List.mem_filterMap.mp member
    obtain ⟨sides, _, rfl⟩ := Option.map_eq_some_iff.mp parsed
    simpa using Code.openNames_read _ sides.2 s written

/-! ## Renaming -/

mutual
/-- Renames the names of a body; a closed name stays closed. -/
def Code.rename (ρ : String → String) : Code → Code
  | .var x => .var x
  | .grounded value => .grounded value
  | .quote term => .quote (Renaming.atom ρ term)
  | .name closed s => .name closed (ρ s)
  | .call closed s args => .call closed (ρ s) (Code.renameAll ρ args)
  | .apply head args => .apply (Code.rename ρ head) (Code.renameAll ρ args)

def Code.renameAll (ρ : String → String) : List Code → List Code
  | [] => []
  | first :: rest => Code.rename ρ first :: Code.renameAll ρ rest
end

def Equation.rename (ρ : String → String) (e : Equation) : Equation :=
  ⟨Renaming.atom ρ e.left, e.body.rename ρ⟩

def Program.rename (ρ : String → String) (P : Program) : Program := P.map (Equation.rename ρ)

/-- Renames the values that variables hold. -/
def renameValues (ρ : String → String) (σ : Subst) : Subst :=
  σ.map fun b => (b.1, Renaming.atom ρ b.2)

/-- The operations do not depend on the names that `ρ` changes. -/
def Operations.Equivariant (ops : Operations) (ρ : String → String) : Prop :=
  ∀ c, ops (Renaming.atom ρ c) = (ops c).map (List.map (Renaming.atom ρ))

section Equivariance

variable {ρ : String → String}

theorem atom_injective (injective : Function.Injective ρ) :
    Function.Injective (Renaming.atom ρ) := by
  obtain ⟨g, inverse⟩ := injective.hasLeftInverse
  exact Function.LeftInverse.injective (Renaming.atom_inverse ρ g inverse)

theorem lookup_renameValues (σ : Subst) (x : String) :
    (renameValues ρ σ).lookup x = (σ.lookup x).map (Renaming.atom ρ) := by
  simp [renameValues, Subst.lookup, List.find?_map, Function.comp_def]

theorem applySubst_rename (σ : Subst) : ∀ t : Atom,
    applySubst (renameValues ρ σ) (Renaming.atom ρ t) = Renaming.atom ρ (applySubst σ t)
  | .symbol _ | .grounded _ => rfl
  | .var x => by
      simp only [Renaming.atom, applySubst, lookup_renameValues]
      cases σ.lookup x <;> rfl
  | .expression terms => congrArg Atom.expression (list terms)
where
  list : ∀ terms : List Atom,
      applySubst.applySubstList (renameValues ρ σ) (Renaming.childrenWith ρ terms) =
        Renaming.childrenWith ρ (applySubst.applySubstList σ terms)
    | [] => rfl
    | first :: rest => congrArg₂ List.cons (applySubst_rename σ first) (list rest)

theorem match_rename {σ σ' : Subst} {pattern c : Atom} (fits : MatchAtomRel σ pattern c σ') :
    MatchAtomRel (renameValues ρ σ) (Renaming.atom ρ pattern) (Renaming.atom ρ c)
      (renameValues ρ σ') := by
  induction fits with
  | var_fresh free => exact .var_fresh (by simp [lookup_renameValues, free])
  | var_bound held => exact .var_bound (by simp [lookup_renameValues, held])
  | symbol => exact .symbol
  | grounded => exact .grounded
  | expr_nil => exact .expr_nil
  | expr_cons _ _ first rest => exact .expr_cons first rest

theorem matchAtom_rename (injective : Function.Injective ρ) (σ : Subst) (pattern c : Atom) :
    matchAtom (renameValues ρ σ) (Renaming.atom ρ pattern) (Renaming.atom ρ c) =
      (matchAtom σ pattern c).map (renameValues ρ) := by
  cases fits : matchAtom σ pattern c with
  | some σ' => exact matchAtom_iff.mpr (match_rename (matchAtom_iff.mp fits))
  | none =>
    obtain ⟨g, inverse⟩ := injective.hasLeftInverse
    cases renamed : matchAtom (renameValues ρ σ) (Renaming.atom ρ pattern) (Renaming.atom ρ c) with
    | none => rfl
    | some τ =>
      have back := match_rename (ρ := g) (matchAtom_iff.mp renamed)
      have values : renameValues g (renameValues ρ σ) = σ := by
        simp [renameValues, Function.comp_def, Renaming.atom_inverse ρ g inverse]
      rw [values, Renaming.atom_inverse ρ g inverse, Renaming.atom_inverse ρ g inverse] at back
      simp [matchAtom_iff.mpr back] at fits

theorem definition?_rename (injective : Function.Injective ρ) (equals : ρ "=" = "=") (a : Atom) :
    definition? (Renaming.atom ρ a) =
      (definition? a).map fun e => (Renaming.atom ρ e.1, Renaming.atom ρ e.2) := by
  cases parsed : definition? a with
  | some sides =>
    obtain ⟨left, right⟩ := sides
    rw [Atoms.definition?_iff.mp parsed]
    exact Atoms.definition?_iff.mpr (by simp [Renaming.atom, Renaming.childrenWith, equals])
  | none =>
    obtain ⟨g, inverse⟩ := injective.hasLeftInverse
    cases renamed : definition? (Renaming.atom ρ a) with
    | none => rfl
    | some sides =>
      have back := congrArg (Renaming.atom g) (Atoms.definition?_iff.mp renamed)
      have token : g "=" = "=" := by simpa [equals] using inverse "="
      rw [Renaming.atom_inverse ρ g inverse] at back
      simp only [Renaming.atom, Renaming.childrenWith, token] at back
      simp [Atoms.definition?_iff.mpr back] at parsed

mutual
/-- Reading a renamed right side is renaming what was read, if the closed names stay closed. -/
theorem Code.read_rename {closed closed' : String → Bool} (injective : Function.Injective ρ)
    (quote : ρ "quote" = "quote") (marks : ∀ s, closed' (ρ s) = closed s) :
    ∀ t : Atom, Code.read closed' (Renaming.atom ρ t) = (Code.read closed t).rename ρ
  | .var _ | .grounded _ | .expression [] => rfl
  | .symbol s => congrArg (Code.name · (ρ s)) (marks s)
  | .expression (.symbol s :: args) => by
      by_cases special : s = "quote" ∧ ∃ t, args = [t]
      · obtain ⟨rfl, t, rfl⟩ := special
        simp only [Renaming.atom, Renaming.childrenWith, quote]
        rfl
      · rw [Code.read_call closed special]
        simp only [Renaming.atom, Renaming.childrenWith]
        rw [Code.read_call closed' ?_, Code.rename, marks,
          Code.readAll_rename injective quote marks args]
        rintro ⟨name, t, one⟩
        refine special ⟨injective (name.trans quote.symm), ?_⟩
        match args, one with
        | [only], _ => exact ⟨only, rfl⟩
  | .expression (.var x :: args) =>
      congrArg (Code.apply (.var x)) (Code.readAll_rename injective quote marks args)
  | .expression (.grounded value :: args) =>
      congrArg (Code.apply (.grounded value)) (Code.readAll_rename injective quote marks args)
  | .expression (.expression first :: args) =>
      congrArg₂ Code.apply (Code.read_rename injective quote marks (.expression first))
        (Code.readAll_rename injective quote marks args)

theorem Code.readAll_rename {closed closed' : String → Bool} (injective : Function.Injective ρ)
    (quote : ρ "quote" = "quote") (marks : ∀ s, closed' (ρ s) = closed s) :
    ∀ terms : List Atom, Code.readAll closed' (Renaming.childrenWith ρ terms) =
      Code.renameAll ρ (Code.readAll closed terms)
  | [] => rfl
  | first :: rest => congrArg₂ List.cons (Code.read_rename injective quote marks first)
      (Code.readAll_rename injective quote marks rest)
end

/-- Reading the renamed atoms of a space is renaming the program that was read. -/
theorem Program.read_rename {closed closed' : String → Bool} (injective : Function.Injective ρ)
    (equals : ρ "=" = "=") (quote : ρ "quote" = "quote") (marks : ∀ s, closed' (ρ s) = closed s)
    (atoms : List Atom) :
    Program.read closed' (atoms.map (Renaming.atom ρ)) = (Program.read closed atoms).rename ρ := by
  simp only [Program.read, Program.rename, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun a _ => ?_
  simp only [Function.comp_apply, definition?_rename injective equals, Option.map_map]
  congr 1
  funext e
  simp [Equation.rename, Code.read_rename injective quote marks]

theorem Program.uses_rename (injective : Function.Injective ρ) (P : Program) (c : Atom) :
    (P.rename ρ).uses (Renaming.atom ρ c) =
      (P.uses c).map fun u => (renameValues ρ u.1, u.2.rename ρ) := by
  simp only [Program.uses, Program.rename, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun e _ => ?_
  have empty := matchAtom_rename injective [] e.left c
  simp only [renameValues, List.map_nil] at empty
  simp only [Function.comp_apply, Equation.rename, empty, Option.map_map]
  rfl

mutual
theorem Code.eval_rename {a b : Atom → List Atom}
    (calls : ∀ c, b (Renaming.atom ρ c) = (a c).map (Renaming.atom ρ)) (σ : Subst) :
    ∀ body : Code, (body.rename ρ).eval b (renameValues ρ σ) =
      (body.eval a σ).map (Renaming.atom ρ)
  | .var x => congrArg (fun v => [v]) (applySubst_rename σ (.var x))
  | .grounded _ | .name true _ => rfl
  | .quote term => congrArg (fun v => [v]) (applySubst_rename σ term)
  | .name false s => calls (.symbol s)
  | .call true s args => by
      simp only [Code.rename, Code.eval, ite_true, Code.evalAll_rename calls σ args, List.map_map]
      rfl
  | .call false s args => by
      simp only [Code.rename, Code.eval, Bool.false_eq_true, ite_false,
        Code.evalAll_rename calls σ args, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun values _ => calls (.expression (.symbol s :: values))
  | .apply head args => by
      simp only [Code.rename, Code.eval, Code.eval_rename calls σ head,
        Code.evalAll_rename calls σ args, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun f _ => List.flatMap_congr fun values _ =>
        calls (.expression (f :: values))

theorem Code.evalAll_rename {a b : Atom → List Atom}
    (calls : ∀ c, b (Renaming.atom ρ c) = (a c).map (Renaming.atom ρ)) (σ : Subst) :
    ∀ args : List Code, Code.evalAll b (renameValues ρ σ) (Code.renameAll ρ args) =
      (Code.evalAll a σ args).map (Renaming.childrenWith ρ)
  | [] => rfl
  | first :: rest => by
      simp only [Code.renameAll, Code.evalAll, Code.eval_rename calls σ first,
        Code.evalAll_rename calls σ rest, List.flatMap_map, List.map_flatMap, List.map_map]
      rfl
end

/-- **Renaming.** For an injective renaming that the built-in operations do not notice, the answers
of the renamed call in the renamed program are the renamed answers. -/
theorem Program.answers_rename {ops : Operations} (injective : Function.Injective ρ)
    (operations : ops.Equivariant ρ) (P : Program) (n : ℕ) (c : Atom) :
    (P.rename ρ).answers ops n (Renaming.atom ρ c) = (P.answers ops n c).map (Renaming.atom ρ) := by
  induction n generalizing c with
  | zero => rfl
  | succ n deeper =>
    rw [Program.answers, Program.answers, operations c]
    cases ops c with
    | some results => rfl
    | none =>
      simp only [Option.map_none, Program.uses_rename injective]
      cases P.uses c with
      | nil => rfl
      | cons use more =>
        change ((use :: more).map fun u => (renameValues ρ u.1, u.2.rename ρ)).flatMap _ = _
        rw [List.flatMap_map, List.map_flatMap]
        exact List.flatMap_congr fun u _ => Code.eval_rename deeper u.1 u.2

theorem Program.answers_rename_iff {ops : Operations} (injective : Function.Injective ρ)
    (operations : ops.Equivariant ρ) (P : Program) (c w : Atom) :
    (P.rename ρ).Answers ops (Renaming.atom ρ c) w ↔
      ∃ v, P.Answers ops c v ∧ Renaming.atom ρ v = w := by
  simp only [Program.answers_iff, Program.answers_rename injective operations, List.mem_map]
  exact ⟨fun ⟨n, v, found, same⟩ => ⟨v, ⟨n, found⟩, same⟩,
    fun ⟨v, ⟨n, found⟩, same⟩ => ⟨n, v, found, same⟩⟩

theorem Program.multiplicity_rename {ops : Operations} (injective : Function.Injective ρ)
    (operations : ops.Equivariant ρ) (P : Program) (c v : Atom) :
    (P.rename ρ).multiplicity ops (Renaming.atom ρ c) (Renaming.atom ρ v) =
      P.multiplicity ops c v := by
  simp only [Program.multiplicity, Program.answers_rename injective operations,
    List.count_map_of_injective _ _ (atom_injective injective)]

end Equivariance

/-! ## Copies and instances -/

section Copies

variable {ops : Operations} {P Q : Program} {c v : Atom}

theorem Program.uses_append : Program.uses (P ++ Q) c = P.uses c ++ Q.uses c :=
  List.filterMap_append

/-- Two copies of a program give every answer of an equation twice, once from each copy. -/
theorem Program.answers_copies (declined : ops c = none) (fits : P.uses c ≠ []) (n : ℕ) :
    Program.answers ops (P ++ P) (n + 1) c =
      ((P.uses c).flatMap fun u => u.2.eval (Program.answers ops (P ++ P) n) u.1) ++
        (P.uses c).flatMap fun u => u.2.eval (Program.answers ops (P ++ P) n) u.1 := by
  rw [Program.answers_of_uses declined (by simp [Program.uses_append, fits]), Program.uses_append,
    List.flatMap_append]

theorem Program.answers_sublist_copies (n : ℕ) (c : Atom) :
    (P.answers ops n c).Sublist (Program.answers ops (P ++ P) n c) := by
  induction n generalizing c with
  | zero => exact .refl _
  | succ n deeper =>
    cases handled : ops c with
    | some results => simp [Program.answers, handled]
    | none =>
      by_cases fits : P.uses c = []
      · simp [Program.answers, handled, Program.uses_append, fits]
      · rw [Program.answers_of_uses handled fits, Program.answers_copies handled fits]
        exact .trans (.flatMap_right _ fun u _ => Code.eval_sublist deeper u.1 u.2)
          (List.sublist_append_left _ _)

/-- Two copies of a program at least double the multiplicity of each answer to a call that fits an
equation. Calls in the bodies are doubled again. -/
theorem Program.multiplicity_copies (declined : ops c = none) (fits : P.uses c ≠ []) :
    2 * P.multiplicity ops c v ≤ Program.multiplicity ops (P ++ P) c v := by
  rw [Program.multiplicity, ENat.mul_iSup]
  refine iSup_le fun n => le_iSup_of_le n ?_
  cases n with
  | zero => simp [Program.answers]
  | succ n =>
    have once : (P.answers ops (n + 1) c).Sublist
        ((P.uses c).flatMap fun u => u.2.eval (Program.answers ops (P ++ P) n) u.1) := by
      rw [Program.answers_of_uses declined fits]
      exact .flatMap_right _ fun u _ => Code.eval_sublist (Program.answers_sublist_copies n) u.1 u.2
    have twice := (once.append once).count_le v
    rw [← Program.answers_copies declined fits, List.count_append, ← two_mul] at twice
    exact_mod_cast twice

/-- If the bodies call nothing, two copies double the multiplicity exactly. -/
theorem Program.multiplicity_copies_of_no_calls (declined : ops c = none) (fits : P.uses c ≠ [])
    (noCalls : ∀ e ∈ P, e.body.openNames = [] ∧ e.body.firstOrder = true) :
    Program.multiplicity ops (P ++ P) c v = 2 * P.multiplicity ops c v := by
  rw [Program.multiplicity, Program.multiplicity, ENat.mul_iSup]
  refine iSup_congr fun n => ?_
  cases n with
  | zero => simp [Program.answers]
  | succ n =>
    have same : ((P.uses c).flatMap fun u => u.2.eval (Program.answers ops (P ++ P) n) u.1) =
        P.answers ops (n + 1) c := by
      rw [Program.answers_of_uses declined fits]
      refine List.flatMap_congr ?_
      rintro ⟨σ, body⟩ fitting
      obtain ⟨e, member, _, rfl⟩ := Program.mem_uses.mp fitting
      refine Code.eval_congr _ fun inner made => ?_
      obtain ⟨s, written, _⟩ := Code.head_of_calls _ (noCalls e member).2 inner made
      simp [(noCalls e member).1] at written
    rw [Program.answers_copies declined fits, same, List.count_append, ← two_mul]
    exact_mod_cast rfl

variable {Id : Type*} {part : Id → Program} {owner : String → Id}

/-- If every name is defined by one part only and no part is there twice, the equations for a name
are those of its part, whatever the order of the parts. -/
theorem Program.equationsFor_parts [DecidableEq Id]
    (owned : ∀ d, ∀ e ∈ part d, ∃ s, e.defines = some s ∧ owner s = d)
    {linked : List Id} (once : linked.Nodup) (s : String) :
    Program.equationsFor (linked.flatMap part) s =
      if owner s ∈ linked then (part (owner s)).equationsFor s else [] := by
  have foreign : ∀ d, owner s ≠ d → (part d).equationsFor s = [] := by
    refine fun d other => Program.equationsFor_eq_nil.mpr fun ⟨e, member, defines⟩ => other ?_
    obtain ⟨t, same, rfl⟩ := owned d e member
    rw [Option.some.inj (same.symm.trans defines)]
  induction linked with
  | nil => rfl
  | cons d rest ih =>
    have parts := List.nodup_cons.mp once
    rw [List.flatMap_cons, Program.equationsFor, List.filter_append]
    change (part d).equationsFor s ++ Program.equationsFor (rest.flatMap part) s = _
    rw [ih parts.2]
    by_cases here : owner s = d
    · subst here
      simp [parts.1]
    · simp [foreign d here, here]

/-- **One instance.** A program linked from parts none of which is there twice contains every
module made of some of the parts, in whatever order they are linked. -/
theorem Program.Contains.of_parts [DecidableEq Id] {M : Module}
    (owned : ∀ d, ∀ e ∈ part d, ∃ s, e.defines = some s ∧ owner s = d)
    {linked own : List Id} (once : linked.Nodup) (ownOnce : own.Nodup) (included : own ⊆ linked)
    (equations : M.equations = own.flatMap part)
    (scope : ∀ s ∈ M.scope, (part (owner s)).DefinesName s → owner s ∈ own) :
    Program.Contains (linked.flatMap part) M := by
  refine ⟨fun e member => ?_, fun s inScope => ?_⟩
  · obtain ⟨d, _, member⟩ := List.mem_flatMap.mp member
    exact (owned d e member).imp fun _ h => h.1
  · rw [equations, Program.equationsFor_parts owned once, Program.equationsFor_parts owned ownOnce]
    by_cases mine : owner s ∈ own
    · simp [mine, included mine]
    · have absent : (part (owner s)).equationsFor s = [] :=
        Program.equationsFor_eq_nil.mpr fun defined => mine (scope s inScope defined)
      simp [mine, absent]

/-- Importing a module again leaves the program of a module space as it is. -/
theorem read_importModule_again (closed : String → Bool) (store : HE.ModuleStore)
    (m : HE.ModuleNode) (d : HE.ModId) (transitive : List HE.ModId) :
    Program.read closed (((m.importModule d transitive).importModule d transitive).view store) =
      Program.read closed ((m.importModule d transitive).view store) := by
  rw [HE.ModuleNode.importModule_importModule_self]

end Copies

/-! ## Controls -/

namespace Controls

instance (P : Program) (s : String) : Decidable (P.DefinesName s) :=
  inferInstanceAs (Decidable (∃ e ∈ P, e.defines = some s))

/-- No built-in operations. -/
def noOperations : Operations := fun _ => none

theorem noOperations_stayIn (S : Set String) (heads : Bool) : noOperations.StayIn S heads :=
  fun _ _ _ handled => absurd handled.symm (Option.some_ne_none _)

private def term (head : String) (args : List Atom) : Atom := .expression (.symbol head :: args)
private def define (left right : Atom) : Atom := .expression [.symbol "=", left, right]
private def x : Atom := .var "x"
private def y : Atom := .var "y"
private def f : Atom := .var "f"
private def five : Atom := .grounded (.int 5)

/-- A variable-headed pattern between two copies of a literal pattern
contributes a different answer at its own position. -/
theorem interleaved_heads :
    let five := Atom.grounded (.int 5)
    let hit : Equation := ⟨.expression [five, .var "x"], .quote (.symbol "literal")⟩
    let anyHead : Equation := ⟨.expression [.var "f", .var "x"], .var "f"⟩
    let named : Equation := ⟨.expression [.symbol "other", .var "x"], .quote (.symbol "other")⟩
    let q := Atom.expression [five, .symbol "arg"]
    Program.answers noOperations [named, hit, anyHead, hit] 1 q =
      [.symbol "literal", five, .symbol "literal"] ∧
    Program.answers noOperations [named, hit, hit] 1 q ≠
      [.symbol "literal", five, .symbol "literal"] := by
  decide +kernel

/-- A call with the single answer `v` at every depth from `k` on has no other answer. -/
private theorem only_answer {ops : Operations} {P : Program} {c v w : Atom} (k : ℕ)
    (stable : ∀ n, P.answers ops (n + k) c = [v]) : P.Answers ops c w ↔ w = v := by
  rw [Program.answers_iff]
  constructor
  · rintro ⟨n, found⟩
    have later := (Program.answers_sublist (Nat.le_add_right n k) c).subset found
    exact List.mem_singleton.mp (stable n ▸ later)
  · rintro rfl
    exact ⟨0 + k, stable 0 ▸ List.mem_singleton_self w⟩

/-- Non-interference for all modules whose equations satisfy `Allowed`, which may mention the scope:
a call to a name of the module in which no name defined by the rest of the program occurs has the
same answers alone and in the program. -/
def NoninterferenceFor (Allowed : List String → Equation → Prop) : Prop :=
  ∀ (scope : List String) (module others : Program),
    (∀ e ∈ module, (∃ s ∈ scope, e.defines = some s) ∧ Allowed scope e) →
    (∀ e ∈ others, ∃ s, e.defines = some s ∧ s ∉ scope) →
    ∀ c, (∃ s ∈ scope, literalHead c = some s) →
      (∀ s ∈ names true c, ¬ Program.DefinesName others s) →
      ∀ v, Program.Answers noOperations (module ++ others) c v ↔
        Program.Answers noOperations module c v

/-- `(= (box $x) boom)` -/
private def boxDefined : Program :=
  .read (fun _ => false) [define (term "box" [x]) (.symbol "boom")]

/-- A module for which `(wrap 5)` gives `(box 5)` alone and `boom` in a program that defines `box`
refutes non-interference. -/
private theorem refuted {Allowed : List String → Equation → Prop} (scope : List String)
    (module : Program) (k : ℕ)
    (allowed : ∀ e ∈ module, (∃ s ∈ scope, e.defines = some s) ∧ Allowed scope e)
    (own : "wrap" ∈ scope) (foreign : "box" ∉ scope)
    (alone : ∀ n, module.answers noOperations (n + k) (term "wrap" [five]) = [term "box" [five]])
    (inside : ∀ n, Program.answers noOperations (module ++ boxDefined) (n + k)
      (term "wrap" [five]) = [.symbol "boom"]) : ¬ NoninterferenceFor Allowed := by
  intro claim
  have defined : ∀ e ∈ boxDefined, e.defines = some "box" := by decide +kernel
  have same := claim scope module boxDefined allowed (fun e h => ⟨"box", defined e h, foreign⟩)
    (term "wrap" [five]) ⟨"wrap", own, rfl⟩ (by decide +kernel) (.symbol "boom")
  rw [only_answer k inside, only_answer k alone] at same
  exact absurd (same.mp rfl) (by decide +kernel)

/-- `(= (wrap $x) (box $x))` -/
private def wrapping : List Atom := [define (term "wrap" [x]) (term "box" [x])]

/-- Without closed names a program that defines `box` changes what `(wrap 5)` gives. -/
theorem not_noninterference_of_open : ¬ NoninterferenceFor fun _ _ => True :=
  refuted ["wrap"] (.read (fun _ => false) wrapping) 3 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun _ => rfl) fun _ => rfl

/-- `(= (apply $f $x) ($f $x))` and `(= (wrap $x) (apply box $x))` -/
private def applying : List Atom :=
  [define (term "apply" [f, x]) (.expression [f, x]),
    define (term "wrap" [x]) (term "apply" [.symbol "box", x])]

/-- **Closed names are not enough**: a closed word that is passed as a function is called. -/
theorem not_noninterference_of_closed :
    ¬ NoninterferenceFor fun scope e => ∀ s ∈ e.body.openNames, s ∈ scope :=
  refuted ["apply", "wrap"] (.read (fun s => s ∉ ["apply", "wrap"]) applying) 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => rfl) fun _ => rfl

/-- `(= (fire ($f $y)) ($f $y))` and `(= (wrap $x) (fire (box $x)))` -/
private def firing : List Atom :=
  [define (term "fire" [.expression [f, y]]) (.expression [f, y]),
    define (term "wrap" [x]) (term "fire" [term "box" [x]])]

/-- A pattern with a variable at the head of an expression takes the closed tag off a term, even if
the module writes no word as data. -/
theorem not_noninterference_of_pattern :
    ¬ NoninterferenceFor fun scope e =>
      (∀ s ∈ e.body.openNames, s ∈ scope) ∧ e.body.dataNames false = [] :=
  refuted ["fire", "wrap"] (.read (fun s => s ∉ ["fire", "wrap"]) firing) 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => rfl) fun _ => rfl

/-- Closed names are enough if every head in the module is a written name. -/
theorem noninterference_of_firstOrder :
    NoninterferenceFor fun scope e =>
      (∀ s ∈ e.body.openNames, s ∈ scope) ∧ e.body.firstOrder = true := by
  intro scope module others mine foreign c own _ v
  let M : Module := ⟨scope, module, fun e h => (mine e h).1, fun e h => (mine e h).2.1⟩
  have contains : Program.Contains ([] ++ M.equations ++ others) M := .of_append foreign
  exact (M.noninterference_of_firstOrder contains (fun e h => (mine e h).2.2) own v).1

/-- Closed names are enough if the module writes plain words only as tags of the terms it builds,
and its patterns do not take the tags off. -/
theorem noninterference_of_tags :
    NoninterferenceFor fun scope e =>
      (∀ s ∈ e.body.openNames, s ∈ scope) ∧ e.body.dataNames false = [] ∧
        fixedHeads e.left = true := by
  intro scope module others mine foreign c own arguments v
  let M : Module := ⟨scope, module, fun e h => (mine e h).1, fun e h => (mine e h).2.1⟩
  have contains : Program.Contains ([] ++ M.equations ++ others) M := .of_append foreign
  refine (M.noninterference contains false own (fun s present defined => ?_)
    (fun s present => ?_) (.inr fun e h => (mine e h).2.2.2) (noOperations_stayIn _ _) v).1
  · exact (Program.definesName_append.mp defined).elim M.mem_scope
      fun h => absurd h (arguments s (names_subset_all c s present))
  · obtain ⟨e, h, written⟩ := List.mem_flatMap.mp present
    simp [(mine e h).2.2.1] at written

private def xs : Atom := .var "xs"
private def nil : Atom := .symbol "nil"
private def cons (first rest : Atom) : Atom := term "cons" [first, rest]

/-- `(= (map $f nil) nil)` and `(= (map $f (cons $x $xs)) (cons ($f $x) (map $f $xs)))` -/
private def lists : Module := .read ["map"]
  [define (term "map" [f, nil]) nil,
    define (term "map" [f, cons x xs]) (cons (.expression [f, x]) (term "map" [f, xs]))]
  (by decide +kernel)

/-- `(= (wrap $x) (box $x))` and `(= (boxes $xs) (map wrap $xs))`; `map` is imported. -/
private def boxing : Module := .read ["map", "wrap", "boxes"]
  [define (term "wrap" [x]) (term "box" [x]),
    define (term "boxes" [xs]) (term "map" [.symbol "wrap", xs])] (by decide +kernel)

private def library : Module := boxing.withImport lists

example : library.equations.answers noOperations 5 (term "boxes" [cons five nil]) =
    [cons (term "box" [five]) nil] := by decide +kernel

/-- `boxes` has the same answers in every program that does not define `nil`, the only word that the
library writes as data. The program may define the tags `box` and `cons`. -/
example (others : Program)
    (foreign : ∀ e ∈ others, ∃ s, e.defines = some s ∧ s ∉ library.scope ∧ s ≠ "nil") (n : ℕ) :
    Program.answers noOperations (library.equations ++ others) n (term "boxes" [cons five nil]) =
      library.equations.answers noOperations n (term "boxes" [cons five nil]) := by
  have contains : Program.Contains ([] ++ library.equations ++ others) library :=
    .of_append fun e h => (foreign e h).imp fun _ h => ⟨h.1, h.2.1⟩
  have undefined : ∀ s ∈ ["nil"], Program.DefinesName (library.equations ++ others) s →
      s ∈ library.scope := by
    refine fun s present defined => (Program.definesName_append.mp defined).elim
      library.mem_scope fun ⟨e, h, defines⟩ => ?_
    obtain ⟨t, same, _, other⟩ := foreign e h
    exact absurd ((Option.some.inj (same.symm.trans defines)).trans (List.mem_singleton.mp present))
      other
  have words : library.words false = ["nil"] := by decide +kernel
  have arguments : names false (term "boxes" [cons five nil]) = ["nil"] := by decide +kernel
  exact library.answers_eq contains false (by decide +kernel) (arguments ▸ undefined)
    (words ▸ undefined) (.inr (by decide +kernel)) (noOperations_stayIn _ _) n

/-- A function of the program that is passed to the module runs. -/
example : Program.answers noOperations
    (.read (fun s => s ∉ ["apply", "wrap"]) applying ++
      .read (fun _ => false) [define (term "next" [x]) (term "later" [x])]) 3
    (term "apply" [.symbol "next", five]) = [term "later" [five]] := by decide +kernel

/-- A name standing alone is a call too, so the mark is needed there as well: `(= (mark) box)`
with `(= box boom)`. -/
example :
    let marking : List Atom := [define (term "mark" []) (.symbol "box")]
    let others : Program := .read (fun _ => false) [define (.symbol "box") (.symbol "boom")]
    Program.answers noOperations (.read (fun _ => false) marking ++ others) 3 (term "mark" []) =
        [.symbol "boom"] ∧
      Program.answers noOperations (.read (fun s => s ∉ ["mark"]) marking ++ others) 3
        (term "mark" []) = [.symbol "box"] := by decide +kernel

/-- An equation with a variable at its root, `(= ($f $x) boom)`, fits the calls of every module, and
one with a compound head, `(= ((box $x) $y) boom)`, those that apply a term. Neither defines a
name. -/
example :
    let others : Program := .read (fun _ => false) [define (.expression [f, x]) (.symbol "boom")]
    let curried : Program :=
      .read (fun _ => false) [define (.expression [term "box" [x], y]) (.symbol "boom")]
    let applied : Program := .read (fun s => s ∉ ["apply", "wrap"])
      [define (term "apply" [f, x]) (.expression [f, x]),
        define (term "wrap" [x]) (term "apply" [term "box" [x], x])]
    Program.answers noOperations (.read (fun s => s ∉ ["wrap"]) wrapping ++ others) 2
        (term "wrap" [five]) = [term "box" [five], .symbol "boom"] ∧
      Program.answers noOperations applied 4 (term "wrap" [five]) =
        [.expression [term "box" [five], five]] ∧
      Program.answers noOperations (applied ++ curried) 4 (term "wrap" [five]) =
        [.symbol "boom"] := by decide +kernel

/-- `(car-atom (a …))` gives `a`. -/
def carAtom : Operations
  | .expression [.symbol "car-atom", .expression (first :: _)] => some [first]
  | _ => none

/-- An operation that takes the tag off a term, with `(= (apply $f $x) ($f $x))` and
`(= (wrap $x) (apply (car-atom (box $x)) $x))`. -/
example :
    let taking : Program := .read (fun s => s ∉ ["apply", "wrap", "car-atom"])
      [define (term "apply" [f, x]) (.expression [f, x]),
        define (term "wrap" [x]) (term "apply" [term "car-atom" [term "box" [x]], x])]
    taking.answers carAtom 4 (term "wrap" [five]) = [term "box" [five]] ∧
      Program.answers carAtom (taking ++ boxDefined) 4 (term "wrap" [five]) = [.symbol "boom"] := by
  decide +kernel

/-- Two copies of `(= (wrap $x) (box $x))` give the answer twice, one instance once. -/
example :
    let once : Program := .read (fun s => s ∉ ["wrap"]) wrapping
    Program.multiplicity noOperations (once ++ once) (term "wrap" [five]) (term "box" [five]) = 2 ∧
      once.multiplicity noOperations (term "wrap" [five]) (term "box" [five]) = 1 := by
  constructor
  · rw [Program.multiplicity_of_stable (answers := [term "box" [five], term "box" [five]]) 2
      fun _ => rfl]
    exact congrArg Nat.cast (by decide +kernel : List.count (term "box" [five]) _ = 2)
  · rw [Program.multiplicity_of_stable (answers := [term "box" [five]]) 2 fun _ => rfl]
    exact congrArg Nat.cast (by decide +kernel : List.count (term "box" [five]) _ = 1)

/-- `(= (first) (second))` and `(= (second) a)`: with two copies the inner call is doubled again. -/
example :
    let nested : Program := .read (fun s => s ∉ ["first", "second"])
      [define (term "first" []) (term "second" []), define (term "second" []) (.symbol "a")]
    nested.answers noOperations 3 (term "first" []) = [.symbol "a"] ∧
      Program.answers noOperations (nested ++ nested) 3 (term "first" []) =
        [.symbol "a", .symbol "a", .symbol "a", .symbol "a"] := by decide +kernel

/-- Modules 1 and 2 both import module 3, and the importer has the equations of module 3 once. -/
example :
    let store : HE.ModuleStore := fun d => if d = 3 then ⟨wrapping⟩ else ⟨[]⟩
    let importer : HE.ModuleNode := ⟨⟨[]⟩, []⟩
    Program.answers noOperations (.read (fun s => s ∉ ["wrap"])
      (((importer.importModule 1 [3]).importModule 2 [3]).view store)) 2 (term "wrap" [five]) =
        [term "box" [five]] := by decide +kernel

private theorem carAtom_iff {c : Atom} {results : List Atom} : carAtom c = some results ↔
    ∃ first rest, c = term "car-atom" [.expression (first :: rest)] ∧ results = [first] := by
  constructor
  · intro handled
    unfold carAtom at handled
    split at handled
    · next first rest => exact ⟨first, rest, rfl, (Option.some.inj handled).symm⟩
    · exact absurd handled.symm (Option.some_ne_none _)
  · rintro ⟨first, rest, rfl, rfl⟩
    rfl

/-- An injective renaming that fixes the name of the operation does not disturb it. -/
theorem carAtom_equivariant {ρ : String → String} (injective : Function.Injective ρ)
    (fixed : ρ "car-atom" = "car-atom") : carAtom.Equivariant ρ := by
  intro c
  cases handled : carAtom c with
  | some results =>
    obtain ⟨first, rest, rfl, rfl⟩ := carAtom_iff.mp handled
    exact carAtom_iff.mpr ⟨_, Renaming.childrenWith ρ rest,
      by simp only [term, Renaming.atom, Renaming.childrenWith, fixed], rfl⟩
  | none =>
    obtain ⟨g, inverse⟩ := injective.hasLeftInverse
    cases renamed : carAtom (Renaming.atom ρ c) with
    | none => rfl
    | some results =>
      obtain ⟨first, rest, same, rfl⟩ := carAtom_iff.mp renamed
      have back := congrArg (Renaming.atom g) same
      have name : g "car-atom" = "car-atom" := by simpa only [fixed] using inverse "car-atom"
      rw [Renaming.atom_inverse ρ g inverse] at back
      simp only [term, Renaming.atom, Renaming.childrenWith, name] at back
      simp [carAtom_iff.mpr ⟨_, _, back, rfl⟩] at handled

/-- Under the name `m.wrap` the function builds the same term. -/
example :
    let once : Program := .read (fun s => s ∉ ["wrap"]) wrapping
    (once.rename (Equiv.swap "wrap" "m.wrap")).answers noOperations 2 (term "m.wrap" [five]) =
      [term "box" [five]] := by decide +kernel

/-- `(name-of a)` gives the name `a` as a string. -/
def nameOf : Operations
  | .expression [.symbol "name-of", .symbol s] => some [.grounded (.string s)]
  | _ => none

/-- An operation that shows a name as a string notices the renaming. -/
example : ¬ nameOf.Equivariant (Equiv.swap "a" "b") := fun same =>
  absurd (same (term "name-of" [.symbol "a"])) (by decide +kernel)

/-- A renaming that identifies two names adds answers: `(= (value a) 5)` and `(= (value b) b)`. -/
example :
    let merge : String → String := fun s => if s = "b" then "a" else s
    let two : Program := .read (fun s => s ∉ ["value"])
      [define (term "value" [.symbol "a"]) five, define (term "value" [.symbol "b"]) (.symbol "b")]
    two.answers noOperations 2 (term "value" [.symbol "a"]) = [five] ∧
      (two.rename merge).answers noOperations 2 (term "value" [.symbol "a"]) =
        [five, .symbol "a"] := by decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.SpaceTheory.ModuleNoninterference
