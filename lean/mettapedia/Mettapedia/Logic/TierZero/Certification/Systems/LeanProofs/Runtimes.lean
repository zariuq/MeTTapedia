module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Runs

/-!
# A runtime computes only types

A runtime evaluates what a run of the clauses leaves for a term. If its operations correspond to those of the host,
then what it reports is a type of the term in lean4lean's theory (`runtime_sound`, and `runtime_sound_in` for a term in
a context); if it reports all that the corresponding values give, these are exactly the types (`runtime_exact`).
Nothing is assumed about the runtime's values, or about what it does with the question.

Checkers that work on lean4lean's terms are the case of interest. Such a checker is a type theory in the sense of
`TypeTheory`, and it may be narrower than Lean's (`TypeTheory.Within`): it may know fewer constants, take fewer types
for equal, for instance only a type and itself, and so give one type for each term, or none. Its operations correspond
to the host's (`TypeTheory.Within.corresponds`). **A narrower checker that satisfies the six clauses gives only types of
Lean** (`TypeTheory.Within.sound`), however it finds its answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Lean4Lean
open ProofLanguage

/-! ## Any runtime -/

theorem clauses_run : definition.rewrites.all runs = true := by decide +kernel

/-- Vectors are the only collections of the definition, so no order is forgotten. -/
theorem leftCommutes (T : TypeTheory) : LeftCommutes T.model := fun kind ordered _ _ _ => by
  cases kind with
  | vec => exact absurd rfl ordered
  | _ => rfl

/-- A run keeps the value of a question, at any values of the variables that are bound around it. -/
theorem value_of_steps {A : Type} {host : FiniteModel A} (satisfies : Satisfies host definition)
    (commutes : LeftCommutes host) {source target : Pattern}
    (steps : Relation.ReflTransGen (Rewrites definition) source target) (outer : List A) :
    eval host (stateValuation host) outer source = eval host (stateValuation host) outer target := by
  induction steps with
  | refl => rfl
  | tail _ step same => exact same.trans (value_of_rewrite satisfies clauses_run commutes step outer)

section Runtime

variable {env : VEnv} {U : ℕ} {B : Type} {runtime : FiniteModel B} {relation bound : Value → B → Prop}
  {reported : B → VExpr → Prop} {names passed : List String}

/-- **A runtime computes only types**, for a term in a well-formed context. `around` are its values for the positions
of the context. -/
theorem runtime_sound_in (ordered : env.Ordered) {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) {e : VExpr}
    {answer : Pattern} (run : Run names (ask e) answer)
    (corresponds : Corresponds relation bound (host env U) runtime names passed)
    {around : List B} (places : List.Forall₂ bound (positions Γ.length) around)
    (agree : ∀ x y, relation x y → ∀ A, reported y A → A ∈ x.types Γ) {A : VExpr}
    (report : reported (eval runtime (stateValuation runtime) around answer) A) : env.HasType U Γ e A := by
  have related := corresponds.value (left := stateValuation _) (right := stateValuation _)
    (fun _ _ _ _ => corresponds.junk) answer run.left.plain run.left.performed places
  have found := agree _ _ related A report
  rw [← value_of_steps (host_satisfies ordered) (leftCommutes _) run.steps] at found
  exact (typing_iff ordered formed e A).mp found

/-- **A runtime computes only types.** Take any run of the clauses on the question about a closed term, and a runtime
whose operations correspond to those of the host. Whatever the runtime reports for what the run leaves is a type of
the term. -/
theorem runtime_sound (ordered : env.Ordered) {e : VExpr} {answer : Pattern} (run : Run names (ask e) answer)
    (corresponds : Corresponds relation bound (host env U) runtime names passed)
    (agree : ∀ x y, relation x y → ∀ A, reported y A → A ∈ x.types []) {A : VExpr}
    (report : reported (value runtime answer) A) : env.HasType U [] e A :=
  runtime_sound_in ordered (Γ := []) trivial run corresponds .nil agree report

/-- A runtime that reports all that the corresponding values give computes exactly the types. -/
theorem runtime_exact (ordered : env.Ordered) {e : VExpr} {answer : Pattern} (run : Run names (ask e) answer)
    (corresponds : Corresponds relation bound (host env U) runtime names passed)
    (agree : ∀ x y, relation x y → ∀ A, reported y A ↔ A ∈ x.types []) (A : VExpr) :
    reported (value runtime answer) A ↔ env.HasType U [] e A := by
  have related := corresponds.run (host_satisfies ordered) clauses_run (leftCommutes _) run.steps run.left.plain
    run.left.performed
  exact (agree _ _ related A).trans (closed_typing_iff ordered e A)

end Runtime

/-! ## Checkers on the same terms -/

/-- **The second value gives no more than the first**: a term in no more contexts, no more types, and nothing at all
where it is undefined. -/
inductive Contains : Value → Value → Prop
  | nothing (x : Value) : Contains x .undefined
  | atom (label : String) : Contains (.atom label) (.atom label)
  | position (place : ℕ) : Contains (.position place) (.position place)
  | level (u : VLevel) : Contains (.level u) (.level u)
  | levels (us : List VLevel) : Contains (.levels us) (.levels us)
  | name (c : Name) : Contains (.name c) (.name c)
  | scheme (constant : VConstant) : Contains (.scheme constant) (.scheme constant)
  | expression {read read' : List VExpr → Option VExpr} : (∀ Γ A, read' Γ = some A → read Γ = some A) →
      Contains (.expression read) (.expression read')
  | family {read read' : List VExpr → Option VExpr} : (∀ Γ A, read' Γ = some A → read Γ = some A) →
      Contains (.family read) (.family read')
  | typing {read read' : List VExpr → Set VExpr} : (∀ Γ, read' Γ ⊆ read Γ) →
      Contains (.typing read) (.typing read')
  | bound {body body' : Introduced → Value} : (∀ given, Contains (body given) (body' given)) →
      Contains (.bound body) (.bound body')

namespace Contains

theorem refl : ∀ x : Value, Contains x x
  | .undefined => .nothing _
  | .atom label => .atom label
  | .position place => .position place
  | .level u => .level u
  | .levels us => .levels us
  | .name c => .name c
  | .scheme constant => .scheme constant
  | .expression _ => .expression fun _ _ => id
  | .family _ => .family fun _ _ => id
  | .typing _ => .typing fun _ _ => id
  | .bound body => .bound fun given => refl (body given)

variable {x y : Value} (contains : Contains x y)
include contains

theorem index? {i : ℕ} (found : y.index? = some i) : x.index? = some i := by
  cases contains <;> first | exact found | cases found

theorem text? {s : String} (found : y.text? = some s) : x.text? = some s := by
  cases contains <;> first | exact found | cases found

theorem name? {c : Name} (found : y.name? = some c) : x.name? = some c := by
  cases contains <;> first | exact found | cases found

theorem level? {U : ℕ} {u : VLevel} (found : y.level? U = some u) : x.level? U = some u := by
  cases contains <;> first | exact found | cases found

theorem levels? {U : ℕ} {us : List VLevel} (found : y.levels? U = some us) : x.levels? U = some us := by
  cases contains <;> first | exact found | cases found

theorem scheme? {constant : VConstant} (found : y.scheme? = some constant) : x.scheme? = some constant := by
  cases contains <;> first | exact found | cases found

theorem expression? {Γ : List VExpr} {A : VExpr} (found : y.expression? Γ = some A) : x.expression? Γ = some A := by
  cases contains with
  | expression fewer => exact fewer Γ A found
  | _ => first | exact found | cases found

theorem family? {Γ : List VExpr} {A : VExpr} (found : y.family? Γ = some A) : x.family? Γ = some A := by
  cases contains with
  | family fewer => exact fewer Γ A found
  | _ => first | exact found | cases found

theorem types {Γ : List VExpr} {A : VExpr} (found : A ∈ y.types Γ) : A ∈ x.types Γ := by
  cases contains with
  | typing fewer => exact fewer Γ found
  | _ => first | exact found | exact absurd found (Set.notMem_empty _)

theorem opened (given : Introduced) : Contains (x.opened given) (y.opened given) := by
  cases contains with
  | bound each => exact each given
  | _ => exact .nothing _

omit contains in
/-- An operation that has a result whenever the narrower one has, and then the same one. -/
theorem ofOption {o o' : Option Value} (same : ∀ value, o' = some value → o = some value) :
    Contains (.ofOption o) (.ofOption o') := by
  cases found : o' with
  | none => exact .nothing _
  | some value =>
    rw [same value found]
    exact refl _

end Contains

namespace TypeTheory

/-- **A theory within another one**, on the same terms and with as many universe parameters: its constants are among
those of the other, it speaks of every context that is well formed there, and there it takes only such types for equal
as the other does. Nothing is said about the types that it gives to terms. -/
structure Within (S T : TypeTheory) : Prop where
  parameters : S.parameters = T.parameters
  constants : ∀ c constant, S.constants c = some constant → T.constants c = some constant
  wellFormed : ∀ Γ, T.wellFormed Γ → S.wellFormed Γ
  equalTypes : ∀ Γ, T.wellFormed Γ → ∀ A, S.equalTypes Γ A ⊆ T.equalTypes Γ A

namespace Within

variable {S T : TypeTheory} (within : Within S T)
include within

theorem level? {x y : Value} (contains : Contains x y) {u : VLevel} (found : y.level? S.parameters = some u) :
    x.level? T.parameters = some u :=
  contains.level? (within.parameters ▸ found)

theorem levels? {x y : Value} (contains : Contains x y) {us : List VLevel}
    (found : y.levels? S.parameters = some us) : x.levels? T.parameters = some us :=
  contains.levels? (within.parameters ▸ found)

theorem claim {gives gives' : List VExpr → VExpr → Prop}
    (fewer : ∀ Γ, T.wellFormed Γ → ∀ A, gives' Γ A → gives Γ A) : Contains (T.claim gives) (S.claim gives') :=
  .typing fun Γ A found formed => fewer Γ formed A (found (within.wellFormed Γ formed))

theorem unary {name : String}
    (typing : name = "derive" → ∀ Γ, T.wellFormed Γ → ∀ e, S.typing Γ e ⊆ T.typing Γ e) {x y : Value}
    (contains : Contains x y) : Contains (T.unary name x) (S.unary name y) := by
  unfold TypeTheory.unary
  split
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨u, read, same⟩ := found
    exact ⟨u, within.level? contains read, same⟩
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨i, read, same⟩ := found
    exact ⟨i, contains.index? read, same⟩
  · refine .expression fun Γ A found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨u, read, same⟩ := found
    exact ⟨u, within.level? contains read, same⟩
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨i, read, same⟩ := found
    exact ⟨i, contains.index? read, same⟩
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨i, read, same⟩ := found
    exact ⟨i, contains.index? read, same⟩
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨c, read, constant, declared, same⟩ := found
    exact ⟨c, contains.name? read, constant, within.constants c constant declared, same⟩
  · exact within.claim fun Γ formed B ⟨A, read, equal⟩ =>
      ⟨A, contains.expression? read, within.equalTypes Γ formed A equal⟩
  · exact within.claim fun Γ formed A ⟨e, read, typed⟩ =>
      ⟨e, contains.expression? read, typing rfl Γ formed e typed⟩
  · exact .nothing _

theorem binary {name : String} {x x' y y' : Value} (first : Contains x x') (second : Contains y y') :
    Contains (T.binary name x y) (S.binary name x' y') := by
  unfold TypeTheory.binary
  split
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨u, read, v, read', same⟩ := found
    exact ⟨u, within.level? first read, v, within.level? second read', same⟩
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨u, read, v, read', same⟩ := found
    exact ⟨u, within.level? first read, v, within.level? second read', same⟩
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨c, read, s, read', same⟩ := found
    exact ⟨c, first.name? read, s, second.text? read', same⟩
  · refine .ofOption fun value found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨c, read, i, read', same⟩ := found
    exact ⟨c, first.name? read, i, second.index? read', same⟩
  · refine .expression fun Γ A found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨c, read, us, read', same⟩ := found
    exact ⟨c, first.name? read, us, within.levels? second read', same⟩
  · refine .expression fun Γ A found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨f, read, a, read', same⟩ := found
    exact ⟨f, first.expression? read, a, second.expression? read', same⟩
  · refine .expression fun Γ A found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨domain, read, body, read', same⟩ := found
    exact ⟨domain, first.expression? read, body, (second.opened _).expression? read', same⟩
  · refine .expression fun Γ A found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨domain, read, body, read', same⟩ := found
    exact ⟨domain, first.expression? read, body, (second.opened _).expression? read', same⟩
  · refine .expression fun Γ A found => ?_
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨constant, read, us, read', same⟩ := found
    exact ⟨constant, first.scheme? read, us, within.levels? second read', same⟩
  · refine .expression fun Γ A found => ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
    obtain ⟨family, read, a, read', same⟩ := found
    exact ⟨family, first.family? read, a, second.expression? read', same⟩
  · exact within.claim fun Γ _ B ⟨u, sort, found⟩ => ⟨u, first.types sort, (second.opened _).types found⟩
  · exact within.claim fun Γ _ C ⟨A, B, function, found⟩ =>
      ⟨A, B, first.types function, ((second.opened _).opened _).types found⟩
  · exact .nothing _

theorem ternary {name : String} {x x' y y' z z' : Value} (first : Contains x x') (second : Contains y y')
    (third : Contains z z') : Contains (T.ternary name x y z) (S.ternary name x' y' z') := by
  unfold TypeTheory.ternary
  split
  · exact within.claim fun Γ _ B ⟨A, read, checked, found⟩ =>
      ⟨A, second.expression? read, first.types checked, third.types found⟩
  · exact within.claim fun Γ _ C ⟨A, read, B, body, found⟩ =>
      ⟨A, first.expression? read, B, (second.opened _).types body, (third.opened _).types found⟩
  · exact within.claim fun Γ _ C ⟨A, read, v, body, found⟩ =>
      ⟨A, first.expression? read, v, (second.opened _).types body, (third.opened _).types found⟩
  · exact .nothing _

theorem operation {name : String}
    (typing : name = "derive" → ∀ Γ, T.wellFormed Γ → ∀ e, S.typing Γ e ⊆ T.typing Γ e) {xs ys : List Value}
    (contains : List.Forall₂ Contains xs ys) : Contains (T.operation name xs) (S.operation name ys) :=
  match contains with
  | .nil => .atom name
  | .cons one .nil => within.unary typing one
  | .cons one (.cons two .nil) => within.binary one two
  | .cons one (.cons two (.cons three .nil)) => within.ternary one two three
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => .nothing _

omit within in
/-- A variable is the same in every theory. -/
theorem passing {xs ys : List Value} (same : List.Forall₂ Eq xs ys) :
    T.operation "Local" xs = S.operation "Local" ys := by
  obtain rfl := List.forall₂_eq_eq_eq ▸ same
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl

/-- **The operations of a theory within another one correspond to those of the other**: what they give is contained in
what those give. If the question is among them, this needs that the types given to terms are among those of the
other. -/
theorem corresponds {names : List String}
    (typing : "derive" ∈ names → ∀ Γ, T.wellFormed Γ → ∀ e, S.typing Γ e ⊆ T.typing Γ e) :
    Corresponds Contains Eq T.model S.model names ["Local"] where
  junk := .nothing _
  operation name inside _ _ contains := within.operation (fun same => typing (same ▸ inside)) contains
  introduced same := same ▸ .refl _
  passing name inside _ _ same := by
    obtain rfl := List.mem_singleton.mp inside
    exact passing same
  lam agree := .bound fun given => agree _ _ rfl
  lamMulti _ := .nothing _
  collectionUnit kind := .refl _
  collectionJoin kind x x' y y' first second := by
    cases kind with
    | vec =>
      refine .ofOption fun value found => ?_
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found ⊢
      obtain ⟨u, read, us, read', same⟩ := found
      exact ⟨u, within.level? first read, us, within.levels? second read', same⟩
    | _ => exact .nothing _

end Within

/-! An expression that asks nothing has the same value whatever types the theory gives to terms. -/

section Quiet

variable (T : TypeTheory) (typing : List VExpr → VExpr → Set VExpr)

/-- The theory with another judgment. -/
def judging : TypeTheory := { T with typing := typing }

theorem operation_judging {name : String} : ∀ {xs : List Value}, (name == "derive" && xs.length == 1) = false →
    (T.judging typing).operation name xs = T.operation name xs
  | [], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _, _ => rfl
  | [x], quiet => by
    have other : name ≠ "derive" := by simpa using quiet
    simp only [operation, unary]
    split <;> first | rfl | exact absurd rfl other

mutual
theorem eval_judging : ∀ (pattern : Pattern) (outer : List Value), asks pattern = false →
    eval (T.judging typing).model (stateValuation (T.judging typing).model) outer pattern =
      eval T.model (stateValuation T.model) outer pattern
  | .bvar _, _, _ | .fvar _, _, _ | .multiLambda _ _ _, _, _ => rfl
  | .apply name arguments, outer, quiet => by
    simp only [asks, Bool.or_eq_false_iff] at quiet
    simp only [eval, evalList_judging arguments outer quiet.2]
    refine operation_judging T typing ?_
    rw [evalList_eq_map, List.length_map]
    exact quiet.1
  | .lambda _ body, outer, quiet =>
    congrArg Value.bound (funext fun given => eval_judging body (given.value :: outer) quiet)
  | .subst body replacement, outer, quiet => by
    simp only [asks, Bool.or_eq_false_iff] at quiet
    simp only [eval, eval_judging replacement outer quiet.2, eval_judging body _ quiet.1]
  | .collection kind elements rest, outer, quiet => by
    simp only [eval, evalList_judging elements outer quiet]
    cases rest <;> rfl

theorem evalList_judging : ∀ (patterns : List Pattern) (outer : List Value), asksList patterns = false →
    evalList (T.judging typing).model (stateValuation (T.judging typing).model) outer patterns =
      evalList T.model (stateValuation T.model) outer patterns
  | [], _, _ => rfl
  | pattern :: patterns, outer, quiet => by
    simp only [asksList, Bool.or_eq_false_iff] at quiet
    simp only [evalList, eval_judging pattern outer quiet.1, evalList_judging patterns outer quiet.2]
end

end Quiet

/-- **Two theories that satisfy the clauses**: if the first is within the second, then so are the types that it gives,
to every term. -/
theorem Within.typesOf_subset {S T : TypeTheory} (within : Within S T) (narrow : Satisfies S.model definition)
    (wide : Satisfies T.model definition) (Γ : List VExpr) (e : VExpr) :
    typesOf S.model Γ e ⊆ typesOf T.model Γ e := by
  intro A found
  have run := run_answerAt e
  have related : Within (S.judging T.typing) T :=
    ⟨within.parameters, within.constants, within.wellFormed, within.equalTypes⟩
  have contains := (related.corresponds fun _ _ _ _ => subset_rfl).value (left := stateValuation T.model)
    (right := stateValuation (S.judging T.typing).model) (fun _ _ _ _ => .nothing _) (answerAt id e)
    run.left.plain run.left.performed (List.forall₂_same.mpr fun _ _ => rfl : List.Forall₂ Eq (positions Γ.length) _)
  unfold typesOf at found ⊢
  rw [value_of_steps narrow (leftCommutes S) run.steps, ← eval_judging S T.typing _ _ run.left.quiet] at found
  rw [value_of_steps wide (leftCommutes T) run.steps]
  exact contains.types found

/-- **A checker that satisfies the definition gives only types of Lean**, however it finds them: a type theory whose
constants are constants of the environment, which speaks of all its contexts and takes only convertible types for
equal. -/
theorem Within.sound {env : VEnv} {U : ℕ} (ordered : env.Ordered) {S : TypeTheory} (within : Within S (theory env U))
    (satisfies : Satisfies S.model definition) {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) {e A : VExpr}
    (found : A ∈ typesOf S.model Γ e) : env.HasType U Γ e A :=
  (typing_iff ordered formed e A).mp (within.typesOf_subset satisfies (host_satisfies ordered) Γ e found)

end TypeTheory

end Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs
