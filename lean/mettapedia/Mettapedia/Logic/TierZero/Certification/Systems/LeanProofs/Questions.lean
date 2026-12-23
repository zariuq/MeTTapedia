module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Host
public import Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch

/-!
# Every term of Lean can be asked about, and the answer is its typing

Each term of lean4lean is an expression of the definition (`write`), and different terms are different expressions
(`write_injective`). A variable that the term does not bind is written `Local x`, for a position `x` that is
bound outside; this is also what the clauses for the two binders write.

**Asking `derive` for the type of a term gives exactly the types that it has in lean4lean's theory**
(`typing_iff`; `closed_typing_iff` for the empty context): for every term, typable or not, in every
well-formed context of an ordered environment. By the reading of the module `LeanLogic`, these are the types `A` for
which that logic derives `e ≡ e : A` (`asked_iff_derives`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Lean4Lean
open ProofLanguage
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch

/-! ## Questions -/

/-- **The expression for a term of Lean.** A variable that is free in the term is `Local x`, where `x` is bound
outside the expression. -/
def write (e : VExpr) : Pattern :=
  ContextSubstitution.substitute (fun index => .apply "Local" [.bvar index]) (Candidates.term e)

/-- The question for the types of a term. -/
def ask (e : VExpr) : Pattern := .apply "derive" [write e]

/-- The positions of a context, the last one first, as its variables count them. -/
def positions : ℕ → List Value
  | 0 => []
  | size + 1 => .position size :: positions size

/-- **The types that a host finds for a term in a context**: the value of the question where the variables of the term
are the positions of the context, read in that context. -/
def typesOf (host : FiniteModel Value) (Γ : List VExpr) (e : VExpr) : Set VExpr :=
  (eval host (stateValuation host) (positions Γ.length) (ask e)).types Γ

/-- For a closed term it is the value of the question, which is a closed expression. -/
theorem typesOf_nil (host : FiniteModel Value) (e : VExpr) :
    typesOf host [] e = (value host (ask e)).types [] := rfl

/-! ## The value of the expression for a term -/

/-- The variables of a context, the last one first. -/
def locals : ℕ → List Value
  | 0 => []
  | size + 1 => .expression (variableAt size) :: locals size

theorem locals_getD (size index : ℕ) : (locals size).getD index .undefined =
    if index < size then .expression (variableAt (size - 1 - index)) else .undefined := by
  induction size generalizing index with
  | zero => simp [locals]
  | succ size ih =>
    cases index with
    | zero => simp [locals]
    | succ index =>
      simp only [locals, List.getD_cons_succ, ih, Nat.add_lt_add_iff_right, Nat.add_sub_cancel]
      rw [Nat.sub_sub, Nat.add_comm]

theorem positions_getD (size index : ℕ) : (positions size).getD index .undefined =
    if index < size then .position (size - 1 - index) else .undefined := by
  induction size generalizing index with
  | zero => simp [positions]
  | succ size ih =>
    cases index with
    | zero => simp [positions]
    | succ index =>
      simp only [positions, List.getD_cons_succ, ih, Nat.add_lt_add_iff_right, Nat.add_sub_cancel]
      rw [Nat.sub_sub, Nat.add_comm]

section Reading

variable (T : TypeTheory)

theorem level_read (outer : List Value) (u : VLevel) :
    (eval T.model (stateValuation T.model) outer (Candidates.universeTerm u)).level? T.parameters =
      if u.WF T.parameters then some u else none := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change (T.unary "lean:succ" (eval T.model (stateValuation T.model) outer (Candidates.universeTerm u))).level?
      T.parameters = _
    simp only [TypeTheory.unary, ih]
    by_cases inScope : u.WF T.parameters <;> simp [Value.level?, VLevel.WF, inScope]
  | max u v ih ih' =>
    change (T.binary "lean:max" (eval T.model (stateValuation T.model) outer (Candidates.universeTerm u))
      (eval T.model (stateValuation T.model) outer (Candidates.universeTerm v))).level? T.parameters = _
    simp only [TypeTheory.binary, ih, ih']
    by_cases one : u.WF T.parameters <;> by_cases two : v.WF T.parameters <;>
      simp [Value.level?, VLevel.WF, one, two]
  | imax u v ih ih' =>
    change (T.binary "lean:imax" (eval T.model (stateValuation T.model) outer (Candidates.universeTerm u))
      (eval T.model (stateValuation T.model) outer (Candidates.universeTerm v))).level? T.parameters = _
    simp only [TypeTheory.binary, ih, ih']
    by_cases one : u.WF T.parameters <;> by_cases two : v.WF T.parameters <;>
      simp [Value.level?, VLevel.WF, one, two]
  | param i =>
    simp [Candidates.universeTerm, LeanHypothetical.ap, eval, evalList, TypeTheory.model, TypeTheory.operation,
      TypeTheory.unary, Value.index?, Nat.toNat?_repr, Value.level?]

/-- A level before a list of levels. -/
theorem levels?_join (first rest : Value) : (T.model.collectionJoin .vec first rest).levels? T.parameters =
    (first.level? T.parameters).bind fun u => (rest.levels? T.parameters).map (u :: ·) := by
  change (Value.ofOption do return .levels ((← first.level? T.parameters) :: (← rest.levels? T.parameters))).levels?
    T.parameters = _
  cases one : first.level? T.parameters with
  | none => rfl
  | some u =>
    cases more : rest.levels? T.parameters with
    | none => rfl
    | some us =>
      exact Value.levels?_levels (List.forall_mem_cons.mpr
        ⟨Value.inScope_of_level? one, Value.inScope_of_levels? more⟩)

theorem levels_read (outer : List Value) (us : List VLevel) :
    (eval T.model (stateValuation T.model) outer
      (.collection .vec (us.map Candidates.universeTerm) none)).levels? T.parameters =
        if ∀ u ∈ us, u.WF T.parameters then some us else none := by
  simp only [eval, evalList_eq_map]
  induction us with
  | nil => simp [restValue, TypeTheory.model, Value.levels?]
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, levels?_join, level_read, ih]
    by_cases more : ∀ u ∈ us, u.WF T.parameters
    · by_cases one : u.WF T.parameters <;> simp [one, eq_true more]
    · by_cases one : u.WF T.parameters <;> simp [one, eq_false more]

theorem name_read (outer : List Value) (c : Name) :
    (eval T.model (stateValuation T.model) outer (Candidates.name c)).name? = some c := by
  induction c with
  | anonymous => rfl
  | str p s ih =>
    change (T.binary "lean:str" (eval T.model (stateValuation T.model) outer (Candidates.name p)) (.atom s)).name? = _
    simp only [TypeTheory.binary, ih, Value.text?]
    rfl
  | num p k ih =>
    change (T.binary "lean:num" (eval T.model (stateValuation T.model) outer (Candidates.name p))
      (.atom k.repr)).name? = _
    simp only [TypeTheory.binary, ih, Value.index?, Nat.toNat?_repr]
    rfl

/-- **The expression for a term has the term as its value**, in a context in which the term is in scope; it has no
value in others. -/
theorem term_read (e e' : VExpr) (Γ : List VExpr) :
    (eval T.model (stateValuation T.model) (locals Γ.length) (Candidates.term e)).expression? Γ = some e' ↔
      InScope T.parameters Γ.length e ∧ e = e' := by
  induction e generalizing Γ e' with
  | bvar index =>
    change ((locals Γ.length).getD index .undefined).expression? Γ = some e' ↔ _
    rw [locals_getD]
    by_cases inside : index < Γ.length
    · have found : Γ.length - 1 - (Γ.length - 1 - index) = index := by omega
      simp [inside, variableAt, indexAt?, InScope, VExpr.ClosedN, VExpr.LevelWF, found,
        show Γ.length - 1 - index < Γ.length by omega]
    · simp [inside, InScope, VExpr.ClosedN]
  | sort u =>
    change (T.unary "lean:sort" (eval T.model (stateValuation T.model) (locals Γ.length)
      (Candidates.universeTerm u))).expression? Γ = some e' ↔ _
    simp only [TypeTheory.unary, Value.expression?_expression, level_read]
    by_cases inScope : u.WF T.parameters <;> simp [inScope, InScope, VExpr.ClosedN, VExpr.LevelWF]
  | const c us =>
    have name := name_read T (locals Γ.length) c
    have levels := levels_read T (locals Γ.length) us
    simp only [Candidates.term, LeanHypothetical.ap]
    rw [eval, evalList, evalList, evalList]
    change (T.binary "lean:const" _ _).expression? Γ = some e' ↔ _
    simp only [TypeTheory.binary, Value.expression?_expression, name, levels]
    by_cases inScope : ∀ u ∈ us, u.WF T.parameters
    · simp [InScope, VExpr.ClosedN, VExpr.LevelWF, eq_true inScope]
    · simp [InScope, VExpr.LevelWF, eq_false inScope]
  | app f x ih ih' =>
    change (T.binary "lean:app" (eval T.model (stateValuation T.model) (locals Γ.length) (Candidates.term f))
      (eval T.model (stateValuation T.model) (locals Γ.length) (Candidates.term x))).expression? Γ = some e' ↔ _
    simp only [TypeTheory.binary, Value.expression?_expression, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, ih, ih']
    constructor
    · rintro ⟨_, ⟨one, rfl⟩, _, ⟨two, rfl⟩, rfl⟩
      exact ⟨⟨⟨one.1, two.1⟩, one.2, two.2⟩, rfl⟩
    · rintro ⟨⟨⟨one, two⟩, one', two'⟩, rfl⟩
      exact ⟨_, ⟨⟨one, one'⟩, rfl⟩, _, ⟨⟨two, two'⟩, rfl⟩, rfl⟩
  | lam A b ih ih' =>
    change (T.binary "lean:lam" (eval T.model (stateValuation T.model) (locals Γ.length) (Candidates.term A))
      (.bound fun given => eval T.model (stateValuation T.model) (given.value :: locals Γ.length)
        (Candidates.term b))).expression? Γ = some e' ↔ _
    have body := fun (A' e' : VExpr) => ih' e' (A' :: Γ)
    simp only [locals, List.length_cons] at body
    simp only [TypeTheory.binary, Value.expression?_expression, Value.opened_bound, Introduced.value,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, ih, body]
    constructor
    · rintro ⟨_, ⟨one, rfl⟩, _, ⟨two, rfl⟩, rfl⟩
      exact ⟨⟨⟨one.1, two.1⟩, one.2, two.2⟩, rfl⟩
    · rintro ⟨⟨⟨one, two⟩, one', two'⟩, rfl⟩
      exact ⟨_, ⟨⟨one, one'⟩, rfl⟩, _, ⟨⟨two, two'⟩, rfl⟩, rfl⟩
  | forallE A b ih ih' =>
    change (T.binary "lean:pi" (eval T.model (stateValuation T.model) (locals Γ.length) (Candidates.term A))
      (.bound fun given => eval T.model (stateValuation T.model) (given.value :: locals Γ.length)
        (Candidates.term b))).expression? Γ = some e' ↔ _
    have body := fun (A' e' : VExpr) => ih' e' (A' :: Γ)
    simp only [locals, List.length_cons] at body
    simp only [TypeTheory.binary, Value.expression?_expression, Value.opened_bound, Introduced.value,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, ih, body]
    constructor
    · rintro ⟨_, ⟨one, rfl⟩, _, ⟨two, rfl⟩, rfl⟩
      exact ⟨⟨⟨one.1, two.1⟩, one.2, two.2⟩, rfl⟩
    · rintro ⟨⟨⟨one, two⟩, one', two'⟩, rfl⟩
      exact ⟨_, ⟨⟨one, one'⟩, rfl⟩, _, ⟨⟨two, two'⟩, rfl⟩, rfl⟩

/-- The same where the variables of the term are written as positions. -/
theorem write_read (e e' : VExpr) (Γ : List VExpr) :
    (eval T.model (stateValuation T.model) (positions Γ.length) (write e)).expression? Γ = some e' ↔
      InScope T.parameters Γ.length e ∧ e = e' := by
  rw [← term_read T e e' Γ, write]
  have same : eval T.model (stateValuation T.model) (positions Γ.length)
      (ContextSubstitution.substitute (fun index => .apply "Local" [.bvar index]) (Candidates.term e)) =
        eval T.model (stateValuation T.model) (locals Γ.length) (Candidates.term e) := by
    refine eval_substitute (stateValuation_independent _) _ _ _ _ fun index => ?_
    change T.unary "Local" ((positions Γ.length).getD index .undefined) = (locals Γ.length).getD index .undefined
    rw [positions_getD, locals_getD]
    split <;> rfl
  rw [same]

/-- **The answer to the question for a term** is what the theory gives for it, where it is in scope. -/
theorem mem_typesOf_model {Γ : List VExpr} (formed : T.wellFormed Γ) (e A : VExpr) :
    A ∈ typesOf T.model Γ e ↔ InScope T.parameters Γ.length e ∧ A ∈ T.typing Γ e := by
  refine (TypeTheory.mem_derive formed).trans ?_
  simp only [write_read]
  constructor
  · rintro ⟨_, ⟨inScope, rfl⟩, typed⟩
    exact ⟨inScope, typed⟩
  · rintro ⟨inScope, typed⟩
    exact ⟨e, ⟨inScope, rfl⟩, typed⟩

end Reading

/-- Every term is in scope of enough variables and parameters. -/
theorem inScope_somewhere (e : VExpr) : ∃ size, ∀ more, size ≤ more → InScope more more e := by
  have level : ∀ u : VLevel, ∃ size, ∀ more, size ≤ more → u.WF more := by
    intro u
    induction u with
    | zero => exact ⟨0, fun _ _ => trivial⟩
    | succ _ ih => exact ih
    | max _ _ ih ih' | imax _ _ ih ih' =>
      obtain ⟨size, one⟩ := ih
      obtain ⟨size', two⟩ := ih'
      exact ⟨size + size', fun more le => ⟨one more (by omega), two more (by omega)⟩⟩
    | param i => exact ⟨i + 1, fun _ le => le⟩
  induction e with
  | bvar index => exact ⟨index + 1, fun _ le => ⟨le, trivial⟩⟩
  | sort u =>
    obtain ⟨size, inScope⟩ := level u
    exact ⟨size, fun more le => ⟨trivial, inScope more le⟩⟩
  | const c us =>
    have all : ∃ size, ∀ more, size ≤ more → ∀ u ∈ us, u.WF more := by
      induction us with
      | nil => exact ⟨0, by simp⟩
      | cons u us ih =>
        obtain ⟨size, one⟩ := level u
        obtain ⟨size', rest⟩ := ih
        exact ⟨size + size', fun more le =>
          List.forall_mem_cons.mpr ⟨one more (by omega), rest more (by omega)⟩⟩
    obtain ⟨size, inScope⟩ := all
    exact ⟨size, fun more le => ⟨trivial, inScope more le⟩⟩
  | app _ _ ih ih' =>
    obtain ⟨size, one⟩ := ih
    obtain ⟨size', two⟩ := ih'
    refine ⟨size + size', fun more le => ?_⟩
    have one := one more (by omega)
    have two := two more (by omega)
    exact ⟨⟨one.1, two.1⟩, one.2, two.2⟩
  | lam _ _ ih ih' | forallE _ _ ih ih' =>
    obtain ⟨size, one⟩ := ih
    obtain ⟨size', two⟩ := ih'
    refine ⟨size + size', fun more le => ?_⟩
    have one := one more (by omega)
    have two := two more (by omega)
    exact ⟨⟨one.1, two.1.mono (by omega)⟩, one.2, two.2⟩

/-- Different terms are different expressions. -/
theorem write_injective : Function.Injective write := by
  intro e e' same
  obtain ⟨size, inScope⟩ := inScope_somewhere (.app e e')
  obtain ⟨⟨closed, closed'⟩, levels, levels'⟩ := inScope size (Nat.le_refl _)
  have length : (List.replicate size (VExpr.sort .zero)).length = size := List.length_replicate
  have one := (write_read (theory .empty size) e e (List.replicate size (.sort .zero))).mpr
    ⟨by rw [length]; exact ⟨closed, levels⟩, rfl⟩
  have two := (write_read (theory .empty size) e' e' (List.replicate size (.sort .zero))).mpr
    ⟨by rw [length]; exact ⟨closed', levels'⟩, rfl⟩
  rw [same, two] at one
  exact (Option.some.inj one).symm

/-! ## The answer is the typing -/

section Typing

variable {env : VEnv} {U : ℕ} (ordered : env.Ordered)
include ordered

/-- **The definition is Lean's typing.** In a well-formed context of an ordered environment, what one obtains by asking
for the types of a term are exactly the types that lean4lean's judgment gives it. -/
theorem typing_iff {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) (e A : VExpr) :
    A ∈ typesOf (host env U) Γ e ↔ env.HasType U Γ e A :=
  (mem_typesOf_model (theory env U) formed e A).trans
    ⟨fun typed => typed.2, fun typed => ⟨inScope_of_typed ordered formed typed, typed⟩⟩

/-- For a term of the empty context, the value of the question is the set of its types. -/
theorem closed_typing_iff (e A : VExpr) : A ∈ (value (host env U) (ask e)).types [] ↔ env.HasType U [] e A :=
  typing_iff ordered (Γ := []) trivial e A

/-- **Asking agrees with the logic.** The types that one obtains by asking are those for which the logic of the module
`LeanLogic` derives that the term is equal to itself. -/
theorem asked_iff_derives {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) (e A : VExpr) :
    A ∈ typesOf (host env U) Γ e ↔ LeanLogicSource.derives env U LeanLogicSource.source
      ⟨Γ.length, LeanHypothetical.hyps Γ, LeanHypothetical.eqJ e e A⟩ :=
  (typing_iff ordered formed e A).trans
    (LeanLogicSource.derivable_iff env U (LeanCore.EnvClosed.of_ordered ordered) Γ e e A).symm

end Typing

end Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs
