module

public import Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.Host
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource

/-!
# Every term of Dedukti can be asked about, and the answer is its typing

Each term is an expression of the definition (`write`), and different terms are different expressions
(`write_injective`). A variable that the term does not bind is written `Local x`, for a position `x` that is bound
outside; this is also what the clauses for the two binders write.

**Asking `derive` for the types of a term gives exactly the types that it has modulo the signature**
(`typing_iff`; `closed_typing_iff` for the empty context): for every signature, every context and every term, typable
or not. By the theorem on the page `DeduktiLogic`, these are the types `A` for which the page derives `t ∈ A`
(`asked_iff_derives`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF (Term)
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx ctxLookup lift subst0)
open Mettapedia.GSLT.Dedukti (Theory LambdaPiModulo)
open ProofLanguage

/-! ## Questions -/

/-- The expression for a term whose free variables are bound outside the expression. -/
def expressionOf : Term → Pattern
  | .srt .type => .apply "Sort" [.apply "Type" []]
  | .srt .kind => .apply "Sort" [.apply "Kind" []]
  | .con c => .apply "Constant" [.apply c []]
  | .var i => .bvar i
  | .pi A B => .apply "Pi" [expressionOf A, .lambda none (expressionOf B)]
  | .lam A t => .apply "Lam" [expressionOf A, .lambda none (expressionOf t)]
  | .app f a => .apply "App" [expressionOf f, expressionOf a]

/-- **The expression for a term.** A variable that is free in the term is `Local x`, where the position `x` is bound
outside the expression. -/
def write (t : Term) : Pattern :=
  ContextSubstitution.substitute (fun index => .apply "Local" [.bvar index]) (expressionOf t)

/-- The question for the types of a term. -/
def ask (t : Term) : Pattern := .apply "derive" [write t]

/-- The positions of a context, the last one first, as its variables count them. -/
def positions : ℕ → List Value
  | 0 => []
  | size + 1 => .position size :: positions size

/-- **What a host answers for a term in a context**: the value of the question where the variables of the term are the
positions of the context, read in that context. -/
def typesOf (host : FiniteModel Value) (Γ : Ctx) (t : Term) : Set Term :=
  (eval host (stateValuation host) (positions Γ.length) (ask t)).types Γ

/-- For a closed term it is the value of the question, which is a closed expression. -/
theorem typesOf_nil (host : FiniteModel Value) (t : Term) : typesOf host [] t = (value host (ask t)).types [] := rfl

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

variable (Θ : Theory)

/-- **The expression for a term has the term as its value** in each context that has its variables, and no value in
the others. -/
theorem expressionOf_read (t : Term) (Γ : Ctx) (e : Term) :
    (eval (host Θ) (stateValuation (host Θ)) (locals Γ.length) (expressionOf t)).expression? Γ = some e ↔
      e = t ∧ LF.WellScoped Γ.length t := by
  induction t generalizing Γ e with
  | srt s =>
    cases s <;> exact ⟨fun h => ⟨(Option.some.inj h).symm, .srt⟩, fun h => congrArg some h.1.symm⟩
  | con c => exact ⟨fun h => ⟨(Option.some.inj h).symm, .con⟩, fun h => congrArg some h.1.symm⟩
  | var i =>
    change ((locals Γ.length).getD i .undefined).expression? Γ = some e ↔ _
    rw [locals_getD]
    split
    next inside =>
      have index : indexAt? Γ (Γ.length - 1 - i) = some i := by
        rw [indexAt?, ite_eq_left (by omega)]
        congr 1
        omega
      simp only [Value.expression?_expression, variableAt, index, Option.map_some, Option.some.injEq]
      exact ⟨fun h => ⟨h.symm, .var inside⟩, fun h => h.1.symm⟩
    next outside =>
      refine ⟨fun h => (Option.some_ne_none _ h.symm).elim, fun h => ?_⟩
      cases h.2 with | var inside => exact absurd inside outside
  | app f a ih ih' =>
    change (do return Term.app (← Value.expression? _ Γ) (← Value.expression? _ Γ)) = some e ↔ _
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ih, ih', Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨_, ⟨rfl, first⟩, _, ⟨rfl, second⟩, rfl⟩
      exact ⟨rfl, .app first second⟩
    · rintro ⟨rfl, inScope⟩
      cases inScope with | app first second => exact ⟨_, ⟨rfl, first⟩, _, ⟨rfl, second⟩, rfl⟩
  | lam A t ih ih' =>
    change (do
      let A ← Value.expression? _ Γ
      return Term.lam A (← Value.expression? (eval (host Θ) _ (locals (A :: Γ).length) _) (A :: Γ))) = some e ↔ _
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ih, ih', Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨_, ⟨rfl, first⟩, _, ⟨rfl, second⟩, rfl⟩
      exact ⟨rfl, .lam first second⟩
    · rintro ⟨rfl, inScope⟩
      cases inScope with | lam first second => exact ⟨_, ⟨rfl, first⟩, _, ⟨rfl, second⟩, rfl⟩
  | pi A B ih ih' =>
    change (do
      let A ← Value.expression? _ Γ
      return Term.pi A (← Value.expression? (eval (host Θ) _ (locals (A :: Γ).length) _) (A :: Γ))) = some e ↔ _
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ih, ih', Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨_, ⟨rfl, first⟩, _, ⟨rfl, second⟩, rfl⟩
      exact ⟨rfl, .pi first second⟩
    · rintro ⟨rfl, inScope⟩
      cases inScope with | pi first second => exact ⟨_, ⟨rfl, first⟩, _, ⟨rfl, second⟩, rfl⟩

/-- The same where the variables of the term are written as positions. -/
theorem write_read (t : Term) (Γ : Ctx) (e : Term) :
    (eval (host Θ) (stateValuation (host Θ)) (positions Γ.length) (write t)).expression? Γ = some e ↔
      e = t ∧ LF.WellScoped Γ.length t := by
  rw [← expressionOf_read Θ, write]
  refine iff_of_eq (congrArg (fun x : Value => x.expression? Γ = some e) ?_)
  refine eval_substitute (stateValuation_independent _) _ _ _ _ fun index => ?_
  change unary Θ "Local" ((positions Γ.length).getD index .undefined) = (locals Γ.length).getD index .undefined
  rw [positions_getD, locals_getD]
  split <;> rfl

end Reading

/-- Different terms are different expressions. -/
theorem write_injective : Function.Injective write := by
  intro t t' same
  obtain ⟨size, inScope⟩ : ∃ size, LF.WellScoped size (.app t t') := by
    have somewhere : ∀ t : Term, ∃ size, LF.WellScoped size t := by
      intro t
      induction t with
      | srt => exact ⟨0, .srt⟩
      | con => exact ⟨0, .con⟩
      | var i => exact ⟨i + 1, .var (Nat.lt_succ_self i)⟩
      | app _ _ ih ih' | lam _ _ ih ih' | pi _ _ ih ih' =>
        obtain ⟨size, first⟩ := ih
        obtain ⟨size', second⟩ := ih'
        refine ⟨size + size', ?_⟩
        constructor
        · exact first.mono (by omega)
        · exact second.mono (by omega)
    exact somewhere _
  cases inScope with
  | app first second =>
    have length : (List.replicate size (Term.srt .type)).length = size := List.length_replicate
    have one := (write_read (Mettapedia.GSLT.Dedukti.Example.withRule) t (List.replicate size (.srt .type)) t).mpr
      ⟨rfl, by rwa [length]⟩
    rw [same] at one
    exact ((write_read _ t' _ t).mp one).1

/-! ## The answer is the typing -/

variable {Θ : Theory} {Γ : Ctx}

/-- A term that has a type mentions variables of the context only. -/
theorem scoped_of_typed {t A : Term} (typed : LambdaPiModulo Θ Γ t A) : LF.WellScoped Γ.length t := by
  induction typed with
  | sort => exact .srt
  | con => exact .con
  | var found => exact .var (by
      rw [Mettapedia.GSLT.Dedukti.ctxLookup_eq_getElem?, Option.map_eq_some_iff] at found
      obtain ⟨_, at_, _⟩ := found
      exact (List.getElem?_eq_some_iff.mp at_).1)
  | pi _ _ _ ih ih' => exact .pi ih ih'
  | lam _ _ _ _ ih _ ih' => exact .lam ih ih'
  | app _ _ ih ih' => exact .app ih ih'
  | conv _ _ _ ih => exact ih

/-- **The definition is Dedukti's typing.** What one obtains by asking for the types of a term are exactly the types
that it has in the λΠ-calculus modulo the signature. -/
theorem typing_iff (t A : Term) : A ∈ typesOf (host Θ) Γ t ↔ LambdaPiModulo Θ Γ t A := by
  change (∃ e, Value.expression? _ Γ = some e ∧ LambdaPiModulo Θ Γ e A) ↔ _
  simp only [write_read]
  constructor
  · rintro ⟨_, ⟨rfl, _⟩, typed⟩
    exact typed
  · intro typed
    exact ⟨t, ⟨rfl, scoped_of_typed typed⟩, typed⟩

/-- For a term of the empty context, the value of the question is the set of its types. -/
theorem closed_typing_iff (t A : Term) : A ∈ (value (host Θ) (ask t)).types [] ↔ LambdaPiModulo Θ [] t A :=
  typing_iff (Γ := []) t A

open Mettapedia.GSLT.Compilation.Correctness Mettapedia.Logic.TierZero.Adequacy in
/-- **Asking agrees with the logic.** The types that one obtains by asking are those for which the page
`DeduktiLogic` derives that the term has them. -/
theorem asked_iff_derives {V : Type} [DecidableEq V]
    (C : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V)))
    (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) (context : DeduktiLogicSource.InScope Γ) {t A : Term}
    (term : LF.WellScoped Γ.length t) (type : LF.WellScoped Γ.length A) :
    A ∈ typesOf (host Θ) Γ t ↔ DeduktiLogicSource.Derives Θ C ⟨DeduktiLogicSource.scopeOf Γ,
      DeduktiLogicSource.hypotheses Γ, DeduktiLogicSource.typed
        (DeduktiLogicSource.encode (DeduktiLogicSource.variableAt Γ) t)
        (DeduktiLogicSource.encode (DeduktiLogicSource.variableAt Γ) A)⟩ :=
  (typing_iff t A).trans (DeduktiLogicSource.agreement C bodies types context term type).symm

end Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs

#print axioms Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.definition_loaded
#print axioms Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.host_satisfies
#print axioms Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.typing_iff
#print axioms Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.asked_iff_derives
#print axioms Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.write_injective
