module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics
public import Mettapedia.UniversalAlgebra.FreeModel
public import Mathlib.Data.Fin.VecNotation

/-!
# Magma laws as equation systems

The terms, models and derivations of `Magma` are those of `Mettapedia.UniversalAlgebra` for the
signature with one binary operation.

* `termEquiv`: magma terms are the terms over this signature, with the same values
  (`evaluate_toTerm`).
* `mmodels_iff_satisfies`: the models of a list of laws are the models of its equation system.
* `derives_iff_equationalConsequence`: derivability is equational consequence.
* `finSepM_iff_exists_finite_model`: finite separation says that a finite model of the equation
  system refutes the equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma

/-- The signature with one binary operation. -/
def magmaSignature : Signature.{0} where
  Operation := Unit
  arity _ := 2

/-- A magma term as a term over `magmaSignature`. -/
def MagmaTerm.toTerm : MagmaTerm → Term magmaSignature
  | .var n => .var n
  | .ap a b => .op () ![a.toTerm, b.toTerm]

/-- A term over `magmaSignature` as a magma term. -/
def MagmaTerm.ofTerm : Term magmaSignature → MagmaTerm
  | .var n => .var n
  | .op _ arguments =>
      .ap (MagmaTerm.ofTerm (arguments (0 : Fin 2))) (MagmaTerm.ofTerm (arguments (1 : Fin 2)))

theorem ofTerm_toTerm : ∀ t : MagmaTerm, MagmaTerm.ofTerm t.toTerm = t
  | .var _ => rfl
  | .ap a b => congrArg₂ MagmaTerm.ap (ofTerm_toTerm a) (ofTerm_toTerm b)

theorem toTerm_ofTerm : ∀ t : Term magmaSignature, (MagmaTerm.ofTerm t).toTerm = t
  | .var _ => rfl
  | .op _ arguments => by
      have h : ∀ i : Fin 2, ![(MagmaTerm.ofTerm (arguments (0 : Fin 2))).toTerm,
          (MagmaTerm.ofTerm (arguments (1 : Fin 2))).toTerm] i = arguments i :=
        Fin.forall_fin_two.2 ⟨toTerm_ofTerm _, toTerm_ofTerm _⟩
      exact congrArg (Term.op (S := magmaSignature) ()) (funext h)

/-- Magma terms are the terms over `magmaSignature`. -/
def termEquiv : MagmaTerm ≃ Term magmaSignature :=
  ⟨MagmaTerm.toTerm, MagmaTerm.ofTerm, ofTerm_toTerm, toTerm_ofTerm⟩

/-- A binary operation as a model of `magmaSignature`. -/
def magmaModel {M : Type} (op : M → M → M) : Model magmaSignature M :=
  ⟨fun _ arguments => op (arguments (0 : Fin 2)) (arguments (1 : Fin 2))⟩

/-- Every model of `magmaSignature` comes from a binary operation. -/
theorem exists_eq_magmaModel {M : Type} (m : Model magmaSignature M) :
    ∃ op : M → M → M, m = magmaModel op := by
  refine ⟨fun a b => m.interpret () ![a, b], ?_⟩
  obtain ⟨interpret⟩ := m
  refine congrArg Model.mk (funext fun _ => funext fun arguments => ?_)
  have h : ∀ i : Fin 2, arguments i = ![arguments (0 : Fin 2), arguments (1 : Fin 2)] i :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  exact congrArg (interpret ()) (funext h)

theorem evaluate_toTerm {M : Type} (op : M → M → M) (γ : ℕ → M) :
    ∀ t : MagmaTerm, t.toTerm.evaluate (magmaModel op) γ = t.eval op γ
  | .var _ => rfl
  | .ap a b => congrArg₂ op (evaluate_toTerm op γ a) (evaluate_toTerm op γ b)

/-- The equation system of a list of laws. -/
def equationSystem (E : List (MagmaTerm × MagmaTerm)) : EquationSystem magmaSignature :=
  ⟨E.map fun r => (r.1.toTerm, r.2.toTerm)⟩

theorem holds_toTerm_iff {M : Type} (op : M → M → M) (s t : MagmaTerm) :
    Equation.Holds (magmaModel op) (s.toTerm, t.toTerm) ↔ ∀ γ : ℕ → M, s.eval op γ = t.eval op γ :=
  forall_congr' fun γ => by rw [evaluate_toTerm, evaluate_toTerm]

/-- An operation satisfies the laws `E` iff it is a model of their equation system. -/
theorem mmodels_iff_satisfies {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm)) :
    MModels op E ↔ (magmaModel op).Satisfies (equationSystem E) := by
  constructor
  · intro h equation hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hmem
    exact (holds_toTerm_iff op r.1 r.2).2 (h r hr)
  · intro h r hr
    exact (holds_toTerm_iff op r.1 r.2).1 (h _ (List.mem_map.2 ⟨r, hr, rfl⟩))

/-- Derivability from laws is equational consequence. -/
theorem derives_iff_equationalConsequence (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    Derives E s t ↔ EquationalConsequence (equationSystem E) (s.toTerm, t.toTerm) := by
  rw [derives_iff_valid, equationalConsequence_iff_entails]
  constructor
  · intro h M m hm
    obtain ⟨op, rfl⟩ := exists_eq_magmaModel m
    exact (holds_toTerm_iff op s t).2 (h M op ((mmodels_iff_satisfies op E).2 hm))
  · intro h M op hM
    exact (holds_toTerm_iff op s t).1 (h M (magmaModel op) ((mmodels_iff_satisfies op E).1 hM))

/-- Finite separation: some finite model of the equation system refutes the equation. -/
theorem finSepM_iff_exists_finite_model (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    FinSepM E s t ↔ ∃ (M : Type) (_ : Finite M) (m : Model magmaSignature M),
      m.Satisfies (equationSystem E) ∧ ¬ Equation.Holds m (s.toTerm, t.toTerm) := by
  constructor
  · rintro ⟨M, hM, op, hE, γ, hne⟩
    exact ⟨M, hM, magmaModel op, (mmodels_iff_satisfies op E).1 hE,
      fun h => hne ((holds_toTerm_iff op s t).1 h γ)⟩
  · rintro ⟨M, hM, m, hE, hne⟩
    obtain ⟨op, rfl⟩ := exists_eq_magmaModel m
    rw [holds_toTerm_iff] at hne
    push Not at hne
    exact ⟨M, hM, op, (mmodels_iff_satisfies op E).2 hE, hne⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma
