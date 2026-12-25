module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.TheoryAgreement
public import Mettapedia.GSLT.Dedukti.GraphModels
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands

/-!
# Levels on Dedukti's page: a symbol that is associative and commutative

`LevelTheory` in `DeduktiLogic.module` is the λΠ-calculus of the page with three constants, `Level`, `zero` and `max`,
and three equations: `max` is associative and commutative, and `zero` is its unit. In a file of Dedukti one word at the
declaration of `max` says the same.

* `language_eq` and `inferences_read`: what the loader reads from the file.
* `agreement`: the page with this theory is the λΠ-calculus with these constants and equations.
* `needed`: each of the three equations is needed. The page derives it, and the page that has all other lines does not.
  For each one there is a graph model in which the other two equations hold and this one fails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule commutes associates absorbs)

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#module_theory "../../../../../../../metta/gslt/module/DeduktiLogic.module" LevelTheory
end

namespace Levels
open Theories (Text expression)
open Mettapedia.GSLT.Dedukti (sum inst wellScoped_of_test)
open Mettapedia.GSLT.Dedukti.GraphModels
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.LanguageDef.LF (WellScoped)
open GuardedPremises (Query)
open FamilyFormation (equation)

/-! ## The theory and its page -/

abbrev level : LF.Term := .con "Level"
abbrev zero : LF.Term := .con "zero"
/-- The greater one of two levels. -/
abbrev greater (x y : LF.Term) : LF.Term := sum "max" x y

/-- **The theory of levels as an author writes it.** -/
def text : Text where
  constants := [("Level", .srt .type), ("zero", level), ("max", .pi level (.pi level level))]
  equations := [(["a", "b", "c"], (associates "max").lhs, (associates "max").rhs),
    (["a", "b"], (commutes "max").lhs, (commutes "max").rhs),
    (["a"], (absorbs "max" zero).lhs, (absorbs "max" zero).rhs)]

theorem proper : text.Proper := Text.proper_of_test (by decide +kernel)

/-- The signature on the page, as the kernel reads it from the file. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] LevelTheory.module).toOption.get (by decide +kernel)).declarations

theorem families_eq : page.families = families := by kernel_reflexivity

/-- The equations and the inferences as they are written on the page. -/
def rules : List (Scheme H ParametricDecode.Rule) :=
  (families_eq ▸ page.signature : ParametricDecode.Declarations (ParametricDecode.heads families)).rules

theorem page_read : ParametricDeclarations.readNamed [] LevelTheory.module =
    .ok ⟨["LevelTheory"], ⟨families, Theories.page text.declared rules⟩⟩ := by kernel_reflexivity

/-- **What the loader reads from the file**: the sorts, the operations and the judgment of the logic, and the three
constants. -/
theorem language_eq : LevelTheory.language = .ok ⟨families, Theories.page text.declared rules⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

/-- **Its inferences are those of the logic, the three equations and the three types.** -/
theorem inferences_read : FamilyFormation.readings (Theories.page text.declared rules) =
    .ok (text.inferences rules) := by kernel_reflexivity

/-! ## What the page derives -/

/-- `max` is declared as associative and commutative. -/
theorem isSum : text.theory.IsSum "max" :=
  ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, ⟨_, List.mem_cons_self, rfl⟩⟩

/-- `zero` is declared as its unit. -/
theorem hasUnit : text.theory.HasUnit "max" zero :=
  ⟨.con, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩⟩

section
variable {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (Theories.names (V := V) text.declared))

section
variable {Δ : Ctx} (context : InScope Δ)
include context

/-- **The page with the theory of levels is the λΠ-calculus with these three constants and three rewrite rules.** It
derives `t ∈ A` from the hypotheses of a context exactly when `t` has the type `A` in this context, where terms are
compared modulo the associativity and commutativity of `max` and its unit `zero`. -/
theorem agreement {t A : LF.Term} (term : WellScoped Δ.length t) (type : WellScoped Δ.length A) :
    text.Derives rules C ⟨scopeOf Δ, Theories.hypotheses Δ, Theories.typed (expression Δ t) (expression Δ A)⟩ ↔
      LambdaPiModulo text.theory Δ t A := Theories.agreement proper inferences_read C context term type

/-- It derives `l == r` exactly when the two terms are convertible. -/
theorem agreement_equal {l r : LF.Term} (left : WellScoped Δ.length l) (right : WellScoped Δ.length r) :
    text.Derives rules C ⟨scopeOf Δ, Theories.hypotheses Δ, equation (expression Δ l) (expression Δ r)⟩ ↔
      Conv text.theory l r := Theories.agreement_equal proper inferences_read C context left right
end

/-- `max y (max x zero) == max x y`, for two levels `x` and `y`. -/
example : text.Derives rules C ⟨scopeOf [level, level], Theories.hypotheses [level, level],
    equation (expression [level, level] (greater (.var 0) (greater (.var 1) zero)))
      (expression [level, level] (greater (.var 1) (.var 0)))⟩ :=
  (agreement_equal C (Δ := [level, level]) ⟨.con, .con, trivial⟩ (wellScoped_of_test _ _ rfl)
    (wellScoped_of_test _ _ rfl)).mpr
    (.trans _ _ _ (GSLT.Dedukti.Conv.sum (.refl _) (hasUnit.right _)) (isSum.comm _ _))
end

/-! ## Each of the three equations is needed

A page with one equation fewer has all other lines of the page. It does not derive the equation that is left out. -/

/-- The inferences of the page without the `i`-th equation. -/
abbrev rulesWithout (i : Nat) : List (Scheme H ParametricDecode.Rule) := rules.eraseIdx (6 + i)

theorem inferences_without : ∀ i < 3, FamilyFormation.readings (Theories.page text.declared (rulesWithout i)) =
    .ok ((text.without i).inferences (rulesWithout i))
  | 0, _ => by kernel_reflexivity
  | 1, _ => by kernel_reflexivity
  | 2, _ => by kernel_reflexivity

/-- The difference of two numbers. This is commutative, zero is its unit, and it is not associative. -/
def difference (m n : Nat) : Nat := (m - n) + (n - m)

/-- What `max` and `zero` stand for in the model without the `i`-th equation: the difference and the number zero, or a
function that takes its first argument, or a function without any value. -/
noncomputable def constants : Nat → String → Set Token
  | 0, "max" => pointwise (D := GSLT.Core.GraphModel.naturalModel) difference
  | 1, "max" => binary fun x _ => x
  | _, "max" => ∅
  | _, _ => number 0

section
variable (ρ : GSLT.GraphTheory.Env GSLT.Core.GraphModel.naturalModel) (x y : LF.Term)

theorem reading_difference : reading (constants 0) ρ (greater x y) =
    Set.image2 (α := Token) (β := Token) difference (reading (constants 0) ρ x) (reading (constants 0) ρ y) :=
  apply_pointwise (D := GSLT.Core.GraphModel.naturalModel) difference _ _

theorem reading_first : reading (constants 1) ρ (greater x y) = reading (constants 1) ρ x :=
  apply_binary (f := fun x _ => x) (fun _ => ScottContinuous.id) ScottContinuous.const _ _

theorem reading_nothing : reading (constants 2) ρ (greater x y) = ∅ :=
  (congrArg (GSLT.Core.GraphModel.naturalModel.apply · _)
    (GSLT.Core.GraphModel.naturalModel.apply_empty (reading (constants 2) ρ x))).trans
      (GSLT.Core.GraphModel.naturalModel.apply_empty _)
end

/-- The other two equations hold in the model. -/
theorem others_hold (ρ : GSLT.GraphTheory.Env GSLT.Core.GraphModel.naturalModel) :
    ∀ i < 3, ∀ e ∈ (text.without i).equations, reading (constants i) ρ e.2.1 = reading (constants i) ρ e.2.2
  | 0, _ => List.forall_mem_cons.mpr ⟨by
      show reading _ _ (greater _ _) = reading _ _ (greater _ _)
      rw [reading_difference, reading_difference]
      exact Set.image2_comm fun m n : Nat => Nat.add_comm (m - n) (n - m),
    List.forall_mem_singleton.mpr (by
      show reading _ _ (greater _ _) = reading _ _ _
      rw [reading_difference]
      exact (Set.image2_singleton_right (α := Nat) (β := Nat)).trans ((Set.image_congr fun m _ => by
        simp only [difference, Nat.sub_zero, Nat.zero_sub, Nat.add_zero]).trans (Set.image_id' _)))⟩
  | 1, _ => List.forall_mem_cons.mpr ⟨by
      show reading _ _ (greater (greater _ _) _) = reading _ _ (greater _ _)
      rw [reading_first, reading_first, reading_first],
    List.forall_mem_singleton.mpr (reading_first ρ _ _)⟩
  | 2, _ => List.forall_mem_cons.mpr ⟨(reading_nothing ρ _ _).trans (reading_nothing ρ _ _).symm,
    List.forall_mem_singleton.mpr ((reading_nothing ρ _ _).trans (reading_nothing ρ _ _).symm)⟩

theorem others_modelled (i : Fin 3) : Models (constants i) (text.without i).theory where
  body _ _ found := nomatch found
  rule := fun _ ⟨e, inside, same⟩ ρ => same ▸ others_hold ρ i i.isLt e inside

/-- Three values for the variables. -/
def values : GSLT.GraphTheory.Env GSLT.Core.GraphModel.naturalModel
  | 0 => number 3
  | 1 => number 2
  | _ => number 1

/-- The equation that is left out does not hold in the model. -/
theorem left_out_fails : ∀ i : Fin 3,
    reading (constants i) values text.equations[i].2.1 ≠ reading (constants i) values text.equations[i].2.2
  | 0 => fun same => by
      change reading (constants 0) _ (greater (greater _ _) _) =
        reading (constants 0) _ (greater _ (greater _ _)) at same
      rw [reading_difference, reading_difference, reading_difference, reading_difference] at same
      have value := pointwise_number difference
      exact absurd (number_injective (((congrArg (Set.image2 _ · _) (value 1 2)).trans (value _ 3)).symm.trans
        (same.trans ((congrArg (Set.image2 _ _) (value 2 3)).trans (value 1 _))))) (by decide)
  | 1 => fun same => by
      change reading (constants 1) _ (greater _ _) = reading (constants 1) _ (greater _ _) at same
      rw [reading_first, reading_first] at same
      exact absurd (number_injective (m := 2) (n := 3) same) (by decide)
  | 2 => fun same => by
      change reading (constants 2) _ (greater _ _) = number 3 at same
      rw [reading_nothing] at same
      exact (Set.singleton_nonempty (α := Nat) 3).ne_empty same.symm

section
variable {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (Theories.names (V := V) text.declared))

/-- A variable of the type `Level` for each unknown of the `i`-th equation. -/
abbrev unknowns (i : Fin 3) : Ctx := List.replicate text.equations[i].1.length level

/-- The `i`-th equation for these variables. -/
def asked (i : Fin 3) : Query Judged (Theories.names (V := V) text.declared) :=
  ⟨scopeOf (unknowns i), Theories.hypotheses (unknowns i),
    equation (expression (unknowns i) text.equations[i].2.1) (expression (unknowns i) text.equations[i].2.2)⟩

theorem at_variables : ∀ i : Fin 3, inst .var text.equations[i].2.1 = text.equations[i].2.1 ∧
    inst .var text.equations[i].2.2 = text.equations[i].2.2
  | 0 => ⟨rfl, rfl⟩
  | 1 => ⟨rfl, rfl⟩
  | 2 => ⟨rfl, rfl⟩

theorem levels_inScope : ∀ n, InScope (List.replicate n level)
  | 0 => trivial
  | n + 1 => ⟨.con, levels_inScope n⟩

/-- **Each of the three equations is needed.** The page derives it. The page that has all lines but this one does
not. -/
theorem needed (i : Fin 3) :
    text.Derives rules C (asked i) ∧ ¬ (text.without i).Derives (rulesWithout i) C (asked i) := by
  have member : text.equations[i] ∈ text.equations := List.getElem_mem _
  obtain ⟨⟨left, right⟩, -⟩ := proper.equations _ member
  rw [← List.length_replicate (n := text.equations[i].1.length) (a := level)] at left right
  constructor
  · refine (agreement_equal C (levels_inScope _) left right).mpr ?_
    have rewritten := GSLT.Dedukti.Conv.rule (theory := text.theory) ⟨_, member, rfl⟩ LF.Term.var
    rwa [(at_variables i).1, (at_variables i).2] at rewritten
  · exact fun derived => left_out_fails i ((others_modelled i).conv ((Theories.agreement_equal (proper.without i)
      (inferences_without i i.isLt) C (levels_inScope _) left right).mp derived) values)
end

end Levels

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
