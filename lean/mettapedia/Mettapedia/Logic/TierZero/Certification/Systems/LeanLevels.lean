module

public import Mettapedia.Logic.TierZero.Certification.ProofLanguage
public import Mettapedia.Languages.Lean.Spec.LevelMaxima
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-!
# The order of Lean's universe levels, from its definition

Lean's logic compares universe levels under every assignment of their parameters, and the module
`LeanLogic` leaves that comparison to its user (its judgment `level`). The module `LeanLevels` gives it
in eight clauses: five read a level as a maximum of guarded summands, one orders two levels summand by
summand, one asks for equality, and one chooses the level of a function type.

**Every clause holds** (`host_satisfies`) when a level means its value as a function of the parameters,
its form means the set of all summands below it, and `level:order` and `level:product` mean the
comparison of these functions and the level `imax u v`. So the answers to the questions about two
levels are exact (`order_iff`, `equality_iff`), and the definition decides the judgment that `LeanLogic`
leaves open, with no distinction of cases on which parameters are zero.

A set of summands may be given by any finite list whose summands cover it. The normal form of
`LevelMaxima` is one such list, and leaving out covered summands gives others.

Controls: without the guards, the clause for the order fails at `max p q` and `imax p q`
(`Controls.unguarded_refused`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec.LevelMaxima
open Lean4Lean (VLevel)
open ProofLanguage

section Source

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#judgment_module_file "../../../../../../../metta/gslt/module/LeanLogic.module"
#module_file "../../../../../../../metta/gslt/module/LeanLevels.module"

end Source

namespace LeanLevels

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews in
/-- The definition, as the module states it. -/
def definition : LanguageDef.Source := module_language_view% LeanLevels.language.toOption

theorem definition_loaded : LeanLevels.language.toOption = some definition := by decide +kernel

/-! ## The host of levels -/

/-- A level up to equality: its value as a function of the parameters. -/
def Level : Type := {value : List ℕ → ℕ // ∃ u : VLevel, size u = value}

namespace Level

def of (u : VLevel) : Level := ⟨size u, u, rfl⟩

def succ (u : Level) : Level :=
  ⟨fun ls => u.1 ls + 1, let ⟨u', same⟩ := u.2; ⟨.succ u', funext fun ls => congrArg (· + 1) (congrFun same ls)⟩⟩

def max (u v : Level) : Level :=
  ⟨fun ls => Max.max (u.1 ls) (v.1 ls), by
    obtain ⟨_, u, rfl⟩ := u
    obtain ⟨_, v, rfl⟩ := v
    exact ⟨.max u v, rfl⟩⟩

/-- Zero where the second level is, and the maximum elsewhere. -/
def imax (u v : Level) : Level :=
  ⟨fun ls => if v.1 ls = 0 then 0 else Max.max (u.1 ls) (v.1 ls), by
    obtain ⟨_, u, rfl⟩ := u
    obtain ⟨_, v, rfl⟩ := v
    exact ⟨.imax u v, funext (size_imax u v)⟩⟩

theorem of_imax (u v : VLevel) : (of u).imax (of v) = of (.imax u v) :=
  Subtype.ext (funext fun ls => (size_imax u v ls).symm)

/-- The order under every assignment. -/
def AtMost (u v : Level) : Prop := ∀ ls, u.1 ls ≤ v.1 ls

theorem of_atMost {u v : VLevel} : (of u).AtMost (of v) ↔ u ≤ v := Iff.rfl

theorem of_eq {u v : VLevel} : of u = of v ↔ u ≈ v := Subtype.ext_iff

theorem eq_iff {u v : Level} : u = v ↔ u.AtMost v ∧ v.AtMost u :=
  ⟨fun same => same ▸ ⟨fun _ => le_refl _, fun _ => le_refl _⟩,
    fun ⟨first, second⟩ => Subtype.ext (funext fun ls => le_antisymm (first ls) (second ls))⟩

end Level

/-- The values of the definition. A maximum is the set of all summands below it. -/
inductive Value where
  | undefined
  | index (i : ℕ)
  | level (u : Level)
  | atMost (u v : Level)
  | equal (u v : Level)
  | product (u v : Level)
  | summand (a : Summand)
  | guard (parameters : Finset ℕ)
  | amount (n : ℕ)
  | maximum (summands : Set Summand)
  | test (holds : Prop)
  | body (read : Summand → Value)

namespace Value

/-! Each operation reads its arguments at their sorts, with a default for a value of another sort. -/

def asIndex : Value → ℕ
  | index i => i
  | _ => 0

def asLevel : Value → Level
  | level u => u
  | _ => .of .zero

def asSummand : Value → Summand
  | summand a => a
  | _ => .one

def asGuard : Value → Finset ℕ
  | guard parameters => parameters
  | _ => ∅

def asAmount : Value → ℕ
  | amount n => n
  | _ => 0

def asMaximum : Value → Set Summand
  | maximum summands => summands
  | _ => ∅

def holds : Value → Prop
  | test holds => holds
  | _ => False

def asBody : Value → Summand → Value
  | body read => read
  | _ => fun _ => undefined

end Value

section Operations

open Value

def nullary : String → Value
  | "lean:zero" => .level (.of .zero)
  | "EmptyMax" => .maximum ∅
  | "ConstantOne" => .summand .one
  | _ => .undefined

def unary (name : String) (x : Value) : Value :=
  match name with
  | "lean:succ" => .level x.asLevel.succ
  | "lean:param" => .level (.of (.param x.asIndex))
  | "level:form" => .maximum (below x.asLevel.1)
  | "level:order" =>
      match x with
      | .atMost u v => .test (u.AtMost v)
      | .equal u v => .test (u = v)
      | _ => .undefined
  | "level:product" =>
      match x with
      | .product u v => .level (u.imax v)
      | _ => .undefined
  | "OneTerm" => .maximum (below fun ls => x.asSummand.value ls)
  | "Parameter" => .summand (.param x.asIndex)
  | "Raise" => .summand x.asSummand.raise
  | "Guard" => .guard x.asSummand.guard
  | "Offset" => .amount x.asSummand.offset
  | "Minimum" => .amount x.asSummand.least
  | _ => .undefined

def binary (name : String) (x y : Value) : Value :=
  match name with
  | "lean:max" => .level (x.asLevel.max y.asLevel)
  | "lean:imax" => .level (x.asLevel.imax y.asLevel)
  | "Below" => .atMost x.asLevel y.asLevel
  | "Same" => .equal x.asLevel y.asLevel
  | "Family" => .product x.asLevel y.asLevel
  | "JoinMax" => .maximum (x.asMaximum ∪ y.asMaximum)
  | "Collect" => .maximum (⋃ a ∈ x.asMaximum, (y.asBody a).asMaximum)
  | "Every" => .test (∀ a ∈ x.asMaximum, (y.asBody a).holds)
  | "SomeOf" => .test (∃ a ∈ x.asMaximum, (y.asBody a).holds)
  | "Restrict" => .summand (x.asSummand.restrict y.asGuard)
  | "Subset" => .test (x.asGuard ⊆ y.asGuard)
  | "AtMost" => .test (x.asAmount ≤ y.asAmount)
  | "SameBase" => .test (x.asSummand.base = y.asSummand.base)
  | "Both" => .test (x.holds ∧ y.holds)
  | _ => .undefined

open Classical in
noncomputable def ternary (name : String) (x y z : Value) : Value :=
  match name with
  | "IfConstant" => .test (if x.asSummand.base = none then y.holds else z.holds)
  | "ChooseLevel" => .level (if x.holds then y.asLevel else z.asLevel)
  | _ => .undefined

noncomputable def operation (name : String) : List Value → Value
  | [] => nullary name
  | [x] => unary name x
  | [x, y] => binary name x y
  | [x, y, z] => ternary name x y z
  | _ => .undefined

end Operations

/-- **The host of levels**: a level means its value under every assignment, and the questions compare
these values. -/
noncomputable def host : FiniteModel Value where
  junk := .undefined
  lam body := .body fun a => body (.summand a)
  operation := operation

/-! ## Every clause holds -/

theorem covers_iff (a b : Summand) : b.Covers a ↔ b.guard ⊆ a.guard ∧
    if a.base = none then a.offset ≤ b.least else a.base = b.base ∧ a.offset ≤ b.offset := by
  obtain ⟨guard, _ | i, offset⟩ := a
  · simp [Summand.Covers]
  · simp [Summand.Covers, eq_comm]

open Classical in
/-- The level of a function type, by cases on the order of its two levels. -/
theorem product_level (u v : Level) : u.imax v =
    if v.AtMost (.of .zero) then v else if u.AtMost (Level.of .zero).succ then v else if u.AtMost v then v
    else if (Level.of .zero).succ.AtMost v then if v.AtMost u then u else u.max v else u.imax v := by
  have zero : ∀ ls, (Level.of .zero).1 ls = 0 := fun _ => rfl
  have one : ∀ ls, (Level.of .zero).succ.1 ls = 1 := fun _ => rfl
  split_ifs with none unit smaller positive larger
  all_goals try rfl
  all_goals
    refine Subtype.ext (funext fun ls => ?_)
    show (if v.1 ls = 0 then 0 else Max.max (u.1 ls) (v.1 ls)) = _
  · have := none ls; have := zero ls; split <;> omega
  · have := unit ls; have := one ls; split <;> omega
  · have := smaller ls; split <;> omega
  · have := positive ls; have := one ls; have := larger ls; split <;> omega
  · have := positive ls; have := one ls
    show _ = Max.max (u.1 ls) (v.1 ls)
    split <;> omega

theorem host_satisfies : Satisfies host definition := by
  intro clause member operands
  have shape : closed clause = true :=
    List.all_eq_true.mp (by decide +kernel : definition.rewrites.all closed = true) clause member
  rw [question_of_closed shape, answer_of_closed shape]
  clear shape
  simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [eval, evalList, host, operation, nullary, unary, binary, ternary]
  · exact congrArg Value.maximum below_zero
  · exact congrArg Value.maximum (below_param _)
  · obtain ⟨_, u, rfl⟩ := (operands "u" []).asLevel
    exact congrArg Value.maximum (below_succ u)
  · obtain ⟨_, u, rfl⟩ := (operands "u" []).asLevel
    obtain ⟨_, v, rfl⟩ := (operands "v" []).asLevel
    exact congrArg Value.maximum (below_max u v)
  · obtain ⟨_, u, rfl⟩ := (operands "u" []).asLevel
    obtain ⟨_, v, rfl⟩ := (operands "v" []).asLevel
    refine (congrArg (fun level : Level => Value.maximum (below level.1)) (Level.of_imax u v)).trans ?_
    exact congrArg Value.maximum (below_imax u v)
  · obtain ⟨_, u, rfl⟩ := (operands "u" []).asLevel
    obtain ⟨_, v, rfl⟩ := (operands "v" []).asLevel
    exact congrArg Value.test (propext <| (le_iff_below u v).trans <| forall₂_congr fun a _ =>
      exists_congr fun b => and_congr_right fun _ => covers_iff a b)
  · exact congrArg Value.test (propext Level.eq_iff)
  · exact congrArg Value.level (product_level _ _)

/-! ## The answers about two levels -/

/-- `level:order (Below u v)` asks whether `u ≤ v` under every assignment. -/
theorem order_iff (u v : VLevel) :
    (host.operation "level:order" [host.operation "Below" [.level (.of u), .level (.of v)]]).holds ↔ u ≤ v :=
  Iff.rfl

/-- `level:order (Same u v)` asks whether `u` and `v` are equal under every assignment, which is the
judgment `level(u, v)` of Lean's logic. -/
theorem equality_iff (u v : VLevel) :
    (host.operation "level:order" [host.operation "Same" [.level (.of u), .level (.of v)]]).holds ↔ u ≈ v :=
  Level.of_eq

/-! ## Controls -/

namespace Controls

/-- The clause for the order without the comparison of guards. -/
def unguarded : RewriteRule :=
  { name := "Order", typeContext := [("u", .base "Level"), ("v", .base "Level")], premises := [],
    left := .apply "level:order" [.apply "Below" [.fvar "u", .fvar "v"]],
    right := .apply "Every" [.apply "level:form" [.fvar "u"], .lambda (some "a")
      (.apply "SomeOf" [.apply "level:form" [.fvar "v"], .lambda (some "b")
        (.apply "IfConstant" [.bvar 1, .apply "AtMost" [.apply "Offset" [.bvar 1], .apply "Minimum" [.bvar 0]],
          .apply "Both" [.apply "SameBase" [.bvar 1, .bvar 0],
            .apply "AtMost" [.apply "Offset" [.bvar 1], .apply "Offset" [.bvar 0]]]])])] }

/-- `max p q` and `imax p q`. -/
def operands : Valuation Value
  | "u", _ => .level (.of (.max (.param 0) (.param 1)))
  | _, _ => .level (.of (.imax (.param 0) (.param 1)))

/-- **The guards cannot be left out**: without them `max p q` would be at most `imax p q`, which is zero
where `q` is. -/
theorem unguarded_refused : ¬ Satisfies host { definition with rewrites := [unguarded] } := by
  intro satisfies
  have wrong := congrArg Value.holds (satisfies unguarded List.mem_cons_self operands)
  have answered : (answer host unguarded operands).holds := by
    show ∀ a ∈ below (size (.max (.param 0) (.param 1))),
      ∃ b ∈ below (size (.imax (.param 0) (.param 1))),
        if a.base = none then a.offset ≤ b.least else a.base = b.base ∧ a.offset ≤ b.offset
    intro a small
    obtain ⟨_, c, inside, covers⟩ := mem_below.mp small
    have compared := ((covers_iff a c).mp covers).2
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨(Summand.param 0).restrict {1}, normal_below (List.mem_cons_of_mem _ List.mem_cons_self), compared⟩
    · obtain rfl := List.mem_singleton.mp inside
      exact ⟨Summand.param 1, normal_below List.mem_cons_self, compared⟩
  have smaller : VLevel.max (.param 0) (.param 1) ≤ .imax (.param 0) (.param 1) :=
    wrong.mpr answered
  exact absurd (atMost_iff.mpr smaller) (by decide)

end Controls

end LeanLevels

end Mettapedia.Logic.TierZero.Certification.Systems
