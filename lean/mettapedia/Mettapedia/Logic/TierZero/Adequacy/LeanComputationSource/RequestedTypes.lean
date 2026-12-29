module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications
public import Mettapedia.Logic.TierZero.Adequacy.EliminationInversion

/-!
# A common requested type and the type of the body

In the comparison theory with a single equation between two product
types, a lambda can be checked at either product. Its eta expansion
can use the requested product directly. The corresponding application
then has two result types that do not convert. The counterexample
concerns arbitrary theories, with no assertion that a checked history
can introduce the extra equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open InversionTransfer
open NatShapeLattice
open ReadbackTerms (Entered)
open TypeGeneration (Path)
open TypedProjection (Equivalent)
open _root_.Lean (Name)

namespace RequestedTypes

abbrev C := Expr.const constC []
abbrev D := Expr.const constD []
abbrev propSort := Expr.sort .zero
abbrev context := [LocalDecl.cdecl propSort,.cdecl C]
abbrev body := Expr.bvar 2
abbrev fn := Expr.lam propSort body
abbrev input := Expr.bvar 0
abbrev target := Expr.forallE propSort D
abbrev expanded := Expr.lam propSort (.app fn.lift (.bvar 0))

variable {Γ : List LocalDecl} {U : Nat}

theorem entered (U : Nat) (P : Name → Prop) :
    Entered .introduced U P piEqTheory .safe context := by
  have ty : Revision.Derives piEqTheory U .safe [] C C (.sort (.succ .zero)) :=
    .constDF (t := piEqTheory) (safety := .safe) cdEnv_lookup_c (by decide) trivial (by nofun) (by nofun) rfl .nil
  exact .formed (.formed .initial ty) (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)

theorem fits : PiEqFits context ((Valuation.nil.push TShape.bot).push TShape.bot) := by
  have x : PiEqFits [.cdecl C] (Valuation.nil.push TShape.bot) := by
    refine .cdecl .nil ?_ (TShape.HasType.bot_iff.mpr S0_hasType_type)
    rw [stripExpr_const]
    exact .constC (TShape.le_refl _)
  refine .cdecl x ?_ (TShape.HasType.bot_iff.mpr (TShape.HasType.sort_type (r := vlevelNonZero .zero)))
  rw [stripExpr_sort]
  exact .sort (TShape.le_refl _)

theorem separate {ρ : Valuation} (good : PiEqFits Γ ρ) :
    ¬ Path piEqTheory U .safe Γ C D := by
  have preserved {A B : Expr} (path : Path piEqTheory U .safe Γ A B) :
      PiEqLE ρ S0 (stripExpr Γ A) → PiEqLE ρ S0 (stripExpr Γ B) := by
    induction path with
    | same => exact id
    | next _ step ih => exact fun a => ((PiEqLE.sound step good).1).mp (ih a)
  intro path
  have inside : PiEqLE ρ S0 (stripExpr Γ C) := by
    rw [stripExpr_const]
    exact .constC (TShape.le_refl _)
  have impossible := preserved path inside
  rw [stripExpr_const] at impossible
  exact S0_not_le_bot (PiEqLE.constD_le impossible)

theorem products (U : Nat) :
    Revision.Derives piEqTheory U .safe context (.forallE propSort C) target (.sort (.succ .zero)) :=
  .extra (df := piEq) (ls := []) (piEqTheory_equations_iff.mpr rfl) (by decide)
    ⟨trivial,by nofun⟩ ⟨trivial,by nofun⟩ trivial (by nofun) rfl

theorem lambda (U : Nat) :
    Revision.Derives piEqTheory U .safe context fn fn (.forallE propSort C) :=
  .lamDF (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl) (.bvar (.succ (.succ .zeroC)))

theorem requested (U : Nat) :
    Revision.Derives piEqTheory U .safe context fn fn target :=
  .defeqDF (products U) (lambda U)

theorem eta (U : Nat) :
    Revision.Derives piEqTheory U .safe context expanded fn target :=
  .eta (requested U)

theorem body_types (U : Nat) :
    Revision.Derives piEqTheory U .safe (.cdecl propSort :: context) body body C ∧
      ¬ Path piEqTheory U .safe (.cdecl propSort :: context) C D := by
  have inner : PiEqFits (.cdecl propSort :: context)
      (((Valuation.nil.push TShape.bot).push TShape.bot).push TShape.bot) := by
    refine .cdecl fits ?_ (TShape.HasType.bot_iff.mpr (TShape.HasType.sort_type (r := vlevelNonZero .zero)))
    rw [stripExpr_sort]
    exact .sort (TShape.le_refl _)
  exact ⟨.bvar (.succ (.succ .zeroC)),separate inner⟩

theorem application (U : Nat) :
    Revision.Derives piEqTheory U .safe context (.app fn input) (.app fn input) C ∧
    Revision.Derives piEqTheory U .safe context (.app fn input) (.app fn input) D ∧
    ¬ Equivalent piEqTheory U .safe context C D := by
  have arg : Revision.Derives piEqTheory U .safe context input input propSort := .bvar .zeroC
  refine ⟨.appDF (lambda U) arg,.appDF (requested U) arg,?_⟩
  intro eq
  apply separate (U := U) fits
  generalize D = B at eq ⊢
  cases eq with
  | same => exact .same
  | atSort step => exact .one step

theorem no_unique (U : Nat) : ¬ TypedSpine.Unique piEqTheory U .safe context := by
  obtain ⟨first,second,apart⟩ := application U
  exact fun unique => apart (unique first second)

theorem local_type (U : Nat) (P : Name → Prop) (ctx : Entered .introduced U P piEqTheory .safe Γ)
    {i : Nat} (atVar : LocalTyLookup Γ i C)
    (separated : ¬ Path piEqTheory U .safe Γ C D) :
    ¬ Revision.Derives piEqTheory U .safe Γ (.bvar i) (.bvar i) D := by
  intro wrong
  obtain ⟨_,shape,path⟩ := (EliminationInversion.piEqTheory_regular.recover ctx wrong).1
  cases shape with
  | variableAt other =>
    obtain rfl := TypeGeneration.one_type atVar other
    exact separated path

theorem body_rejected (U : Nat) :
    ¬ Revision.Derives piEqTheory U .safe (.cdecl propSort :: context) body body D := by
  have ctx := entered U (NameAvailable piEqTheory.visible .safe)
  exact local_type U _ (.formed ctx (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl))
    (.succ (.succ .zeroC)) (body_types U).2

theorem beta_at_requested_type (U : Nat) :
    Revision.Derives piEqTheory U .safe context (.app fn input) (.app fn input) D ∧
    Revision.Derives piEqTheory U .safe context (.app fn input) (.bvar 1) C ∧
    ¬ Revision.Derives piEqTheory U .safe context (.app fn input) (.bvar 1) D := by
  have arg : Revision.Derives piEqTheory U .safe context input input propSort := .bvar .zeroC
  refine ⟨(application U).2.1,.beta (body_types U).1 arg,?_⟩
  intro wrong
  exact local_type U _ (entered U (NameAvailable piEqTheory.visible .safe)) (.succ .zeroC)
    (separate fits) (wrong.symm.trans wrong)

end RequestedTypes
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
