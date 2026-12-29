module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArgumentExtraction
public import Mettapedia.Languages.Lean.Spec.RecursorQuestions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A unique signature at every family binder

Adding another family or entering a recursive argument moves the
binder. Its type at the new occurrence is the original signature
lifted through the intervening fields.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace IndexBindings

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open ContextualAssumptions (Locals)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Spec (Revision InductDecl)
open Spec.FamilyAssignment (Source headers)
open Spec.ProductFormation (region)
open HeaderContexts (Supports atTerm)
open ScopedConstructors (Owners liftOwners)
open ConstructorPositions (Layout depth)
open OrdinaryTerms (Bound)
open PublicFormationSource (slots)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω : List (Ty H Empty)} {scope : Scope (Names N) Ω} {ns : Owners Ω}
    {hs : Facts Judged (Names N) Ω}
    {D : ConstantTable.Table} {old : DeclarationOrder.Library N}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {d : InductDecl} {t : Revision.Theory} {Γ before : List Spec.Expr}
    {x A a : Spec.Expr} {xs ts : List Spec.Expr} {k i : Nat}

open FormationSpine (Header enter)
open FieldFormation (among)
open HeaderScope (place owners)
open ArgumentExtraction (Binding newest)
open Elimination (inside under)
open BlockFormation (withFormer)
open Spec (InductiveType)
open Spec.ProductFormation (signature)
open FamilyIndices (outside)

variable {Δ : List (Ty H Empty)} {p : Header (Names N) Ω Δ}
    {types : List InductiveType} {ty : InductiveType}
    {v : Var Ω expr} {a' : T (Names N) Ω expr}

/-- The family variables in the binder context have unique declared
types equal to the written signatures at the present depth. -/
def Aligned (scope : Scope (Names N) Ω) (ns : Owners Ω) (hs : Facts Judged (Names N) Ω)
    (types : List InductiveType) (k : Nat) :=
  ∀ ⦃i : Nat⦄ ⦃v : Var Ω expr⦄, ns[i]? = some v → ∃ ty e, types[i]? = some ty ∧
    scope.write ((signature ty).liftN k) = some e ∧ Binding hs v e

theorem first (locals : Locals hs) (a : T (Names N) Ω expr) :
    Binding (withFormer hs a) .zero (under a) :=
  (newest locals a).mark _ (by intro _ eq; cases eq)

theorem later (locals : Locals hs) (h : Binding hs v a') (a : T (Names N) Ω expr) :
    Binding (withFormer hs a) (.succ v) (under a') :=
  (h.add locals a).mark _ (by intro _ eq; cases eq)

set_option smartUnfolding true

theorem retained (locals : Locals hs) (formed : PublicHeader.formers scope types = some ⟨_,p⟩)
    (written : scope.write x = some a') (bound : Binding hs v a') :
    ∃ b, (HeaderScope.push p scope).write x = some b ∧ Binding (enter p hs) (place p v) b := by
  induction types generalizing Ω hs with
  | nil =>
    rw [PublicHeader.formers] at formed
    cases formed
    exact ⟨_,written,bound⟩
  | cons ty ts ih =>
    rw [PublicHeader.formers] at formed
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at formed
    obtain ⟨a,_,⟨_,tail⟩,rest,eq⟩ := formed
    cases eq
    exact ih (Ω := expr::Ω) (hs := withFormer hs a) (v := .succ v) (locals.former a) rest
      ((FamilyIndices.outside_write scope x).trans (congrArg (Option.map under) written))
      (later locals bound a)

theorem formers (locals : Locals hs) (formed : PublicHeader.formers scope types = some ⟨_,p⟩) :
    Aligned (HeaderScope.push p scope) (owners p) (enter p hs) types 0 := by
  induction types generalizing Ω hs with
  | nil =>
    rw [PublicHeader.formers] at formed
    cases formed
    intro i v h
    cases h
  | cons ty ts ih =>
    rw [PublicHeader.formers] at formed
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at formed
    obtain ⟨a,hit,⟨_,tail⟩,rest,eq⟩ := formed
    cases eq
    intro i v atOwner
    cases i with
    | zero =>
      rw [owners,List.getElem?_cons_zero] at atOwner
      cases atOwner
      obtain ⟨b,shown,typed⟩ := retained (locals.former a) rest
        ((FamilyIndices.outside_write scope (signature ty)).trans (congrArg (Option.map under) hit))
        (first locals a)
      exact ⟨ty,b,rfl,by rw [Spec.Expr.liftN_zero]; exact shown,typed⟩
    | succ i =>
      rw [owners,List.getElem?_cons_succ] at atOwner
      obtain ⟨t,b,hit,shown,typed⟩ := ih (locals.former a) rest atOwner
      exact ⟨t,b,hit,shown,typed⟩

theorem parameters (locals : Locals hs) (formed : PublicHeader.write scope ts types = some ⟨_,p⟩) :
    Aligned (HeaderScope.push p scope) (owners p) (enter p hs) types 0 := by
  induction ts generalizing Ω hs with
  | nil => exact formers locals formed
  | cons d ds ih =>
    rw [PublicHeader.write] at formed
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at formed
    obtain ⟨a,_,⟨_,tail⟩,rest,eq⟩ := formed
    cases eq
    exact ih (Ω := expr::Ω) (hs := inside hs a) (locals.inside a) rest

theorem initial (locals : Locals hs) (ordinary : d.norig = d.ntypes)
    (formed : PublicHeader.render scope d = some ⟨_,p⟩) :
    Aligned (HeaderScope.push p scope) (owners p) (enter p hs) d.types 0 := by
  rw [PublicHeader.render,ordinary,InductDecl.ntypes,List.take_length] at formed
  exact parameters locals formed

theorem Aligned.add (atStart : Aligned scope ns hs types k) (locals : Locals hs)
    (a : T (Names N) Ω expr) :
    Aligned scope.push (liftOwners ns) (inside hs a) types (k+1) := by
  intro i v hit
  rw [liftOwners,List.getElem?_map] at hit
  obtain ⟨w,placed,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨ty,b,whereAt,shown,typed⟩ := atStart placed
  refine ⟨ty,under b,whereAt,?_,typed.add locals a⟩
  rw [← Spec.Expr.liftN_liftN_merge _ k 1 0 0 (Nat.le_refl _) (Nat.zero_le _),
    ScopeShift.push_write,shown]
  rfl

theorem Aligned.signature (atStart : Aligned scope ns hs d.types k)
    (address : ns[i]? = some v) :
    ∃ u e, scope.write (Spec.Expr.forallTel (Spec.Expr.liftTel k 0 (d.indicesOf i)) (.sort u)) =
      some e ∧ Binding hs v e := by
  obtain ⟨ty,e,hit,shown,typed⟩ := atStart address
  refine ⟨ty.level,e,?_,typed⟩
  rw [InductDecl.indicesOf,hit]
  rw [Spec.ProductFormation.signature,Spec.RecursorQuestions.lift_products] at shown
  exact shown

end IndexBindings
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
