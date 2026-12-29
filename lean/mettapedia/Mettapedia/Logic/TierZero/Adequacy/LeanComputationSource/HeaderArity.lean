module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderContexts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the indices of a type former

The arity judgment binds an index without assuming a type for it.
The type comes from the independently required comparison of the
whole product with itself.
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

namespace HeaderArity

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers)
open LocalSyntax (Reads universeAt)
open LevelAgreement (written)
open Files (Names Issued)
open Ordinary (From)
open OrdinaryLibrary (Supplies)
open UnseenValues (convert sortAt sameLevel)
open LocalJudgments (Typed)
open Lean4Lean (VLevel)
open HeaderContexts (Supports atTerm)

variable {N : Type} (M : Places N) {Ω Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : DeclarationOrder.Library N} {D : ConstantTable.Table} {U : Nat}
    {Γ : List Spec.Expr} {a : T (Names N) Ω expr} {A : Spec.Expr}
    {l : T (Names N) Ω level}

theorem signature (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    (shape : From (Issued old) ⟨Ω,hs,FieldFormation.arity a l⟩)
    (read : Reads D U Γ.length (atTerm M a) A) :
    ∃ (indices : List Spec.Expr) (u v : VLevel), A = Spec.Expr.forallTel indices (.sort u) ∧
      u.WF U ∧ v.WF U ∧ u ≈ v ∧ atTerm M l = universeAt Γ.length v := by
  have clean : ∀ j, Issued old j → FieldFormation.arityFree j := by
    rintro _ ⟨_,_,rfl⟩
    nofun
  induction size : sizeOf A using Nat.strongRecOn generalizing A Γ Ω with
  | ind n ih =>
    cases (FieldFormation.arity_iff clean (HeaderContexts.arityFree M ctx) _ _).mp shape with
    | @sort m eq =>
      obtain ⟨u,v,wf,good,left,right,agree⟩ := HeaderContexts.levels M lib ctx eq
      change Reads D U Γ.length (LocalSyntax.sort (atTerm M m)) A at read
      rw [left] at read
      exact ⟨[],u,v,read.unique (.sort wf),wf,good,agree,right⟩
    | @index d b next =>
      change Reads D U Γ.length (LocalSyntax.pi (atTerm M d) (atTerm M b)) A at read
      obtain ⟨X,Y,rfl,_,body⟩ := read.product
      obtain ⟨tail,u,v,shown,wf,good,agree,val⟩ :=
        ih (sizeOf Y) (by rw [← size]; simp) (HeaderContexts.weaken M ctx X) next body rfl
      rw [HeaderContexts.shift,List.length_cons] at val
      exact ⟨X::tail,u,v,congrArg (Spec.Expr.forallE X) shown,
        wf,good,agree,LocalSteps.lower_level val⟩

/-- All indices receive formation at their actual binder positions.
The result level is compared with the common block level. -/
theorem telescope {t : Spec.Revision.Theory} (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    (available : ConstantTable.Available D t .safe)
    (built : Spec.OrdinaryProducts.Ready t)
    (formation : ∃ h, From (Issued old) ⟨Ω,hs,convert a a (sortAt noSorts h)⟩)
    (shape : From (Issued old) ⟨Ω,hs,FieldFormation.arity a l⟩) :
    ∃ (indices : List Spec.Expr) (u v : VLevel),
      Reads D U Γ.length (atTerm M a) (Spec.Expr.forallTel indices (.sort u)) ∧
      u.WF U ∧ v.WF U ∧ u ≈ v ∧ atTerm M l = universeAt Γ.length v ∧
      (Spec.Revision.familyJ t .safe).TelWF U Γ indices := by
  obtain ⟨_,checked⟩ := formation
  obtain ⟨_,_,read,_,_,typed⟩ := HeaderContexts.type_of M lib ctx checked
  obtain ⟨indices,u,v,rfl,wf,good,agree,val⟩ := signature M lib ctx shape read
  exact ⟨indices,u,v,read,wf,good,agree,val,
    (Spec.RevisionProducts.telescope built.closed built.products (typed t _ available)).1⟩

end HeaderArity
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
