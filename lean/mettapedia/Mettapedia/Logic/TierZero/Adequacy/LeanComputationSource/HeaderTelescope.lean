module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderArity
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderScope
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The actual parameter and family telescope

The common sort is recovered from the declaration. Each individual
index is typed in the context in which it was introduced, including
the available earlier families.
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

namespace HeaderTelescope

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

open FormationSpine (Header enter lift wrap)
open Spec.Revision (familyJ)
open Articles (Policy publishing)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open InductiveAdmission (declaration)
open Ordinary (params)
open UnseenValues (forAll)

variable {v : VLevel} {t : Spec.Revision.Theory} {h : Header (Names N) Ω Δ}
    {xs : List Spec.Expr}

/-- Exact spelling, scoped levels, and the index telescope for every
former. The common level is fixed for the whole declaration. -/
inductive Spells (M : Places N) (D : ConstantTable.Table) (U : Nat) (v : VLevel)
    (t : Spec.Revision.Theory) :
    {Ω Δ : List (Ty H Empty)} → List Spec.Expr →
      Header (Names N) Ω Δ → List Spec.Expr → Prop
  | stop {Ω : List (Ty H Empty)} {Γ : List Spec.Expr} : Spells M D U v t (Ω := Ω) Γ .stop []
  | parameter {Ω Δ : List (Ty H Empty)} {Γ : List Spec.Expr} {a : T (Names N) Ω expr} {A : Spec.Expr} {h : Header (Names N) (expr :: Ω) Δ} {xs : List Spec.Expr} :
      Reads D U Γ.length (atTerm M a) A → A.LevelWF U →
      Spells M D U v t (A::Γ) h xs → Spells M D U v t Γ (.parameter a h) (A::xs)
  | former {Ω Δ : List (Ty H Empty)} {Γ : List Spec.Expr} {a : T (Names N) Ω expr} {h : Header (Names N) (expr :: Ω) Δ} {xs is : List Spec.Expr} {u : VLevel} :
      Reads D U Γ.length (atTerm M a) (Spec.Expr.forallTel is (.sort u)) →
      u.WF U → u ≈ v → (familyJ t .safe).TelWF U Γ is →
      Spells M D U v t (Spec.Expr.forallTel is (.sort u)::Γ) h xs →
      Spells M D U v t Γ (.former a h) (Spec.Expr.forallTel is (.sort u)::xs)

set_option smartUnfolding true in
theorem width (record : Spells M D U v t Γ h xs) :
    xs.length = HeaderScope.parameters h + (HeaderScope.owners h).length := by
  induction record with
  | stop => rfl
  | parameter _ _ _ ih | former _ _ _ _ _ ih =>
    simp only [List.length_cons,HeaderScope.parameters,HeaderScope.owners]
    omega

/-- Recover the common level from the last formation premise.
Each step returns the scope in which the constructors are typed. -/
theorem derive (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    (available : ConstantTable.Available D t .safe)
    (built : Spec.OrdinaryProducts.Ready t)
    (checks : FormationSpine.Ready (Issued old) h hs l)
    (finalLevel : From (Issued old) ⟨Δ,enter h hs,sameLevel (lift h l) (lift h l)⟩) :
    ∃ (xs : List Spec.Expr) (v : VLevel), v.WF U ∧ atTerm M l = universeAt Γ.length v ∧
      Spells M D U v t Γ h xs ∧ (familyJ t .safe).TelWF U Γ xs ∧
      Supports M D U (xs.reverse ++ Γ) (enter h hs) := by
  induction h generalizing Γ with
  | stop =>
    obtain ⟨u,_,wf,_,read,_,_⟩ := HeaderContexts.levels M lib ctx finalLevel
    exact ⟨[],u,wf,read,.stop,by trivial,ctx⟩
  | parameter a tail ih =>
    obtain ⟨⟨_,checked⟩,remaining⟩ := checks
    obtain ⟨A,u,domain,_,_,typed⟩ := HeaderContexts.type_of M lib ctx checked
    obtain ⟨xs,v,wf,levelEq,recorded,forms,result⟩ :=
      ih (HeaderContexts.bind M ctx domain) remaining finalLevel
    rw [HeaderContexts.shift,List.length_cons] at levelEq
    refine ⟨A::xs,v,wf,LocalSteps.lower_level levelEq,
      .parameter domain (LocalAdmission.scopedLevels domain) recorded,⟨⟨u,typed t _ available⟩,forms⟩,?_⟩
    rwa [List.reverse_cons,List.append_assoc,List.singleton_append]
  | former a tail ih =>
    obtain ⟨⟨_,checked⟩,arity,remaining⟩ := checks
    obtain ⟨_,u,domain,_,_,typed⟩ := HeaderContexts.type_of M lib ctx checked
    obtain ⟨is,k,l,rfl,good,_,related,earlier⟩ := HeaderArity.signature M lib ctx arity domain
    obtain ⟨xs,v,wf,levelEq,recorded,forms,result⟩ :=
      ih (HeaderContexts.former M ctx domain) remaining finalLevel
    rw [HeaderContexts.shift,List.length_cons] at levelEq
    have common := LocalSteps.lower_level levelEq
    obtain rfl := LocalSyntax.universe_injective (earlier.symm.trans common)
    have indices := (Spec.RevisionProducts.telescope built.closed built.products (typed t _ available)).1
    refine ⟨_::xs,_,wf,common,.former domain good related indices recorded,⟨⟨u,typed t _ available⟩,forms⟩,?_⟩
    rwa [List.reverse_cons,List.append_assoc,List.singleton_append]


section
variable {l : T (Names N) (params U) level} {e : T (Names N) (params U) elimination}
    {r : T (Names N) (params U) recTy}
    {header : Header (Names N) (params U) Δ}
    {members : List (InductiveFiles.Family (Names N) Δ)}

theorem from_checks (lib : Supplies M D old)
    (available : ConstantTable.Available D t .safe)
    (built : Spec.OrdinaryProducts.Ready t)
    (checks : InductiveFiles.Checks old l e r header members) :
    ∃ (xs : List Spec.Expr) (v : VLevel), v.WF U ∧ atTerm M l = universeAt 0 v ∧
      Spells M D U v t [] header xs ∧ (familyJ t .safe).TelWF U [] xs ∧
      Supports M D U xs.reverse (enter header (Ordinary.context N U)) := by
  obtain ⟨xs,v,wf,lev,record,ok,ctx⟩ :=
    derive M lib (Γ := []) (LocalSoundness.parameters M U) available built checks.1 checks.2.2.1
  rw [List.append_nil] at ctx
  exact ⟨xs,v,wf,lev,record,ok,ctx⟩

end

end HeaderTelescope
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
