module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryLibrary
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a declaration in its original form

Opening a universe binder preserves both the arity and the written
value. Only definitions may be used for computation after the line
has been added.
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

namespace OrdinaryLine

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Lean4Lean (VLevel)
open Spec (Revision ConstInfo AxiomPolicy)
open ConstantTable (Table Entry Available)
open ConstantSchemes (wrap quantified statement defined defOp proofOp opaqueOp assumedOp)
open ExportOrder (turn bounded)
open LocalJudgments (Typed Comparison)
open LocalSyntax (Reads)
open _root_.Lean (Name)

def openOp : HeadCode := evaluated% (operationNamed "Open")
def inductiveOp : HeadCode := evaluated% (operationNamed "Inductive")
def opened : Tree := .node openOp .nil
def proved (e : Tree) : Tree := .node proofOp (.cons 0 e .nil)
def hidden (e : Tree) : Tree := .node opaqueOp (.cons 0 e .nil)
def assumed : Tree := .node assumedOp .nil

/-- Syntactic agreement before hiding the value of a theorem or an
opaque declaration. The universe arity is the number of binders. -/
inductive Spelling (D : Table) (name : Name) : Tree → ConstInfo → Prop
  | definition {U a v A e} :
      Reads D U 0 a A → Reads D U 0 v e →
      Spelling D name (wrap U (statement a (defined v))) (.defnInfo name U (turn U A) (turn U e) .safe)
  | opaqueValue {U a v A e} :
      Reads D U 0 a A → Reads D U 0 v e →
      Spelling D name (wrap U (statement a (hidden v))) (.opaqueInfo name U (turn U A) (turn U e) false)
  | proof {U a v A e} :
      Reads D U 0 a A → Reads D U 0 v e →
      Spelling D name (wrap U (statement a (proved v))) (.thmInfo name U (turn U A) (turn U e))
  | assumption {U a A} : Reads D U 0 a A →
      Spelling D name (wrap U (statement a assumed)) (.axiomInfo name U (turn U A) false)

/-- An open request can introduce a safe arbitrary axiom. Before
any inductive families are available even the three specific
permissions cannot introduce their distinguished axiom. -/
def Compatible (p : Tree) (policy : AxiomPolicy) :=
  p = opened → policy.allowedAxioms = none

def ValidLine (D : Table) (p b : Tree) :=
  ∀ name, ∃ ci, Spelling D name b ci ∧
    ∀ policy base, Compatible p policy → Spec.isQuotFamily name = false →
      Available D base .safe → Revision.Single policy base ci

/-- The first line outside an ordinary prefix must introduce an
inductive family. Merely declaring a quotient or literal interface
would require an earlier inductive declaration. -/
def IsFamily (b : Tree) :=
  ∃ n fields, b = wrap n (.node inductiveOp fields)

def Classification (D : Table) (U : Nat) (p b : Tree) :=
  IsFamily b ∨ ValidLine D p (wrap U b)

variable {D : Table} {U : Nat} {p a b v l : Tree} {name : Name} {ci : ConstInfo}

theorem Spelling.named (written : Spelling D name b ci) : ci.name = name := by
  cases written <;> rfl

theorem single (type : Comparison D U [] a a (LocalSyntax.sort l))
    (body : Comparison D U [] v v a) :
    ∃ A e u, Reads D U 0 a A ∧ Reads D U 0 v e ∧
      Typed D U [] A A (.sort u) ∧ Typed D U [] e e A := by
  obtain ⟨_,_,u,left,right,_,_,ok⟩ := type.at_sort
  obtain ⟨_,_,term,domain,typed⟩ := body.diagonal
  rw [right.unique left] at ok
  rw [domain.unique left] at typed
  exact ⟨_,_,u,left,term,ok,typed⟩

theorem definition (type : Comparison D U [] a a (LocalSyntax.sort l))
    (body : Comparison D U [] v v a) :
    Classification D U p (statement a (defined v)) := by
  obtain ⟨_,_,_,domain,witness,formed,typed⟩ := single type body
  exact .inr fun n => ⟨_,.definition domain witness,fun _ base _ _ available =>
    .definition (by decide) (fun never => nomatch never)
      (bounded U _) (bounded U _)
      (ExportOrder.published formed base _ available) (ExportOrder.published typed base _ available)⟩

theorem opaqueValue (type : Comparison D U [] a a (LocalSyntax.sort l))
    (body : Comparison D U [] v v a) :
    Classification D U p (statement a (hidden v)) := by
  obtain ⟨_,_,_,domain,witness,formed,typed⟩ := single type body
  exact .inr fun n => ⟨_,.opaqueValue domain witness,fun _ base _ _ available =>
    .opaqueValue (fun never => nomatch never)
      (bounded U _) (bounded U _)
      (ExportOrder.published formed base _ available) (ExportOrder.published typed base _ available)⟩

theorem proof (type : Comparison D U [] a a (LocalSyntax.sort (LocalSyntax.universeAt 0 .zero)))
    (body : Comparison D U [] v v a) :
    Classification D U p (statement a (proved v)) := by
  obtain ⟨_,_,domain,sort,formed⟩ := type.diagonal
  obtain ⟨_,_,witness,read,typed⟩ := body.diagonal
  rw [sort.unique (.sort (l := VLevel.zero) trivial)] at formed
  rw [read.unique domain] at typed
  exact .inr fun n => ⟨_,.proof domain witness,fun _ base _ _ available =>
    .proof (bounded U _) (bounded U _)
      (ExportOrder.published formed base _ available) (by rfl) (ExportOrder.published typed base _ available)⟩

theorem assumption (type : Comparison D U [] a a (LocalSyntax.sort l)) :
    Classification D U opened (statement a assumed) := by
  obtain ⟨_,_,_,domain,right,_,_,formed⟩ := type.at_sort
  rw [right.unique domain] at formed
  right
  intro n
  refine ⟨_,.assumption domain,?_⟩
  intro policy base ok allowed available
  have auth := ok rfl
  exact .assumption (by simp [Spec.axiomAllowed,allowed,auth])
    (by rw [auth]; nofun) (bounded U _) (ExportOrder.published formed base .safe available)

theorem bind (child : Classification D (U+1) (p.lift 0 1) b) :
    Classification D U p (quantified b) := by
  rcases child with ⟨n,fields,rfl⟩ | issued
  · exact .inl ⟨n+1,fields,rfl⟩
  right
  rw [ConstantSchemes.snoc]
  intro name
  obtain ⟨ci,read,ok⟩ := issued name
  refine ⟨ci,read,fun policy base permitted => ok policy base ?_⟩
  intro shifted
  apply permitted
  have undo (t : Tree) :
      (t.lift 0 1).substituteMany (SignatureIndexedABT.Scheme.supplied 0 [.idx 0]) = t :=
    (SignatureIndexedABT.Scheme.substitute_supplied_lift 0 [.idx 0] t).trans
      (SignatureIndexedABT.Scheme.lift_nothing t)
  exact (undo p).symm.trans (congrArg (Term.substituteMany
    (SignatureIndexedABT.Scheme.supplied 0 [.idx 0])) shifted)

end OrdinaryLine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
