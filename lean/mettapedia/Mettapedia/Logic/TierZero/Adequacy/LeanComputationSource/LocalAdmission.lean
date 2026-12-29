module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalSoundness
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ExportOrder
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From a local proof to declaration admission

A declaration can be checked without any library facts. In that case
recover the type and body, and prove that the same declaration can be
added at any fresh, nonreserved name in every revision.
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

namespace LocalAdmission

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open CodedDerivations
open Lean4Lean (VLevel)
open Spec (Revision LocalDecl)
open Spec.Revision (Single)
open Articles (Policy publishing)
open Files (Names Issued)
open Ordinary (From Expression Level HasType)
open UnseenValues (convert forAll saying proved hidden defined assumed prop)
open LocalJudgments (Typed)
open ExportOrder (turn bounded)
open LocalSyntax (Reads)
open LocalSoundness (tree)

variable {U n : Nat} {Γ : List LocalDecl} {t : Tree} {x y A : Spec.Expr}

theorem scopedLevels {D : ConstantTable.Table} (h : Reads D U n t x) : x.LevelWF U := by
  induction h with
  | var => exact trivial
  | sort good => exact good
  | constant _ good => exact fun _ h => good _ (List.mem_reverse.mp h)
  | app _ _ a b | lam _ _ a b | pi _ _ a b => exact ⟨a,b⟩
  | bind _ _ _ a b c => exact ⟨a,b,c⟩

/-- Recover a typed comparison under the guard of either
historical edition when no prior names are required. -/
theorem reference (h : Typed ConstantTable.start U Γ x y A) (pg : Spec.ProjGuardPolicy)
    (s : _root_.Lean.DefinitionSafety) :
    Spec.TypedDefEq true pg Spec.Env.empty (fun _ => False) U s Γ x y A :=
  Spec.Revision.Derives.legacy_iff.mp
    (h (.legacy pg Spec.Env.empty (fun _ => False)) s (ConstantTable.initial _ _))

variable {N : Type} (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    {p : Policy} {a v : Expression N U}

theorem type_of (h : HasType C [] v a) :
    ∃ x A, Reads ConstantTable.start U 0 (tree M v) x ∧ Reads ConstantTable.start U 0 (tree M a) A ∧ Typed ConstantTable.start U [] x x A := by
  have proof : From (Issued []) ⟨_,Ordinary.context N U,convert v v a⟩ :=
    (Ordinary.from_iff C _).mpr h
  exact (LocalSoundness.comparison M (LocalSoundness.clear U) proof
    (LocalSoundness.parameters M U)).diagonal

theorem formation {l : Level N U} (h : HasType C [] a (Ordinary.sort l)) :
    ∃ A u, Reads ConstantTable.start U 0 (tree M a) A ∧ Typed ConstantTable.start U [] A A (.sort u) := by
  obtain ⟨x,_,read,sort,typed⟩ := type_of M C h
  change Reads ConstantTable.start U 0 (LocalSyntax.sort (LevelAgreement.tree noParameters M l)) _ at sort
  generalize eq : LevelAgreement.tree noParameters M l = level at sort
  cases sort with
  | sort good => exact ⟨_,_,read,typed⟩

theorem proposition (h : HasType C [] a prop) :
    ∃ A, Reads ConstantTable.start U 0 (tree M a) A ∧ Typed ConstantTable.start U [] A A (.sort .zero) := by
  obtain ⟨x,_,read,sort,typed⟩ := type_of M C h
  rw [sort.unique (.sort (l := VLevel.zero) trivial)] at typed
  exact ⟨x,read,typed⟩


variable {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {S : Files.Says N} {nm : _root_.Lean.Name}

include M in
theorem allows (run : Execution.Uses F p [] S) : DeclarationOrder.Allows C p [] S :=
  Files.admitted_of_admits M C (before := []) List.nodup_nil (run.admits F)

theorem body (checked : Execution.Uses F p [] (forAll U (saying a (proved v)))) :
    ∃ T e, Reads ConstantTable.start U 0 (tree M a) T ∧ Reads ConstantTable.start U 0 (tree M v) e ∧
      Typed ConstantTable.start U [] T T (.sort .zero) ∧ Typed ConstantTable.start U [] e e T := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have both := (Ordinary.proof_body I).mp (allows M I checked)
  obtain ⟨T,domain,formed⟩ := proposition M I both.1
  obtain ⟨e,_,witness,type,typed⟩ := type_of M I both.2
  rw [type.unique domain] at typed
  exact ⟨T,e,domain,witness,formed,typed⟩

theorem term (checked : Execution.Uses F p [] (forAll U (saying a (defined v))) ∨
    Execution.Uses F p [] (forAll U (saying a (hidden v)))) :
    ∃ T e u, Reads ConstantTable.start U 0 (tree M a) T ∧ Reads ConstantTable.start U 0 (tree M v) e ∧
      Typed ConstantTable.start U [] T T (.sort u) ∧ Typed ConstantTable.start U [] e e T := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have both := checked.elim
    (fun h => (Ordinary.definition_body I).mp (allows M I h))
    (fun h => (Ordinary.opaque_body I).mp (allows M I h))
  obtain ⟨l,yes⟩ := both.1
  obtain ⟨T,u,domain,formed⟩ := formation M I yes
  obtain ⟨e,_,witness,type,typed⟩ := type_of M I both.2
  rw [type.unique domain] at typed
  exact ⟨T,e,u,domain,witness,formed,typed⟩


/-- Only ordinary declarations. In particular a primitive with a
privileged name cannot enter this class. -/
inductive Form (N : Type) : Files.Says N → Prop
  | definition {U : Nat} {A v : Expression N U} : Form N (forAll U (saying A (defined v)))
  | opaqueValue {U : Nat} {A v : Expression N U} : Form N (forAll U (saying A (hidden v)))
  | proof {U : Nat} {A v : Expression N U} : Form N (forAll U (saying A (proved v)))

/-- The selected declaration carries the same body and type as the
reference declaration. Even an opaque body is compared before hiding. -/
inductive Spells (M : Places N) (nm : _root_.Lean.Name) : Files.Says N → Spec.ConstInfo → Prop
  | definition {U : Nat} {A v : Expression N U} {T e : Spec.Expr} :
      Reads ConstantTable.start U 0 (tree M A) T → Reads ConstantTable.start U 0 (tree M v) e →
      Spells M nm (forAll U (saying A (defined v))) (.defnInfo nm U (turn U T) (turn U e) .safe)
  | opaqueValue {U : Nat} {A v : Expression N U} {T e : Spec.Expr} :
      Reads ConstantTable.start U 0 (tree M A) T → Reads ConstantTable.start U 0 (tree M v) e →
      Spells M nm (forAll U (saying A (hidden v))) (.opaqueInfo nm U (turn U T) (turn U e) false)
  | proof {U : Nat} {A v : Expression N U} {T e : Spec.Expr} :
      Reads ConstantTable.start U 0 (tree M A) T → Reads ConstantTable.start U 0 (tree M v) e →
      Spells M nm (forAll U (saying A (proved v))) (.thmInfo nm U (turn U T) (turn U e))

theorem portable (form : Form N S) (run : Execution.Uses F p [] S)
    (name : _root_.Lean.Name) :
    ∃ ci, Spells M name S ci ∧ ci.name = name ∧
      ∀ policy base, Single policy base ci := by
  cases form with
  | definition =>
    obtain ⟨_,_,u,domain,witness,formed,typed⟩ := term M (.inl run)
    exact ⟨_,.definition domain witness,rfl,fun _ base =>
      .definition (by decide) (fun never => nomatch never)
        (bounded _ _) (bounded _ _)
        (ExportOrder.published formed base _ (ConstantTable.initial _ _)) (ExportOrder.published typed base _ (ConstantTable.initial _ _))⟩
  | opaqueValue =>
    obtain ⟨_,_,u,domain,witness,formed,typed⟩ := term M (.inr run)
    exact ⟨_,.opaqueValue domain witness,rfl,fun _ base =>
      .opaqueValue (fun never => nomatch never) (bounded _ _) (bounded _ _)
        (ExportOrder.published formed base _ (ConstantTable.initial _ _)) (ExportOrder.published typed base _ (ConstantTable.initial _ _))⟩
  | proof =>
    obtain ⟨_,_,domain,witness,formed,typed⟩ := body M run
    exact ⟨_,.proof domain witness,rfl,fun _ base =>
      .proof (bounded _ _) (bounded _ _)
        (ExportOrder.published formed base _ (ConstantTable.initial _ _)) (by rfl) (ExportOrder.published typed base _ (ConstantTable.initial _ _))⟩

theorem publish {base : Revision.Theory} {policy : Spec.AxiomPolicy}
    (prior : Revision.History policy base)
    (fresh : base.env.lookup nm = none) (allowed : Spec.isQuotFamily nm = false)
    (form : Form N S) (run : Execution.Uses F p [] S) :
    ∃ ci, Spells M nm S ci ∧ Revision.History policy (base.append [ci]) := by
  obtain ⟨ci,spelling,rfl,h⟩ := portable M form run nm
  exact ⟨ci,spelling,.step prior (.single fresh allowed (h policy base))⟩

end LocalAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
