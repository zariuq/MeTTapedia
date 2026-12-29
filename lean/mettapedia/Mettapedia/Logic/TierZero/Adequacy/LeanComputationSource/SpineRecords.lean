module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineParameters
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineProofArguments
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineHistory
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# Projection, computation and reconstruction from public records

The record data are indexed by the receiver type. They do not refer
to a field being selected, the arguments of a constructed receiver
or the proposed answer. Those are recovered using application
spines, the field telescope and the actual source judgments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (noSorts)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open FieldIndices (Scope)
open Check (StructRec)
open Lean4Lean (VLevel)
open _root_.Lean (Name)
open Files (Names Issued)
open Ordinary (From)
open CoreReadback (Book)
open RecordEta (typeOf)
open ReadbackRecords (Head Common)
open Elimination (expandAt)
open ProjectionInputs (record)

namespace TypedSpine

variable {N : Type} {U : Nat} {R : Book N U} {D : ReadbackScope.Reader N U R.names}

structure Record (R : Book N U) (Γ : List LocalDecl)
    (owner : Name) (r : StructRec) (ls : List VLevel) (C : Expr) : Prop where
  grant : R.theory.allow Features.projections owner
  result : ∃ us args, r.BC = typeOf owner us args
  fields : Fields R.theory U R.safety (r.lT.inst ls) Γ C r.nF
  computation :
    (Domains R.theory U R.safety Γ (.const r.ctorNm ls) ∧
      Disjoint R.theory U R.safety Γ (.const r.ctorNm ls) owner) ∨
    (¬ projStructNeverProp R.theory.guard (r.lT.inst ls) ∧
      DeclaredDomains R.theory U R.safety Γ (.const r.ctorNm ls) (r.ctorTy.instL ls))

structure Extensional (R : Book N U) (Γ : List LocalDecl)
    (owner : Name) (r : StructRec) (ls : List VLevel) (ps : List Expr) (C : Expr) : Prop where
  grant : R.theory.allow Features.eta owner
  ordinary : r.isRec = false
  parameters : Shared R.theory U R.safety Γ owner r ls
  result : ∃ ds : List Expr, ds.length = r.nF ∧
    C = Expr.forallTel ds ((typeOf owner ls ps).liftN ds.length)

def Records (R : Book N U) (D : ReadbackScope.Reader N U R.names) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ w c k b v g S⦄,
    D.path R.root env hs Γ → R.Context env hs Γ D → Head R.old hs w c k b v g →
    D.term env w S → (∃ x, Revision.Derives R.theory U R.safety Γ x x S) →
    ∃ owner r ls ps is C, env.recordAt owner = (c,k) ∧
      Common R env Γ owner r ls ps is C w b v D ∧ Record R Γ owner r ls C ∧
      (From (B := Names N) (Issued R.old) ⟨Ω,hs,record w c k (expandAt noSorts) b v⟩ →
        is = [] ∧ Extensional R Γ owner r ls ps C)

theorem Records.directory (records : Records R D) (closed : EnvClosed R.theory.visible R.theory.equations)
    (known : Signature R.theory R.safety) (introduced : R.rule = .introduced) :
    ReadbackRecords.Directory R D where
  selection := by
    intro Ω env hs Γ w c k e b v g x S path ctx header _ subject obj
    obtain ⟨owner,r,ls,ps,is,C,key,common,row,_⟩ :=
      records path ctx header subject ⟨x,obj⟩
    obtain rfl := D.unique subject common.subject ctx.distinct
    have issued := ctx.entered
    rw [introduced] at issued
    have seen := (recover closed known issued obj).1
    refine ⟨owner,r,ls,ps,is,C,key,common,row.grant,row.result,?_,?_⟩
    · obtain ⟨_,walk⟩ := projections closed common.row row.grant obj common.parameters row.fields
      intro j A B prior _
      exact checked walk prior (ReadbackWalk.bound common.row row.result common.parameters prior)
    · rcases row.computation with ⟨agree,distinct⟩ | ⟨guard,agree⟩
      · exact .inl (arguments common.row row.grant row.result agree distinct seen obj)
      · exact .inr (proof_arguments common.row row.grant guard agree seen obj)
  eta := by
    intro Ω env hs Γ w c k e b v x S path ctx permission _ subject obj
    obtain ⟨owner,r,ls,ps,is,C,key,common,row,restore⟩ :=
      records path ctx (.declared permission) subject ⟨x,obj⟩
    obtain ⟨rfl,eta⟩ := restore permission
    obtain rfl := D.unique subject common.subject ctx.distinct
    have issued := ctx.entered
    rw [introduced] at issued
    have seen := (recover closed known issued common.row.sort).1
    have args := eta.parameters.parameters closed common.row seen common.parameters
    rw [List.append_nil] at obj
    exact ⟨owner,r,ls,ps,C,key,common,eta.grant,eta.ordinary,
      reconstruction closed common.row row.grant obj args row.fields eta.result⟩

theorem Records.of_history {p : AxiomPolicy} (records : Records R D)
    (run : Revision.History p R.theory) (stable : Uniform R.theory)
    (safe : R.safety = .safe) (introduced : R.rule = .introduced) :
    ReadbackRecords.Directory R D :=
  records.directory run.valid.hidden (by rw [safe]; exact history run stable) introduced

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
