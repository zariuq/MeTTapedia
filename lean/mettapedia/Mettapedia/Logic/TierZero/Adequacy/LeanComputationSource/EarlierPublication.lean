module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FirstPublication
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The historical family boundary

The earlier recursor policy is inferred from the family. For the cases where it is forced independently of the field annotations, a successful article extends the actual historical environment. Its eta equations use the inferred field universes.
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

namespace EarlierPublication

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OriginalArticle (Steps)
open Articles (Policy)
open ArticleEncoding (Vocabulary Faithful)
open ConstructorArticle (Input)
open FormationSpine (Header)
open Files (Names)
open Ordinary (params)
open DeclaredFeatures (recTy)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Spec (Revision AxiomPolicy InductDecl ConstInfo ProjGuardPolicy Env Equation EnvClosed)
open Spec.Revision.Layout (Request Verified Resident)
open Spec.FieldUniverses (Assignment group)
open Spec.FamilyRecords (annotateRequest)
open Spec.ConstructorFormation (Pattern)
open Spec.FamilyDomains (InhabitedSort)

variable {r : Request} {E : Env} {eqs : Spec.Equation → Prop} {pg : ProjGuardPolicy}
    {α : AxiomPolicy} {pick : Assignment} {d : InductDecl}
    {N : Type} {M : Places N} {external : Name → N} {refer : N → Name}
    {env : Vocabulary N} {Δ : List (Ty H Empty)}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {constants : List ConstInfo} {first : N} {p : Policy}
    {h : Header (Names N) (params r.d.uvars) Δ} {members : List (InductiveFiles.Family (Names N) Δ)}
    {l : T (Names N) (params r.d.uvars) level} {recursion : T (Names N) (params r.d.uvars) recTy}
    {e : T (Names N) (params r.d.uvars) EquationPermission.elimination}

/-- If there is a single constructor of a possibly propositional
family, changing the sort of a field may change elimination. No
such condition is needed for data or multiple constructors. -/
def Fixed (d : InductDecl) :=
  VLevel.succ .zero ≤ d.resultLevel ∨
    ∀ ty c, d.types = [ty] → ty.ctors = [c] → c.fields = []

set_option smartUnfolding true in
theorem agreement (fixed : Fixed d) (pick : Assignment) :
    (group pick d).largeElim = d.largeElim := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨low,t,c,one,single,diff⟩ := Spec.FieldUniverses.difference pick d changed
  have empty := fixed.resolve_left low t c one single
  apply diff
  simp only [InductDecl.fieldsInRet,Spec.FieldUniverses.annotate,empty,Spec.FieldUniverses.put]

theorem obstruction : ¬ Fixed Spec.FieldUniverses.witness := by
  intro fixed
  obtain ⟨_,_,old,new,_⟩ := Spec.FieldUniverses.different_elimination
  exact Bool.false_ne_true (old.symm.trans ((agreement fixed Spec.FieldUniverses.lowered).symm.trans new))

structure Records (E : Env) (r : Request) : Prop where
  shape : Request.Matches .v436 r
  safe : r.isUnsafe = false
  fresh : ∀ ci ∈ r.records, E.lookup ci.name = none
  distinct : (r.records.map ConstInfo.name).Nodup
  reserved : ∀ ci ∈ r.records, Spec.isQuotFamily ci.name = false

theorem verify (closed : EnvClosed E eqs) (raw : Records E r)
    (keep : (group pick r.d).largeElim = r.d.largeElim)
    (formation : ∀ prior, Revision.Layout.Formation .v436
      (Revision.familyJ (.legacy pg E eqs) .safe) prior
      (Revision.familyJ (Spec.FamilyAssignment.headers (.legacy pg E eqs) (group pick r.d)) .safe)
      (group pick r.d) ∧ Spec.Block.LaidOut prior (group pick r.d)) :
    Verified .v436 pg α E eqs (annotateRequest pick r) := by
  have shape := Spec.FamilyRecords.legacy pick raw.shape keep
  have safe : (annotateRequest pick r).safety = .safe := by
    simp [annotateRequest,Request.safety,raw.safe]
  refine Spec.RecursorFormation.earlier closed shape ?_ raw.fresh raw.distinct raw.reserved ?_ ?_
  · intro yes
    exact (Bool.false_ne_true (raw.safe.symm.trans yes)).elim
  · rw [safe,show (annotateRequest pick r).isUnsafe = false from raw.safe]
    exact (formation _).1
  · rw [safe]
    exact (formation _).2

theorem article [DecidableEq N] {start rest : Steps N p}
    (ready : Spec.OrdinaryProducts.Ready (.legacy pg E eqs))
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, E.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (input : Input env external refer r.d h members)
    (direct : ∀ q ∈ r.d.ctors, Pattern r.d q.2)
    (seed : 1 < r.d.norig →
      InhabitedSort ((Revision.Theory.legacy pg E eqs).append constants)
        .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (raw : Records (constants.foldl Env.extend E) r)
    (fixed : Fixed r.d)
    (run : Execution.Checks F p []
      (start ++ .publish first (HeaderArticle.block l e recursion h members) :: rest))
    (evidence : FirstPublication.Evidence M F env p start r.d h) :
    let prior := constants.foldl Env.extend E
    ∃ choice : Assignment, Input env external refer (group choice r.d) h members ∧
      Verified .v436 pg α prior eqs (annotateRequest choice r) ∧
      Spec.TypedEnvExt true pg α (E,eqs)
        (r.after prior,fun df => eqs df ∨ df ∈ Spec.Block.blockEqns (group choice r.d) false) := by
  have heads := Revision.HeaderStage.subset raw.shape
  rw [raw.safe] at heads
  obtain ⟨seq,choice,read,_,formed⟩ := FirstPublication.reconstruct (r := r)
    ready aligned unique free compatible permitted original input direct seed
    (fun ci m => raw.fresh ci (heads.subset m)) (raw.distinct.sublist (heads.map ConstInfo.name))
    run evidence
  have prior : EnvClosed (constants.foldl Env.extend E) eqs := by
    have ok := (ready.sequence seq).closed
    change EnvClosed (constants.foldl Env.extend E)
      (Revision.Theory.legacy pg (constants.foldl Env.extend E) eqs).equations at ok
    rwa [Revision.Theory.legacy_equations] at ok
  have yes := verify (α := α) (pg := pg) prior raw (agreement fixed choice) formed
  refine ⟨choice,read,yes,.step (Spec.OrdinaryHistory.earlier seq) ?_⟩
  have step := yes.legacy
  rw [show (annotateRequest choice r).isUnsafe = false from raw.safe] at step
  exact step

end EarlierPublication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
