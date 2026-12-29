module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublishedRecursion
public import Mettapedia.Languages.Lean.Spec.Versions.MotiveSpecialization
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a recursor at a chosen universe

The header retains its original sorts. Reindexing commutes with the
reader under every binder, and all constructor slots and recursive
flags are independent of the sort at the end of each arity.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric hiding withSort
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace MotiveReading

open Elimination (block)
open FieldIndices (Scope)
open ScopedConstructors (Owners)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.MotiveTemplate (template terminal withSort)
open Spec.Revision.ConstructorTelescopes (domains canonical)
open ProductFormation (signature)
open MemberRendering (rows row)
open UnseenValues (head)
open InductiveFiles (Family)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)}
    {d : InductDecl} {u : VLevel} {hidden : List Lean.Name} {mark : Nat → Option Bool}

theorem slots (d : InductDecl) (u : VLevel) (k : Nat) (fs : List Spec.Field) :
    domains (withSort d u) k fs = domains d k fs := by
  induction fs generalizing k with
  | nil => rfl
  | cons f fs ih =>
    rw [domains,domains,ih]
    simp only [canonical,MotiveTemplate.applied]

theorem fields (d : InductDecl) (u : VLevel) (known : PublicMethods.Fields hidden d) :
    PublicMethods.Fields hidden (withSort d u) where
  fits := by rw [MotiveTemplate.constructors]; simpa only [slots] using known.fits
  outside := by rw [MotiveTemplate.constructors]; exact known.outside
  returns := by rw [MotiveTemplate.constructors]; exact known.returns

theorem marks (d : InductDecl) (u : VLevel) (granted : PublicMethods.Marks d mark) :
    PublicMethods.Marks (withSort d u) mark := by
  intro j ty here b hb
  rw [withSort,List.getElem?_map] at here
  obtain ⟨prior,found,rfl⟩ := Option.map_eq_some_iff.mp here
  rw [MotiveTemplate.recursion]
  exact granted _ _ found b hb

theorem dependencies (ns : List Lean.Name) (xs : List Spec.Expr) (u v : VLevel) :
    (Spec.Expr.forallTel xs (.sort u)).mentions ns =
      (Spec.Expr.forallTel xs (.sort v)).mentions ns := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Spec.Expr.forallTel_cons,Spec.Expr.forallTel_cons,Spec.Expr.mentions,Spec.Expr.mentions,ih]

theorem data (ok : PublicOpening.Data hidden mark d) (u : VLevel) :
    PublicOpening.Data hidden mark (withSort d u) where
  plain := by rw [MotiveTemplate.norig,MotiveTemplate.ntypes,ok.plain]
  parameters := ok.parameters
  signatures := by
    intro t h
    obtain ⟨prior,atPrior,rfl⟩ := List.mem_map.mp h
    exact (dependencies hidden prior.indices u prior.level).trans (ok.signatures _ atPrior)
  fields := fields _ _ ok.fields
  permissions := marks _ _ ok.permissions

theorem ordered (d : InductDecl) (u : VLevel) :
    (withSort d u).types.map InductiveType.indices = d.types.map InductiveType.indices := by
  simp only [withSort,List.map_map]
  rfl

theorem members (d : InductDecl) (u : VLevel) (src : Scope B Γ) (ns : Owners Γ)
    (mark : Nat → Option Bool) : rows src ns mark (withSort d u) = rows src ns mark d := by
  simp only [rows,withSort,List.zipIdx_map]
  apply DisplayBlock.map_same
  rintro ⟨t,i⟩ _
  rfl

theorem names (d : InductDecl) (u : VLevel) :
    BlockNames.names (withSort d u) = BlockNames.names d := by
  rw [BlockNames.names,MotiveTemplate.directory,BlockNames.names]

theorem flag (d : InductDecl) (u : VLevel) :
    RecursorAdmission.marking (B := B) (Γ := Γ) (withSort d u) = RecursorAdmission.marking d := by
  rw [RecursorAdmission.marking,MotiveTemplate.recursion,RecursorAdmission.marking]

noncomputable def reindex (env : Scope B Γ) (ls : List VLevel) : Scope B Γ where
  localAt := env.localAt
  universeAt u := env.universeAt (u.inst ls)
  constantAt n us := env.constantAt n (us.map (VLevel.inst ls))
  recordAt := env.recordAt
  literalAt := env.literalAt

theorem enter (env : Scope B Γ) (ls : List VLevel) :
    (reindex env ls).push = reindex env.push ls := rfl

theorem specialization (env : Scope B Γ) (ls : List VLevel) (e : Spec.Expr) :
    (reindex env ls).write e = env.write (e.instL ls) := by
  induction e generalizing Γ with
  | bvar | sort | const | lit => rfl
  | app _ _ ih ja => rw [Spec.Expr.instL,Scope.write,Scope.write,ih,ja]
  | lam _ _ ih jb | forallE _ _ ih jb => rw [Spec.Expr.instL,Scope.write,Scope.write,ih,enter,jb]
  | letE _ _ _ ih jv jb => rw [Spec.Expr.instL,Scope.write,Scope.write,ih,jv,enter,jb]
  | proj _ _ _ ih =>
    rw [Spec.Expr.instL,Scope.write,Scope.write,ih]
    rfl

end MotiveReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
