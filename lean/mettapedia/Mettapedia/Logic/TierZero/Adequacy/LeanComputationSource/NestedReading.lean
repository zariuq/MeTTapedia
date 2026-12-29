module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedOpening
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotiveReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The motive parameter does not change the mixed declaration

The public syntax records the actual index telescopes and terminal
sorts, including those of the containers. Changing the bookkeeping
for the motive cannot create a new binding or change a method.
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

namespace NestedReading

open Elimination (block)
open FieldIndices (Scope)
open ScopedConstructors (Owners)
open ContainerReader (owner prefer many)
open NestedOpening (Data)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.MotiveTemplate (template withSort terminal)
open Spec.Revision.CanonicalRecursion (display)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {mark : Nat → Option Bool} {v : Revision} {r : Layout.Request}

theorem directory (d : InductDecl) (u : VLevel) :
    PublishedNames.names (withSort d u) = PublishedNames.names d := by
  rw [PublishedNames.names,PublishedNames.with_sort]; rfl

theorem member (d : InductDecl) (u : VLevel) (ns : Owners Γ)
    (k : Nat) (e : Spec.Expr) :
    owner (withSort d u) ns k e = owner d ns k e := by
  rw [owner,MotiveTemplate.applied,owner]

theorem choice (d : InductDecl) (u : VLevel) (ns : Owners Γ)
    (k : Nat) (e : Spec.Expr) (other : Option (T B Γ expr)) :
    prefer (withSort d u) ns k e other = prefer d ns k e other := by
  rw [prefer,member,prefer]

theorem argument (d : InductDecl) (u : VLevel) (hidden : List Lean.Name)
    (src : Scope B Γ) (ns : Owners Γ) (k : Nat) (e : Spec.Expr) :
    ContainerReader.read (withSort d u) hidden src ns k e = ContainerReader.read d hidden src ns k e := by
  induction e generalizing Γ k with
  | bvar | const | sort | lit =>
    rw [ContainerReader.read,ContainerReader.read,choice] <;> (intros; contradiction)
  | app _ _ ihf iha => rw [ContainerReader.read,ContainerReader.read,choice,ihf,iha]
  | lam _ _ iha ihb | forallE _ _ iha ihb => rw [ContainerReader.read,ContainerReader.read,iha,ihb]
  | letE _ _ _ iha ihu ihb => rw [ContainerReader.read,ContainerReader.read,iha,ihu,ihb]
  | proj _ _ _ ih => rw [ContainerReader.read,ContainerReader.read,ih]

theorem arguments (d : InductDecl) (u : VLevel) (hidden : List Lean.Name)
    (src : Scope B Γ) (ns : Owners Γ) (k : Nat) (es : List Spec.Expr) :
    many (withSort d u) hidden src ns k es = many d hidden src ns k es := by
  induction es with
  | nil => rfl
  | cons _ _ ih => rw [many,many,argument,ih]

theorem binder (d : InductDecl) (u : VLevel) (src : Scope B Γ) (ns : Owners Γ)
    (j : Nat) (a : T B Γ expr) (rest : T B (expr :: Γ) block) :
    NestedOpening.bind src ns (withSort d u) j a rest = NestedOpening.bind src ns d j a rest := by
  rw [NestedOpening.bind,NestedOpening.bind,MotiveTemplate.container,directory]
  split
  · rfl
  · rw [arguments]

theorem row (d : InductDecl) (u : VLevel) (src : Scope B Γ) (ns : Owners Γ)
    (t : InductiveType) (j : Nat) (tail : T B Γ seqTy) :
    NestedMethods.write src ns mark (withSort d u) (terminal u t,j) tail =
      NestedMethods.write src ns mark d (t,j) tail := by
  have same : MemberRendering.row src ns mark (terminal u t,j) =
      MemberRendering.row src ns mark (t,j) := rfl
  simp only [NestedMethods.write,MotiveTemplate.container,MotiveTemplate.norig,
    directory,same,arguments]
  rfl

theorem rows (d : InductDecl) (u : VLevel) (src : Scope B Γ) (ns : Owners Γ)
    (types : List InductiveType) (j : Nat) :
    NestedMethods.rows src ns mark (withSort d u) ((types.map (terminal u)).zipIdx j) =
      NestedMethods.rows src ns mark d (types.zipIdx j) := by
  induction types generalizing j with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons,List.zipIdx_cons,List.zipIdx_cons,NestedMethods.rows,NestedMethods.rows,ih]
    simp only [row]

theorem family (d : InductDecl) (u : VLevel) (src : Scope B Γ) (ns : Owners Γ)
    (types : List InductiveType) (j : Nat) :
    NestedOpening.formers (withSort d u) mark src ns j types = NestedOpening.formers d mark src ns j types := by
  induction types generalizing Γ j with
  | nil =>
    rw [NestedOpening.formers,NestedOpening.formers]
    exact congrArg (fun xs => do
      return Elimination.whereAt noSorts (← xs)) (rows (mark := mark) d u src ns d.types 0)
  | cons _ _ ih =>
    rw [NestedOpening.formers,NestedOpening.formers,ih]
    simp only [binder]

theorem unchanged (d : InductDecl) (u : VLevel) (src : Scope B Γ)
    (types : List InductiveType) (args : List Spec.Expr) :
    NestedOpening.write (withSort d u) mark types src args = NestedOpening.write d mark types src args := by
  induction args generalizing Γ with
  | nil => exact family d u src [] types 0
  | cons _ _ ih => rw [NestedOpening.write,NestedOpening.write,ih]

theorem data (ok : Data d mark) (u : VLevel) : Data (withSort d u) mark where
  earlier := ContainerAuthority.marked ok.earlier _
  parameters := by rw [directory]; exact ok.parameters
  fields := by rw [directory]; exact MotiveReading.fields _ _ ok.fields
  permissions := MotiveReading.marks _ _ ok.permissions

end NestedReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
