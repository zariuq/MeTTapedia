module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContainerAccess
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# When a major premise permits an equation

Parameter and ordinary family binders increase the context depth.
A copied family leaves it unchanged and substitutes its container
application. Access to an earlier declaration survives this substitution.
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

namespace NestedMajor

open Elimination (block paramAt formerAt whereAt under)
open BlockFormation (nestedAt)
open UnseenValues (head const)
open ContainerInstance (applyArgs)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open FamilyIndices (outside)
open ScopedConstructors (Owners)
open PublicMotives (introduced)
open ContainerAccess (After Supplies)
open Mettapedia.Languages.Lean
open Spec.Revision
open RecursorSubstitution (Map)
open MajorInputs (ask)
open Ordinary (context params)
open Files (Names Issued)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {d : InductDecl} {src : Scope B Γ}
    {σ : Map B Γ Δ} {hs : Facts Judged B Δ} {A : ClosedJudgment Judged B → Prop}
    {k i j : Nat} {C : Container} {ns : Owners Γ} {mark : Nat → Option Bool}
    {b : T B Γ block}

local notation "act" => RecursorSubstitution.apply
local notation "liftMap" => RecursorSubstitution.push

/-- Only the original header can supply the permission. An ordinary
type former has no such external dependency. -/
def Needs (d : InductDecl) (A : ClosedJudgment Judged B → Prop)
    (hs : Facts Judged B Δ) (σ : Map B Γ Δ) (src : Scope B Γ) (depth j : Nat) :=
  ∀ C, d.containerOf j = some C →
    After A depth hs (act σ (src.constantAt C.name C.levels)) C.args.length

theorem parameter (known : Needs d A hs σ src (k+1) i) :
    Needs d A (FamilyFormation.below expr hs) (liftMap σ) src.push k i := by
  intro C origin
  change After _ _ _ (act _ (under (src.constantAt C.name C.levels))) _
  rw [RecursorSubstitution.under_apply]
  exact known _ origin

theorem former (known : Needs d A hs σ src (k+1) i) :
    Needs d A (FamilyFormation.below expr hs) (liftMap σ) (outside src) k i :=
  parameter known

theorem applied (known : Needs d A hs σ src k i) (x : T B Δ expr) :
    Needs d A hs (RecursorSubstitution.insert σ x) (outside src) k i := by
  intro C origin
  change After _ _ _ (act _ (under (src.constantAt C.name C.levels))) _
  rw [RecursorSubstitution.inserted]
  exact known _ origin

variable (prior : ∀ a, A a → ContainerAccess.Clear a)
    (quiet : ∀ a ∈ hs, ContainerAccess.Clear a)
include prior quiet

theorem nested (known : Needs d A hs σ src 0 j) (origin : d.containerOf j = some C)
    {args : MotiveTable.ArgsIn B Γ}
    (read : ContainerReader.many d (PublishedNames.names d) src ns 0 C.args = some args) :
    MajorSteps.Licensed A hs (act σ (ContainerExpressions.instanceAt src C C.name args)) := by
  let c := src.constantAt C.name C.levels
  change MajorSteps.Licensed _ _ (act σ (Returned.indices (const c) args))
  rw [FamilyViews.applied]
  have source : Supplies A hs (act σ c) C.args.length := known _ origin
  have size := (ContainerReader.members read).length_eq
  exact ContainerAccess.licensed prior quiet source (by rw [List.length_map,size])

theorem formers (ordered : PublishedNames.Partition d)
    {ts : List InductiveType} (count : j + ts.length = d.ntypes) (inside : i < ts.length)
    (render : NestedOpening.formers d mark src ns j ts = some b)
    (known : Needs d A hs σ src (d.norig - j) (j+i)) :
    From A ⟨Δ,hs,ask (act σ b) (position i)⟩ := by
  induction ts generalizing Γ Δ j i with
  | nil => exact (Nat.not_lt_zero _ inside).elim
  | cons ty ts ih =>
    rw [NestedOpening.formers] at render
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at render
    obtain ⟨a,_,rest,next,read⟩ := render
    rw [NestedOpening.bind] at read
    rw [List.length_cons] at count inside
    have major := fun a h => (prior a h).major
    have locals := fun a h => (quiet a h).major
    have more : j + 1 + ts.length = d.ntypes := by omega
    cases origin : d.containerOf j with
    | none =>
      rw [origin] at read
      cases read
      change From A ⟨Δ,hs,ask (formerAt noSorts (act σ a) (act (liftMap σ) rest)) (position i)⟩
      cases i with
      | zero => exact MajorSteps.first_member major locals _ _
      | succ i =>
        rw [MajorSteps.later_member major locals]
        have early := ordered j (by omega) origin
        rw [show d.norig - j = d.norig - (j+1) + 1 by omega,
          show j + (i+1) = j+1+i by omega] at known
        exact ih (ContainerAccess.descend quiet) more (Nat.lt_of_succ_lt_succ inside)
          next (former known)
    | some C =>
      rw [origin] at read
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
      obtain ⟨args,seen,rfl⟩ := read
      let f := ContainerExpressions.instanceAt src C C.name args
      change From A ⟨Δ,hs,ask (nestedAt noSorts (act σ f) (act σ a)
        (act (liftMap σ) rest)) (position i)⟩
      have later := UniformArguments.later_only origin
      rw [Nat.sub_eq_zero_of_le later] at known
      cases i with
      | zero =>
        rw [FieldIndices.Scope.position,MajorSteps.nested major locals]
        exact nested prior quiet known origin seen
      | succ i =>
        rw [MajorSteps.past_nested major locals,RecursorSubstitution.instantiate]
        rw [show j + (i+1) = j+1+i by omega] at known
        have prev := applied known (act σ f)
        rw [← Nat.sub_eq_zero_of_le (Nat.le_succ_of_le later)] at prev
        exact ih quiet more (Nat.lt_of_succ_lt_succ inside) next prev


theorem telescope (ordered : PublishedNames.Partition d)
    {types : List InductiveType} (count : types.length = d.ntypes) (inside : i < d.ntypes)
    {args : List Spec.Expr} (render : NestedOpening.write d mark types src args = some b)
    (known : Needs d A hs σ src (args.length + d.norig) i) :
    From A ⟨Δ,hs,ask (act σ b) (position i)⟩ := by
  induction args generalizing Γ Δ with
  | nil =>
    rw [NestedOpening.write] at render
    rw [List.length_nil,Nat.zero_add] at known
    exact formers prior quiet ordered (j := 0) ((Nat.zero_add _).trans count) (count.symm ▸ inside)
      render (by rw [Nat.sub_zero,Nat.zero_add]; exact known)
  | cons a xs ih =>
    rw [NestedOpening.write] at render
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at render
    obtain ⟨domain,_,rest,next,rfl⟩ := render
    rw [List.length_cons,Nat.succ_add] at known
    change From A ⟨Δ,hs,ask (paramAt noSorts (act σ domain) (act (liftMap σ) rest)) (position i)⟩
    rw [MajorSteps.parameter (fun a h => (prior a h).major) (fun a h => (quiet a h).major)]
    exact ih (ContainerAccess.descend quiet) next (parameter known)

omit prior quiet

variable {N : Type} {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}

def Access (old : DeclarationOrder.Library N)
    (src : Scope (Names N) (params r.d.uvars)) (i : Nat) :=
  ∀ C, r.d.containerOf i = some C →
    After (Issued old) (r.d.nparams + r.d.norig) (context N r.d.uvars)
      ((BlockEnvironment.source r.d src).constantAt C.name C.levels) C.args.length

theorem ordinary (old : DeclarationOrder.Library N)
    (src : Scope (Names N) (params r.d.uvars)) (original : i < r.d.norig) :
    Access (r := r) old src i := by
  intro C origin
  rw [r.d.containerOf_of_lt_norig original] at origin
  contradiction

theorem permitted (input : NestedOwners.Input t v r) (old : DeclarationOrder.Library N)
    {src : Scope (Names N) (params r.d.uvars)}
    {b : T (Names N) (params r.d.uvars) block}
    (render : NestedDeclaration.text src r = some b) (inside : i < r.d.ntypes)
    (known : Access (r := r) old src i) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,ask b (position i)⟩ := by
  have splitAt : PublishedNames.Partition (CanonicalRecursion.display r.d) := by
    unfold PublishedNames.Partition
    rw [CanonicalRecursion.ntypes,CanonicalRecursion.norig,CanonicalRecursion.container]
    exact PublishedNames.partition input.header
  have allowed := telescope (ContainerAccess.clean old) (ContainerAccess.levels N _) splitAt
    (σ := PublishedEnvironment.publicView.right)
    (types := r.d.types) (CanonicalRecursion.ntypes r.d).symm
    (i := i) (by rwa [CanonicalRecursion.ntypes]) (args := r.d.params)
    (src := BlockEnvironment.source r.d src) (mark := RowPermissions.marker r)
    (b := b) render
  rw [show act PublishedEnvironment.publicView.right b = b from PublishedEnvironment.ordinary _]
    at allowed
  apply allowed
  intro C origin
  rw [CanonicalRecursion.container] at origin
  rw [CanonicalRecursion.norig,show act PublishedEnvironment.publicView.right _ = _ from
    PublishedEnvironment.ordinary ((BlockEnvironment.source r.d src).constantAt C.name C.levels)]
  exact known _ origin

end NestedMajor
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
