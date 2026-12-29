module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorUse
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Supplying the public name of the block

Closing the abstract head binder at a real name restores external
references and keeps the new constructors distinct. The output uses the
same level vector as the view under the binder.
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

namespace PublishedEnvironment

open Elimination (under block)
open ContainerInstance (shift substitute)
open UnseenValues (head)
open ConstructorLookup (first)
open DeclaredFeatures (recTy)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open MotiveTable (member)
open RecursorViews (Views Related)
open RecursorAdmission (marking)
open BlockEnvironment (opened source expected denote)
open Mettapedia.Languages.Lean
open Spec.Revision.BlockNames (target pull)
open Spec.Revision
open Spec.Revision.CanonicalRecursion (display)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}
    {hs : Facts Judged B Γ} {s : Ty H Empty}

noncomputable section

def publicView : Views B Γ Γ :=
  ⟨fun _ x => .var (.succ x),fun _ x => .var x⟩

def applied (src : Scope B Γ) (d : InductDecl) (h : T B Γ head) (l : VLevel) : Scope B Γ where
  localAt _ := none
  universeAt u := src.universeAt (u.inst (pull d l))
  constantAt n us := substitute ((opened d src l).constantAt n us) h
  recordAt := src.recordAt
  literalAt := src.literalAt

end

theorem symbolic (a : T B Γ s) : publicView.inspect a = shift head a :=
  bind_var_eq_rename _ _

theorem ordinary (a : T B Γ s) : publicView.read a = a := by
  change Mettapedia.OSLF.Binding.bind (S := ParametricSource.ParameterTerms Terms B) (fun _ x => .var x) a = _
  exact Mettapedia.OSLF.Binding.bind_id a

variable (src : Scope B Γ) (h : T B Γ head) (l : VLevel)

theorem at_name {role : BlockNames.Role} {c : Lean.Name}
    (found : BlockNames.find c (BlockNames.entries d) = some role) :
    (applied src d h l).constantAt c (expected d role) = denote h (src.universeAt (target d l)) role := by
  change substitute ((opened d src l).constantAt c _) h = _
  rw [BlockEnvironment.supplied _ found]
  cases role with
  | member j =>
    change InductiveAdmission.memberAt noSorts h
      (RecursorSubstitution.apply (extend h) (position j)) = _
    rw [RecursorSubstitution.position]
    rfl
  | ctor j i =>
    change CopiedConstructors.nameAt noSorts h
      (RecursorSubstitution.apply (extend h) (position j))
      (RecursorSubstitution.apply (extend h) (position i)) = _
    rw [RecursorSubstitution.position,RecursorSubstitution.position]
    rfl
  | recursor j =>
    change InductiveAdmission.recursorAt noSorts
      (InductiveAdmission.memberAt noSorts h (RecursorSubstitution.apply (extend h) (position j)))
      (substitute (shift head (src.universeAt (target d l))) h) = _
    rw [RecursorSubstitution.position,show substitute (shift head (src.universeAt (target d l))) h =
      src.universeAt (target d l) from inst_weaken _ _]
    rfl

theorem visible (d : InductDecl) :
    Related d (BlockNames.names d) publicView (source d src) (applied src d h l) := by
  have real : RecursorSubstitution.Transfer d (BlockNames.names d) publicView.right
      (source d src) (applied src d h l) := by
    constructor
    · intro i; rfl
    · intro u
      change publicView.read _ = src.universeAt _
      rw [ordinary,BlockNames.reindex]
      rfl
    · intro c us legal
      change publicView.read _ = substitute (BlockEnvironment.select d src l c _) h
      rw [ordinary,BlockEnvironment.select,BlockNames.reserved _ _ legal]
      change _ = substitute (shift head (src.constantAt _ _)) h
      rw [BlockNames.external_levels]
      exact (inst_weaken _ _).symm
    · intro c
      change (publicView.read (src.recordAt c).1,publicView.read (src.recordAt c).2) = _
      rw [ordinary,ordinary]
      rfl
    · exact fun a => ordinary (src.literalAt a)
  exact ⟨real.rename (fun _ x => .succ x),real⟩

theorem names (known : (BlockNames.names d).Nodup) :
    PublicRecursors.Named (applied src d h l) d h where
  type := by
    intro j inRange _
    rw [PublicRecursors.levels,BlockNames.family_levels]
    exact at_name src h l (BlockNames.type_at known inRange)
  ctor := by
    intro j i c atSlot _
    rw [PublicRecursors.levels,BlockNames.family_levels]
    exact at_name src h l (BlockNames.constructor_at known atSlot)

theorem signature (valid : d.Scoped) (known : (BlockNames.names d).Nodup) :
    RecursorOpening.Signature (applied src d h l) d h (src.universeAt (target d l)) := by
  refine ⟨valid,?_,?_,?_⟩
  · intro i; exact iff_of_false (by nofun) (Nat.not_lt_zero _)
  · unfold applied RecursorProducts.destination target pull
    split <;> rfl
  · intro i inRange
    exact at_name src h l (BlockNames.recursor_at known inRange)


open PublicRecursion (Public)
open EquationRendering (Writes)
open MethodTargets (code)
open MethodRows (Permits)
open RecursionSteps (question)

variable (input : Public t v r) (src : Scope B Γ)
    {w : RowPermissions.Written B Γ}
    (written : RowPermissions.ordinary (source r.d src) r = some w)
    (h : T B Γ head) (l : VLevel)

noncomputable def state (src : Scope B Γ) (h : T B Γ head) (l : VLevel) (d : InductDecl) :=
  RecursorOpening.start h (src.universeAt (target d l)) (marking d)

theorem authorized (d : InductDecl) :
    Permits (state src h l d) (ConstructorOrder.table d) := by
  rw [RecursorAdmission.permissions]
  intro used
  have yes : Block.isRecB d = true := by
    change (d.isRec || Nested.recursiveB d) = true
    rw [used,Bool.or_true]
  change marking d = _
  rw [marking,ite_eq_left yes]

include input written

theorem aligned (fresh : RecursorOpening.Fresh hs) :
    let b := PublicOpening.body w.header w.members
    RecursorParameters.Aligned (display r.d) hs (state src h l (display r.d))
      (applied src (display r.d) h l) [] 0 (shift head b) b := by
  have named := PublicRecursion.displayed_distinct input src written
  have ok := DisplayBlock.data input.header input.shape (PublicRecursion.width r src) input.external written
  rw [← PublicRecursion.same_names] at ok
  have pre : PublicOpening.Prefix hs (state src h l (display r.d)) publicView
      (source (display r.d) src) (applied src (display r.d) h l) [] (display r.d)
      (BlockNames.names (display r.d)) 0 (src.universeAt (target (display r.d) l)) :=
    ⟨RecursorOpening.initial
      (signature src h l (CanonicalRecursion.scope input.header.scope) named) fresh,
      visible _ _ _ _,names _ _ _ named,rfl,MotiveTable.Positions.start,rfl⟩
  obtain ⟨header,rows⟩ := DisplayBlock.read input.header (PublicRecursion.width r src) written
  unfold PublicHeader.render at header
  rw [ok.plain,InductDecl.ntypes,List.take_length] at header
  have ready := PublicOpening.parameters ok (j := 0) rfl (Nat.zero_le _) pre header rows
  rw [symbolic,ordinary] at ready
  exact ready

noncomputable def ask (src : Scope B Γ) (h : T B Γ head) (l : VLevel) (d : InductDecl)
    (b : T B Γ block) (goal : RecursorQuestions.Request)
    (out : EquationSteps.Equation B Γ) :=
  question (state src h l d) (src.universeAt (target d l)) first
    (shift head b) b (code (state src h l d) goal) out

theorem agrees {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    (fresh : RecursorOpening.Fresh hs)
    {goal : RecursorQuestions.Request} (valid : goal.valid (display r.d))
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,ask src h l (display r.d) (PublicOpening.body w.header w.members) goal out⟩ ↔
      Writes (applied src (display r.d) h l) (RecursorQuestions.answered (display r.d) goal) out := by
  have ok := signature src h l (CanonicalRecursion.scope input.header.scope)
    (PublicRecursion.displayed_distinct input src written)
  exact (RecursorOpening.agrees lib ok fresh (aligned input src written h l fresh) valid out).trans
    (and_iff_right (authorized src h l _))

theorem unique {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    (fresh : RecursorOpening.Fresh hs)
    {goal : RecursorQuestions.Request} (valid : goal.valid (display r.d)) :
    ∃! out, From A ⟨Γ,hs,ask src h l (display r.d) (PublicOpening.body w.header w.members) goal out⟩ := by
  simp only [agrees input src written h l lib fresh valid]
  exact MethodPass.writable (RecursorQuestions.closed (CanonicalRecursion.scope input.header.scope) valid)
    (fun i => iff_of_false (by nofun) (Nat.not_lt_zero i))

end PublishedEnvironment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
