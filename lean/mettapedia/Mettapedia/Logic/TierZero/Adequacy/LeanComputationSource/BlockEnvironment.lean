module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DisplayBlock
public import Mettapedia.Languages.Lean.Spec.Versions.BlockNames
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening the name of a mutual declaration

Each published member, constructor and recursor is identified
by its original name and its universe vector. Unrelated references
keep their external representation under the new binder.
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

namespace BlockEnvironment

open Elimination (under)
open ContainerInstance (shift)
open UnseenValues (head)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open MotiveTable (member)
open RecursorViews (opening)
open InductiveAdmission (recursorAt)
open CopiedConstructors (nameAt)
open Mettapedia.Languages.Lean
open Spec.Revision.BlockNames (Role entries pull target)
open Spec.Revision

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope B Γ}

noncomputable section

/-- Interpret the source in its own list of level variables. For
well-formed levels this projection does not change anything. -/
def source (d : InductDecl) (src : Scope B Γ) : Scope B Γ where
  localAt _ := none
  universeAt u := src.universeAt (u.inst (VLevel.params d.uvars))
  constantAt n us := src.constantAt n (us.map (VLevel.inst (VLevel.params d.uvars)))
  recordAt := src.recordAt
  literalAt := src.literalAt

def expected (d : InductDecl) : Role → List VLevel
  | .recursor _ => VLevel.params d.recUvars
  | .member _ | .ctor _ _ => d.blockLevels

def denote (h : T B Γ head) (u : T B Γ level) : Role → T B Γ head
  | .member j => member h j
  | .ctor j i => nameAt noSorts h (position j) (position i)
  | .recursor j => recursorAt noSorts (member h j) u

/-- An unrelated constant keeps its original owner. Recognizing
the name of a new constant is insufficient to supply its head
at arbitrary universe arguments. -/
def select (d : InductDecl) (src : Scope B Γ) (l : VLevel) (n : Lean.Name)
    (us : List VLevel) : T B (head :: Γ) head := by
  classical
  exact match BlockNames.find n (entries d) with
    | none => shift head (src.constantAt n (us.map (VLevel.inst (pull d l))))
    | some role =>
      if us = expected d role then
        denote (.var .zero) (shift head (src.universeAt (target d l))) role
      else shift head (src.constantAt n (us.map (VLevel.inst (pull d l))))

def opened (d : InductDecl) (src : Scope B Γ) (l : VLevel) : Scope B (head :: Γ) where
  localAt _ := none
  universeAt u := shift head (src.universeAt (u.inst (pull d l)))
  constantAt := select d src l
  recordAt n := (shift head (src.recordAt n).1,shift head (src.recordAt n).2)
  literalAt a := shift head (src.literalAt a)

end

theorem level_agrees (d : InductDecl) (src : Scope B Γ) {u : VLevel} (wf : u.WF d.uvars) :
    (source d src).universeAt u = src.universeAt u := by
  rw [source]; simp only [VLevel.inst_id wf]

theorem constant_agrees (d : InductDecl) (src : Scope B Γ) (n : Lean.Name) {us : List VLevel}
    (wf : ∀ u ∈ us, u.WF d.uvars) : (source d src).constantAt n us = src.constantAt n us := by
  change src.constantAt n (us.map _) = _
  have same : us.map (VLevel.inst (VLevel.params d.uvars)) = us.map id :=
    List.map_congr_left (fun u h => VLevel.inst_id (wf u h))
  rw [same,List.map_id]

theorem supplied {n : Lean.Name} {role : Role} (l : VLevel)
    (found : BlockNames.find n (entries d) = some role) :
    (opened d src l).constantAt n (expected d role) =
      denote (.var .zero) (shift head (src.universeAt (target d l))) role := by
  change select d src l n _ = _
  rw [select,found]
  simp

theorem different {n : Lean.Name} {role : Role} {us : List VLevel} (l : VLevel)
    (found : BlockNames.find n (entries d) = some role) (wrong : us ≠ expected d role) :
    (opened d src l).constantAt n us =
      shift head (src.constantAt n (us.map (VLevel.inst (pull d l)))) := by
  change select d src l n _ = _
  rw [select,found]
  simp [wrong]

theorem transfer (d : InductDecl) (src : Scope B Γ) (l : VLevel) :
    RecursorSubstitution.Transfer d (BlockNames.names d) opening.right (source d src) (opened d src l) where
  localAt := fun _ => rfl
  levelAt := by
    intro u
    change opening.read _ = shift head (src.universeAt _)
    rw [RecursorViews.initial_right,BlockNames.reindex]
    rfl
  constant := by
    intro c us legal
    change opening.read _ = select d src l c _
    rw [RecursorViews.initial_right,select,BlockNames.reserved _ _ legal]
    simp only [BlockNames.external_levels]
    rfl
  record := by
    intro c
    change (opening.read (src.recordAt c).1,opening.read (src.recordAt c).2) = _
    rw [RecursorViews.initial_right,RecursorViews.initial_right]
    rfl
  literal := fun l => RecursorViews.initial_right (src.literalAt l)

theorem public_names (src : Scope B Γ) (l : VLevel) (distinct : (BlockNames.names d).Nodup) :
    PublicRecursors.Named (opened d src l) d (.var .zero) where
  type := by
    intro j inRange _
    rw [PublicRecursors.levels,BlockNames.family_levels]
    exact supplied l (BlockNames.type_at distinct inRange)
  ctor := by
    intro j i c atSlot _
    rw [PublicRecursors.levels,BlockNames.family_levels]
    exact supplied l (BlockNames.constructor_at distinct atSlot)

theorem destination (src : Scope B Γ) (d : InductDecl) (l : VLevel) :
    (opened d src l).universeAt (RecursorProducts.destination d) =
      shift head (src.universeAt (target d l)) := by
  unfold opened RecursorProducts.destination target pull
  split <;> rfl

theorem signature (src : Scope B Γ) (l : VLevel) (valid : d.Scoped) (distinct : (BlockNames.names d).Nodup) :
    RecursorOpening.Signature (opened d src l) d (.var .zero)
      (shift head (src.universeAt (target d l))) := by
  refine ⟨valid,?_,destination _ _ _,?_⟩
  · intro i; exact iff_of_false (by nofun) (Nat.not_lt_zero _)
  · intro i known
    exact supplied l (BlockNames.recursor_at distinct known)

theorem initial (zero : src.universeAt .zero = zeroAt noSorts) (distinct : (BlockNames.names d).Nodup) :
    DisplayBlock.Environment (source d src) (opened d src .zero) d (BlockNames.names d) := by
  have atZero : shift head (src.universeAt (target d .zero)) = zeroAt noSorts := by
    unfold target
    split <;> rw [zero] <;> rfl
  refine ⟨?_,transfer _ _ _,public_names _ _ distinct,(destination _ _ _).trans atZero,?_⟩
  · intro i; exact iff_of_false (by nofun) (Nat.not_lt_zero _)
  · intro i known
    rw [← atZero]
    exact supplied _ (BlockNames.recursor_at distinct known)

end BlockEnvironment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
