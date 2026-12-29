module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotivePolicy
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Outputs at a particular recursor policy

The questions here are phrased directly using the original declaration.
The internal choice of template leaves neither a modified declaration
nor an additional premise in the questions.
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

namespace SpecializedOutput

open Elimination (block)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open UnseenValues (head)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.MotiveTemplate (template)
open Spec.Revision.CanonicalRecursion (display)
open BlockEnvironment (source)
open PublishedEnvironment (ask)
open RecursorConclusions (demand)
open MotiveInstance (prepared actual)
open RecursorAdmission (marking)
open InductiveAdmission (typeOfAt)
open MotiveTable (member)
open EquationRendering (Writes)
open ConstructorOrder (Slot)
open MotivePolicy (nonempty)
open Recursors (Policy)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}
    {hs : Facts Judged B Γ}
    {A : ClosedJudgment Judged B → Prop}

noncomputable def typeQuestion (h : T B Γ head) (m : T B Γ level) (d : InductDecl)
    (b : T B Γ block) (j : Nat) (x y ty : T B Γ expr) :=
  demand h m (marking d) b (typeOfAt noSorts (member h j)) x y ty

noncomputable def ruleQuestion (h : T B Γ head) (m : T B Γ level) (d : InductDecl)
    (b : T B Γ block) (s : Slot) (out : EquationSteps.Equation B Γ) :=
  demand h m (marking d) b (MethodSources.ruleOfAt noSorts
    (CopiedConstructors.nameAt noSorts h (position s.family) (position s.ordinal)))
      out.left out.right out.type

variable (src : Scope B Γ) (h : T B Γ head) (m : VLevel)

theorem type_input (shape : Revision.Layout.Request.Matches v r) (b : T B Γ block) (j : Nat)
    (out : EquationSteps.Equation B Γ) :
    ask src h m (template (display r.d)) b (.typeOf j) out =
      typeQuestion h (src.universeAt m) r.d b j out.left out.right out.type := by
  unfold ask PublishedEnvironment.state
  rw [MotivePolicy.target shape,MotivePolicy.marked]
  rfl

theorem rule_input (shape : Revision.Layout.Request.Matches v r) (b : T B Γ block) (i : Nat)
    (s : Slot) (out : EquationSteps.Equation B Γ) :
    ask src h m (template (display r.d)) b (.ruleOf i s) out =
      ruleQuestion h (src.universeAt m) r.d b s out := by
  unfold ask PublishedEnvironment.state
  rw [MotivePolicy.target shape,MotivePolicy.marked]
  rfl

theorem at_slot {i : Nat} {s : Slot} (here : (ConstructorOrder.table d)[i]? = some s) :
    (ConstructorOrder.table (template d))[i]? = some s := by
  rw [template,MotiveTemplate.table]
  exact here

theorem valid {i : Nat} {s : Slot} (here : (ConstructorOrder.table d)[i]? = some s) :
    s.family < d.ntypes := by
  obtain ⟨family,ordinal,ctor⟩ := s
  obtain ⟨a,atFamily,_⟩ := ConstructorOrder.member.mp (List.mem_of_getElem? here)
  exact (List.getElem?_eq_some_iff.mp atFamily).1

theorem slot {i : Nat} {s : Slot} (used : d.types ≠ [])
    (here : (ConstructorOrder.table d)[i]? = some s)
    {p : Policy} (large : p.large = true) :
    RecursorQuestions.answered (template d) (.ruleOf i s) = p.equation d i s.family s.ctor := by
  have found := at_slot here
  rw [MotiveSpecialization.computation d used large]
  exact Option.some.inj ((RecursorQuestions.rule_of found).symm.trans (ConstructorOrder.equation found))

variable {b : T B Γ block} (shape : Revision.Layout.Request.Matches v r)
    (ready : MotivePolicy.Ready src h hs (template (display r.d)) b)
    (lib : MethodContext.Library A)
include shape ready lib

/-- This covers both inferred and declared policies, even if they
disagree on the arity of the recursor. -/
theorem type_iff (p : Policy) {j : Nat} (known : j < r.d.ntypes) (ty : T B Γ expr) :
    let l := MotiveSpecialization.target p m
    (∃ lhs rhs, From A ⟨Γ,hs,
      typeQuestion h (src.universeAt l) r.d b j lhs rhs ty⟩) ↔
      (actual src h l (template (display r.d))).write
        ((p.signature (display r.d) j).instL (MotiveSpecialization.arguments (display r.d) p m)) = some ty := by
  let l := MotiveSpecialization.target p m
  have inside : RecursorQuestions.Request.valid (template (display r.d)) (.typeOf j) := by
    change j < (template _).ntypes
    rw [MotivePolicy.size]
    exact known
  have same := MotivePolicy.agrees l ready lib inside
  dsimp only
  rw [← MotiveInstance.specializes src h m _ (nonempty shape) p j]
  constructor
  · rintro ⟨lhs,rhs,found⟩
    rw [← RecursorQuestions.type_of]
    have right := same ⟨lhs,rhs,ty⟩
    rw [type_input _ _ _ shape] at right
    exact (right.mp found).2.2
  · intro typed
    obtain ⟨out,found,_⟩ := MotivePolicy.unique l ready lib inside
    have read := ((same _).mp found).2.2
    rw [RecursorQuestions.type_of] at read
    obtain rfl := Option.some.inj (read.symm.trans typed)
    rw [type_input _ _ _ shape] at found
    exact ⟨out.left,out.right,found⟩

theorem rule_iff {p : Policy} (large : p.large = true) {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,ruleQuestion h (src.universeAt m) r.d b s out⟩ ↔
      Writes (prepared src h m (template (display r.d)))
        (p.equation (display r.d) i s.family s.ctor) out := by
  have hit : RecursorQuestions.Request.valid (template (display r.d)) (.ruleOf i s) := at_slot here
  have same := MotivePolicy.agrees m ready lib hit out
  rw [← rule_input _ _ _ shape _ i,same,
    slot (nonempty shape) here large]

end SpecializedOutput
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
