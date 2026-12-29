module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicPage
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Answers of the selected public recursor

Compute a type from its motive policy and identify every direct equation
answer with the entry for that constructor. The old and current formats
differ even on a block for which both recursors are small.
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

namespace PublicAnswers

open Elimination (block)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open Ordinary (context params)
open Files (Names Issued)
open UnseenValues (head headSays saying primitive convert)
open DeclarationOrder (Library)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.MotiveTemplate (template)
open BlockEnvironment (source)
open InductiveAdmission (declaration recursorAt)
open RecursorAdmission (marking)
open PublicPage (Page)
open PublicPage.Page (owner)
open MotiveSpecialization (target arguments)
open SpecializedOutput (typeQuestion ruleQuestion)
open MotiveTable (member)
open EquationRendering (Writes)
open ConstructorOrder (Slot)

variable {v : Revision} {r : Request} {t : Revision.Theory} {N : Type} {M : Places N}
    (page : Page M t v r) (a : N) (m : VLevel)

noncomputable section

def destination := page.src.universeAt (target page.policy m)

def signature (j : Nat) :=
  (page.policy.signature (display r.d) j).instL (arguments (display r.d) page.policy m)

def familyScope :=
  MotiveInstance.actual page.src (owner M r a) (target page.policy m) (template (display r.d))

def equationScope :=
  match v with
  | .v436 => MotiveInstance.prepared page.src (owner M r a) m (display r.d)
  | .v438 => MotiveInstance.prepared page.src (owner M r a) m (template (display r.d))

def record (j : Nat) := recursorAt noSorts (member (owner M r a) j) (destination page m)

end

theorem general :
    MotivePolicy.Ready page.src (owner M r a) (context N r.d.uvars) (template (display r.d)) page.text :=
  NestedDeclaration.generic page.input page.external _ _ page.written (PublishedRecursion.fresh N _)

theorem type_iff (old : Library N) {j : Nat} (known : j < r.d.ntypes)
    (ty : T (Names N) (params r.d.uvars) expr) :
    (∃ lhs rhs, From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      typeQuestion (owner M r a) (destination page m) r.d page.text j lhs rhs ty⟩) ↔
      (familyScope page a m).write (signature page m j) = some ty :=
  SpecializedOutput.type_iff page.src (owner M r a) m page.input.shape
    (general page a)
    (MethodContext.issued old) page.policy known ty

theorem type_total (old : Library N) {j : Nat} (known : j < r.d.ntypes) :
    ∃! ty, (familyScope page a m).write (signature page m j) = some ty := by
  have inside : RecursorQuestions.Request.valid (template (display r.d)) (.typeOf j) := by
    change j < (template _).ntypes
    rw [MotivePolicy.size]
    exact known
  obtain ⟨out,found,_⟩ := MotivePolicy.unique (target page.policy m)
    (general page a)
    (MethodContext.issued old) inside
  rw [SpecializedOutput.type_input _ _ _ page.input.shape] at found
  have written := (type_iff page a m old known out.type).mp ⟨_,_,found⟩
  exact ⟨_,written,fun _ other => Option.some.inj (other.symm.trans written)⟩

theorem old_target (p : Page M t .v436 r) (m : VLevel) :
    target p.policy m = BlockNames.target (display r.d) m := by
  rw [BlockNames.target,CanonicalRecursion.elimination]
  rfl

theorem old_equation (p : Page M t .v436 r) (i j : Nat) (c : Spec.Constructor) :
    p.policy.equation (display r.d) i j c = (display r.d).iotaRule i j c := by
  rw [← Recursors.legacy_equation]
  unfold PublicPage.Page.policy PublicLicence.select Recursors.inferred
  rw [CanonicalRecursion.elimination]
  rfl

theorem rule_iff (old : Library N) {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true)
    (out : EquationSteps.Equation (Names N) (params r.d.uvars)) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      ruleQuestion (owner M r a) (destination page m) r.d page.text s out⟩ ↔
      Writes (equationScope page a m) (page.policy.equation (display r.d) i s.family s.ctor) out := by
  cases v with
  | v436 =>
    have valid : RecursorQuestions.Request.valid (display r.d) (.ruleOf i s) := here
    have opened := NestedDeclaration.original page.input page.external _ (owner M r a)
      page.written (PublishedRecursion.fresh N _)
    have same := MotivePolicy.agrees m opened (MethodContext.issued old) valid out
    have rule := Option.some.inj ((RecursorQuestions.rule_of here).symm.trans (ConstructorOrder.equation here))
    unfold destination
    rw [old_equation,old_target,← rule]
    unfold PublishedEnvironment.ask PublishedEnvironment.state at same
    have flag : marking (B := Names N) (Γ := params r.d.uvars) (display r.d) = marking r.d := by
      rw [marking,CanonicalRecursion.recursion,marking]
    rw [flag] at same
    exact same
  | v438 =>
    have large : page.policy.large = true := active
    unfold destination target
    rw [ite_eq_left large]
    exact SpecializedOutput.rule_iff page.src (owner M r a) m page.input.shape
      (general page a)
      (MethodContext.issued old) large here out

theorem generated {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s) (active : page.policy.computes = true) :
    (page.policy.equations (display r.d) r.isUnsafe)[i]? =
      some {page.policy.equation (display r.d) i s.family s.ctor with isUnsafe := r.isUnsafe} := by
  rw [Recursors.Policy.equations,ite_eq_left active,List.getElem?_map,List.getElem?_zipIdx,
    ConstructorOrder.located here,Nat.zero_add]
  cases s
  rfl

theorem registered {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (out : EquationSteps.Equation (Names N) (params r.d.uvars)) :
    (∃ eq, (page.policy.equations (display r.d) r.isUnsafe)[i]? = some eq ∧
      Writes (equationScope page a m) eq out) ↔
    page.policy.computes = true ∧
      Writes (equationScope page a m) (page.policy.equation (display r.d) i s.family s.ctor) out := by
  cases active : page.policy.computes with
  | false => simp [MotiveSpecialization.inactive _ active]
  | true =>
    rw [generated page here active]
    simp only [Option.some.injEq,true_and]
    constructor
    · rintro ⟨eq,rfl,answer⟩
      exact answer
    · intro answer
      exact ⟨_,rfl,answer⟩

variable (C : GuardedPremises.Interpretation (Names N))

include C in
/-- This characterizes the direct equation premise. Other comparisons
of the same endpoints can succeed for independent reasons. -/
theorem direct_iff (old : Library N) {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (out : EquationSteps.Equation (Names N) (params r.d.uvars)) :
    (From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,EquationPermission.ask page.mode⟩ ∧
     From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
       ruleQuestion (owner M r a) (destination page m) r.d page.text s out⟩) ↔
    ∃ eq, (page.policy.equations (display r.d) r.isUnsafe)[i]? = some eq ∧
      Writes (equationScope page a m) eq out := by
  rw [registered page a m here out,page.equation_iff C]
  exact and_congr_right (fun allowed => rule_iff page a m old here allowed out)

end PublicAnswers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
