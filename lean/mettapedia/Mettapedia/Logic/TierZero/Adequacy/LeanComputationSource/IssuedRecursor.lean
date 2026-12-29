module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAnswers
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recursor type and conversion from one published line

A complete lookup at the original parameters gives the recursor type.
One registered constructor step gives the corresponding typed equality.
Unsafe entries are excluded at the boundary of the trusted library.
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

namespace IssuedRecursor

open Elimination (block)
open FieldIndices.Scope (position)
open Ordinary (context params)
open Files (Names Issued)
open UnseenValues (headSays saying primitive convert)
open DeclarationOrder (Library Allows)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open PublicPage (Page)
open PublicPage.Page (owner)
open PublicAnswers (destination signature familyScope equationScope record)
open MotiveSpecialization (target)
open SpecializedOutput (typeQuestion ruleQuestion)
open EquationRendering (Writes)
open ConstructorOrder (Slot)
open Articles (Policy publishing)

variable {v : Revision} {r : Request} {t : Revision.Theory} {N : Type} {M : Places N}
    (page : Page M t v r) (a : N) (old : Library N)

/-- The trusted library keeps no line for a skipped declaration. -/
noncomputable def steps (p : Policy) : List (publishing N p).Step :=
  if r.isUnsafe then [] else [.publish a page.line]

noncomputable def update : Library N := if r.isUnsafe then old else (a,page.line) :: old

theorem after (p : Policy) :
    DeclarationOrder.after old (steps page a p) = update page a old := by
  unfold steps update
  split <;> rfl

theorem tasks (p : Policy) (ordinary : r.isUnsafe = false) :
    DeclarationOrder.tasks old (steps page a p) = [(old,page.line)] := by
  rw [steps,ordinary,ite_eq_right (by decide)]
  rfl

theorem skipped (p : Policy) (risk : r.isUnsafe = true) :
    DeclarationOrder.tasks old (steps page a p) = [] ∧ update page a old = old := by
  rw [steps,update,ite_eq_left risk,ite_eq_left risk]
  exact ⟨rfl,rfl⟩

variable (C : GuardedPremises.Interpretation (Names N))

/-- The permission checks are made against the earlier library.
None of the new names are among those assumptions. -/
theorem ready (p : Policy) (ordinary : r.isUnsafe = false) :
    DeclarationOrder.Ready C p (DeclarationOrder.tasks old (steps page a p)) ↔
      From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
        BlockFormation.formed page.result page.mode page.text⟩ ∧
      From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
        Elimination.ask page.result page.text page.mode⟩ := by
  rw [tasks page a old p ordinary,← page.admission C (p := p)]
  simp [DeclarationOrder.Ready]

include C

theorem available (unused : a ∉ old.map Prod.fst) :
    From (Issued (update page a old)) ⟨params r.d.uvars,context N r.d.uvars,
      headSays (owner M r a) page.header⟩ ↔ r.isUnsafe = false := by
  cases risk : r.isUnsafe with
  | false =>
    refine iff_of_true (page.declared C ?_) rfl
    rw [update,risk,ite_eq_right (by decide)]
    exact List.mem_cons_self
  | true =>
    rw [update,ite_eq_left risk]
    exact iff_of_false (PublicLicence.absent M C unused _ (TelescopePublication.parameters _) _) (by decide)

variable {a old} (present : (a,page.line) ∈ old) {m : VLevel} (wf : m.WF r.d.uvars)
include present wf

theorem recursor {j : Nat} (known : j < r.d.ntypes) {ty : T (Names N) (params r.d.uvars) expr}
    (typed : (familyScope page a m).write (signature page m j) = some ty) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      headSays (record page a m j) (saying ty primitive)⟩ := by
  obtain ⟨lhs,rhs,proof⟩ := (PublicAnswers.type_iff page a m old known ty).mpr typed
  exact RecursorUse.recursor (D := From (Issued old)) (k := position j) (x := lhs) (y := rhs)
    (pageOf logicText).derivesBy_closed (page.declared C present) (page.permitted C old m wf) proof

theorem at_type {j : Nat} (known : j < r.d.ntypes) :
    ∃! ty, (familyScope page a m).write (signature page m j) = some ty ∧
      From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
        headSays (record page a m j) (saying ty primitive)⟩ := by
  obtain ⟨ty,correct,unique⟩ := PublicAnswers.type_total page a m old known
  exact ⟨ty,⟨correct,recursor page C present wf known correct⟩,fun other ok => unique other ok.1⟩

theorem computation {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (access : NestedMajor.Access (r := r) old page.src s.family)
    {eq : Spec.Equation} (registered : (page.policy.equations (display r.d) r.isUnsafe)[i]? = some eq)
    {out : EquationSteps.Equation (Names N) (params r.d.uvars)}
    (rendered : Writes (equationScope page a m) eq out) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,convert out.left out.right out.type⟩ := by
  obtain ⟨enabled,proof⟩ := (PublicAnswers.direct_iff page a m C old here out).mpr ⟨_,registered,rendered⟩
  have within := SpecializedOutput.valid here
  rw [CanonicalRecursion.ntypes] at within
  have major := NestedMajor.permitted page.input old page.written within access
  exact RecursorUse.computation (D := From (Issued old)) (k := position s.family) (i := position s.ordinal)
    (pageOf logicText).derivesBy_closed (page.declared C present) (page.permitted C old m wf)
      proof enabled major


omit present wf C in
theorem output {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true) :
    ∃! out, Writes (equationScope page a m)
      (page.policy.equation (display r.d) i s.family s.ctor) out := by
  let d := MotiveTemplate.template (display r.d)
  have hits : RecursorQuestions.Request.valid d (.ruleOf i s) := SpecializedOutput.at_slot here
  obtain ⟨out,found,_⟩ := MotivePolicy.unique (target page.policy m)
    (PublicAnswers.general page a)
    (MethodContext.issued ([] : Library N)) hits
  rw [SpecializedOutput.rule_input _ _ _ page.input.shape] at found
  have written := (PublicAnswers.rule_iff page a m [] here active out).mp found
  exact ⟨out,written,fun other ok => (written.iff other).mp ok⟩

theorem at_rule {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true)
    (access : NestedMajor.Access (r := r) old page.src s.family) :
    ∃! out, Writes (equationScope page a m)
        (page.policy.equation (display r.d) i s.family s.ctor) out ∧
      From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,convert out.left out.right out.type⟩ := by
  obtain ⟨out,written,unique⟩ := output page (a := a) (m := m) here active
  have proof := computation page C present wf here access (PublicAnswers.generated page here active)
    (out := out) written
  exact ⟨out,⟨written,proof⟩,fun other ok => unique other ok.1⟩

omit present wf in
theorem inactive {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (off : page.policy.computes = false) (out : EquationSteps.Equation (Names N) (params r.d.uvars)) :
    ¬ (From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,EquationPermission.ask page.mode⟩ ∧
      From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
        ruleQuestion (owner M r a) (destination page m) r.d page.text s out⟩) := by
  rw [PublicAnswers.direct_iff page a m C old here out]
  simp [MotiveSpecialization.inactive _ off]

end IssuedRecursor
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
