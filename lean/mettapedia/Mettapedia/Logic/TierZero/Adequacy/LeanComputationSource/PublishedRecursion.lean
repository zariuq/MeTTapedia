module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublishedEnvironment
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recursor declarations and their typed equations

A public family supplies a major premise at every declared position.
The equation and its type come from the same constructor, while the
elimination target and the use of equations have separate licences.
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

namespace PublishedRecursion

open Elimination (block)
open UnseenValues (head headSays saying primitive convert)
open Files (Names Issued)
open Ordinary (context params)
open InductiveAdmission (declaration recursorAt)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open MotiveTable (member)
open BlockEnvironment (source)
open PublishedEnvironment (ask applied agrees)
open PublicOpening (body)
open RecursorAdmission (marking)
open EquationRendering (Writes)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.BlockNames (target)

variable {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}
    {N : Type} {n : Nat} {old : DeclarationOrder.Library N}
    {w : RowPermissions.Written (Names N) (params n)}
    {src : Scope (Names N) (params n)}
    {h : T (Names N) (params n) head} {l : VLevel}
    {lv : T (Names N) (params n) level} {e : T (Names N) (params n) elimination}

theorem fresh (N : Type) (n : Nat) : RecursorOpening.Fresh (context N n) := by
  have safe := RecursorAdmission.levels N n
  exact ⟨⟨fun j m => (safe j m).internal,
    fun j m => ⟨(safe j m).occurs,(safe j m).atMotive,.other (safe j m).motives⟩⟩,
    fun j m => ⟨(safe j m).motives,(safe j m).methods⟩⟩

variable (input : PublicRecursion.Public t v r)
    (written : RowPermissions.ordinary (source r.d src) r = some w)

include input written

/-- At the public header only a genuinely declared family supplies
a major premise. Reading its size does not inspect a computation. -/
theorem major_iff (old : DeclarationOrder.Library N) (j : Nat) :
    From (Issued old) ⟨params n,context N n,
      MajorInputs.ask (body w.header w.members) (position j)⟩ ↔ j < r.d.ntypes := by
  unfold body
  rw [MajorSteps.public_iff (MajorSteps.issued old) (MajorSteps.levels N n),
    (PublicHeader.size (RowPermissions.components written).1).2,
    (PublicRecursion.available input src).mp (Option.isSome_iff_exists.mpr ⟨_,written⟩)]

theorem member_type (old : DeclarationOrder.Library N) (h : T (Names N) (params n) head)
    (l : VLevel) (j : Nat) (known : j < r.d.ntypes) (ty : T (Names N) (params n) expr) :
    (∃ lhs rhs, From (Issued old) ⟨params n,context N n,
      ask src h l (display r.d) (body w.header w.members) (.typeOf j) ⟨lhs,rhs,ty⟩⟩) ↔
      (applied src (display r.d) h l).write ((display r.d).recType j) = some ty := by
  have valid : RecursorQuestions.Request.valid (display r.d) (.typeOf j) := by
    change j < (display _).ntypes
    rw [CanonicalRecursion.ntypes]
    exact known
  have same := agrees input src written h l (MethodContext.issued old) (fresh N n) valid
  constructor
  · rintro ⟨lhs,rhs,found⟩
    rw [← RecursorQuestions.type_of]
    exact ((same _).mp found).2.2
  · intro typed
    obtain ⟨out,found,_⟩ := PublishedEnvironment.unique input src written h l
      (MethodContext.issued old) (fresh N n) valid
    obtain ⟨left,right,read⟩ := (same out).mp found
    rw [RecursorQuestions.type_of] at read
    obtain rfl := Option.some.inj (read.symm.trans typed)
    exact ⟨out.left,out.right,found⟩

theorem member_rule (old : DeclarationOrder.Library N) (h : T (Names N) (params n) head)
    (l : VLevel) {i : Nat} {s : ConstructorOrder.Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (out : EquationSteps.Equation (Names N) (params n)) :
    From (Issued old) ⟨params n,context N n,
      ask src h l (display r.d) (body w.header w.members) (.ruleOf i s) out⟩ ↔
      ∃ eq, (display r.d).iotaRules[i]? = some eq ∧ Writes (applied src (display r.d) h l) eq out := by
  have valid : RecursorQuestions.Request.valid (display r.d) (.ruleOf i s) := here
  rw [agrees input src written h l (MethodContext.issued old) (fresh N n) valid,
    RecursorQuestions.rule_of here]
  simp

variable (line : From (Issued old) ⟨params n,context N n,headSays h
      (declaration lv e (marking (display r.d)) (body w.header w.members))⟩)
    (allowed : From (Issued old) ⟨params n,context N n,
      RecursorTarget.ask e (src.universeAt (target (display r.d) l))⟩)
include line allowed

theorem recursor {j : Nat} (known : j < r.d.ntypes) {ty : T (Names N) (params n) expr}
    (typed : (applied src (display r.d) h l).write ((display r.d).recType j) = some ty) :
    From (Issued old) ⟨params n,context N n,
      headSays (recursorAt noSorts (member h j) (src.universeAt (target (display r.d) l)))
        (saying ty primitive)⟩ := by
  obtain ⟨lhs,rhs,proof⟩ := (member_type input written old h l j known ty).mpr typed
  exact RecursorUse.recursor (D := From (Issued old)) (k := position j) (x := lhs) (y := rhs)
    (pageOf logicText).derivesBy_closed line allowed proof

theorem computation {i : Nat} {s : ConstructorOrder.Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (enabled : From (Issued old) ⟨params n,context N n,EquationPermission.ask e⟩)
    {eq : Spec.Equation} (registered : (display r.d).iotaRules[i]? = some eq)
    {out : EquationSteps.Equation (Names N) (params n)}
    (rendered : Writes (applied src (display r.d) h l) eq out) :
    From (Issued old) ⟨params n,context N n,convert out.left out.right out.type⟩ := by
  have proof := (member_rule input written old h l here out).mpr ⟨eq,registered,rendered⟩
  have atMember : s.family < r.d.ntypes := by
    obtain ⟨family,ordinal,ctor⟩ := s
    obtain ⟨a,atFamily,_⟩ := ConstructorOrder.member.mp (List.mem_of_getElem? here)
    rw [← CanonicalRecursion.ntypes]
    exact (List.getElem?_eq_some_iff.mp atFamily).1
  have major := (major_iff input written old s.family).mpr atMember
  exact RecursorUse.computation (D := From (Issued old)) (k := position s.family)
    (i := position s.ordinal) (pageOf logicText).derivesBy_closed line allowed proof enabled major

end PublishedRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
