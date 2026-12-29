module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralSyntax
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The same recursor questions on different declarations

The examples start from checked input headers. Nat can choose whether
to compute. The revised Wrap gains a universe argument, whereas the
revised Acc loses one. Every example can be read in any external
directory without assumptions about answers to recursor questions.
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

namespace FamilyControls

open Elimination (block)
open FieldIndices (Scope)
open Ordinary (context params)
open Files (Names Issued)
open DeclarationOrder (Library)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.Controls
open Spec.Revision.HistoryControls (initial largeNat)
open CheckControls
open PublicPage (Page)
open PublicAnswers (signature familyScope)
open Spec.Revision.CanonicalRecursion (display)

variable {r : Request} {t : Revision.Theory} {v : Revision}
    {N : Type} {M : Places N}

/-- The environment supplies only external symbols. The cases
below work for any choice of those symbols. -/
structure Directory (N : Type) where
  names : Lean.Name → N
  fields : Lean.Name → N × Nat
  numbers : N
  texts : N

noncomputable def environment (M : Places N) (lib : Directory N) (n : Nat) :=
  LiteralSyntax.scope M n lib.names lib.fields lib.numbers lib.texts

theorem pages (M : Places N) (lib : Directory N) (input : PublicRecursion.Public t v r)
    (all : r.d.norig = r.d.ntypes) :
    ∃ page : Page M t v r, page.src = environment M lib r.d.uvars :=
  PublicPage.ordinary input all _ rfl

def current (r : Request) := Theory.empty.append (Block.typeInfos r.d r.isUnsafe)

theorem from_initial (first : initial r = true)
    (external : DisplayBlock.External (BlockNames.names r.d) r.d) :
    PublicRecursion.Public (current r) .v438 r := by
  have checked := (Bool.and_eq_true _ _).mp first
  exact PublicRecursion.current (Core.family_sound (eqL := []) (fun _ m => nomatch m) checked.1)
    Theory.init external

theorem nat_names : DisplayBlock.External (BlockNames.names natDecl) natDecl := by
  constructor <;> simp [natDecl,InductDecl.ctors,List.zipIdx,FieldViews.External,ProductFormation.signature,
    Spec.Expr.forallTel,Spec.Expr.mentions]

theorem acc_names : DisplayBlock.External (BlockNames.names accessible) accessible := by
  constructor <;> simp [accessible,InductDecl.ctors,List.zipIdx,FieldViews.External,ProductFormation.signature,
    Spec.Expr.forallTel,Spec.Expr.mentions]

theorem wrap_names : DisplayBlock.External (BlockNames.names wrapDecl) wrapDecl := by
  constructor <;> simp [wrapDecl,InductDecl.ctors,List.zipIdx,FieldViews.External,ProductFormation.signature,
    Spec.Expr.forallTel,Spec.Expr.mentions]

theorem natural_large : PublicRecursion.Public (current largeNat) .v438 largeNat :=
  from_initial HistoryControls.natural.1 nat_names

theorem natural_small : PublicRecursion.Public (current natSmall) .v438 natSmall :=
  from_initial HistoryControls.natural.2 nat_names

theorem wrap : PublicRecursion.Public (current wrapNew) .v438 wrapNew :=
  from_initial HistoryControls.full wrap_names

theorem accessible_now : PublicRecursion.Public (current accNew) .v438 accNew :=
  from_initial HistoryControls.accessibility.1 acc_names

def past := Revision.Theory.legacy .strictNeverZero
  ((Block.typeInfos accessible false).foldl Env.extend Env.empty) (fun _ => False)

theorem accessible_then : PublicRecursion.Public past .v436 accOld :=
  PublicRecursion.earlier (Revision.Layout.verify_sound (eqL := []) (fun _ h => nomatch h) old_layout)
    envClosed_empty acc_names

theorem found (M : Places N) (lib : Directory N) :
    Nonempty (Page M (current largeNat) .v438 largeNat) ∧
    Nonempty (Page M (current natSmall) .v438 natSmall) ∧
    Nonempty (Page M (current wrapNew) .v438 wrapNew) ∧
    Nonempty (Page M (current accNew) .v438 accNew) ∧
    Nonempty (Page M past .v436 accOld) :=
  ⟨⟨(pages M lib natural_large rfl).choose⟩,
   ⟨(pages M lib natural_small rfl).choose⟩,
   ⟨(pages M lib wrap rfl).choose⟩,
   ⟨(pages M lib accessible_now rfl).choose⟩,
   ⟨(pages M lib accessible_then rfl).choose⟩⟩


theorem explicit (page : Page M t .v438 r) {f : Features}
    (which : RowPermissions.choices r 0 = some f) :
    page.policy = Recursors.declared f := by
  have eq := Option.some.inj (page.read.symm.trans which)
  unfold PublicPage.Page.policy
  rw [eq]
  rfl

variable (C : GuardedPremises.Interpretation (Names N))

/-- The permission together with a complete constructor step.
No conclusion about a search which fails to find a step is needed. -/
def Step (page : Page M t v r) (a : N) (m : VLevel) (s : ConstructorOrder.Slot) :=
  ∃ out, From (Issued ([] : Library N)) ⟨params r.d.uvars,context N r.d.uvars,
      EquationPermission.ask page.mode⟩ ∧
    From (Issued ([] : Library N)) ⟨params r.d.uvars,context N r.d.uvars,
      SpecializedOutput.ruleQuestion (PublicPage.Page.owner M r a) (PublicAnswers.destination page m)
        r.d page.text s out⟩

include C

theorem step_iff (page : Page M t v r) (a : N) (m : VLevel) {i : Nat} {s : ConstructorOrder.Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s) :
    Step page a m s ↔ page.policy.computes = true := by
  constructor
  · rintro ⟨_,enabled,_⟩
    exact (page.equation_iff C []).mp enabled
  · intro active
    obtain ⟨out,ready,_⟩ := IssuedRecursor.output page (a := a) (m := m) here active
    exact ⟨out,(page.equation_iff C []).mpr active,(PublicAnswers.rule_iff page a m [] here active _).mpr ready⟩

theorem natural_chooses (full : Page M (current largeNat) .v438 largeNat)
    (limited : Page M (current natSmall) .v438 natSmall) (a : N) :
    ∃ slot, (ConstructorOrder.table (display natDecl))[1]? = some slot ∧
      Step full a .zero slot ∧ ¬ Step limited a .zero slot := by
  let slot := (ConstructorOrder.table (display natDecl))[1]
  have atSlot : (ConstructorOrder.table (display natDecl))[1]? = some slot := rfl
  refine ⟨slot,atSlot,?_,?_⟩
  · apply (step_iff C full a _ atSlot).mpr
    rw [explicit full (f := { HistoryControls.plain with large := true }) rfl]
    rfl
  · intro step
    have wrong := (step_iff C limited a _ atSlot).mp step
    rw [explicit limited (f := HistoryControls.plain) rfl] at wrong
    cases wrong

theorem record_gains (page : Page M (current wrapNew) .v438 wrapNew) (a : N) :
    page.policy.arity wrapNew.d = 2 ∧ wrapNew.d.recUvars = 1 ∧
    From (Issued ([] : Library N)) ⟨params 1,context N 1,RecursorTarget.ask page.mode
      (page.src.universeAt (.succ .zero))⟩ ∧
    (∃! ty, (familyScope page a (.succ .zero)).write (signature page (.succ .zero) 0) = some ty) ∧
    (∃ slot, (ConstructorOrder.table (display wrapNew.d))[0]? = some slot ∧
      Step page a (.succ .zero) slot) := by
  have q := explicit page (f := dataRecord) rfl
  refine ⟨by rw [q]; rfl,by decide +kernel,?_,PublicAnswers.type_total page a _ [] (by decide +kernel),?_⟩
  · exact (page.target_iff C [] (m := .succ .zero) (by trivial)).mpr (.inl (by rw [q]; rfl))
  · let slot := (ConstructorOrder.table (display wrapNew.d))[0]
    have here : (ConstructorOrder.table (display wrapNew.d))[0]? = some slot := rfl
    exact ⟨_,here,(step_iff C page a _ here).mpr (by rw [q]; rfl)⟩

theorem accessibility_loses (before : Page M past .v436 accOld)
    (now : Page M (current accNew) .v438 accNew) (a : N) :
    before.policy.arity accOld.d = 2 ∧ now.policy.arity accNew.d = 1 ∧
    (∃! ty, (familyScope now a .zero).write (signature now .zero 0) = some ty) ∧
    (¬ From (Issued ([] : Library N)) ⟨params 1,context N 1,
      RecursorTarget.ask now.mode (now.src.universeAt (.succ .zero))⟩) ∧
    ∃ slot, (ConstructorOrder.table (display accessible))[0]? = some slot ∧
      Step before a .zero slot ∧ ¬ Step now a .zero slot := by
  have q := explicit now (f := propOnly) rfl
  let slot := (ConstructorOrder.table (display accessible))[0]
  have here : (ConstructorOrder.table (display accessible))[0]? = some slot := rfl
  refine ⟨?_,by rw [q]; rfl,PublicAnswers.type_total now a _ [] (by decide +kernel),
    now.wrong_target C [] (by rw [q]; rfl) (.succ .zero) (by trivial) nofun,
    slot,here,(step_iff C before a _ here).mpr rfl,?_⟩
  · change (Recursors.inferred accessible).arity accessible = 2
    decide +kernel
  · intro got
    have wrong := (step_iff C now a _ here).mp got
    rw [q] at wrong
    cases wrong

end FamilyControls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
