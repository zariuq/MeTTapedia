module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodSlots
public import Mettapedia.Languages.Lean.Spec.RecursorQuestions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recursor type or defining equation

The head function accumulates the same sequence of arguments for both
questions. The goal chooses which terminal judgment supplies the result.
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

namespace MethodTargets

open Elimination (under)
open ContainerInstance (substitute)
open UnseenValues (head)
open InductiveAdmission (goal typeOfAt)
open ConstructorLookup (pos done)
open MethodContext (Layout)
open MethodSteps (question)
open MethodInstances (bindMethod supplied)
open EquationRendering (Writes)
open MotiveTable (ArgsIn Positions later member)
open RecursorFacts (method motive)
open Introductions (Clear)
open FieldIndices.Scope (position)
open Mettapedia.Languages.Lean
open Spec.ConstructorOrder (Slot)
open Spec.ConstructorEquation (above remaining)
open Spec.RecursorQuestions (Request result applied)
open Spec.RecursorProducts (indices movedIndices)
open Spec.Expr (forallTel)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {ctx : MethodSteps.State B Γ} {base live : FieldIndices.Scope B Γ}
    {params values : ArgsIn B Γ} {decl : InductDecl}
    {s : Slot} {j n : Nat} {owner : T B Γ head} {op : T B (head :: Γ) expr}

/-- A type question belongs to a family. A rule question belongs
to a particular constructor within that family. -/
noncomputable def code (ctx : MethodSteps.State B Γ) : Request → T B Γ goal
  | .typeOf j => typeOfAt noSorts (member ctx.owner j)
  | .ruleOf _ s => MethodSources.ruleOfAt noSorts (MethodSlots.name ctx s)

theorem code_enter (ctx : MethodSteps.State B Γ) (r : Request) :
    under (code ctx r) = code ctx.enter r := by
  cases r with
  | typeOf j =>
    change typeOfAt noSorts (under (member ctx.owner j)) = _
    rw [MotiveTable.after_member]
    rfl
  | ruleOf m s =>
    change MethodSources.ruleOfAt noSorts (under (MethodSlots.name ctx s)) = _
    rw [MethodSlots.after_name]
    rfl

/-- An operation still open on the family head. Each binder in
the telescope supplies the next argument. -/
def Applied (env : FieldIndices.Scope B Γ) (owner : T B Γ head) (op : T B (head :: Γ) expr)
    (d : InductDecl) (n : Nat) : Prop :=
  ∀ i, i < d.ntypes → env.write (applied d i n) = some (substitute op (member owner i))

theorem Applied.enter (ok : Applied live owner op decl n) :
    Applied live.push (under owner) (supplied op) decl (n+1) := by
  intro i known
  rw [← RecursorQuestions.next,← MotiveTable.after_member]
  have next := ScopeShift.apply_fresh (ok i known)
  refine next.trans ?_
  have step := fill_shifted expr (member owner i) op
  exact congrArg (fun x => some (AppliedFamily.appAt noSorts x (.var .zero))) step.symm

theorem Applied.finished (ok : Applied live owner op decl (decl.nparams + decl.ntypes + decl.nminors)) :
    EquationRendering.Heads live owner op decl 0 := by
  intro i known
  rw [← RecursorQuestions.finish]
  exact ok i known

/-- A motive assumption stores the entire index telescope and the
corresponding type applied to the parameters. The scope has grown by
the number of motive and method binders encountered since then. -/
def HasMotive (hs : Facts Judged B Γ) (env : FieldIndices.Scope B Γ) (owner : T B Γ head)
    (d : InductDecl) (n j : Nat) : Prop :=
  ∃ (u : VLevel), ∃ t f w q,
    motive (member owner j) t f w q ∈ hs ∧
    env.write ((forallTel (indices d j) (.sort u)).liftN n) = some t ∧
    env.write ((RecursorProducts.base d j).liftN n) = some w

theorem shifted {t : T B Γ expr} {x : Spec.Expr} (written : live.write (x.liftN n) = some t) :
    live.push.write (x.liftN (n+1)) = some (under t) := by
  have step := ScopeShift.push_write live (x.liftN n)
  rw [Spec.Expr.liftN_liftN_merge _ _ _ _ _ (by decide) (by omega),written] at step
  exact step

theorem HasMotive.enter (given : HasMotive hs live owner decl n j) (fact : J B (expr :: Γ)) :
    HasMotive (fact :: FamilyFormation.below expr hs) live.push (under owner) decl (n+1) j := by
  obtain ⟨u,t,f,w,q,known,tel,arg⟩ := given
  refine ⟨u,under t,reopenUnder expr f,under w,under q,List.mem_cons_of_mem _ ?_,
    shifted tel,shifted arg⟩
  rw [← MotiveTable.after_member]
  exact List.mem_map.mpr ⟨_,known,rfl⟩

theorem identify (tab : MotiveTable.Table hs owner params values)
    {t f w q} (known : motive (member owner j) t f w q ∈ hs) :
    values[j]? = some q := by
  obtain ⟨_,value,which,_⟩ := (tab.sound _ known).exposes
  cases (MotiveTable.member_unique which).2
  exact value

theorem same_motive (tab : MotiveTable.Table hs owner params values)
    {t f w q t' f' w' q'}
    (known : motive (member owner j) t f w q ∈ hs)
    (other : motive (member owner j) t' f' w' q' ∈ hs) :
    t = t' ∧ f = f' ∧ w = w' ∧ q = q' := by
  cases Option.some.inj ((identify tab known).symm.trans (identify tab other))
  obtain ⟨_,rfl,rfl,rfl⟩ := tab.roles.unique_motive known other
  exact ⟨rfl,rfl,rfl,rfl⟩


variable [DecidableEq V] (lib : MethodContext.Library A)
    (layout : Layout hs ctx base live params values decl decl.nminors)
include lib layout

/-- The selected motive, the two identical endpoints and the major
argument type all refer to the same member of the block. -/
theorem type_at (heads : EquationRendering.Heads live ctx.owner ctx.recursors decl 0)
    (present : j < decl.ntypes) (linked : HasMotive hs live ctx.owner decl (above decl) j)
    (k i : T B Γ pos) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i done done (code ctx (.typeOf j)) out⟩ ↔
      Writes live (result decl (.typeOf j)) out := by
  obtain ⟨u,t,f,w,q,known,tel,arg⟩ := linked
  have indexed := identify layout.table known
  have slot := MethodTransport.exposed layout.gap layout.slots indexed
  rw [layout.length] at slot
  rw [RecursorQuestions.lift_indices] at tel
  have major := EveryProduct.agrees (fun j h => (lib.separate j h).every)
    (fun j h => (layout.locals.separate j h).every) (movedIndices decl j) .result tel arg slot out.type
  have mot := fun d t f w q => RecursorFacts.motive_iff (hs := hs)
    (fun j h => (lib.families j h).2.2) d t f w q
  rw [code,MethodSteps.type_goal (fun j h => (lib.separate j h).methods)
    (fun j h => (layout.locals.separate j h).methods)]
  change _ ↔ live.write (decl.recHead 0 0 j) = some out.left ∧
    live.write (decl.recHead 0 0 j) = some out.right ∧
    live.write (RecursorProducts.major decl j) = some out.type
  rw [heads j present]
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨left,right,t',f',w',q',seen,answer⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same_motive layout.table known ((mot _ _ _ _ _).mp seen)
    exact ⟨left.symm,right.symm,major.mp answer⟩
  · rintro ⟨left,right,answer⟩
    exact ⟨left.symm,right.symm,_,_,_,_,(mot _ _ _ _ _).mpr known,major.mpr answer⟩

theorem terminal (methods : MethodSlots.Table hs ctx base live params decl (ConstructorOrder.table decl))
    (operators : Applied live ctx.owner ctx.recursors decl (decl.nparams + decl.ntypes + decl.nminors))
    (types : ∀ j, j < decl.ntypes → HasMotive hs live ctx.owner decl (above decl) j)
    (k i : T B Γ pos) {request : Request} (valid : request.valid decl) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx k i done done (code ctx request) out⟩ ↔
      Writes live (result decl request) out := by
  cases request with
  | typeOf j => exact type_at lib layout operators.finished valid (types j valid) k i out
  | ruleOf m s => exact MethodSlots.equation lib layout methods valid operators.finished k i out

end MethodTargets
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
