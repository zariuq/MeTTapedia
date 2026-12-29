module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadActionConversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadActionContext
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingTransfer

/-!
# From a comparison at each constant to a conservative retraction

Generation exposes the immediate subterms at their actual types.
Consequently replacement of constants by convertible terms works
even when the comparison passes through casts, eta or irrelevance.
The same result identifies the source and translated contexts and
allows product inversion to be reflected.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open InversionTransfer (mapCtx ConservativeRetraction)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace HeadAction

open TypeGeneration (Generation entered_of_context)
open ReadbackTerms (Entered)
open InertShapeInversion (InertCtx)

def Reduces (t : Theory) (φ : Expr → Expr) :=
  ∀ ⦃U c ci⦄ ⦃ls : List VLevel⦄, t.visible.lookup c = some ci → constAllowed .safe ci →
    ci.type.LevelWF ci.uvars → (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
    Revision.Derives t U .safe [] (.const c ls) (φ (.const c ls)) (ci.type.instL ls)

variable {φ : Expr → Expr} {t u : Theory} {U : Nat} {x T : Expr} {Γ : List LocalDecl}
    {P : Name → Prop}

theorem Reduces.identity (t : Theory) : Reduces t id := by
  intro U n c ls hit legal scope wf size
  exact .constDF hit legal scope wf wf size (ReferenceConversion.reflexive _)

variable (heads : Reduces t φ) (op : Action φ) (ok : Generation t .safe)
include heads op ok

theorem Reduces.term (ctx : Entered .introduced U P t .safe Γ)
    (typed : Revision.Derives t U .safe Γ x x T) : Revision.Derives t U .safe Γ x (φ x) T := by
  induction x generalizing Γ T with
  | bvar => rw [op.variableAt]; exact typed
  | sort => rw [op.sort]; exact typed
  | lit => rw [op.literal]; exact typed
  | const =>
    obtain ⟨_,shape,_⟩ := (ok.recover ctx typed).1
    cases shape with
    | constant hit =>
      obtain ⟨safe,scope,wf,size,path⟩ := ok.constant ctx hit typed
      exact path.cast (outside ok.closed _ (heads hit safe scope wf size))
  | app _ _ fn arg =>
    obtain ⟨_,_,first,second,path⟩ := ok.application ctx typed
    rw [op.app]
    exact path.cast (.appDF (fn ctx first) (arg ctx second))
  | lam _ _ dom body =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | lambda first second =>
      rw [op.lam]
      exact path.cast (.lamDF (dom ctx first) (body (.formed ctx first) second))
  | forallE _ _ dom body =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | product first second =>
      rw [op.pi]
      exact path.cast (.forallEDF (dom ctx first) (body (.formed ctx first) second))
  | letE _ _ _ dom value body =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | define first val second =>
      rw [op.letE]
      exact path.cast (.letDF (dom ctx first) (value ctx val) (body (.defined ctx val) second))
  | proj _ _ _ under =>
    obtain ⟨_,_,pick,path⟩ := ok.projection ctx typed
    rw [op.project]
    exact path.cast (pick.congruent (under ctx pick.subject))

theorem Reduces.context (ctx : InertCtx t U Γ) : Supports t U (mapCtx φ Γ) Γ := by
  induction ctx with
  | nil => exact .initial
  | cdecl prev type ih =>
    have here := entered_of_context (P := NameAvailable t.visible .safe) prev
    exact ih.binder ok.closed (heads.term op ok here type)
  | ldecl prev type value ih =>
    have here := entered_of_context (P := NameAvailable t.visible .safe) prev
    exact ih.definition ok.closed (heads.term op ok here type) (heads.term op ok here value)

omit op in
theorem Reduces.conservative (forward : Interprets t u φ) (backward : Interprets u t id) (U : Nat) :
    ConservativeRetraction t u U φ where
  closed := ok.closed
  products := ok.types.products
  forward := forward.morphism U
  backward ctx typed := by
    have old := (backward.morphism U).map_derives typed
    rw [InversionTransfer.mapCtx_id] at old
    exact (heads.context forward.action ok ctx).transfer ok.closed old
  retract_formed ctx typed := NatWeakHead.TypePath.one
    (heads.term forward.action ok (entered_of_context (P := NameAvailable t.visible .safe) ctx) typed)

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
