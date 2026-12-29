module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackTerms
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The hypotheses admitted by an open conversion

Scope alone allows a local definition to assert a value at an arbitrary
type. For arguments extracted from a typed application one can instead
start at the empty context and keep the evidence used when each binder
was introduced. A stored value has its type in the strictly smaller
context before the declaration entered it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)

open Spec (CtxClosed NameSources EnvClosed ContextNamesIn)
open ReadbackTerms (Entered LocalRule)

namespace ReadbackContexts

variable {U : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl} {t : Revision.Theory}
    {P : Name → Prop} {A v : Expr} {rule : LocalRule}

theorem suffix (h : Entered .introduced U P t s (Δ ++ Γ)) : Entered .introduced U P t s Γ := by
  induction Δ with
  | nil => exact h
  | cons d Δ ih =>
    cases h with
    | external bad => cases bad
    | formed prior _ | inhabited prior _ | domain prior _ | defined prior _ => exact ih prior

theorem before (h : Entered .introduced U P t s (Δ ++ .ldecl A v :: Γ)) :
    Entered .introduced U P t s Γ ∧ Revision.Derives t U s Γ v v A :=
  (suffix h).value

theorem closed (ok : EnvClosed t.visible t.equations) (h : Entered .introduced U P t s Γ) :
    CtxClosed Γ := by
  generalize eq : LocalRule.introduced = rule at h
  induction h with
  | initial => trivial
  | external bad => cases eq.trans bad
  | formed _ ty ih =>
    exact ⟨ih,(Spec.TypedDefEq.closedN ok (ty.forget (fun _ => ok)) ih).1⟩
  | inhabited _ val ih =>
    exact ⟨ih,(Spec.TypedDefEq.closedN ok (val.forget (fun _ => ok)) ih).2.2⟩
  | domain _ fn ih =>
    exact ⟨ih,(Spec.TypedDefEq.closedN ok (fn.forget (fun _ => ok)) ih).2.2.1⟩
  | defined _ val ih =>
    have data := Spec.TypedDefEq.closedN ok (val.forget (fun _ => ok)) ih
    exact ⟨ih,data.2.2,data.1⟩

theorem levels (ok : t.revision = .v438 → EnvClosed t.visible t.equations)
    (h : Entered rule U P t s Γ) : ∀ d ∈ Γ, LocalDecl.LevelWF U d := by
  induction h with
  | initial => simp
  | external _ scope _ => exact scope
  | formed _ ty ih => exact List.forall_mem_cons.mpr ⟨((ty.forget ok).levelScope ih).1,ih⟩
  | inhabited _ val ih => exact List.forall_mem_cons.mpr ⟨((val.forget ok).levelScope ih).2.2,ih⟩
  | domain _ fn ih => exact List.forall_mem_cons.mpr ⟨((fn.forget ok).levelScope ih).2.2.1,ih⟩
  | defined _ val ih =>
    have data := (val.forget ok).levelScope ih
    exact List.forall_mem_cons.mpr ⟨⟨data.2.2,data.1⟩,ih⟩

theorem names (ok : t.revision = .v438 → EnvClosed t.visible t.equations)
    (book : NameSources P t.visible t.equations s) (h : Entered rule U P t s Γ) :
    ContextNamesIn P Γ := by
  induction h with
  | initial => trivial
  | external _ _ active => exact active
  | formed _ ty ih => exact ⟨ih,((ty.forget ok).namesIn book ih).1⟩
  | inhabited _ val ih => exact ⟨ih,((val.forget ok).namesIn book ih).2.2⟩
  | domain _ fn ih => exact ⟨ih,((fn.forget ok).namesIn book ih).2.2.1⟩
  | defined _ val ih =>
    have data := (val.forget ok).namesIn book ih
    exact ⟨ih,data.2.2,data.1⟩

theorem introduced (U : Nat) (P : Name → Prop) (s : DefinitionSafety) :
    Entered .introduced U P .empty s [.ldecl (.sort (.succ .zero)) (.sort .zero)] :=
  .defined .initial (.sortDF trivial trivial rfl)

def raw (n : Name) : LocalDecl := .ldecl (.sort .zero) (.const n [])

theorem byScope (U : Nat) (n : Name) (s : DefinitionSafety) :
    Entered .scoped U (· = n) .empty s [raw n] :=
  .external rfl (List.forall_mem_singleton.mpr ⟨trivial,fun _ h => nomatch h⟩) ⟨trivial,trivial,rfl⟩

theorem assumed (U : Nat) (n : Name) (s : DefinitionSafety) :
    Revision.Derives .empty U s [raw n] (.const n []) (.const n []) (.sort .zero) := by
  have lookup : Revision.Derives .empty U s [raw n] (.bvar 0) (.const n []) (.sort .zero) :=
    .bvarZeta (.zero (val := .const n []) (ty := .sort .zero))
  exact .trans lookup.symm lookup

theorem rejected (n : Name) (Δ : List LocalDecl) :
    ¬ Entered .introduced U P .empty s (Δ ++ [raw n]) := by
  intro allowed
  have prior := (before (A := .sort .zero) (v := .const n []) (Δ := Δ) (Γ := []) allowed).2
  have noNames : NameSources (fun _ => False) Revision.Theory.empty.visible
      Revision.Theory.empty.equations s := by
    constructor
    · intro _ _ hit; cases hit
    · intro _ _ _ hit; cases hit
    · rintro _ ⟨_,bad,_⟩; cases bad
  exact ((prior.forget (fun _ => Revision.Theory.init.hidden)).namesIn noNames trivial).1

end ReadbackContexts
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
