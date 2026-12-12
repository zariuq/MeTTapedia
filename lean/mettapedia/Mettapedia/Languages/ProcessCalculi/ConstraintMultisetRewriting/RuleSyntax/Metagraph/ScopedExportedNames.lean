module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningSupply
public import Mettapedia.OSLF.Syntax.ContextualFamilyReindex

/-! # A freshly allocated name can escape through a use argument
A captured body may ignore, duplicate, or bury this argument beneath object
binders. All copies of an exported local must be renamed together. Genuine
shared variables and all retained scope blocks stay fixed. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualFreshening (assignment declarations scopedDeclarations)
open Activation (Names decl key)
open Mettapedia.Logic.LP (ScopedVar)
open PartTransfer (Spine)
variable {S : Signature} {L C : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures
local notation "T" => declarations locals captures

def mapKey (π : Equiv.Perm Nat) : Names L C → Names L C
  | .inl n => .inl ⟨π n.scope,n.name⟩
  | .inr c => .inr c

theorem preserves (π : Equiv.Perm Nat) (v : Names L C) : D (mapKey π v) = D v := by
  cases v <;> rfl

def action (π : Equiv.Perm Nat) : Assignment D D := reindex (mapKey π) (preserves π)

/-- Reindexing by a scope permutation is invertible on the original
intrinsically scoped terms; it never renumbers an object-language binder. -/
theorem inverse (π : Equiv.Perm Nat) {Γ : Ctx S} {s : S.Srt} (t : Term (Ext S D) Γ s) :
    instantiate (action π.symm) (instantiate (action π) t) = t := by
  apply instantiate_reindex_inverse
  rintro (⟨n,k⟩ | c)
  · simp [mapKey]
  · rfl

theorem fixed_term (π : Equiv.Perm Nat) {Γ : Ctx S} {s : S.Srt} (t : Term (Ext S D) Γ s)
    (fixed : ∀ k ∈ support t, mapKey π k = k) : instantiate (action π) t = t := by
  calc
    instantiate (action π) t = instantiate (generator D) t := by
      apply instantiate_congr; intro k mem
      exact cast_generator_of_identity (fixed k mem) _
    _ = t := instantiate_identity t

theorem opening (π : Equiv.Perm Nat) (scope : Nat) (v : L ⊕ C) :
    instantiate (action π) (assignment locals captures scope v) = assignment locals captures (π scope) v := by
  cases v with
  | inl l => change instantiate (action π) (generator D (key scope l)) = _
             rw [instantiate_generator]; rfl
  | inr c => change instantiate (action π) (generator D (.inr c)) = _
             rw [instantiate_generator]; rfl

def opened {Δ Θ : Ctx S} (scope : Nat) (us : Spine (Ext S T) Δ Θ) : Spine (Ext S D) Δ Θ :=
  instantiateArgs (assignment locals captures scope) us

theorem opened_action (π : Equiv.Perm Nat) {Δ Θ : Ctx S} (n : Nat) (us : Spine (Ext S T) Δ Θ) :
    instantiateArgs (action π) (opened n us) = opened (π n) us := by
  unfold opened
  rw [instantiateArgs_comp]
  exact congrArg (fun a => instantiateArgs a us) (funext (opening π n))

/-- The two results are actual simultaneous substitutions with the actual
opened argument spine. A single permutation covers every position, even
beneath additional binders and inside arguments of unresolved metavariables. -/
theorem used_body (π : Equiv.Perm Nat) {Δ Θ : Ctx S} {s : S.Srt} (n : Nat)
    (us : Spine (Ext S T) Δ Θ) (t : Term (Ext S D) Δ s)
    (fixed : ∀ k ∈ support t, mapKey π k=k) :
    instantiate (action π) (bind (argsToSub (opened n us)) t) =
      bind (argsToSub (opened (π n) us)) t := by
  rw [instantiate_bind,fixed_term π t fixed]
  congr 1
  funext sort i
  rw [← argsToSub_instantiateArgs (action π) Δ (opened n us),opened_action]

variable [DecidableEq S.Srt]
local instance : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

/-- Refusals included. Freshness of the caller is needed only for the
source support, not for unused terms elsewhere in the signature. -/
theorem moved (π : Equiv.Perm Nat) {Γ Δ Θ : Ctx S} {s : S.Srt} (n : Nat)
    (cs : Spine (Ext S D) Δ Γ) (us : Spine (Ext S T) Δ Θ) (v : Term (Ext S D) Γ s)
    (fixed : ∀ k ∈ support v, mapKey π k=k) :
    (PartTransfer.move? cs (opened n us) v).map (instantiate (action π)) =
      PartTransfer.move? cs (opened (π n) us) v := by
  unfold PartTransfer.move?
  cases h : recognizeVariableArguments cs with
  | none => rfl
  | some sel =>
    simp only [Option.bind_some]
    cases hd : strengthenT sel.inverse v with
    | none => rfl
    | some t =>
      apply congrArg some
      have got : recover cs v = some t := by simp [recover,h,hd]
      exact used_body π n us t (by rwa [recovered_support cs got])

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
