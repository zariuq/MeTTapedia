module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPrograms

/-! # Fixed structural rules for closed dependent calls

A template may contain binders introduced when an authored operation
expands to an eliminator. Locally bound indices stay literal. A schema
variable below binders matches the unchanged encoding of its closed value.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralClosedPrograms

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep
  (appTerm symTerm labelCode encode encodeList inst_appTerm inst_symTerm)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (toTerm inst inst_toTerm)
open RuleSyntax.ComputedConditions

abbrev Row := RuleSyntax.Presentation.Schematic.Tm
variable {H : Type} {k n : Nat}
variable (codec : KernelAuthority.Checker.PartialCodec H Pattern) (scalars : PatternCodec.ScalarCodecs)

private theorem indices_lift {k m : Nat} (ρ : Ren k m) (same : ∀ i, (ρ i).val = i.val) :
    ∀ i, (liftRen ρ i).val = i.val :=
  Fin.cases rfl (fun i => congrArg Nat.succ (same i))

/-- A renaming which preserves each numeric index has identical wire data;
weakening a closed argument under local binders is a special case. -/
theorem encode_rename {m : Nat} (t : Tm H k) (ρ : Ren k m) (same : ∀ i, (ρ i).val = i.val) :
    PatternCodec.WithScalars.encodeTm scalars codec (rename ρ t) = PatternCodec.WithScalars.encodeTm scalars codec t := by
  induction t generalizing m with
  | var i => simp only [rename,PatternCodec.WithScalars.encodeTm,same]
  | const _ | head _ => rfl
  | pi a b ha hb | sigma a b ha hb =>
    simp only [rename,PatternCodec.WithScalars.encodeTm]
    rw [ha ρ same,hb (liftRen ρ) (indices_lift ρ same)]
  | lam a ha =>
    simp only [rename,PatternCodec.WithScalars.encodeTm]
    rw [ha (liftRen ρ) (indices_lift ρ same)]
  | app a b ha hb | pair a b ha hb =>
    simp only [rename,PatternCodec.WithScalars.encodeTm]
    rw [ha ρ same,hb ρ same]
  | id a b c ha hb hc =>
    simp only [rename,PatternCodec.WithScalars.encodeTm]
    rw [ha ρ same,hb ρ same,hc ρ same]
  | fst a ha | snd a ha | refl a ha =>
    simp only [rename,PatternCodec.WithScalars.encodeTm]
    rw [ha ρ same]

def lowerAt {m : Nat} (depth : Nat) (t : Tm H m) : Row :=
  StructuralPrograms.lowerTemplate codec scalars (fun slot _ => slot) depth t

private def Agrees {k m : Nat} (depth : Nat) (σ : Sub H k m) (θ : Nat → Expr) : Prop :=
  ∀ i, if i.val < depth then ∃ j : Fin m, j.val = i.val ∧ σ i = .var j
  else ∃ t : Tm H 0, σ i = rename Fin.elim0 t ∧ θ (i.val-depth) = encode (PatternCodec.WithScalars.encodeTm scalars codec t)

private theorem agrees_lift {k m depth : Nat} {σ : Sub H k m} {θ : Nat → Expr}
    (same : Agrees codec scalars depth σ θ) : Agrees codec scalars (depth+1) (liftSub σ) θ := by
  apply Fin.cases
  · simp [liftSub_zero]
  · intro i
    have h := same i
    by_cases localIndex : i.val < depth
    · simp [localIndex] at h ⊢
      obtain ⟨j,number,val⟩ := h
      exact ⟨j.succ,congrArg Nat.succ number,by rw [val]; rfl⟩
    · simp [localIndex] at h ⊢
      obtain ⟨t,val,image⟩ := h
      refine ⟨t,?_,image⟩
      rw [val, rename_comp]
      exact congrArg (fun ren => rename ren t) (funext (fun i => i.elim0))

private theorem inst_at {m : Nat} (t : Tm H k) (depth : Nat) (σ : Sub H k m) (θ : Nat → Expr)
    (compatible : Agrees codec scalars depth σ θ) :
    inst θ (lowerAt codec scalars depth t) = encode (PatternCodec.WithScalars.encodeTm scalars codec (subst σ t)) := by
  induction t generalizing m depth with
  | var i =>
    have h := compatible i
    by_cases fixed : i.val < depth
    · simp only [fixed,if_true] at h
      obtain ⟨j,same,value⟩ := h
      simp [lowerAt,StructuralPrograms.lowerTemplate,fixed,inst_toTerm,subst,value,PatternCodec.WithScalars.encodeTm,same]
    · simp only [fixed,if_false] at h
      obtain ⟨v,value,image⟩ := h
      simp only [lowerAt,StructuralPrograms.lowerTemplate, fixed, if_false, subst, value]
      change θ (i.val-depth) = _
      rw [image,encode_rename codec scalars v Fin.elim0 (fun i => i.elim0)]
  | const c | head c => exact inst_toTerm _ _
  | _ =>
    simp only [lowerAt,StructuralPrograms.lowerTemplate, StructuralPrograms.constructorRow, List.foldr, inst_appTerm, inst_symTerm, subst,
      PatternCodec.WithScalars.encodeTm, encode, encodeList, Expr.app.injEq, true_and, and_true]
    repeat' apply And.intro
    all_goals solve_by_elim [agrees_lift]

/-- All closed substitutions commute with this lowering, including values
which themselves contain binders. -/
theorem inst_lower (t : Tm H k) (σ : Sub H k 0) :
    inst (StructuralPrograms.assignment codec scalars σ) (lowerAt codec scalars 0 t) =
      (Hosting.termEncoding codec 0 scalars).store (subst σ t) := by
  apply inst_at
  intro i
  simp only [Nat.not_lt_zero,if_false,Nat.sub_zero]
  refine ⟨σ i,?_,?_⟩
  · rw [show (Fin.elim0 : Ren 0 0) = idRen from funext (fun i => i.elim0),rename_id]
  · simp [StructuralPrograms.assignment,i.isLt,Hosting.termEncoding,Compilation.OSLFReferenceOnTheStep.patternEncoding]

/-- With one ambient variable, replaying its unshifted encoding under a
lambda would capture it. Closed instantiation avoids this discrepancy. -/
theorem open_capture :
    let template : Tm H 1 := .lam (.var 1)
    let σ : Sub H 1 1 := fun _ => .var 0
    inst (StructuralPrograms.assignment codec scalars σ) (lowerAt codec scalars 0 template) ≠
      (Hosting.termEncoding codec 1 scalars).store (subst σ template) := by
  change (Hosting.termEncoding codec 1 scalars).store (.lam (.var 0)) ≠
    (Hosting.termEncoding codec 1 scalars).store (.lam (.var 1))
  intro same
  have different := (Hosting.termEncoding codec 1 scalars).injective same
  cases different

/-- Both endpoints retain the displayed source type. -/
def left (s : Schema H) :=
  appTerm (lowerAt codec scalars 0 s.leftType) (lowerAt codec scalars 0 s.left)

def right (s : Schema H) :=
  appTerm (lowerAt codec scalars 0 s.leftType) (lowerAt codec scalars 0 s.right)

def emit (s : Schema H) : Option Executable.Schema :=
  let l := left codec scalars s
  let r := right codec scalars s
  if Executable.BoundBy [l] r then some ⟨l,[],r⟩ else none

theorem executes (s : Schema H) (r : Executable.Schema) (emitted : emit codec scalars s = some r)
    (B : Executable.Builtins) (σ : Sub H s.arity 0) :
    let encode := InferredRootPrograms.typedEncoding (Hosting.termEncoding codec 0 scalars)
    let type := subst σ s.leftType
    r.successors B (encode.store (type, subst σ s.left)) = [encode.store (type, subst σ s.right)] := by
  unfold emit at emitted
  dsimp only at emitted
  split at emitted
  next bound =>
    cases emitted
    have raw := StructuralPrograms.plain_successors B _ _ bound (StructuralPrograms.assignment codec scalars σ)
    simpa only [left,right,inst_appTerm,inst_lower codec scalars,InferredRootPrograms.typedEncoding] using raw
  next => cases emitted

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralClosedPrograms
