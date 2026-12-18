module

public import Mettapedia.GSLT.Compilation.Correctness.DependentRequests

/-!
# Forming all declarations of a selected judgment theory

The signature, the judgment telescopes and the rules are checked before
they can be used. An ill-typed rule fails even if the current question
would never visit it. Guard checks are themselves dependent formation
derivations, using the same conversion as the object declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (Answers)
open DependentFormation.Standard (decoder choices Evidence)
open FormationSensitiveRuleSignature (judgment)
open ModuleSource.JudgmentTelescopes (Header Rule)
open DependentSignatures (Profile)

variable {n m : Nat}

open ModuleSource
open ModuleSource.JudgmentTelescopes (Section headers inferences)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)

structure Language where
  target : Path
  entry : Entry
  judgments : Signature
  instructions : List (Inference judgments)

def atEntry (name : Path) (parts : List Section) (entry : Entry) : Decode Language := do
  let some ds := signature entry (headers parts) | throw "ill-scoped judgment declaration"
  let some rs := (inferences parts).mapM (inference entry ds) | throw "ill-scoped inference"
  return ⟨name,entry,ds,rs⟩

def compile (name : Path) (parts : List Section) : Decode Language := do
  atEntry name parts (← assemble parts)

def read (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String := none) :
    Decode Language := do
  let (target,parts) ← JudgmentTelescopes.select library root name
  compile target parts

/-- An authored inference is kept at its own position, even when two
rules have the same label. -/
theorem order_at {name : Path} {parts : List Section} {e : Entry} {L}
    (ok : atEntry name parts e = .ok L) :
    L.entry = e ∧ L.instructions.map Inference.label = (inferences parts).map Rule.name := by
  unfold atEntry at ok
  split at ok
  · rename_i ds _
    split at ok
    · rename_i rs found
      obtain rfl := Except.ok.inj ok
      refine ⟨rfl,?_⟩
      have rel := List.mapM_eq_some_iff_forall₂.mp found
      suffices ∀ {xs : List Rule} {ys : List (Inference ds)},
          List.Forall₂ (fun r i => inference e ds r = some i) xs ys →
            ys.map Inference.label = xs.map Rule.name by exact this rel
      intro xs ys paired
      induction paired with
      | nil => rfl
      | cons checked _ ih => exact congrArg₂ List.cons (label_of_inference checked) ih
    · contradiction
  · contradiction

theorem order {name : Path} {parts : List Section} {L}
    (ok : compile name parts = .ok L) :
    L.instructions.map Inference.label = (inferences parts).map Rule.name := by
  unfold compile at ok
  cases a : assemble parts with
  | error msg => rw [a] at ok; contradiction
  | ok e =>
    rw [a] at ok
    exact (order_at (show atEntry name parts e = .ok L from ok)).2

def Language.declarations (L : Language) : List Check :=
  (program L.entry).profiles.map (fun p => .scope (.snoc .nil p.2.type)) ++
  L.judgments.map (fun j => .scope j.telescope) ++
  L.instructions.flatMap Inference.formation

structure Formed (L : Language) : Prop where
  objects : ∀ p ∈ (program L.entry).profiles,
    FormationSensitive.ContextFormation (rules L.entry) (.snoc .nil p.2.type)
  judgments : ∀ j ∈ L.judgments,
    FormationSensitive.ContextFormation (rules L.entry) j.telescope
  instructions : ∀ i ∈ L.instructions, Valid L.entry i.formation

theorem formed_iff (L : Language) :
    Valid L.entry L.declarations ↔ Formed L := by
  unfold Language.declarations Valid
  simp only [List.mem_append,or_imp,forall_and,List.forall_mem_map,List.forall_mem_flatMap]
  have scope_ok : ∀ {n} (Γ : Context n), Answers (program L.entry) (Check.scope Γ).answer ↔
      FormationSensitive.ContextFormation (rules L.entry) Γ := fun Γ =>
    DependentFormation.answers_iff (P := program L.entry) (.context Γ)
  simp only [scope_ok]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.objects,h.judgments⟩,h.instructions⟩⟩

theorem verified (L : Language) :
    (∃ h, replay L.entry L.declarations h) ↔ Formed L :=
  (replay_iff _ _).trans (formed_iff L)

theorem accepted {L : Language} {fuel : Nat} {h : Receipts L.declarations}
    (seen : propose L.entry fuel L.declarations = some h) : Formed L :=
  (formed_iff L).mp (proposed _ _ _ seen)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.verified
