module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralValueRuns
public import Mettapedia.GSLT.Core.InevitableObservation

/-! # Length and inevitability of returned-value executions

The count is in generated evaluator transitions. The statement covers every
maximal trace and rules out an infinite avoiding trace without a fairness
assumption.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open InevitableObservation (Inevitable)

variable {α : Type*} {R : α → α → Prop}

theorem Forced.must {a b n} (run : Forced R a n b) {goal : α → Prop} (yes : goal b) : Inevitable R goal a := by
  induction run with
  | nil => exact .hit yes
  | advance _ only _ ih =>
    exact .progress ⟨_,(only _).mpr rfl⟩ (fun u moves => ((only u).mp moves).symm ▸ ih yes)

theorem Forced.no_infinite {a b n} (run : Forced R a n b) (last : ∀ t, ¬ R b t) :
    ¬ ∃ path : Nat → α, path 0 = a ∧ ∀ i, R (path i) (path (i+1)) := by
  rintro ⟨path,start,steps⟩
  induction run generalizing path with
  | nil => exact last _ (start ▸ steps 0)
  | advance _ only _ ih =>
    have first := (only _).mp (start ▸ steps 0)
    exact ih last (fun i => path (i+1)) first (fun i => steps (i+1))

theorem Forced.maximal_length {a b n} (run : Forced R a n b) (last : ∀ t, ¬ R b t)
    (xs : List α) (path : (a :: xs).IsChain R) (ends : ∀ t, ¬ R (xs.getLastD a) t) :
    xs.length = n ∧ xs.getLastD a = b := by
  induction run generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ _ => exact (last _ (List.isChain_cons_cons.mp path).1).elim
  | advance _ only _ ih =>
    cases xs with
    | nil => exact (ends _ ((only _).mpr rfl)).elim
    | cons x xs =>
      obtain ⟨edge,later⟩ := List.isChain_cons_cons.mp path
      obtain rfl := (only x).mp edge
      rw [List.getLastD_cons] at ends ⊢
      obtain ⟨length,finish⟩ := ih last xs later ends
      exact ⟨by simp [length],finish⟩

private theorem may_of_must {goal : α → Prop} {a : α} (all : Inevitable R goal a) :
    ∃ b, Relation.ReflTransGen R a b ∧ goal b := by
  induction all with
  | hit h => exact ⟨_,.refl,h⟩
  | progress live _ ih =>
    obtain ⟨next,edge⟩ := live
    obtain ⟨b,rest,done_⟩ := ih next edge
    exact ⟨b,.head edge rest,done_⟩

theorem must_value_iff {p : Program} {n : Layout} {l : LanguageDef.Source} (env : Engine.RelationEnv) {sort : String}
    (checked : check p n l sort = true) {t : Pattern}
    (val : Control.StructuralValues.Value (V := Control.TermView.ofPattern) p.code.fields t)
    {free : LanguageDef.WellSorted.FreeTypeContext} {bound} (typed : LanguageDef.WellSorted.HasType p.language free bound t (.base sort))
    (canonical : t.hasCanonicalBinderMetadata = true) (v : Pattern) :
    Inevitable (Step env l) (fun u => u = value n sort v) (load n sort t) ↔ v = t := by
  constructor
  · intro all
    obtain ⟨_,path,rfl⟩ := may_of_must all
    exact (published_iff env checked val typed canonical v).mp path
  · rintro rfl
    exact (loaded_value env checked val typed canonical).must rfl

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
