module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.DisequalityControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Core

/-! # Asking a disequality before and after extending its frame

Interpret a disequality guard `x ≠ blue` using an absence query on a
protected singleton whose only label is `blue`. At each substitution this
query expresses exactly the indicated inequality. The old and extended
frames of one admitted first-order firing give different guard verdicts.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Disequality.GuardTiming

open Mettapedia.Logic.LP
open _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Disequality.Controls
  (signature A X a bind openState tellApart P)

/-- The distinguished label `a` represents blue; the occurrence `()` is its marker. -/
def guard {D E : Frame A} (f : Hom A D E) : Prop :=
  RuleSyntax.checkHolds (frames A) f (fun _ : Unit => a) {()} (.predicate .none X)

theorem guard_iff {D E : Frame A} (f : Hom A D E) :
    guard f ↔ f.1 0 ≠ a := by
  change (∀ o ∈ ({()} : Finset Unit), ¬ A.E (A.apply f.1 X) (A.apply f.1 a)) ↔ _
  simp

/-- The selected request carries no equation constraining `X`. -/
def entailed (D : Frame A) : Prop := (frames A).Entails (a := D) [] (fun _ f => guard f)

theorem entailed_iff (D : Frame A) :
    entailed D ↔ ∀ σ : Subst signature, Separates A σ D.1 → σ 0 ≠ a := by
  have semantics := entails_iff (D := D) [] (fun (σ : Subst signature) => σ 0 ≠ Controls.a)
  constructor
  · intro h σ separated
    exact semantics.mp (fun _ f solved => (guard_iff f).mp (h _ f solved)) σ
      (by intro e member; cases member) separated
  · intro h B f solved
    exact (guard_iff f).mpr (semantics.mpr (fun σ _ separated => h σ separated) B f solved)

theorem before_and_after :
    P.Admits (tellApart openState rfl) ∧ ¬ entailed openState.disequations ∧
      entailed (tellApart openState rfl).target := by
  refine ⟨Controls.tellApart_admitted, ?_, ?_⟩
  · intro h
    have collision := (entailed_iff _).mp h (bind a) (separates_nil _)
    exact collision (Controls.bind_zero a)
  · apply (entailed_iff _).mpr
    intro σ separated
    exact separated (X,a) (by exact List.mem_singleton_self _)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Disequality.GuardTiming
