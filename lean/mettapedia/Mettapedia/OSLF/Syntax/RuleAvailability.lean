module

public import Mettapedia.OSLF.Syntax.UnusedParameters
public import Mettapedia.OSLF.Syntax.ContextualEquationClassEvents
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# Removing rules without instances at a given context

A failed search rules out the entire fibre of assignments at this
context. Filtering the list retains separate indices for equal rules.
The equivalence applies to the actual firing data at each position.

For the closed step relation, an equation-closed firing contains a closed
root firing. Hence filtering at the empty context preserves its evidence,
and the two generated modalities, for arbitrary authored equations.
When entering a binder the available variables change and the test must
be applied to the new context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RuleAvailability

open ContextualRootEvents.Inhabitation
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.ProofRelevant

section Occurrences

variable {α : Type} (F : α → Type)

/-- The index identifies an occurrence even when the list repeats a value. -/
abbrev Occurrences (xs : List α) := (i : Fin xs.length) × F (xs.get i)

def separate (x : α) (xs : List α) :
    Occurrences F (x :: xs) ≃ F x ⊕ Occurrences F xs where
  toFun := by
    rintro ⟨i, e⟩
    cases i using Fin.cases with
    | zero => exact .inl e
    | succ j => exact .inr ⟨j, e⟩
  invFun
    | .inl e => ⟨0, e⟩
    | .inr ⟨i, e⟩ => ⟨i.succ, e⟩
  left_inv := by
    rintro ⟨i, e⟩
    cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (e | ⟨i, e⟩) <;> rfl

def skipEmpty {β : Type} {x : α} (empty : F x → False) : F x ⊕ β ≃ β where
  toFun
    | .inl e => (empty e).elim
    | .inr b => b
  invFun := .inr
  left_inv := by
    rintro (e | b)
    · exact (empty e).elim
    · rfl
  right_inv _ := rfl

/-- Deleting empty fibres is reversible, with no equality test on rules,
terms or evidence. -/
def retain (keep : α → Bool) (live : ∀ x, F x → keep x = true) :
    (xs : List α) → Occurrences F xs ≃ Occurrences F (xs.filter keep)
  | [] => Equiv.refl _
  | x :: xs => by
    rw [List.filter_cons]
    split
    · exact (separate F x xs).trans
        ((Equiv.sumCongr (Equiv.refl _) (retain keep live xs)).trans
          (separate F _ _).symm)
    · rename_i h
      exact (separate F x xs).trans
        ((skipEmpty F (fun e => h (live x e))).trans (retain keep live xs))

end Occurrences

variable {S : Signature} [DecidableEq S.Srt]
    (C : FieldScopes.Inhabitation.Catalogue S) (L : UnpositionedPresentation S)

/-- The test asks whether the rule can fire somewhere in this particular
scope. Matching the subject and selecting an occurrence remain separate. -/
def select (Γ : Ctx S) : UnpositionedPresentation S where
  metas := L.metas
  eqs := L.eqs
  rules := L.rules.filter fun R => (firing C R Γ).isSome

/-- Located instances retain the context, metavariables and valuation. -/
def located (Γ : Ctx S) (s : S.Srt) :
    ContextualEquationClassEvents.PresentationInstance L Γ s ≃
      ContextualEquationClassEvents.PresentationInstance (select C L Γ) Γ s :=
  retain (fun R => ContextualLocatedEvents.Instance (S := S) (M := L.metas) R Γ s)
    (fun R => (firing C R Γ).isSome)
    (fun R e => (firing_exact C R Γ).mpr ⟨e.root⟩) L.rules

/-- The selected list reindexes actual proofs at the original endpoints,
including their equation representatives and one-hole contexts. -/
def proofs (s : S.Srt) (x y : Term S [] s) :
    (L.stepEvidenceAt s).Evidence x y ≃
      ((select C L []).stepEvidenceAt s).Evidence x y := by
  refine retain (fun R => UnpositionedRewrite.EquationClosedFiring L.eqs R x y)
    (fun R => (firing C R []).isSome) ?_ L.rules
  intro R e
  apply (closed_exact C R).mpr
  exact ⟨e.firing.redex, e.firing.reduct, e.firing.root.body, e.firing.root.close,
    e.firing.root.source_eq, e.firing.root.target_eq⟩

abbrev system (presentation : UnpositionedPresentation S) (s : S.Srt) : ProofRelevantGSLT :=
  ⟨presentation.toExtensionalGSLTAt s, presentation.stepEvidenceAt s⟩

/-- Both directions carry evidence, including from the shortened list
back to the original occurrence. -/
def translation (s : S.Srt) :
    ExactTranslation (system L s) (system (select C L []) s) where
  mapTerm x := x
  mapEquiv h := h
  mapEvidence := fun {x y} e => proofs C L s x y e
  liftEvidence := fun {x y} e => ⟨y, (proofs C L s x y).symm e, ⟨⟨rfl⟩⟩⟩
  evidenceEquiv := proofs C L s
  evidenceEquiv_agrees _ _ _ := rfl

theorem step_iff (s : S.Srt) (x y : Term S [] s) :
    ((select C L []).toExtensionalGSLTAt s).Step x y ↔
      (L.toExtensionalGSLTAt s).Step x y := by
  exact (((select C L []).stepEvidenceAt s).erases_iff x y).symm.trans
    ((proofs C L s x y).symm.nonempty_congr.trans ((L.stepEvidenceAt s).erases_iff x y))

theorem diamond_iff (s : S.Srt) (p : Term S [] s → Prop) (x : Term S [] s) :
    gsltDiamond ((select C L []).toExtensionalGSLTAt s) p x ↔
      gsltDiamond (L.toExtensionalGSLTAt s) p x :=
  (gsltDiamond_spec ((select C L []).toExtensionalGSLTAt s) p x).trans
    ((exists_congr fun y => and_congr_left' (step_iff C L s x y)).trans
      (gsltDiamond_spec (L.toExtensionalGSLTAt s) p x).symm)

/-- The right adjoint quantifies over predecessors. -/
theorem box_iff (s : S.Srt) (p : Term S [] s → Prop) (y : Term S [] s) :
    gsltBox ((select C L []).toExtensionalGSLTAt s) p y ↔
      gsltBox (L.toExtensionalGSLTAt s) p y :=
  (gsltBox_spec ((select C L []).toExtensionalGSLTAt s) p y).trans
    ((forall_congr' fun x => imp_congr_left (step_iff C L s x y)).trans
      (gsltBox_spec (L.toExtensionalGSLTAt s) p y).symm)

end Mettapedia.OSLF.Binding.RuleAvailability
