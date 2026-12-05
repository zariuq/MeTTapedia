import Mettapedia.GSLT.Compilation.Hosting.Soup.Compiler
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Characterization.CongruentTranslations

/-!
# Renaming the unknowns of a reaction changes no step

A **renaming** of a reaction into another (`Renaming`) is a map of their frames that carries the taken and made
members of the one to those of the other, with a left inverse on the members. The rule of the renamed reaction is
the rule of the reaction renamed along the map (`reactionRule_renamed`).

**Two presentations with one bag former and one similarity, whose reactions rename each other, have the same
steps** (`succ_iff_of_renamings`): a firing of a renamed reaction is a firing of the reaction, with the opening
composed with the renaming, and back (`CongruentTranslations.variant_fires`, `variant_fires_back`); heating and
clearing are the same rules in both programs (`Equivalence.reprogram`). So the names a presentation gives its
unknowns, and the type that indexes them, are not seen by the step.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence
  (reprogram admits_reprogram)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Characterization.CongruentTranslations
  (variant_fires variant_fires_back)
open Interface.Frames (Frame)

variable {S : Signature}

/-- **A renaming of a reaction into another**: a map of their frames carrying the taken and made members of the
one to those of the other, with a left inverse on them. -/
structure Renaming {proc : S.Srt} (r r' : Reaction S proc) where
  forth : Assignment r.frame.arity r'.frame.arity
  back : Assignment r'.frame.arity r.frame.arity
  take : r'.take = r.take.map (instantiate forth)
  make : r'.make = r.make.map (instantiate forth)
  inverse : ∀ t ∈ r.take ++ r.make, instantiate back (instantiate forth t) = t

/-- A rule with its unknowns renamed along a map of frames. -/
abbrev renamedRule (K : Similarity S) (rule : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S)) {F : Frame S}
    (ρ : Assignment rule.locals.arity F.arity) : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S) :=
  RuleSyntax.Equivalence.Characterization.CongruentTranslations.Rule.along (knowledgeOf K) rule (L' := F) ρ

section Rules

variable (K : Similarity S) (B : BagFormer S)

/-- **The rule of a renamed reaction is the rule renamed.** -/
theorem reactionRule_renamed {r r' : Reaction S B.proc} (ρ : Renaming r r') :
    B.reactionRule r' = renamedRule K (B.reactionRule r) (F := r'.frame) ρ.forth := by
  simp only [renamedRule, BagFormer.reactionRule,
    RuleSyntax.Equivalence.Characterization.CongruentTranslations.Rule.along, RuleInstance.map, List.map_map,
    List.map_nil, ρ.take, ρ.make]
  rfl

/-- The left inverse of a renaming undoes it on every term of the reaction's rule. -/
theorem reactionRule_inverse {r r' : Reaction S B.proc} (ρ : Renaming r r') :
    ∀ t ∈ (B.reactionRule r).terms,
      (knowledgeOf K).act ρ.back ((knowledgeOf K).act ρ.forth t) = t := by
  intro t member
  have inside : t ∈ r.take.map B.obs ∨ t ∈ r.make.map B.obs := by
    simpa [RuleSyntax.Rule.terms, BagFormer.reactionRule] using member
  rcases inside with inside | inside <;> obtain ⟨u, mem, rfl⟩ := List.mem_map.mp inside
  · exact congrArg B.obs (ρ.inverse u (List.mem_append_left _ mem))
  · exact congrArg B.obs (ρ.inverse u (List.mem_append_right _ mem))

end Rules

/-! ## The same steps -/

section Steps

variable (B : BagFormer S) (K : Similarity S)

/-- Every step of the presentation with the renamed reactions is a step of the presentation. -/
theorem succ_of_renamed {rs rs' : List (Reaction S B.proc)}
    (renamed : ∀ r' ∈ rs', ∃ r ∈ rs, Nonempty (Renaming r r'))
    {s s' : RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ}
    (stepped : LogicOverTheStep.StepSpan.Succ (stepOf ⟨B, rs', K⟩).toStep s s') :
    LogicOverTheStep.StepSpan.Succ (stepOf ⟨B, rs, K⟩).toStep s s' := by
  obtain ⟨f, admitted, rfl⟩ := stepped
  rcases (mem_compile _ f.rule).mp f.member with ⟨r', mem', isRule⟩ | isRule | isRule | isRule
  · obtain ⟨r, mem, ⟨ρ⟩⟩ := renamed r' mem'
    obtain ⟨rule, member, ext, ι, selection, seen⟩ := f
    change rule = B.reactionRule r' at isRule
    rw [reactionRule_renamed K B ρ] at isRule
    subst isRule
    have memberG : B.reactionRule r ∈ compile ⟨B, rs, K⟩ :=
      (mem_compile _ _).mpr (Or.inl ⟨r, mem, rfl⟩)
    obtain ⟨admittedG, results⟩ := variant_fires (X := knowledgeOf K)
      (E := RuleSyntax.Contextual.declarations S) (B.reactionRule r) ρ.forth ρ.back
      (reactionRule_inverse K B ρ) member memberG ext ι selection seen admitted
    exact ⟨⟨B.reactionRule r, memberG, ext, (knowledgeOf K).comp ι ρ.forth, selection, seen⟩, admittedG,
      results⟩
  · exact ⟨reprogram f ((mem_compile _ _).mpr (Or.inr (Or.inl isRule))),
      (admits_reprogram (X := knowledgeOf K) f _).mpr admitted, rfl⟩
  · exact ⟨reprogram f ((mem_compile _ _).mpr (Or.inr (Or.inr (Or.inl isRule)))),
      (admits_reprogram (X := knowledgeOf K) f _).mpr admitted, rfl⟩
  · exact ⟨reprogram f ((mem_compile _ _).mpr (Or.inr (Or.inr (Or.inr isRule)))),
      (admits_reprogram (X := knowledgeOf K) f _).mpr admitted, rfl⟩

/-- Every step of the presentation is a step of the presentation with the renamed reactions. -/
theorem succ_to_renamed {rs rs' : List (Reaction S B.proc)}
    (renames : ∀ r ∈ rs, ∃ r' ∈ rs', Nonempty (Renaming r r'))
    {s s' : RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ}
    (stepped : LogicOverTheStep.StepSpan.Succ (stepOf ⟨B, rs, K⟩).toStep s s') :
    LogicOverTheStep.StepSpan.Succ (stepOf ⟨B, rs', K⟩).toStep s s' := by
  obtain ⟨f, admitted, rfl⟩ := stepped
  rcases (mem_compile _ f.rule).mp f.member with ⟨r, mem, isRule⟩ | isRule | isRule | isRule
  · obtain ⟨r', mem', ⟨ρ⟩⟩ := renames r mem
    obtain ⟨rule, member, ext, ι, selection, seen⟩ := f
    change rule = B.reactionRule r at isRule
    subst isRule
    have memberG : renamedRule K (B.reactionRule r) (F := r'.frame) ρ.forth ∈ compile ⟨B, rs', K⟩ := by
      rw [← reactionRule_renamed K B ρ]
      exact (mem_compile _ _).mpr (Or.inl ⟨r', mem', rfl⟩)
    obtain ⟨admittedG, results⟩ := variant_fires_back (X := knowledgeOf K)
      (E := RuleSyntax.Contextual.declarations S) (B.reactionRule r) ρ.forth ρ.back
      (reactionRule_inverse K B ρ) member memberG ext ι selection seen admitted
    exact ⟨⟨_, memberG, ext, (knowledgeOf K).comp ι ρ.back, selection, seen⟩, admittedG, results⟩
  · exact ⟨reprogram f ((mem_compile _ _).mpr (Or.inr (Or.inl isRule))),
      (admits_reprogram (X := knowledgeOf K) f _).mpr admitted, rfl⟩
  · exact ⟨reprogram f ((mem_compile _ _).mpr (Or.inr (Or.inr (Or.inl isRule)))),
      (admits_reprogram (X := knowledgeOf K) f _).mpr admitted, rfl⟩
  · exact ⟨reprogram f ((mem_compile _ _).mpr (Or.inr (Or.inr (Or.inr isRule)))),
      (admits_reprogram (X := knowledgeOf K) f _).mpr admitted, rfl⟩

/-- **Renaming the unknowns of the reactions changes no step.** -/
theorem succ_iff_of_renamings {rs rs' : List (Reaction S B.proc)}
    (renamed : ∀ r' ∈ rs', ∃ r ∈ rs, Nonempty (Renaming r r'))
    (renames : ∀ r ∈ rs, ∃ r' ∈ rs', Nonempty (Renaming r r'))
    (s s' : RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ) :
    LogicOverTheStep.StepSpan.Succ (stepOf ⟨B, rs', K⟩).toStep s s' ↔
      LogicOverTheStep.StepSpan.Succ (stepOf ⟨B, rs, K⟩).toStep s s' :=
  ⟨succ_of_renamed B K renamed, succ_to_renamed B K renames⟩

end Steps

#print axioms reactionRule_renamed
#print axioms succ_iff_of_renamings

end Mettapedia.GSLT.Compilation.Hosting.Soup
