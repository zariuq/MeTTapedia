module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Transport
public import Mettapedia.OSLF.Syntax.ContextualFamilyReindex

/-!
# Exchanging two blocks of fresh contextual declarations

Canonical opening uses a coproduct with the rule frame. Swapping the
two fresh blocks fixes the entry frame and preserves each declaration's
complete arity. This is the existing arity-preserving reindexing on a
particular equivalence, not a renumbering of bound object variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.DeclarationExchange

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Interface (Frames)
open Interface.Frames (Frame)

variable {S : Signature}

def names (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr y) => .inr y
    | .inr z => .inl (.inr z)
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr z) => .inr z
    | .inr y => .inl (.inr y)
  left_inv := by rintro ((x | y) | z) <;> rfl
  right_inv := by rintro ((x | z) | y) <;> rfl

abbrev both (F A B : Frame S) : Frame S := extend S (extend S F A) B

theorem arity (F A B : Frame S) (n : (both F A B).Names) :
    (both F B A).arity (names F.Names A.Names B.Names n) = (both F A B).arity n := by
  rcases n with (a | b) | c <;> rfl

def exchange (F A B : Frame S) : Assignment (both F A B).arity (both F B A).arity :=
  reindex (names F.Names A.Names B.Names) (arity F A B)

theorem exchange_twice (F A B : Frame S) :
    Assignment.compose (exchange F B A) (exchange F A B) = generator (both F A B).arity :=
  reindex_left_inverse _ _ _ _ (by rintro ((a | b) | c) <;> rfl)

theorem inverse_on_terms (F A B : Frame S) (t : Terms S (both F A B)) :
    instantiateObservation (exchange F B A) (instantiateObservation (exchange F A B) t) = t := by
  rw [instantiateObservation_comp,exchange_twice,instantiateObservation_identity]

def iso (F A B : Frame S) : (Frames.contextual S).Iso (both F A B) (both F B A) where
  hom := exchange F A B
  inv := exchange F B A
  inv_hom := inverse_on_terms F A B
  hom_inv := inverse_on_terms F B A

private theorem fixed_entry (F A B : Frame S) :
    Assignment.compose (exchange F A B)
        (Assignment.compose (weakenNames S (extend S F A) B) (weakenNames S F A)) =
      Assignment.compose (weakenNames S (extend S F B) A) (weakenNames S F B) := by
  funext n
  exact (congrArg (fun t => instantiate (exchange F A B) t)
    (instantiate_generator (weakenNames S (extend S F A) B) (.inl n))).trans
      ((instantiate_generator (exchange F A B) (.inl (.inl n))).trans
        (instantiate_generator (weakenNames S (extend S F B) A) (.inl n)).symm)

private theorem first_to_last (F A B : Frame S) :
    Assignment.compose (exchange F A B)
        (Assignment.compose (weakenNames S (extend S F A) B) (canonicalOpening S F A)) =
      canonicalOpening S (extend S F B) A := by
  funext n
  calc
    _ = instantiate (exchange F A B) (generator (both F A B).arity (.inl (.inr n))) :=
      congrArg (fun t => instantiate (exchange F A B) t)
        (instantiate_generator (weakenNames S (extend S F A) B) (.inr n))
    _ = _ := instantiate_generator (exchange F A B) (.inl (.inr n))

private theorem last_to_first (F A B : Frame S) :
    Assignment.compose (exchange F A B) (canonicalOpening S (extend S F A) B) =
      Assignment.compose (weakenNames S (extend S F B) A) (canonicalOpening S F B) := by
  funext n
  exact (instantiate_generator (exchange F A B) (.inr n)).trans
    (instantiate_generator (weakenNames S (extend S F B) A) (.inr n)).symm

theorem on_entry (F A B : Frame S) (t : Terms S F) :
    instantiateObservation (exchange F A B)
      (instantiateObservation (weakenNames S (extend S F A) B)
        (instantiateObservation (weakenNames S F A) t)) =
      instantiateObservation (weakenNames S (extend S F B) A)
        (instantiateObservation (weakenNames S F B) t) := by
  simpa only [instantiateObservation_comp] using
    congrArg (fun change => instantiateObservation change t) (fixed_entry F A B)

theorem on_first (F A B : Frame S) (t : Terms S A) :
    instantiateObservation (exchange F A B)
      (instantiateObservation (weakenNames S (extend S F A) B)
        (instantiateObservation (canonicalOpening S F A) t)) =
      instantiateObservation (canonicalOpening S (extend S F B) A) t := by
  simpa only [instantiateObservation_comp] using
    congrArg (fun change => instantiateObservation change t) (first_to_last F A B)

theorem on_second (F A B : Frame S) (t : Terms S B) :
    instantiateObservation (exchange F A B)
      (instantiateObservation (canonicalOpening S (extend S F A) B) t) =
      instantiateObservation (weakenNames S (extend S F B) A)
        (instantiateObservation (canonicalOpening S F B) t) := by
  simpa only [instantiateObservation_comp] using
    congrArg (fun change => instantiateObservation change t) (last_to_first F A B)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.DeclarationExchange
