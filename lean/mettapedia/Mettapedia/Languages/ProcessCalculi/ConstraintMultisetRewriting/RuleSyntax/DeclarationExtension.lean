module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ContextualDiamond

/-!
# Lifting a contextual assignment through a new declaration block

Use the original assignment on the entry names and the canonical
opening on the added names. A firing can therefore extend either
side of a frame isomorphism by its very own local declarations.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.DeclarationExtension

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Interface (Frames)
open Interface.Frames (Frame)

variable {S : Signature} {F G H : Frame S}

abbrev Map (A B : Frame S) := Assignment A.arity B.arity

def lift (f : Map F G) (D : Frame S) : Map (extend S F D) (extend S G D) :=
  copair S (Assignment.compose (weakenNames S G D) f) (canonicalOpening S G D)

theorem lift_weaken (f : Map F G) (D : Frame S) :
    Assignment.compose (lift f D) (weakenNames S F D) =
      Assignment.compose (weakenNames S G D) f := by
  funext n
  exact instantiate_generator (lift f D) (.inl n)

theorem lift_open (f : Map F G) (D : Frame S) :
    Assignment.compose (lift f D) (canonicalOpening S F D) = canonicalOpening S G D := by
  funext n
  exact instantiate_generator (lift f D) (.inr n)

theorem on_entry (f : Map F G) (D : Frame S) (v : Terms S F) :
    instantiateObservation (lift f D) (instantiateObservation (weakenNames S F D) v) =
      instantiateObservation (weakenNames S G D) (instantiateObservation f v) := by
  simpa only [instantiateObservation_comp] using
    congrArg (fun m => instantiateObservation m v) (lift_weaken f D)

theorem on_opening (f : Map F G) (D : Frame S) (v : Terms S D) :
    instantiateObservation (lift f D) (instantiateObservation (canonicalOpening S F D) v) =
      instantiateObservation (canonicalOpening S G D) v := by
  simpa only [instantiateObservation_comp] using
    congrArg (fun m => instantiateObservation m v) (lift_open f D)

theorem lift_compose (f : Map F G) (g : Map G H) (D : Frame S) :
    Assignment.compose (lift g D) (lift f D) = lift (Assignment.compose g f) D := by
  funext n
  cases n with
  | inl v =>
    change instantiate (lift g D) (instantiate (weakenNames S G D) (f v)) =
      instantiate (weakenNames S H D) (instantiate g (f v))
    rw [← Assignment.instantiate_compose, lift_weaken, Assignment.instantiate_compose]
  | inr v => exact instantiate_generator (lift g D) (.inr v)

theorem lift_id (F D : Frame S) :
    lift (generator F.arity) D = generator (extend S F D).arity := by
  funext n
  cases n with
  | inl v => exact instantiate_generator (weakenNames S F D) v
  | inr _ => rfl

theorem inverse_comp (f : (Frames.contextual S).Iso F G) (D : Frame S) :
    Assignment.compose (lift f.inv D) (lift f.hom D) = generator (extend S F D).arity := by
  rw [lift_compose, Interface.Helpers.compose_inv_hom, lift_id]

theorem inverse_on_terms (f : (Frames.contextual S).Iso F G) (D : Frame S) (t : Terms S (extend S F D)) :
    instantiateObservation (lift f.inv D) (instantiateObservation (lift f.hom D) t) = t := by
  rw [instantiateObservation_comp, inverse_comp, instantiateObservation_identity]

def liftIso (f : (Frames.contextual S).Iso F G) (D : Frame S) :
    (Frames.contextual S).Iso (extend S F D) (extend S G D) where
  hom := lift f.hom D
  inv := lift f.inv D
  inv_hom := inverse_on_terms f D
  hom_inv := inverse_on_terms f.symm D

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual.DeclarationExtension
