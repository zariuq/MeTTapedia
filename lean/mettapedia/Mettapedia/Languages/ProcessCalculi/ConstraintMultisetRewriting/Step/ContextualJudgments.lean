module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Frames

/-!
# Judgments over a contextual signature

A judgment has a declared head and a vector of intrinsically sorted
arguments in an object context. Each argument can bind variables. A
frame assignment instantiates all the arguments and keeps the head,
arity, and object context fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface
open Frames (Frame)

variable {S : Signature} {Head : Type} (arity : Head → List (Ctx S × S.Srt))

structure Judgment (F : Frame S) where
  head : Head
  context : Ctx S
  arguments : Args (signature S F.arity) (arity head) context

variable {arity} {F G : Frame S}

def Judgment.instantiate (σ : Assignment F.arity G.arity) (j : Judgment arity F) : Judgment arity G :=
  ⟨j.head, j.context, instantiateArgs σ j.arguments⟩

variable (arity)

def judgmentFrames :
    Frames (Judgment arity) (fun F G : Frame S => Assignment F.arity G.arity) where
  E := fun x y => x = y
  equivalence _ := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  act := Judgment.instantiate
  id := (Frames.contextual S).id
  comp := (Frames.contextual S).comp
  act_id := by
    rintro F ⟨head, context, arguments⟩
    change Judgment.mk head context (instantiateArgs (generator F.arity) arguments) = _
    rw [instantiateArgs_identity]
  act_comp := by
    rintro F G H g f ⟨head, context, arguments⟩
    change Judgment.mk head context (instantiateArgs (Assignment.compose g f) arguments) =
      Judgment.mk head context (instantiateArgs g (instantiateArgs f arguments))
    exact congrArg (Judgment.mk head context) (instantiateArgs_comp f g arguments).symm
  preserves := fun {_ _} f {_ _} same => congrArg (Judgment.instantiate f) same

end Mettapedia.OSLF.Binding.ContextualFamily
