module

public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaWorldSemantics
public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaTransformDemand
public import Mettapedia.GSLT.Dynamics.AnswerEffect

/-!
# When PeTTa search can be observed through an answer effect

A finite search can change the world even when its continuation rejects
every answer. The right zero law for answer collections has exactly the
force of forgetting this final change. In the presence of replacement
and reading, preserving that law, ordinary sequencing, choice and values
would collapse every result type of the target effect.

The analysis uses only the world-polymorphic search and its actual demand
operation. It makes no assumption about the term language or matching.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaAnswerEffects

open Mettapedia.GSLT.Dynamics.AnswerEffects
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search Trace)
open PeTTaWorldSemantics.Search (pure modify append)

variable {S A B : Type}

/-- Ordinary failure returns control with the world it was given. -/
def fail : Search S A := Trace.done

/-- Drop every result, allowing each residual to run. -/
theorem reject_all (t : Trace S A) :
    t.bind (fun _ => fail) = (Trace.done t.drain.2 : Trace S B) := by
  induction t with
  | done w => rfl
  | answer a w later ih => exact ih w

theorem right_zero_iff (m : Search S A) :
    m.bind (fun _ => fail) = (fail : Search S B) ↔ ∀ s, (m s).drain.2 = s := by
  rw [funext_iff]
  apply forall_congr'
  intro s
  change (m s).bind _ = Trace.done s ↔ _
  rw [reject_all, Trace.done.injEq]

/-- A proposed compositional interpretation of the existing PeTTa
search type into a collection of answers. -/
structure Interpretation (S : Type) (E : AnswerEffect.{0}) where
  read : {A : Type} → Search S A → E.Carrier A
  value : ∀ {A : Type} (x : A), read (pure x) = E.pure x
  failure : ∀ {A : Type}, read (fail : Search S A) = E.empty
  choice : ∀ {A : Type} (m n : Search S A),
    read (append m n) = E.choice (read m) (read n)
  sequence : ∀ {A B : Type} (m : Search S A) (f : A → Search S B),
    read (m.bind f) = E.bind (read m) (fun x => read (f x))

namespace Interpretation

variable {E : AnswerEffect.{0}} (F : Interpretation S E)

/-- Replacing the store, failing, and succeeding in the next alternative
implements the original update. Right zero would erase that update. -/
theorem forgets_update (f : S → S) :
    F.read (modify f) = E.pure () := by
  have split : modify f =
      append ((modify f).bind (fun _ => fail)) (pure ()) := rfl
  rw [split, F.choice, F.sequence, F.value]
  simp only [F.failure, E.bind_empty, E.empty_choice]

def current : Search S S := fun s => .answer s s .done

/-- Reading after a replacement gives the supplied state as an answer. -/
theorem forgets_read (x : S) : F.read current = E.pure x := by
  have get : (modify (fun _ : S => x)).bind (fun _ => current) =
      (modify (fun _ : S => x)).bind (fun _ => pure x) := rfl
  have h := congrArg F.read get
  simpa only [F.sequence, F.forgets_update, E.pure_bind, F.value] using h

/-- Two possible stores force arbitrary target answers to agree. No
assumption about the target's ability to observe stores is needed. -/
theorem collapse (F : Interpretation S E) (x y : S) (ne : x ≠ y) (a b : E.Carrier A) : a = b := by
  classical
  let k := fun s : S => if s = x then a else b
  have same := (F.forgets_read x).symm.trans (F.forgets_read y)
  have both := congrArg (fun r => E.bind r k) same
  simpa [E.pure_bind,k,Ne.symm ne] using both

end Interpretation

theorem no_lists (x y : S) (ne : x ≠ y) :
    ¬ Nonempty (Interpretation S listEffect) := by
  rintro ⟨F⟩
  have clash : ([] : List Nat) = [1] :=
    F.collapse (A := Nat) x y ne ([] : List Nat) [1]
  contradiction

end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaAnswerEffects
