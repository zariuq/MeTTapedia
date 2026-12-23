module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallRuns

/-!
# Starting a private call in an ambient frame

The initial state holds two live occurrences, a task and the book it
will consult. Other worlds, tasks and books are handled in LiveCallRuns.
The frames here can be open. The sealed data does not instantiate any
of their terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

open Interface (Frames)
open Worlds.Packages (Term extend)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O P Q Y S G : Type}

open Relation (ReflTransGen)

variable (X : Frames Tm Hom) (inspect : View Q Y S) (a : Obj) (prior : G)

def boot (b : Book P Q Y) (x : S) : World Tm ℕ P Q Y S G :=
  ⟨a,[],{0,1},fun i => if i = 0 then .inr (.task 1 x) else .inr (.library b)⟩

theorem starts (b : Book P Q Y) (x : S) :
    let s : World Tm ℕ P Q Y S G := boot a b x
    valid X s ∧ books s 1 = some b ∧ tasks s = {(1,x)} := by
  intro s
  refine ⟨⟨a,X.id a,?_⟩,?_,?_⟩
  · intro e h
    cases h
  · rw [books_iff,live_slot]
    simp [s,boot]
  · unfold tasks
    simp [s,boot,active]
    rfl

def Reaches (b : Book P Q Y) (x z : S) : Prop :=
  ∃ t, ReflTransGen (anyTask (O := ℕ) (P := P) X inspect prior).Moves (boot a b x) t ∧
    tasks t = {(1,z)}

theorem reaches_iff (b : Book P Q Y) (x z : S) :
    Reaches X inspect a prior b x z ↔ ReflTransGen (Jump inspect (some b)) x z := by
  obtain ⟨v,h,t⟩ := starts (G := G) X a b x
  exact one_iff inspect X prior v t h z

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls
