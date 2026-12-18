module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

/-!
# Translating replay evidence

Two readers can represent a rule use differently. A translation of
these uses preserves execution if the readers recover the same body,
agree on the tests, and compare stored questions in the same way.
This also preserves the entire continuation at every prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

open CallReturn

variable {Q V T I J K L : Type}
  {P : Program Q V T I} {S : Program Q V T J}

structure Translation (first : Reader P K) (second : Reader S L) where
  transfer : K → L
  clause : ∀ q k, (second.clause q (transfer k)).map Prod.snd = (first.clause q k).map Prod.snd
  tests : second.test = first.test
  questions : second.sameRequest = first.sameRequest

namespace Translation

variable {first : Reader P K} {second : Reader S L} (t : Translation first second)

def move : Move Q V K → Move Q V L
  | .enter k => .enter (t.transfer k)
  | .test => .test
  | .push q => .push q
  | .yield v => .yield v
  | .pop v => .pop v
  | .cite n q v => .cite n q v

variable [DecidableEq Q] [DecidableEq V]

theorem next (book : Results Q V) (before : State Q V T) (m : Move Q V K) :
    step second book before (t.move m) = step first book before m := by
  obtain ⟨focus,stack⟩ := before
  cases focus with
  | call q =>
    cases m with
    | enter k =>
      have same := t.clause q k
      cases a : first.clause q k <;> cases b : second.clause q (t.transfer k) <;>
        simp [step,move,a,b] at same ⊢
      exact same
    | _ => simp [step,move,t.questions]
  | run b =>
    cases b <;> cases m <;> simp [step,move,t.tests,t.questions]
  | returned v => cases stack <;> cases m <;> simp [step,move]

theorem run (book : Results Q V)
    (charge : Work Q V T L) (moves : List (Move Q V K)) (before : State Q V T) :
    replay second book charge (moves.map t.move) before =
      replay first book (fun s m => charge s (t.move m)) moves before := by
  induction moves generalizing before with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons,replay,t.next,ih]

end Translation

end Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay.Translation.run
