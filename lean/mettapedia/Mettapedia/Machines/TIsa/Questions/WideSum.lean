module

public import Mettapedia.Machines.TIsa.Questions.SignedSum

/-!
# A wider implementation after a word overflow

The host representation accumulates positive and negative amounts
separately. There is no word bound on the difference. It accepts
every source continuation. The word image can be preferred at every
fresh entry without causing a change of answer at any finite cut.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Questions

open Mettapedia.Machines.ReadOnlyQuery


variable {S T Q V A : Type}

theorem uninterrupted (issue : T → Issue T Q V A) (service : Q → Option V)
    (ok : ∀ t, issue t ≠ .interrupt) (n : ℕ) (t : T) :
    (drive issue service n t).atCut.trial ≠ .interrupted := by
  induction n generalizing t with
  | zero => simp [drive,Phase.trial]
  | succ n ih =>
    cases h : issue t with
    | interrupt => exact (ok t h).elim
    | decline | answer => simp [drive,h,Phase.trial]
    | next x => simp only [drive,h,Visit.add]; exact ih x
    | ask q f =>
      cases response : (service q).bind f with
      | none => simp [drive,h,response,Phase.trial]
      | some x => simp only [drive,h,response,Visit.add]; exact ih x

namespace Sum

/-- Only the counter and two natural totals are retained. -/
inductive Wide where
  | openSum (count plus minus : ℕ)
  | empty

def wideState : Input → Wide
  | .missing => .empty
  | .more n a b => .openSum n (a.toNat + b.toNat) ((-a).toNat + (-b).toNat)

inductive Kept : Input → Wide → Prop
  | empty : Kept .missing .empty
  | more {a b : Int} {n p m : ℕ} (same : (p : Int) - m = a+b) :
      Kept (.more n a b) (.openSum n p m)

def wider : Wide → Issue Wide ℕ (Option Int) (Option Int)
  | .empty => .answer none
  | .openSum 0 p m => .answer (some ((p : Int) - m))
  | .openSum (n+1) p m => .ask n (fun v =>
    match v with
    | none => some .empty
    | some x => some (.openSum n (p+x.toNat) (m+(-x).toNat)))

theorem kept (s : Input) : Kept s (wideState s) := by
  cases s with
  | missing => exact .empty
  | more n a b => exact .more (by omega)

theorem wider_step (s : Input) (t : Wide) (ok : Kept s t) :
    Represents Kept (task s) (wider t) := by
  cases ok with
  | empty => exact .answer _
  | @more a b n p m same =>
    cases n with
    | zero =>
      rw [task,after,wider,same]
      exact .answer _
    | succ n =>
      apply Represents.ask
      intro v t installed
      cases v with
      | none => cases installed; exact .empty
      | some x => cases installed; exact .more (by omega)

def hosted (w : ℕ → Option Int) : Image task w Wide where
  enter := fun x => some (wideState x)
  issue := wider
  service := some ∘ w
  represents := Kept
  inputs := by rintro x _ h; cases h; exact kept x
  step := wider_step
  replies := fun _ _ h => (Option.some.inj h).symm

theorem always (w : ℕ → Option Int) (n : ℕ) (s : Input) :
    (hosted w).tryAt n s = .observed (run w (cut task n s)).answer := by
  have steps (t : Wide) : ∀ k, ∃ result,
      (drive wider (some ∘ w) k t).atCut.trial = .observed result := by
    intro k
    induction k generalizing t with
    | zero => exact ⟨_,rfl⟩
    | succ k ih =>
      cases t with
      | empty => exact ⟨_,rfl⟩
      | openSum count p m =>
        cases count with
        | zero => exact ⟨_,rfl⟩
        | succ count =>
          simp only [drive,wider,Function.comp_apply,Option.bind_some]
          cases w count <;> exact ih _
  obtain ⟨z,hz⟩ := steps (wideState s) n
  have ready := (hosted w).allowed n s
  change Allowed _ (drive wider (some ∘ w) n (wideState s)).atCut.trial at ready
  rw [hz] at ready
  change (drive wider (some ∘ w) n (wideState s)).atCut.trial = _
  rw [hz]
  cases ready
  rfl

theorem both (w : ℕ → Option Int) (n : ℕ) (s : Input) :
    ((narrow w).tryAt n s).otherwise ((hosted w).tryAt n s) =
      .observed (run w (cut task n s)).answer := by
  have ongoing (m : Cpu) : physical.issue m ≠ .interrupt := by
    simp only [Placement.issue,show physical.poll m = false from rfl, Bool.false_eq_true, ite_false]
    split
    · simp
    · rename_i v _
      cases v with
      | answer => simp [encode]
      | ask => simp [encode]
      | next => rw [encode]; split <;> simp
  have notStop : (narrow w).tryAt n s ≠ .interrupted := by
    unfold Image.tryAt
    split
    · nofun
    · exact uninterrupted _ _ ongoing _ _
  rw [always]
  have ok := (narrow w).allowed n s
  generalize (narrow w).tryAt n s = x at notStop ok ⊢
  cases ok <;> first | rfl | contradiction

end Sum

end Mettapedia.Machines.TIsa.Questions
