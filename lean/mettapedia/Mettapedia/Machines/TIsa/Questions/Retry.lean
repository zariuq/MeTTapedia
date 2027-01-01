module

public import Mettapedia.Machines.TIsa.Questions.Images
public import Mettapedia.Machines.ForeignCall.Restart

/-!
# The boundary between an attempt and a committed answer

An image may keep private partial results and ask several questions
before it declines. Its private ticks do not deliver effects or publish
answers. This is precisely where a retry is licensed. Once a reply has
been delivered, the ordinary continuation must resume instead.

The result includes the order and multiplicity of the preexisting
transcript. Replaying a read-only query still requires a stable view
of those reads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Questions

open Mettapedia.Machines.ReadOnlyQuery


open Mettapedia.Machines.ForeignCall

variable {Q V A T W E : Type}

/-- While an attempt is private, even a completed answer belongs to
the pending task. Delivery is a separate action. -/
def privateTick (issue : T → Issue T Q V A) (service : Q → Option V)
    (w : W) (p : Phase T Q V A) : Pulse A W E (Phase T Q V A) :=
  .next w [] [tick issue service p]

theorem session_slice (issue : T → Issue T Q V A) (service : Q → Option V)
    (w : W) (history : List (Item A E)) (n : ℕ) (p : Phase T Q V A) :
    Session.run (privateTick issue service) n ⟨w,[p],history⟩ =
      ⟨w,[slice issue service n p],history⟩ := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Session.run, Session.step, privateTick, Session.takeStep, List.map_nil,
      List.append_nil, slice]
    exact ih _

/-- At every such cut, discarding the private queue and reinstating
the original one gives the exact original session. -/
theorem rollback (issue : T → Issue T Q V A) (service : Q → Option V)
    (w : W) (history : List (Item A E)) (n : ℕ) (p : Phase T Q V A) :
    let original : Session A W E (Phase T Q V A) := ⟨w,[p],history⟩
    Session.restart original (Session.run (privateTick issue service) n original) = original := by
  dsimp only
  rw [session_slice]
  rfl

/-- Even one leaked event makes reinstating the initial work and
repeating the prefix distinguishable. This uses the general session
law, so an effect or an error is as relevant as an early answer. -/
theorem published {step : W → T → Pulse A W E T}
    {origin : Session A W E T} {n : ℕ} {item : Item A E} {xs : List (Item A E)}
    (same : (Session.run step n origin).world = origin.world)
    (delivered : (Session.run step n origin).history = origin.history ++ item :: xs) :
    Session.run step n (Session.restart origin (Session.run step n origin)) ≠
      Session.run step n origin := by
  intro replay
  have eq := (Session.restart_iff step n origin same).mp replay
  rw [delivered] at eq
  have len := congrArg List.length eq
  simp at len

/-- An arithmetic program can be abandoned after a stopped read with
no public change even when it spent nearly the whole grant. -/
theorem exact_ticks (issue : T → Issue T Q V A) (service : Q → Option V)
    (w : W) (history : List (Item A E)) (n : ℕ) (t : T) :
    let v := drive issue service n t
    v.turns + v.calls ≤ 2*n ∧
      Session.run (privateTick issue service) (v.turns + v.calls) ⟨w,[.executing t],history⟩ =
        ⟨w,[v.atCut],history⟩ := by
  obtain ⟨le,small,run⟩ := drive_cost issue service n t
  dsimp only
  rw [session_slice,run]
  exact ⟨by omega,rfl⟩

namespace Image

variable {S U : Type} {source : S → Turn S Q V A} {world : Q → V}

def cost (im : Image source world T) (n : ℕ) (s : S) : ℕ :=
  match im.enter s with
  | none => 0
  | some t =>
    let v := drive im.issue im.service n t
    v.turns + v.calls

theorem cost_bound (im : Image source world T) (n : ℕ) (s : S) : im.cost n s ≤ 2*n := by
  unfold cost
  split
  · exact Nat.zero_le _
  · rename_i t _
    obtain ⟨one,two,_⟩ := drive_cost im.issue im.service n t
    dsimp only
    omega

/-- The accounting is in private turns and host exchanges. It does
not estimate the machine instructions or the cost of each query. -/
def attempts (first : Image source world T) (second : Image source world U)
    (n : ℕ) (s : S) : ℕ :=
  first.cost n s + match first.tryAt n s with
    | .declined => second.cost n s
    | _ => 0

theorem attempt_cost (first : Image source world T) (second : Image source world U)
    (n : ℕ) (s : S) :
    attempts first second n s ≤ 4*n ∧
      (first.tryAt n s ≠ .declined → attempts first second n s ≤ 2*n) := by
  have a := first.cost_bound n s
  have b := second.cost_bound n s
  unfold attempts
  cases first.tryAt n s <;> simp <;> omega

/-- The two implementations and any fresh ordinary fallback give the
same completed answers on all finite observations. No termination of
the source program is assumed. -/
theorem answers_iff (first : Image source world T) (second : Image source world U)
    (s : S) (a : A) (live : ∀ n, route first second world n s ≠ .interrupted) :
    (∃ n, (run world (cut source n s)).answer = some a) ↔
      ∃ n, route first second world n s = .observed (some a) := by
  simp only [fun n => same_world first second n s (live n), Trial.observed.injEq]

end Image

end Mettapedia.Machines.TIsa.Questions
