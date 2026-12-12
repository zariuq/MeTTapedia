module

public import Mettapedia.Ethics.ContingentChoicePolicy
public import Mettapedia.GSLT.Dynamics.IndexedPolynomialProtocol

/-! # The indexed interaction protocol of contingent choices

On the information available to the agent, a command is a warranted
commitment or a viable question. Positions over a question are precisely
its possible visible replies. The next index is the remaining inquiry
budget and the posterior information cell. A committed result retains the
cell that licenses it. The environment supplies a reply; the resolver
selects a command. Both become part of the proof-relevant GSLT event.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.ChoiceInteraction
open Mettapedia.Ethics.ContingentChoice
open Mettapedia.GSLT.Dynamics.IndexedPolynomialProtocol
universe u
variable {W A Q B : Type u} [DecidableEq B]

inductive Stage (W A : Type u) where
  | deliberating (budget : ℕ) (cell : List W)
  | published (action : A) (residual : List W)

inductive Offer (p : Problem W A Q B) : Stage W A → Type u where
  | commit {n : ℕ} {c : List W} (a : A) (valid : a ∈ p.commitments c) : Offer p (.deliberating n c)
  | inquire {n : ℕ} {c : List W} (q : Q) (valid : q ∈ p.goodQuestions (p.solvable n) c) :
      Offer p (.deliberating (n+1) c)

variable (p : Problem W A Q B)

def Reply : {s : Stage W A} → Offer p s → Type u
  | _, .commit _ _ => PUnit
  | _, .inquire (c := c) q _ => {b : B // b ∈ p.replies c q}

def advance : {s : Stage W A} → (cmd : Offer p s) → Reply p cmd → Stage W A
  | _, .commit (c := c) a _, _ => .published a c
  | _, .inquire (n := n) (c := c) q _, b => .deliberating n (p.posterior c q b.val)

def protocol : ProtocolPolynomial (Stage W A) where
  Shape := fun _ s => Offer p s
  Position := Reply p
  next := advance p

def Viable : Stage W A → Prop
  | .deliberating n c => p.solvable n c = true
  | .published a c => a ∈ p.commitments c

def fuel : Stage W A → ℕ
  | .deliberating n _ => n+1
  | .published _ _ => 0

private theorem viable_ask {n : ℕ} {c : List W} {q : Q} (ok : q ∈ p.goodQuestions (p.solvable n) c) :
    (∃ w, w ∈ c) ∧ ∃ b, b ∈ p.replies c q := by
  cases c with
  | nil => simp [Problem.goodQuestions] at ok
  | cons w tail =>
    have inside : ∃ v, v ∈ w :: tail := ⟨w,List.mem_cons_self⟩
    have allowed := ((p.mem_goodQuestions inside).mp ok).2.1 w List.mem_cons_self
    have nonempty := (Bool.and_eq_true_iff.mp allowed).2
    have has : p.respond w q ≠ [] := fun h => by simp [h] at nonempty
    obtain ⟨⟨b,v⟩,resp⟩ := List.exists_mem_of_ne_nil _ has
    exact ⟨inside,b,p.mem_replies.mpr ⟨v,p.mem_posterior.mpr ⟨w,List.mem_cons_self,resp⟩⟩⟩

theorem step_preserves {s t : Stage W A} (step : (lts (protocol p)).Step s t) : Viable p t := by
  obtain ⟨move⟩ := step
  cases move with
  | fire cmd b =>
    change Viable p (advance p cmd b)
    cases cmd with
    | commit a ok => exact ok
    | inquire q ok => exact ((p.mem_goodQuestions (viable_ask p ok).1).mp ok).2.2 b.val b.property

theorem step_decreases {s t : Stage W A} (step : (lts (protocol p)).Step s t) : fuel t < fuel s := by
  obtain ⟨move⟩ := step
  cases move with
  | fire cmd b =>
    change fuel (advance p cmd b) < _
    cases cmd <;> simp [advance,fuel]

/-- At each live deliberation index, some real command-response event can
occur precisely when the original all-replies synthesis has a solution. -/
theorem progress_iff (n : ℕ) (c : List W) :
    (∃ t, (lts (protocol p)).Step (.deliberating n c) t) ↔ p.solvable n c = true := by
  rw [p.solvable_eq_nonempty]
  have menu : (!(p.firstMoves n c).isEmpty) = true ↔ ∃ x, x ∈ p.firstMoves n c := by
    cases p.firstMoves n c <;> simp
  rw [menu]
  constructor
  · rintro ⟨_,⟨move⟩⟩
    cases move with
    | fire cmd b =>
      cases cmd with
      | commit a ok => exact ⟨.commit a,by cases n <;> simp [Problem.firstMoves,ok]⟩
      | inquire q ok => exact ⟨.inquire q,by simp [Problem.firstMoves,ok]⟩
  · rintro ⟨move,member⟩
    cases move with
    | commit a =>
      have valid : a ∈ p.commitments c := by cases n <;> simpa [Problem.firstMoves] using member
      exact ⟨_,⟨Move.fire (protocol := protocol p) (source := .deliberating n c) (Offer.commit a valid) PUnit.unit⟩⟩
    | inquire q =>
      cases n with
      | zero => simp [Problem.firstMoves] at member
      | succ n =>
        have ok : q ∈ p.goodQuestions (p.solvable n) c := by simpa [Problem.firstMoves] using member
        obtain ⟨b,observed⟩ := (viable_ask p ok).2
        exact ⟨_,⟨Move.fire (protocol := protocol p) (source := .deliberating (n+1) c) (Offer.inquire q ok) ⟨b,observed⟩⟩⟩

/-- A viable terminal state carries an actual warranted publication. -/
theorem terminal_publication {s : Stage W A} (safe : Viable p s) (ended : ¬∃ t, (lts (protocol p)).Step s t) :
    ∃ a c, s = .published a c ∧ a ∈ p.commitments c := by
  cases s with
  | published a c => exact ⟨a,c,rfl,safe⟩
  | deliberating n c => exact (ended ((progress_iff p n c).mpr safe)).elim

end Mettapedia.CognitiveArchitecture.ChoiceInteraction
