module

public import Mettapedia.Machines.ClosedArguments
public import Mettapedia.Machines.ConstraintPropagation

/-!
# Closed arguments with unrelated suspended goals

A successful bounded inspection rules out writes to open variables inside
the input. If none of the result positions is watched, the ordinary
binding service can publish the values in one batch. The table and its
entire ordered queue agree afterwards, including goals with several
watches and goals already waiting to be run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.ClosedCall

open Mettapedia.Machines.ClosedArguments

variable {V A G : Type*} [DecidableEq V]

def individual (s : TableState V A G) : List (V × A) → TableState V A G
  | [] => s
  | (x, a) :: rest => individual (s.bind x a) rest

def batch (s : TableState V A G) (writes : List (V × A)) : TableState V A G :=
  { s with value := writes.foldl (fun f pair => Function.update f pair.1 (some pair.2)) s.value }

theorem one (s : TableState V A G) (x : V) (a : A) (quiet : s.watching x = []) :
    s.bind x a = batch s [(x, a)] := by
  obtain ⟨index, queue⟩ := table_bind_unwatched s x a quiet
  unfold TableState.bind at index queue ⊢
  dsimp only at index queue
  simp only [batch, List.foldl_cons, List.foldl_nil, index, queue]

theorem unwatched (s : TableState V A G) (writes : List (V × A))
    (quiet : ∀ pair ∈ writes, s.watching pair.1 = []) :
    individual s writes = batch s writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨x, a⟩ := pair
    rw [individual, one s x a (quiet (x, a) (by simp))]
    exact ih _ (fun pair member => quiet pair (List.mem_cons_of_mem _ member))

/-- The possible targets of binding an argument or returning a result.
Private variables outside the published graph have no public write. -/
def Target (g : Graph V) (inputs outputs : List V) (x : V) : Prop :=
  x ∈ outputs ∨ (∃ i ∈ inputs, Path g i x ∧ g.bound x = false)

theorem closed_delivery (s : TableState V A G) (g : Graph V)
    (inputs outputs : List V) (cached : V → Bool) (fuel : Nat)
    (valid : ∀ v, cached v = true → Closed g v)
    (inspected : inspect g cached fuel inputs = true)
    (privateOutputs : ∀ x ∈ outputs, s.watching x = [])
    (writes : List (V × A)) (bounded : ∀ p ∈ writes, Target g inputs outputs p.1) :
    individual s writes = batch s writes := by
  apply unwatched
  intro p member
  rcases bounded p member with output | ⟨i, root, path, free⟩
  · exact privateOutputs _ output
  · have bound := inspect_sound g cached valid fuel inputs inspected i root _ path
    simp [bound] at free

def waiting : TableState Nat Nat Nat :=
  ⟨fun _ => none, [(7, [1, 2]), (7, [1]), (9, [8])], [0, 1], [2]⟩

theorem repeated_writes_unrelated :
    individual waiting [(4, 3), (4, 9), (6, 12)] = batch waiting [(4, 3), (4, 9), (6, 12)] := by
  apply unwatched
  intro pair h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem hidden_watch_matters :
    (individual waiting [(1, 4), (2, 5)]).woken = [2, 0, 1] ∧
    (batch waiting [(1, 4), (2, 5)]).woken = [2] := by decide

/-- Two independent observations are needed at a protected boundary.
A returned value may still have a visible retry. A declined run may
already have excluded every clause before the last. -/
inductive Demand
  | returned
  | declined

def observe (bits : Bool × Bool) : Demand → Bool
  | .returned => bits.1
  | .declined => bits.2

theorem distinct_observations {Summary : Type} (remember : Bool × Bool → Summary)
    (read : Summary → Demand → Bool)
    (adequate : ∀ bits d, read (remember bits) d = observe bits d) :
    Function.Injective remember := by
  intro x y same
  apply Prod.ext
  · exact (adequate x .returned).symm.trans (same ▸ adequate y .returned)
  · exact (adequate x .declined).symm.trans (same ▸ adequate y .declined)

theorem independent_lower_bound {Summary : Type} [Fintype Summary]
    (remember : Bool × Bool → Summary) (read : Summary → Demand → Bool)
    (adequate : ∀ bits d, read (remember bits) d = observe bits d) :
    4 ≤ Fintype.card Summary := by
  simpa using Fintype.card_le_of_injective remember (distinct_observations _ read adequate)

theorem shared_flag_loses_information :
    let joined := fun bits : Bool × Bool => bits.1 || bits.2
    joined (true, false) = joined (false, true) ∧
    observe (true, false) .returned ≠ observe (false, true) .returned ∧
    observe (true, false) .declined ≠ observe (false, true) .declined := by decide

end Mettapedia.Machines.ConstraintPropagation.ClosedCall
