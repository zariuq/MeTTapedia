module

public import Mettapedia.Machines.ConstraintPropagation.ClosedCall
public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Structural questions without constructing a substituted term

An inspection follows resolved edges in a single view. A positive
answer gives two facts. Every reachable label passed, and the walk
can be unfolded into a finite tree if every skipped subtree can.
Use the first fact for watches or groundness, the second for absence
of cycles. Failure of the inspection makes neither assertion.

The lower bound concerns a fixed set of exposed labels. Without
summaries or relations between those labels, all must be read on
every positive instance. A failing label admits a shorter witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReachableTests

open ClosedArguments ReadOnlyQuery ConstraintPropagation ConstraintPropagation.ClosedCall

variable {V A G : Type}

def edge (g : Graph V) (child parent : V) := child ∈ g.fields parent

theorem finite_walk (g : Graph V) (cached : V → Bool)
    (valid : ∀ v, cached v = true → Acc (edge g) v)
    (fuel : Nat) (xs : List V) (ok : inspect g cached fuel xs = true) :
    ∀ x ∈ xs, Acc (edge g) x := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons => simp [inspect] at ok
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [inspect] at ok
      split at ok
      next h => exact List.forall_mem_cons.mpr ⟨valid x h, ih xs ok⟩
      next =>
        have all := ih _ (Bool.and_eq_true_iff.mp ok).2
        simp only [List.mem_append, or_imp, forall_and] at all
        exact List.forall_mem_cons.mpr ⟨.intro x all.1,all.2⟩

theorem follow {g : Graph V} {x y z : V} (path : Path g x y)
    (last : z ∈ g.fields y) : Path g x z := by
  induction path with
  | here => exact .next last (.here _)
  | next h _ ih => exact .next h (ih last)

theorem no_return (g : Graph V) (x : V) (finite : Acc (edge g) x) :
    ∀ y ∈ g.fields x, ¬ Path g y x := by
  induction finite with
  | intro x _ ih =>
    intro y child path
    cases path with
    | here => exact ih _ child _ child (.here _)
    | next h tail => exact ih _ child _ h (follow tail child)

theorem no_cycle (g : Graph V) (cached : V → Bool)
    (valid : ∀ v, cached v = true → Acc (edge g) v)
    (fuel : Nat) (xs : List V) (ok : inspect g cached fuel xs = true)
    (root : V) (present : root ∈ xs) (v : V) (reach : Path g root v) :
    ∀ y ∈ g.fields v, ¬ Path g y v := by
  apply no_return
  have rootAcc := finite_walk g cached valid fuel xs ok root present
  clear present
  induction reach with
  | here => exact rootAcc
  | next h _ ih => exact ih (rootAcc.inv h)

variable [DecidableEq V]

/-- Every public write is to an inspected coordinate. Watches outside
that set can remain present throughout. The queue is part of the result. -/
theorem unrelated (s : TableState V A G) (cached : V → Bool)
    (fuel : Nat) (xs : List V)
    (g : Graph V) (labels : ∀ x, g.bound x = true → s.watching x = [])
    (valid : ∀ x, cached x = true → Closed g x)
    (ok : inspect g cached fuel xs = true)
    (writes : List (V × A))
    (reached : ∀ e ∈ writes, ∃ i ∈ xs, Path g i e.1) :
    individual s writes = batch s writes := by
  apply unwatched
  intro e mem
  obtain ⟨x,h,reach⟩ := reached e mem
  exact labels _ (inspect_sound g cached valid fuel xs ok x h _ reach)

def clear (keys : List V) (cells : V → Bool) : Bool := keys.all cells

theorem necessary (keys : List V) (q : Program V Bool Bool)
    (right : ∀ cells, (run cells q).answer = clear keys cells)
    (cells : V → Bool) (ok : clear keys cells = true) (v : V) (mem : v ∈ keys) :
    v ∈ (run cells q).reads.map Prod.fst := by
  apply must_read_changed _ q right cells v false
  rw [ok]
  intro yes
  have h := List.all_eq_true.mp yes v mem
  simp at h

theorem finite_labels_can_still_cycle :
    let loop : Graph Bool := ⟨fun _ => true, fun x => [!x]⟩
    Closed loop false ∧ ¬ Acc (edge loop) false := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  exact no_return _ _ h true (by decide) (.next (x := false) (by decide) (.here _))

theorem watch_outside :
    individual waiting [(6,9)] = batch waiting [(6,9)] := by
  let g : Graph Nat := ⟨fun v => v == 6, fun _ => []⟩
  apply unrelated waiting (fun _ => false) 1 [6] g
  · intro x h
    have eq : x = 6 := by simpa [g] using h
    subst x
    rfl
  · simp
  · decide
  · intro e he
    simp only [List.mem_singleton] at he
    subst e
    exact ⟨6,by simp,.here _⟩

end Mettapedia.Machines.ReachableTests
