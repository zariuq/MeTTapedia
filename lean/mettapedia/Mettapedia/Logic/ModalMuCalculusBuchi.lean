module

public import Mettapedia.Logic.ModalQuantaleSemantics
public import Mettapedia.Logic.Arithmetic.BuchiAutomaton
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTMuCalculusBoundary

/-!
# Existential Büchi recurrence in the modal μ-calculus

The formula `ν Z. μ Y. ((F ∧ ◇ Z) ∨ ◇ Y)` holds exactly when an infinite
path visits `F` beyond every finite prefix.  The free variable supplies `F`;
both bound variables occur positively.  All modalities here follow outgoing
transitions.  In particular this is neither the OSLF incoming right adjoint
nor an assertion about every nondeterministic path.

The least fixed point supplies a finite route to the next accepting
visit with a winning successor. Following one such route at a time
constructs an infinite path even when there is no uniform length bound.
Conversely, an accepting path gives a postfixed set by backwards
induction from its next accepting visit.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ModalMuCalculus

open Mettapedia.Logic.ModalQuantaleSemantics.Boolean
open Mettapedia.GSLT.LanguageDef.CertificateGSLT

universe u v

namespace Formula

/-- Existential infinite recurrence of the free observation at index zero. -/
def buchi {Act : Type v} (action : Act) : Formula Act 1 :=
  .nu (.mu (.disj
    (.conj (.var 2) (.diamond action (.var 1)))
    (.diamond action (.var 0))))

theorem buchi_positive {Act : Type v} (action : Act) :
    MuCalculusBoundary.fixedPointsPositive (buchi action) = true := rfl

end Formula

private def returnBody {Act : Type v} (action : Act) : Formula Act 3 :=
  .disj (.conj (.var 2) (.diamond action (.var 1)))
    (.diamond action (.var 0))

/-- Infinite recurrence along some outgoing path of one chosen action. -/
def BuchiPath {S : Type u} {Act : Type v} (lts : LTS S Act)
    (action : Act) (accepting : Set S) (root : S) : Prop :=
  ∃ path : Nat → S, path 0 = root ∧
    (∀ index, lts.trans (path index) action (path (index + 1))) ∧
    ∀ lower, ∃ visit, lower ≤ visit ∧ path visit ∈ accepting

private theorem buchi_unfold {S : Type u} {Act : Type v}
    (lts : LTS S Act) (action : Act) (accepting : Set S) (state : S) :
    satisfies lts (fun _ => accepting) (Formula.buchi action) state ↔
      satisfies lts
        (Env.extend ((fun _ => accepting) : Env S 1)
          (sat lts (fun _ => accepting) (Formula.buchi action)))
        (.mu (returnBody action)) state :=
  satisfies_nu_unfold_iff lts (fun _ => accepting)
    (.mu (returnBody action)) rfl state

private theorem path_satisfies_buchi {S : Type u} {Act : Type v}
    (lts : LTS S Act) (action : Act) (accepting : Set S) (root : S)
    (pathExists : BuchiPath lts action accepting root) :
    satisfies lts (fun _ => accepting) (Formula.buchi action) root := by
  obtain ⟨path, starts, edges, recurring⟩ := pathExists
  refine ⟨Set.range path, ⟨0, starts⟩, ?_⟩
  rintro _ ⟨index, rfl⟩ candidate preFixed
  obtain ⟨visit, after, accepted⟩ := recurring index
  have atVisit : path visit ∈ candidate := by
    apply preFixed (path visit)
    left
    refine ⟨accepted, path (visit + 1), edges visit, ?_⟩
    exact ⟨visit + 1, rfl⟩
  exact Nat.decreasingInduction (motive := fun i _ => path i ∈ candidate)
    (fun i _ rest => preFixed _ (Or.inr ⟨path (i + 1), edges i, rest⟩))
    atVisit after

private theorem buchi_has_path {S : Type u} {Act : Type v}
    (lts : LTS S Act) (action : Act) (accepting : Set S) (root : S)
    (satisfied : satisfies lts (fun _ => accepting) (Formula.buchi action) root) :
    BuchiPath lts action accepting root := by
  classical
  let winning := sat lts (fun _ => accepting) (Formula.buchi action)
  -- A visit counts only if it has a successor in the greatest fixed point.
  let visit := fun s => s ∈ accepting ∧ ∃ t, lts.trans s action t ∧ t ∈ winning
  let reaches : ℕ → S → Prop := Nat.rec visit
    (fun _ prior s => ∃ t, lts.trans s action t ∧ prior t)
  have finite : ∀ s ∈ winning, ∃ d, reaches d s := by
    intro s win
    apply (buchi_unfold lts action accepting s).mp win {x | ∃ d, reaches d x}
    intro x h
    rcases h with hit | ⟨y, step, d, rest⟩
    · exact ⟨0, hit⟩
    · exact ⟨d + 1, y, step, rest⟩
  -- Follow one finite witness to its end before choosing the next one.
  let State := {p : S × ℕ // reaches p.2 p.1}
  have advance (p : State) : ∃ q : State, lts.trans p.val.1 action q.val.1 ∧
      (p.val.1 ∈ accepting ∨ q.val.2 < p.val.2) := by
    rcases p with ⟨⟨s, _ | d⟩, h⟩
    · obtain ⟨accepted, t, step, win⟩ := show visit s from h
      obtain ⟨n, reach⟩ := finite t win
      exact ⟨⟨(t, n), reach⟩, step, .inl accepted⟩
    · obtain ⟨t, step, rest⟩ := show ∃ t, lts.trans s action t ∧ reaches d t from h
      exact ⟨⟨(t, d), rest⟩, step, .inr (Nat.lt_succ_self d)⟩
  obtain ⟨d, first⟩ := finite root satisfied
  let path : ℕ → State := Nat.rec ⟨(root, d), first⟩ (fun _ p => (advance p).choose)
  refine ⟨fun i => (path i).val.1, rfl, fun i => (advance (path i)).choose_spec.1, ?_⟩
  intro lower
  -- Every suffix attains a least remaining distance. It cannot decrease there.
  have nonempty : ∃ n, ∃ i ≥ lower, (path i).val.2 = n := ⟨_, lower, le_rfl, rfl⟩
  obtain ⟨i, after, minimal⟩ := Nat.find_spec nonempty
  refine ⟨i, after, ?_⟩
  rcases (advance (path i)).choose_spec.2 with hit | smaller
  · exact hit
  · exact False.elim (Nat.find_min nonempty (minimal ▸ smaller) ⟨i + 1, by omega, rfl⟩)

/-- Exact existential Büchi semantics, including infinitely branching systems. -/
theorem satisfies_buchi_iff_path {S : Type u} {Act : Type v}
    (lts : LTS S Act) (action : Act) (accepting : Set S) (root : S) :
    satisfies lts (fun _ => accepting) (Formula.buchi action) root ↔
      BuchiPath lts action accepting root :=
  ⟨buchi_has_path lts action accepting root,
    path_satisfies_buchi lts action accepting root⟩

namespace Buchi

open Mettapedia.Logic.Arithmetic.BuchiAutomaton

/-- Read an automaton's independently declared labelled transitions as an LTS. -/
def nbaLTS {S Act : Type} (automaton : NBA Act S) : LTS S Act where
  trans source action target := automaton.step source action target = true
  final := {state | automaton.accept state = true}

/-- Restrict only the initial-state predicate to the queried root. -/
def atRoot {S Act : Type} [DecidableEq S] (automaton : NBA Act S)
    (root : S) : NBA Act S :=
  { automaton with start := fun state => decide (state = root) }

/-- A native Büchi query at one root is acceptance by the automaton with that
root selected.  A unit alphabet quantifies over outgoing graph paths without
imposing an external word schedule. -/
theorem satisfies_buchi_iff_accepts {S : Type} [DecidableEq S]
    (automaton : NBA Unit S) (root : S) :
    satisfies (nbaLTS automaton)
        (fun _ => {state | automaton.accept state = true})
        (Formula.buchi ()) root ↔
      Accepts (atRoot automaton root) (fun _ => ()) := by
  rw [satisfies_buchi_iff_path]
  constructor
  · rintro ⟨path, starts, edges, recurring⟩
    exact ⟨path, decide_eq_true starts, edges, recurring⟩
  · rintro ⟨path, starts, edges, recurring⟩
    exact ⟨path, of_decide_eq_true starts, edges, recurring⟩

/-- The original initial-state predicate is retained when asking whether any
admitted root has an accepting infinite path. -/
theorem accepts_iff_exists_satisfies_buchi {S : Type}
    (automaton : NBA Unit S) :
    Accepts automaton (fun _ => ()) ↔
      ∃ root, automaton.start root = true ∧
        satisfies (nbaLTS automaton)
          (fun _ => {state | automaton.accept state = true})
          (Formula.buchi ()) root := by
  constructor
  · rintro ⟨path, starts, edges, recurring⟩
    refine ⟨path 0, starts, (satisfies_buchi_iff_path _ _ _ _).mpr ?_⟩
    exact ⟨path, rfl, edges, recurring⟩
  · rintro ⟨root, starts, satisfied⟩
    obtain ⟨path, pathStarts, edges, recurring⟩ :=
      (satisfies_buchi_iff_path _ _ _ _).mp satisfied
    exact ⟨path, pathStarts.symm ▸ starts, edges, recurring⟩

/-- Reuse the independently proved finite Büchi emptiness checker. -/
theorem decideNonempty_iff_buchi {S : Type} [Fintype S] [DecidableEq S]
    [Enumerable S] (automaton : NBA Unit S) (root : S) :
    decideNonempty (atRoot automaton root) = true ↔
      satisfies (nbaLTS automaton)
        (fun _ => {state | automaton.accept state = true})
        (Formula.buchi ()) root := by
  rw [decideNonempty_iff, satisfies_buchi_iff_accepts]
  constructor
  · rintro ⟨word, accepted⟩
    simpa only [Subsingleton.elim word (fun _ : Nat => ())] using accepted
  · intro accepted
    exact ⟨_, accepted⟩

/-- A finite native Büchi query has exactly the positive evidence checked by
the existing retained lasso machine.  Refusing one supplied lasso does not
refute the query. -/
theorem buchi_iff_lassoChecker {S : Type} [Fintype S] [DecidableEq S]
    (automaton : NBA Unit S) (root : S) :
    satisfies (nbaLTS automaton)
        (fun _ => {state | automaton.accept state = true})
        (Formula.buchi ()) root ↔
      ∃ certificate,
        (lassoChecker.run (lassoBudget certificate.stem certificate.loop)
          (Lasso.checkpoint (atRoot automaton root) certificate)).2 =
            .finished true := by
  rw [← accepts_iff_lassoChecker, satisfies_buchi_iff_accepts]
  constructor
  · intro accepted
    exact ⟨_, accepted⟩
  · rintro ⟨word, accepted⟩
    simpa only [Subsingleton.elim word (fun _ : Nat => ())] using accepted

namespace Controls

/-- Acceptance at a deadlock supplies no infinite path. -/
def acceptingTerminal : NBA Unit Unit where
  step _ _ _ := false
  start _ := true
  accept _ := true

theorem accepting_terminal_not_buchi :
    ¬ satisfies (nbaLTS acceptingTerminal) (fun _ => Set.univ)
      (Formula.buchi ()) () := by
  rw [satisfies_buchi_iff_path]
  rintro ⟨path, _starts, edges, _recurring⟩
  have impossible := edges 0
  change false = true at impossible
  cases impossible

/-- `AG EF True` is true at a deadlock, separating it from infinite recurrence. -/
theorem accepting_terminal_agef :
    satisfies (nbaLTS acceptingTerminal) Env.empty
      (Formula.alwaysEventually () .tt) () := by
  refine ⟨Set.univ, Set.mem_univ (), ?_⟩
  intro state _
  constructor
  · intro candidate preFixed
    exact preFixed state (Or.inl trivial)
  · intro target edge
    change false = true at edge
    cases edge

/-- Repeated visits on a genuine loop satisfy the same formula. -/
theorem accepting_loop_buchi :
    satisfies (nbaLTS ({ acceptingTerminal with step := fun _ _ _ => true }))
      (fun _ => Set.univ) (Formula.buchi ()) () := by
  apply (satisfies_buchi_iff_path _ _ _ _).mpr
  exact ⟨fun _ => (), rfl, fun _ => rfl, fun lower => ⟨lower, le_rfl, trivial⟩⟩

/-- A strictly increasing run can revisit a predicate without repeating a state. -/
theorem every_other :
    satisfies (⟨fun (n : ℕ) (_ : Unit) m => m = n + 1, Set.univ⟩ : LTS ℕ Unit)
      (fun _ => {n | n % 2 = 0}) (Formula.buchi ()) 0 := by
  apply (satisfies_buchi_iff_path _ _ _ _).mpr
  exact ⟨id, rfl, fun _ => rfl, fun n => ⟨2 * n, by omega, by change 2 * n % 2 = 0; omega⟩⟩

/-- At the root choose an arbitrary positive number. Count down to one,
which has no successor. Every state accepts. -/
def countdown : LTS ℕ Unit where
  trans n _ m := 0 < m ∧ (n = 0 ∨ m + 1 = n)

theorem all_finite_lengths (n : ℕ) :
    ∃ run : ℕ → ℕ, run 0 = 0 ∧ ∀ i < n, countdown.trans (run i) () (run (i + 1)) := by
  refine ⟨fun i => if i = 0 then 0 else n + 2 - i, rfl, ?_⟩
  intro i hi
  cases i with
  | zero => exact ⟨by change 0 < n + 2 - 1; omega, .inl rfl⟩
  | succ i =>
    change 0 < n + 2 - (i + 1 + 1) ∧ (n + 2 - (i + 1) = 0 ∨ n + 2 - (i + 1 + 1) + 1 = n + 2 - (i + 1))
    omega

theorem no_recurrent_countdown :
    ¬ satisfies countdown (fun _ => Set.univ) (Formula.buchi ()) 0 := by
  rw [satisfies_buchi_iff_path]
  rintro ⟨run, _, edges, _⟩
  have bound (i : ℕ) : run (i + 1) + i = run 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have pos := (edges i).1
      have step := (edges (i + 1)).2
      omega
  have := bound (run 1 + 1)
  omega

end Controls

end Buchi

end Mettapedia.Logic.ModalMuCalculus
