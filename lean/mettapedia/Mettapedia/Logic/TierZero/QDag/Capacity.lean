module

public import Mettapedia.Logic.TierZero.QDag.Storage

/-!
# Exact storage demand of a schedule

The mathematics counts references, not bytes of their referents. Peaks are
per sort and include the initial state. The summary commutes with arbitrary
relabeling, including forgetting the distinction between a theorem and a
failed result. A missing operand is a structural failure at both levels.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag

inductive Action (S α : Type) where
  | input (p : Port S)
  | output (t : Target S) (a : α)

structure Summary (S α : Type) where
  final : Store S α
  stackPeak : S → Nat
  livePeak : S → Nat

variable {S α β : Type}

def Summary.map (f : α → β) (z : Summary S α) : Summary S β :=
  { z with final := z.final.map f }

def Summary.prepend (m : Store S α) (z : Summary S α) : Summary S α :=
  { z with stackPeak := fun s => max (m.depth s) (z.stackPeak s)
           livePeak := fun s => max (Bank.live (m.bank s)) (z.livePeak s) }

def Action.map (f : α → β) : Action S α → Action S β
  | .input p => .input p
  | .output t a => .output t (f a)

variable [DecidableEq S]

def Action.step (m : Store S α) : Action S α → Option (Store S α)
  | .input p => (m.read p).map Prod.snd
  | .output t a => some (m.write t a)

theorem Action.step_map (m : Store S α) (a : Action S α) (f : α → β) :
    (a.map f).step (m.map f) = (a.step m).map (Store.map f) := by
  cases a with
  | input p => simp [map, step, Store.read_map, Function.comp_def]
  | output t x => simp [map, step, Store.write_map]

theorem Store.read_width {m n : Store S α} {x : α} {p : Port S}
    (h : m.read p = some (x,n)) (s : S) : n.width s = m.width s := by
  rcases p with ⟨t,a⟩
  cases a with
  | pop =>
    simp only [read] at h
    split at h
    · contradiction
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
  | borrow | keep _ | take _ =>
    simp [read] at h
    obtain ⟨_, _, _, rfl⟩ := h
    all_goals first | rfl | (by_cases eq : s = t <;> simp [width, setBank, Bank.release, eq])

theorem Action.width_step {m n : Store S α} {a : Action S α}
    (h : a.step m = some n) (s : S) :
    n.width s = max (m.width s) (Bank.live (n.bank s)) := by
  cases a with
  | input p =>
    simp [step] at h
    obtain ⟨x, h⟩ := h
    have e := Store.read_width h s
    rw [← e]
    exact (Nat.max_eq_left (Bank.live_le _)).symm
  | output t x =>
    obtain ⟨t,d⟩ := t
    cases d <;> simp only [step, Store.write, Option.some.injEq] at h <;> subst n
    · exact (Nat.max_eq_left (Bank.live_le _)).symm
    · by_cases eq : s = t
      · subst s
        simp [Store.width, Store.setBank, Bank.width_save]
      · simp [Store.width, Store.setBank, eq, Nat.max_eq_left (Bank.live_le _)]
    · exact (Nat.max_eq_left (Bank.live_le _)).symm

def summarize (m : Store S α) : List (Action S α) → Option (Summary S α)
  | [] => some ⟨m, m.depth, fun s => Bank.live (m.bank s)⟩
  | a :: as => do
    let n ← a.step m
    let z ← summarize n as
    return z.prepend m

theorem summarize_map (m : Store S α) (as : List (Action S α)) (f : α → β) :
    summarize (m.map f) (as.map (Action.map f)) =
      (summarize m as).map (Summary.map f) := by
  induction as generalizing m with
  | nil =>
    simp [summarize, Summary.map, show (m.map f).depth = m.depth from
      funext (Store.depth_map f m)]
  | cons a as ih =>
    simp only [List.map_cons, summarize, Action.step_map]
    cases a.step m with
    | none => rfl
    | some n =>
      simp [ih]
      cases summarize n as <;> simp [Summary.map, Summary.prepend]

/-- Every realization has the same exact peaks, address occupancy,
and underflow behavior as the run with one token for each output. -/
theorem static_exact (m : Store S α) (as : List (Action S α)) (shape : Summary S Unit) :
    summarize m.shape (as.map (Action.map fun _ => ())) = some shape ↔
      ∃ z, summarize m as = some z ∧ z.final.shape = shape.final ∧
        z.stackPeak = shape.stackPeak ∧ z.livePeak = shape.livePeak := by
  rw [Store.shape, summarize_map]
  cases shape
  simp [Summary.map, Store.shape]

theorem Summary.ge_initial {m : Store S α} {as : List (Action S α)} {z}
    (ok : summarize m as = some z) (s : S) :
    Bank.live (m.bank s) ≤ z.livePeak s := by
  cases as with
  | nil => simp [summarize] at ok; subst z; exact Nat.le_refl _
  | cons a as =>
    simp [summarize, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    exact Nat.le_max_left _ _

/-- Starting from empty, the width of the bank at the end equals the
largest number of simultaneously occupied slots, even after releases. -/
theorem high_water {m : Store S α} {as : List (Action S α)} {z}
    (ok : summarize m as = some z) (s : S) :
    z.final.width s = max (m.width s) (z.livePeak s) := by
  induction as generalizing m z with
  | nil =>
    simp [summarize] at ok
    subst z
    exact (Nat.max_eq_left (Bank.live_le _)).symm
  | cons a as ih =>
    simp [summarize, Option.bind_eq_some_iff] at ok
    obtain ⟨n,step,u,rest,rfl⟩ := ok
    simp only [Summary.prepend, ih rest, Action.width_step step]
    have h := Summary.ge_initial rest s
    have l : Bank.live (m.bank s) ≤ m.width s := Bank.live_le _
    omega

theorem empty_high_water {as : List (Action S α)} {z}
    (ok : summarize Store.empty as = some z) (s : S) :
    z.final.width s = z.livePeak s := by
  simpa [Store.width, Store.empty] using high_water ok s

end Mettapedia.Logic.TierZero.QDag
