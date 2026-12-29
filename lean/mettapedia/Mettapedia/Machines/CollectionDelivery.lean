module

public import Mathlib.Data.List.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Delivering one ordered group

The general grouping operation restores records in reverse order and
places their results back into occurrence order. When there is one
unsorted group, no joint key and no pending goals, its original sequence
can supply the output directly. Restoring a record may allocate fresh
names. Its state transition need not commute with the next one.

The second part counts the returned spine as well as the storage that
it retains. It bounds the collection threshold between two collections.
It makes no assumption about the operating system's resident page count.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CollectionDelivery

variable {Row Answer State Error : Type*}

abbrev Restore (Row Answer State Error : Type*) :=
  State → Row → Except Error (State × Answer)

/-- Visit a prepared group in the order of its slots. -/
def visit (restore : Restore Row Answer State Error) :
    State → List Row → Except Error (State × List Answer)
  | s, [] => .ok (s, [])
  | s, x :: xs => do
    let (t,y) ← restore s x
    let (u,ys) ← visit restore t xs
    return (u,y::ys)

/-- Traverse the original records from the end. An earlier source position
gets its restored value after all the later positions have been visited. -/
def direct (restore : Restore Row Answer State Error) (s : State) :
    List Row → Except Error (State × List Answer)
  | [] => .ok (s, [])
  | x :: xs => do
    let (t,ys) ← direct restore s xs
    let (u,y) ← restore t x
    return (u,y::ys)

theorem visit_append (restore : Restore Row Answer State Error)
    (s : State) (xs ys : List Row) :
    visit restore s (xs ++ ys) =
      (do let (t,as) ← visit restore s xs
          let (u,bs) ← visit restore t ys
          return (u,as ++ bs)) := by
  induction xs generalizing s with
  | nil =>
    cases h : visit restore s ys <;> simp [visit,h,bind,Except.bind,pure,Except.pure]
  | cons x xs ih =>
    cases h : restore s x with
    | error err => simp [visit,h,bind,Except.bind]
    | ok pair =>
      obtain ⟨t,a⟩ := pair
      cases h' : visit restore t xs with
      | error err => simp [visit,h,ih,h',bind,Except.bind]
      | ok pair =>
        obtain ⟨u,as⟩ := pair
        cases h'' : visit restore u ys <;>
          simp [visit,h,ih,h',h'',bind,Except.bind,pure,Except.pure]

/-- Result, order, allocation state and the first exception agree. -/
theorem direct_exact (restore : Restore Row Answer State Error) (s : State) (xs : List Row) :
    direct restore s xs =
      (do let (t,ys) ← visit restore s xs.reverse
          return (t,ys.reverse)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [direct, ih, List.reverse_cons, visit_append]
    cases h : visit restore s xs.reverse with
    | error e => rfl
    | ok pair =>
      obtain ⟨t,ys⟩ := pair
      cases h' : restore t x <;> simp [visit,h',bind,Except.bind,pure,Except.pure]

def deliver {Out : Type*} (cons : Answer → Out → Out) (tail : Out) :
    Except Error (State × List Answer) → Except Error (State × Out)
  | .error e => .error e
  | .ok (s,ys) => .ok (s,ys.foldr cons tail)

/-- A supplied tail, including an open one, is kept as a parameter. -/
theorem with_tail {Out : Type*} (restore : Restore Row Answer State Error)
    (cons : Answer → Out → Out) (tail : Out) (s : State) (xs : List Row) :
    deliver cons tail (direct restore s xs) =
    match visit restore s xs.reverse with
    | .error e => .error e
    | .ok (t,zs) => .ok (t,zs.reverse.foldr cons tail) := by
  rw [direct_exact]
  cases visit restore s xs.reverse <;> rfl

def fresh (next : Nat) (x : Nat) : Except Nat (Nat × (Nat × Nat)) :=
  .ok (next + 1,(x,next))

theorem duplicate_rows :
    direct fresh 0 [7,7] = .ok (2,[(7,1),(7,0)]) ∧
    direct fresh 0 [7,7] ≠ visit fresh 0 [7,7] := by
  simp [direct, visit, fresh, bind, Except.bind, pure, Except.pure]

theorem last_failure_first :
    direct (fun _ x : Nat => (.error x : Except Nat (Nat × Nat))) 0 [1,2] =
      .error 2 := by rfl

/-- Each return requests a threshold relative to the same base. -/
def raiseTo (base limit previous : Nat) (bytes : Nat) : Nat :=
  max previous (min limit (base + 2 * bytes))

theorem largest_return (base limit previous : Nat) (xs : List Nat) :
    xs.foldl (raiseTo base limit) previous =
      max previous (xs.foldl (raiseTo base limit) 0) := by
  induction xs generalizing previous with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (raiseTo base limit 0 x)]
    unfold raiseTo
    omega

theorem headroom_bound (base limit largest previous : Nat) (xs : List Nat)
    (bounded : ∀ x ∈ xs, x ≤ largest) :
    xs.foldl (raiseTo base limit) previous ≤
      max previous (min limit (base + 2 * largest)) := by
  induction xs generalizing previous with
  | nil => exact Nat.le_max_left _ _
  | cons x xs ih =>
    rw [List.foldl_cons]
    have first := bounded x (by simp)
    have tail := ih (raiseTo base limit previous x) (fun y hy =>
      bounded y (List.mem_cons_of_mem _ hy))
    apply Nat.le_trans tail
    unfold raiseTo
    omega

theorem saturate_before_cap (base limit cap records spine : Nat) (within : limit ≤ cap) :
    min limit (min cap (base + min cap (2 * min cap (records + spine)))) =
    min limit (base + 2 * (records + spine)) := by
  omega

theorem missing_spine :
    raiseTo 10 1000 10 8 < 8 + 24 ∧ 8 + 24 ≤ raiseTo 10 1000 10 (8 + 24) := by
  decide

/-! A freshly delivered list can feed a second producer, for example
a filter of the characters of a text. Both lists can be live at once.
The charge below covers just the deliveries. Other work has to fit in
the original budget or cause a collection in the usual way. -/

theorem two_returns (base limit previous first second : Nat) :
    raiseTo base limit (raiseTo base limit previous first) second =
      raiseTo base limit previous (max first second) := by
  unfold raiseTo
  omega

/-- The least threshold that covers every consumer of at most the
input size, retaining the old floor and respecting a binding limit. -/
theorem least_room_for_one_consumer (base limit previous bytes bound : Nat) :
    raiseTo base limit previous bytes ≤ bound ↔
      previous ≤ bound ∧
      ∀ live ≤ base, ∀ made ≤ bytes, min limit (live + bytes + made) ≤ bound := by
  unfold raiseTo
  constructor
  · intro h
    exact ⟨by omega, fun live hl made hm => by omega⟩
  · rintro ⟨h,room⟩
    have := room base (Nat.le_refl _) bytes (Nat.le_refl _)
    omega

theorem largest_across_producers (base limit previous : Nat) (xs : List Nat)
    (floor : base ≤ previous) :
    xs.foldl (raiseTo base limit) previous =
      raiseTo base limit previous (xs.foldl max 0) := by
  have join : ∀ (more : List Nat) (a : Nat),
      more.foldl (raiseTo base limit) (raiseTo base limit previous a) =
        raiseTo base limit previous (more.foldl max a) := by
    intro more
    induction more with
    | nil => intro a; rfl
    | cons x tail ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, two_returns, ih]
  have zero : raiseTo base limit previous 0 = previous := by unfold raiseTo; omega
  simpa only [zero] using join xs 0

/-- In the absence of reclamation even identical deliveries exhaust
the allowance. Size means newly allocated bytes that remain live. -/
theorem repeated_returns_eventually_exceed (base limit bytes : Nat)
    (positive : 0 < bytes) :
    ∃ n, (List.replicate n bytes).foldl (raiseTo base limit) base < n * bytes := by
  refine ⟨base + 3, ?_⟩
  have upper := headroom_bound base limit bytes base (List.replicate (base + 3) bytes)
    (by intro x hx; have := (List.mem_replicate.mp hx).2; omega)
  have enough := Nat.mul_le_mul_left base positive
  rw [Nat.mul_one] at enough
  rw [Nat.add_mul]
  omega

theorem adding_each_return_hides_pressure :
    let xs := [5,5,5,5]
    xs.foldl (raiseTo 2 100) 2 < 20 ∧
      20 ≤ xs.foldl (fun old bytes => raiseTo old 100 old bytes) 2 := by decide

theorem stack_limit_wins :
    raiseTo 10 15 10 20 < 10 + 20 := by decide

end Mettapedia.Machines.CollectionDelivery
