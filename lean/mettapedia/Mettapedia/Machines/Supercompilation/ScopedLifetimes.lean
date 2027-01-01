module

public import Mettapedia.Machines.Supercompilation.ScopedCallbacks

/-!
# Resource traces of scoped specialization

The projection records only successful acquisitions, installations and
their corresponding cleanup. An unsuccessful attempt can still change
the world. The full report preserves that change even on interruption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Supercompilation.Scoped

variable {Owner Effect World : Type} (h : Host Owner Effect World)

theorem play_bind (p : Dialogue Owner Effect) (k : Status → Dialogue Owner Effect) (w : World) :
    play h (p.bind k) w =
      let first := play h p w
      let rest := play h (k first.status) first.world
      { rest with trace := first.trace ++ rest.trace } := by
  induction p generalizing w with
  | finish => simp [Dialogue.bind, play]
  | act _ _ ih => simp [Dialogue.bind, play, Report.prepend, ih]
  | ask _ _ ih => simp [Dialogue.bind, play, Report.prepend, ih]

inductive Lifetime (Owner : Type) where
  | acquired
  | installed (owner : Owner)
  | action (a : Action Owner)
  deriving DecidableEq, Repr

def lifetime : Event Owner Effect → Option (Lifetime Owner)
  | .reply .attempt true => some .acquired
  | .reply (.install x) true => some (.installed x)
  | .action a => some (.action a)
  | _ => none

def Report.life (r : Report Owner Effect World) := r.trace.filterMap lifetime

@[simp] theorem life_empty (s : Status) (w : World) :
    (Report.mk s w ([] : List (Event Owner Effect))).life = [] := rfl

theorem life_bind (p : Dialogue Owner Effect) (k : Status → Dialogue Owner Effect) (w : World) :
    (play h (p.bind k) w).life =
      (play h p w).life ++ (play h (k (play h p w).status) (play h p w).world).life := by
  simp [play_bind, Report.life]

@[simp] theorem life_prepend (r : Report Owner Effect World) (e : Event Owner Effect) :
    (r.prepend e).life = (lifetime e).toList ++ r.life := by
  cases eq : lifetime e <;> simp [Report.prepend, Report.life, eq]

@[simp] theorem life_finish (s : Status) (w : World) :
    (play h (.finish s) w).life = [] := by rfl

theorem body_life (owner : Option Owner) (row : List (Step Effect)) (w : World) :
    (play h (body owner row) w).life = [] := by
  induction row generalizing w with
  | nil => rfl
  | cons step row ih =>
    cases step <;> cases owner <;> simp only [body, play, life_prepend, ih] <;>
      split <;> simp [ih, lifetime]

def pair : Option Owner → List (Lifetime Owner)
  | none => []
  | some x => [.installed x, .action (.clear x)]

def pairs (owner : Option Owner) (n : Nat) := (List.replicate n (pair owner)).flatten

theorem pairs_add (owner : Option Owner) (m n : Nat) :
    pairs owner (m+n) = pairs owner m ++ pairs owner n := by
  simp only [pairs, List.replicate_add, List.flatten_append]

theorem visit_life (owner : Option Owner) (row : List (Step Effect)) (w : World) :
    ∃ n : Nat, n ≤ 1 ∧ ((play h (visit owner row) w).status = .done → n = 1) ∧
      (play h (visit owner row) w).life = pairs owner n := by
  cases owner with
  | none => exact ⟨1, le_rfl, fun _ => rfl, body_life h none row w⟩
  | some x =>
    cases ok : (h.ask (.install x) w).1 with
    | false =>
      refine ⟨0, by decide, ?_, ?_⟩ <;> simp [visit, play, ok, Report.prepend, Report.life, pairs, lifetime]
    | true =>
      refine ⟨1, le_rfl, fun _ => rfl, ?_⟩
      simp only [visit, play, ok, ↓reduceIte, life_prepend, life_bind, body_life]
      rfl

theorem visits_life (owner : Option Owner) (rows : List (List (Step Effect))) (w : World) :
    ∃ n : Nat, n ≤ rows.length ∧ ((play h (visits owner rows) w).status = .done → n = rows.length) ∧
      (play h (visits owner rows) w).life = pairs owner n := by
  induction rows generalizing w with
  | nil => exact ⟨0, le_rfl, fun _ => rfl, rfl⟩
  | cons row rest ih =>
    obtain ⟨n, bound, done, events⟩ := visit_life h owner row w
    by_cases ok : (play h (visit owner row) w).status = .done
    · obtain ⟨m, limit, finished, later⟩ := ih (play h (visit owner row) w).world
      refine ⟨n+m, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · simp only [visits, play_bind, ok, ↓reduceIte, List.length_cons]
        intro success
        rw [done ok, finished success, Nat.add_comm]
      · simp only [visits, life_bind, events, ok, ↓reduceIte, later, pairs_add]
    · refine ⟨n, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · simp [visits, play_bind, ok, play]
      · simp only [visits, life_bind, ok, ↓reduceIte, life_finish, List.append_nil, events]

@[simp] theorem status_prepend (r : Report Owner Effect World) (e : Event Owner Effect) :
    (r.prepend e).status = r.status := rfl

theorem enter_life (owner : Option Owner) (n : Nat) (w : World) :
    (play h (enter owner n) w).life =
      if (play h (enter owner n) w).status = .done then [.acquired] else [] := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases owner with
    | none =>
      cases got : (h.ask .attempt w).1 <;> simp [enter, play, got, lifetime, ih]
    | some x =>
      cases poll : (h.ask (.poll x) w).1 with
      | true => simp [enter, play, poll, lifetime]
      | false =>
        cases got : (h.ask .attempt (h.ask (.poll x) w).2).1 <;>
          simp [enter, play, poll, got, lifetime, ih]

def opening : Option Owner → List (Lifetime Owner)
  | none => []
  | some x => [.action (.retain x)]

def closing : Option Owner → List (Lifetime Owner)
  | none => [.action .unlock]
  | some x => [.action .unlock, .action (.release x)]

theorem inside_life (owner : Option Owner) (rows : List (List (Step Effect))) (w : World) :
    ∃ n : Nat, n ≤ rows.length ∧ ((play h (inside owner rows) w).status = .done → n = rows.length) ∧
      (play h (inside owner rows) w).life = opening owner ++ pairs owner n ++ closing owner := by
  cases owner with
  | none =>
    obtain ⟨n,le,ok,life⟩ := visits_life h none rows w
    refine ⟨n,le,?_,?_⟩
    · simpa [inside, play_bind, play, Report.prepend] using ok
    · simp only [inside, life_bind, life, opening, List.nil_append]
      rfl
  | some x =>
    obtain ⟨n,le,ok,life⟩ := visits_life h (some x) rows (h.act (.retain x) w)
    refine ⟨n,le,?_,?_⟩
    · simpa [inside, play_bind, play, Report.prepend] using ok
    · simp only [inside, play, life_prepend, life_bind, life]
      rfl

/-- Failed admission has no discharge. Successful admission has one
unlock, and exactly one release after it for each retained owner.
All inner captures are gone by then, even on a failed or interrupted read. -/
theorem exact_discharge (owner : Option Owner) (attempts : Nat)
    (rows : List (List (Step Effect))) (w : World) :
    let entry := play h (enter owner attempts) w
    let r := execute h (compile owner attempts rows) w []
    if entry.status = .done then
      ∃ n : Nat, n ≤ rows.length ∧ (r.status = .done → n = rows.length) ∧
        r.life = .acquired :: (opening owner ++ pairs owner n ++ closing owner)
    else r = entry ∧ r.life = [] := by
  simp only [execution, source]
  have entry := enter_life h owner attempts w
  split
  next ok =>
    obtain ⟨n,le,complete,life⟩ :=
      inside_life h owner rows (play h (enter owner attempts) w).world
    refine ⟨n,le,?_,?_⟩
    · simpa [play_bind, ok] using complete
    · simp [life_bind, entry, ok, life]
  next bad =>
    constructor
    · simp [play_bind, bad, play]
    · simp [life_bind, bad, entry]

/-- A wait can be observed in finite pieces. Only exhausting the wait
continues with another attempt. A negative reply to installation occurs
after entry and must never cause a retry. -/
theorem enter_add (owner : Option Owner) (m n : Nat) :
    (enter owner (m+n) : Dialogue Owner Effect) =
      (enter owner m).bind (fun s => if s = .unavailable then enter owner n else .finish s) := by
  induction m with
  | zero => simp [enter, Dialogue.bind]
  | succ m ih =>
    rw [Nat.succ_add]
    cases owner <;> simp only [enter, Dialogue.bind, ih] <;>
      congr 1 <;> funext reply <;> cases reply <;> simp [Dialogue.bind]
    funext answer
    cases answer <;> simp [Dialogue.bind]

/-- Every finite prefix of a longer wait preserves the effects already
performed. After a timeout, resume from the resulting world, with no
locks or captures pending. Once entry succeeds or is cancelled, extending
the wait cannot change the result, even if a later operation failed. -/
theorem wait_resume (owner : Option Owner) (m n : Nat)
    (rows : List (List (Step Effect))) (w : World) :
    let first := play h (enter owner m) w
    let short := execute h (compile owner m rows) w []
    let long := execute h (compile owner (m+n) rows) w []
    if first.status = .unavailable then
      let more := execute h (compile owner n rows) first.world []
      short = first ∧ short.life = [] ∧
        long = { more with trace := first.trace ++ more.trace }
    else long = short := by
  simp only [execution, source, enter_add, Dialogue.bind_assoc, play_bind]
  split
  next timeout =>
    have life := enter_life h owner m w
    simp [timeout] at life
    simp [timeout, play]
    rw [← timeout]
    exact ⟨rfl, life⟩
  next => rfl

end Mettapedia.Machines.Supercompilation.Scoped
