module

public import Mettapedia.Logic.TierZero.QDag.Capacity

/-!
# Atomic resource semantics

Read all operands before inspecting the first failed placeholder. Output
placement is tentative until a whole record commits. A refusal in probe
mode publishes one failed cell for each retained output and updates the
previous verdict. A strict refusal, malformed reference, or interruption
leaves the record uncommitted. The world may include labels, deliveries,
theory history and policy. Only a successful operation replaces it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag

inductive Verdict where
  | success | refused | dependent | checkFailed
  deriving DecidableEq, Repr

inductive Reply (W α : Type) where
  | done (world : W) (values : List α)
  | refuse
  | checkFailed
  | interrupt

structure Record (S W α : Type) where
  inputs : List (Port S)
  outputs : List (Target S)
  perform : Verdict → W → List α → Reply W α

structure State (S W α : Type) where
  world : W
  previous : Verdict
  cells : Store S (Option α)

inductive Result (S W α : Type) where
  | commit (after : State S W α)
  | malformed
  | refused (why : Verdict)
  | resource
  | wrongArity

variable {S W α : Type}

def Result.state (before : State S W α) : Result S W α → State S W α
  | .commit u => u
  | _ => before

def Record.plan (r : Record S W α) : List (Action S Unit) :=
  r.inputs.map Action.input ++ r.outputs.map (fun t => .output t ())

variable [DecidableEq S]

def advance (m : Store S α) : List (Action S α) → Option (Store S α)
  | [] => some m
  | a :: as => (a.step m).bind fun n => advance n as

theorem advance_append (m : Store S α) (as bs : List (Action S α)) :
    advance m (as ++ bs) = (advance m as).bind (fun n => advance n bs) := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, advance]
    cases a.step m <;> simp [ih]

theorem advance_eq (m : Store S α) (as : List (Action S α)) :
    advance m as = (summarize m as).map Summary.final := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    simp only [advance, summarize]
    cases a.step m with
    | none => rfl
    | some n => simp [ih, Summary.prepend, Function.comp_def]
                <;> cases summarize n as <;> rfl

theorem advance_inputs (m : Store S α) (ps : List (Port S)) :
    advance m (ps.map Action.input) = (m.fetch ps).map Prod.snd := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, advance, Action.step, Store.fetch]
    cases m.read p with
    | none => rfl
    | some z =>
      rcases z with ⟨x,n⟩
      simp [ih, Function.comp_def]
      cases n.fetch ps <;> rfl

def publish (m : Store S α) : List (Target S) → List α → Option (Store S α)
  | [], [] => some m
  | t :: ts, a :: xs => publish (m.write t a) ts xs
  | _, _ => none

def allocate (m : Store S Unit) : List (Target S) → Store S Unit
  | [] => m
  | t :: ts => allocate (m.write t ()) ts

theorem advance_outputs (m : Store S Unit) (ts : List (Target S)) :
    advance m (ts.map (fun t => .output t ())) = some (allocate m ts) := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih => exact ih _

theorem publish_shape {m n : Store S α} {ts : List (Target S)} {xs : List α}
    (h : publish m ts xs = some n) : allocate m.shape ts = n.shape := by
  induction ts generalizing xs m with
  | nil => cases xs <;> simp [publish] at h; rw [h]; rfl
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have e := Store.write_map (fun _ : α => ()) m t x
      simp only [allocate, Store.shape, e]
      exact ih h

/-- All occupied cells are inspected for failure only after successful
structural decoding, including the references after a failed premise. -/
def values : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: xs => (values xs).map (a :: ·)

def finish (targets : List (Target S)) (m : Store S (Option α))
    (w : W) (v : Verdict) (xs : List (Option α)) : Result S W α :=
  match publish m targets xs with
  | some n => .commit ⟨w,v,n⟩
  | none => .wrongArity

def failRecord (probe : Bool) (ts : List (Target S)) (m : Store S (Option α))
    (w : W) (why : Verdict) : Result S W α :=
  if probe then finish ts m w why (List.replicate ts.length none)
  else .refused why

def step (probe : Bool) (r : Record S W α) (b : State S W α) : Result S W α :=
  match b.cells.fetch r.inputs with
  | none => .malformed
  | some (xs,m) =>
    match values xs with
    | none => failRecord probe r.outputs m b.world .dependent
    | some vs =>
      match r.perform b.previous b.world vs with
      | .refuse => failRecord probe r.outputs m b.world .refused
      | .checkFailed => failRecord probe r.outputs m b.world .checkFailed
      | .interrupt => .resource
      | .done w ys => finish r.outputs m w .success (ys.map some)

theorem finish_shape {ts : List (Target S)} {m : Store S (Option α)}
    {w : W} {v : Verdict} {xs : List (Option α)} {a : State S W α}
    (h : finish ts m w v xs = .commit a) :
    allocate m.shape ts = a.cells.shape ∧ a.world = w ∧ a.previous = v := by
  unfold finish at h
  split at h
  · cases h
    exact ⟨publish_shape (by assumption), rfl, rfl⟩
  · contradiction

theorem failure_shape {ts : List (Target S)} {m : Store S (Option α)}
    {w : W} {v : Verdict} {a : State S W α} {probe : Bool}
    (h : failRecord probe ts m w v = .commit a) :
    allocate m.shape ts = a.cells.shape ∧ a.world = w ∧ a.previous = v := by
  cases probe with
  | false => contradiction
  | true => exact finish_shape h

/-- Every committed step, including a failed probe, agrees with its static
schedule. A failed probe cannot change the logical world. -/
theorem commit_shape {probe : Bool} {r : Record S W α} {b a : State S W α}
    (h : step probe r b = .commit a) :
    advance b.cells.shape r.plan = some a.cells.shape ∧
      (a.previous ≠ .success → a.world = b.world) := by
  rw [Record.plan, advance_append, advance_inputs, Store.shape, Store.fetch_map]
  unfold step at h
  cases hr : b.cells.fetch r.inputs with
  | none => simp [hr] at h
  | some pair =>
    rcases pair with ⟨xs, m⟩
    rw [hr] at h
    simp only [Option.map_some]
    change advance m.shape _ = _ ∧ _
    rw [advance_outputs, Option.some.injEq]
    cases hv : values xs with
    | none =>
      simp only [hv] at h
      exact ⟨(failure_shape h).1, fun _ => (failure_shape h).2.1⟩
    | some vs =>
      simp only [hv] at h
      split at h
      · exact ⟨(failure_shape h).1, fun _ => (failure_shape h).2.1⟩
      · exact ⟨(failure_shape h).1, fun _ => (failure_shape h).2.1⟩
      · contradiction
      · exact ⟨(finish_shape h).1, fun hn => False.elim (hn (finish_shape h).2.2)⟩

/-- A prefix ending immediately before a stop is also a committed run. -/
inductive Commits (probe : Bool) : State S W α → List (Record S W α) → State S W α → Prop
  | nil (b) : Commits probe b [] b
  | cons {b a z r rs} (first : step probe r b = .commit a)
      (rest : Commits probe a rs z) : Commits probe b (r :: rs) z

theorem Commits.layout {probe : Bool} {b z : State S W α} {rs}
    (run : Commits probe b rs z) :
    advance b.cells.shape (rs.flatMap Record.plan) = some z.cells.shape := by
  induction run with
  | nil => rfl
  | cons first _ ih =>
    rw [List.flatMap_cons, advance_append, (commit_shape first).1]
    exact ih

theorem Commits.capacity {probe : Bool} {b z : State S W α} {rs}
    (run : Commits probe b rs z) :
    ∃ summary, summarize b.cells.shape (rs.flatMap Record.plan) = some summary ∧
      summary.final = z.cells.shape ∧
      (∀ s, z.cells.width s = max (b.cells.width s) (summary.livePeak s)) ∧
      (summary.final.clear ↔ z.cells.clear) := by
  have layout := run.layout
  rw [advance_eq, Option.map_eq_some_iff] at layout
  obtain ⟨u,ok,h⟩ := layout
  refine ⟨u,ok,h,?_,?_⟩
  · intro s
    simpa [h, Store.shape] using high_water ok s
  · rw [h, Store.shape, Store.clear_map]

variable {probe : Bool}
    {a b c : State S W α} {xs ys : List (Record S W α)}

theorem Commits.deterministic (h : Commits probe a xs b) (other : Commits probe a xs c) :
    b = c := by
  induction h with
  | nil => cases other; rfl
  | cons first _ ih =>
    cases other with
    | cons hnext rest =>
      rw [first] at hnext
      cases hnext
      exact ih rest

/-- A cut at any decoded record boundary gives exactly the same state
as uninterrupted replay, including the observation of the last verdict. -/
theorem append_iff :
    Commits probe a (xs ++ ys) c ↔
      ∃ b, Commits probe a xs b ∧ Commits probe b ys c := by
  induction xs generalizing a with
  | nil =>
    constructor
    · intro h; exact ⟨_, .nil a,h⟩
    · rintro ⟨_,h,k⟩; cases h; exact k
  | cons r rs ih =>
    constructor
    · intro h
      cases h with
      | cons first rest =>
        obtain ⟨u,left,right⟩ := ih.mp rest
        exact ⟨u,.cons first left,right⟩
    · rintro ⟨u,left,right⟩
      cases left with
      | cons first rest => exact .cons first (ih.mpr ⟨u,rest,right⟩)

theorem Commits.append (left : Commits probe a xs b) (right : Commits probe b ys c) :
    Commits probe a (xs ++ ys) c := append_iff.mpr ⟨_, left,right⟩

/-- Any interruption discovered after the inputs have been fetched
leaves even the consumed addresses intact. The surrounding computation
can resume with the original record at the same prefix. -/
theorem interrupted (probe : Bool) (r : Record S W α) (a : State S W α)
    {cells xs vs} (fetched : a.cells.fetch r.inputs = some (xs,cells))
    (ok : values xs = some vs) (stop : r.perform a.previous a.world vs = .interrupt) :
    step probe r a = .resource ∧ (step probe r a).state a = a := by
  simp [step, fetched, ok, stop, Result.state]

/-- If an output is unreachable, its computation still has to succeed
in strict mode. In particular a discard cannot launder a refusal. -/
theorem strict_refusal (r : Record S W α) (a : State S W α)
    {cells xs vs} (fetched : a.cells.fetch r.inputs = some (xs,cells))
    (ok : values xs = some vs) (bad : r.perform a.previous a.world vs = .refuse) :
    step false r a = .refused .refused ∧ (step false r a).state a = a := by
  simp [step, fetched, ok, bad, failRecord, Result.state]

end Mettapedia.Logic.TierZero.QDag
