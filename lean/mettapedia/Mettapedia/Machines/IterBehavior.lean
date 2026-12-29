module

public import Mettapedia.Machines.IterController

/-!
# Behavioral laws for upstream Iter control

The TurnDecisions theory in Iter.module has four input forms. The host chooses
the signal, validates transformations, classifies provider replies and
supplies the two finish bits. Upstream models the name test in Iter d207c43.
SuccessfulNop models the alternative policy of counting only successful returns.

Pacing counts cycles that reach their finish decision. No bound on a
network wait, retry sequence, failed step, or time to solve a task follows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IterController.Upstream

/-- The four input forms exported by the standalone theory. -/
def core : Instruction → Prop
  | .poll .. | .fold .. | .response .. | .finish .. => True
  | _ => False

/-- The only history change on these decisions is the transformation verdict. -/
def note (s : Layers) : Instruction → Layers
  | .fold ok => {s with history := .edited ok :: s.history}
  | _ => s

/-- Unlike a general erasure theorem this also gives existence. Neither a
missing grant nor an empty purse can suppress a pure controller decision. -/
theorem transparent (i : Instruction) (h : core i) :
    ∃ a, choices i = [a] ∧ ∀ s, step i s = some (a, note s i) := by
  cases i <;> simp_all [core, choices, step, note]

theorem trace (xs : List Instruction) (s : Layers) (h : ∀ i ∈ xs, core i) :
    run xs s = some (xs.foldl note s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨_, _, hi⟩ := transparent i (h i (by simp))
    simpa [run, hi] using ih (note s i) (fun j hj => h j (by simp [hj]))

structure Pace where
  count : Nat
  burst : Bool
  post : Bool
  deriving DecidableEq

/-- A proposed call can be refused before the tool executes. In that case
there is no result receipt, but the name is still in the retained list. -/
structure Call where
  name : String
  result : Option Verdict
  deriving DecidableEq

structure Cycle where
  signal : Signal
  calls : List Call
  deriving DecidableEq

def calledNop (cap : Nat) (calls : List Call) : Bool :=
  (calls.take cap).any (fun c => c.name == "nop")

/-- Tallying each retained name before dispatch gives Iter's batch decision. -/
theorem tally_names (calls : List Call) (prior : Bool) :
    calls.foldl (fun seen c => seen || c.name == "nop") prior =
      (prior || calls.any fun c => c.name == "nop") := by
  induction calls generalizing prior with
  | nil => simp
  | cons c cs ih => simp [ih, Bool.or_assoc]

def used (p : Pace) (v : Cycle) : Nat :=
  if v.signal = .user then 0 else p.count + 1

def full (limit : Nat) (p : Pace) (v : Cycle) : Bool := decide (limit ≤ used p v)

def rest (limit cap : Nat) (p : Pace) (v : Cycle) : Bool :=
  calledNop cap v.calls || full limit p v

def next (limit cap : Nat) (p : Pace) (v : Cycle) : Pace := {
  count := if rest limit cap p v then 0 else used p v
  burst := calledNop cap v.calls
  post := if v.signal = .user then false else p.burst || p.post
}

def prompt (p : Pace) (s : Signal) : Answer := prepare s p.burst p.post

/-- Relate the two boundaries of a cycle to the executable rewrites for
arbitrary intermediate layer states. The host supplies the two finish bits. -/
theorem cycle_steps (limit cap : Nat) (p : Pace) (v : Cycle) (s t : Layers) :
    let q := next limit cap p v
    step (.poll v.signal p.burst p.post) s = some (prompt p v.signal, s) ∧
    (∃ d, prompt p v.signal = .prepare d q.post (decide (v.signal = .user))) ∧
    step (.finish (calledNop cap v.calls) (full limit p v)) t =
      some (.boundary (rest limit cap p v) q.burst (rest limit cap p v), t) ∧
    q.count = (if rest limit cap p v then 0 else used p v) := by
  cases v with
  | mk sig calls =>
    cases sig <;> cases p with
    | mk n burst post => cases burst <;> cases post <;> simp [step, prompt, prepare, next, rest]

theorem notices_preserve_direction (p : Pace) : prompt p .notice = prompt p .quiet := by
  simp [prompt, prepare]

theorem task_has_priority (p : Pace) : prompt p .user = .prepare .direct false true := by
  simp [prompt, prepare]

theorem pause_preserves_focus (limit cap : Nat) (p : Pace) (v : Cycle)
    (focus : p.post = false) (same : p.burst = false)
    (ordinary : calledNop cap v.calls = false) (due : full limit p v = true) :
    rest limit cap p v = true ∧
    prompt (next limit cap p v) .quiet = .prepare .continue false false := by
  simp [rest, due, prompt, next, prepare, focus, same, ordinary]

theorem nop_selects_again (limit cap : Nat) (p : Pace) (v : Cycle)
    (called : calledNop cap v.calls = true) :
    rest limit cap p v = true ∧
    prompt (next limit cap p v) .quiet = .prepare .select true false ∧
    prompt (next limit cap p v) .notice = .prepare .select true false := by
  simp [rest, called, prompt, next, prepare]

/-- On a stretch with no new user input, an autonomous cycle cannot
restore a past task. The only way to leave focus is a retained nop. -/
theorem continue_iff (limit cap : Nat) (p : Pace) (vs : List Cycle)
    (quiet : ∀ v ∈ vs, v.signal ≠ .user) :
    prompt (vs.foldl (next limit cap) p) .quiet = .prepare .continue false false ↔
      prompt p .quiet = .prepare .continue false false ∧
        ∀ v ∈ vs, calledNop cap v.calls = false := by
  induction vs generalizing p with
  | nil => simp
  | cons v vs ih =>
    have hv := quiet v (by simp)
    have one : prompt (next limit cap p v) .quiet = .prepare .continue false false ↔
        prompt p .quiet = .prepare .continue false false ∧ calledNop cap v.calls = false := by
      cases p with
      | mk n b a =>
        cases b <;> cases a <;> cases h : calledNop cap v.calls <;>
          simp [prompt, prepare, next, hv, h]
    rw [List.foldl_cons, ih _ (fun j hj => quiet j (by simp [hj])), one]
    simp [and_assoc]

/-- Exact criterion after the most recent user task, including its own
tool batch. It is independent of every preceding state and pace limit. -/
theorem focus_since_task (limit cap : Nat) (p : Pace) (calls : List Call) (vs : List Cycle)
    (quiet : ∀ v ∈ vs, v.signal ≠ .user) :
    let turns := (⟨.user, calls⟩ : Cycle) :: vs
    prompt (turns.foldl (next limit cap) p) .quiet = .prepare .continue false false ↔
      ∀ v ∈ turns, calledNop cap v.calls = false := by
  dsimp only
  rw [List.foldl_cons, continue_iff _ _ _ _ quiet]
  cases h : calledNop cap calls <;> simp [prompt, prepare, next, h]

/-- At the cap, even a later nop cannot change the decision. -/
theorem ignored_suffix (limit cap : Nat) (p : Pace) (sig : Signal) (xs ys : List Call)
    (enough : cap ≤ xs.length) :
    next limit cap p ⟨sig, xs ++ ys⟩ = next limit cap p ⟨sig, xs⟩ := by
  simp only [next, rest, full, used, calledNop, List.take_append_of_le_length enough]
  rfl

/-- Pacing observes retained names. It cannot distinguish an accepted
call from a refused one with the same name, even in a longer batch. -/
theorem outcome_blind (limit cap : Nat) (p : Pace) (sig : Signal) (xs ys : List Call)
    (names : (xs.take cap).map Call.name = (ys.take cap).map Call.name) :
    next limit cap p ⟨sig, xs⟩ = next limit cap p ⟨sig, ys⟩ := by
  have same := congrArg (fun ns => ns.any fun name => name == "nop") names
  simp only [List.any_map, Function.comp_def] at same
  have agree : calledNop cap xs = calledNop cap ys := same
  simp only [next, rest, full, used, agree]
  rfl

/-- A fast segment is a sequence of completed, non-user cycles that
continued without a pause. A new task deliberately starts a new counter. -/
def fastSegment (limit cap : Nat) : Pace → List Cycle → Prop
  | _, [] => True
  | p, v :: vs => v.signal ≠ .user ∧ rest limit cap p v = false ∧
      fastSegment limit cap (next limit cap p v) vs

/-- With the default limit of 20 the twentieth autonomous cycle must
pause or an earlier cycle has already paused. Notices count as cycles. -/
theorem fast_bound (limit cap : Nat) (p : Pace) (vs : List Cycle)
    (initial : p.count < limit) (fast : fastSegment limit cap p vs) :
    p.count + vs.length < limit := by
  induction vs generalizing p with
  | nil => simpa
  | cons v vs ih =>
    obtain ⟨other, keep, tail⟩ := fast
    have eq : (next limit cap p v).count = p.count + 1 := by simp [next, keep, used, other]
    have room : p.count + 1 < limit := by
      have empty := Bool.or_eq_false_iff.mp keep
      simpa [full, used, other] using empty.2
    have later := ih _ (by simpa [eq] using room) tail
    rw [eq] at later
    simp only [List.length_cons]
    omega

/-- A proposed nop can change the next task even without a tool result.
This is the name test of the pinned loop before the correction. -/
theorem refused_nop (p : Pace) (limit cap : Nat) :
    let rejected : Cycle := ⟨.notice, [⟨"nop", none⟩]⟩
    prompt (next limit (cap+1) p rejected) .quiet = .prepare .select true false :=
  (nop_selects_again limit (cap+1) p ⟨.notice, [⟨"nop", none⟩]⟩ (by simp [calledNop])).2.1

/-- In particular, a fresh burst is insufficient evidence that the tool
was authorized. A different rejected name continues the same task. -/
theorem selection_without_grant :
    let opening : Pace := ⟨0, false, false⟩
    let ask (name : String) : Cycle := ⟨.notice, [⟨name, none⟩]⟩
    step (.issue .tool) { funds := [.tool] } = none ∧
    prompt (next 20 10 opening (ask "nop")) .quiet = .prepare .select true false ∧
    prompt (next 20 10 opening (ask "other")) .quiet = .prepare .continue false false := by
  decide

/-- New user turns can reset the counter indefinitely. They need no nop. -/
theorem repeated_user (limit cap : Nat) (p : Pace) (calls : List Call)
    (ordinary : calledNop cap calls = false) :
    let request : Cycle := ⟨.user, calls⟩
    rest (limit+1) cap p request = false ∧ next (limit+1) cap p request = ⟨0, false, false⟩ := by
  simp [rest, ordinary, full, used, next]

#print axioms transparent
#print axioms trace
#print axioms cycle_steps
#print axioms focus_since_task
#print axioms fast_bound
#print axioms refused_nop
#print axioms outcome_blind
#print axioms tally_names
#print axioms selection_without_grant

end Mettapedia.Machines.IterController.Upstream

namespace Mettapedia.Machines.IterController.SuccessfulNop

open Upstream

/-- The effect log retains every result. Only the pacing observation projects
successful calls. Apply the limit first, so refusal cannot free a position. -/
def observed (cap : Nat) (v : Cycle) : Cycle :=
  {v with calls := (v.calls.take cap).filter (fun c => c.result == some .returned)}

def advance (limit cap : Nat) (p : Pace) (v : Cycle) : Pace :=
  next limit cap p (observed cap v)

/-- A successful return must belong to this very nop. A success on another
tool cannot count, nor can a nop outside the retained prefix. -/
theorem burst_iff (limit cap : Nat) (p : Pace) (v : Cycle) :
    (advance limit cap p v).burst = true ↔ ⟨"nop", some .returned⟩ ∈ v.calls.take cap := by
  have short : (observed cap v).calls.length ≤ cap :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  change calledNop cap (observed cap v).calls = true ↔ _
  rw [calledNop, List.take_of_length_le short, List.any_eq_true]
  simp only [observed, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨name, result⟩, ⟨mem, rfl⟩, rfl⟩
    exact mem
  · exact fun mem => ⟨⟨"nop", some .returned⟩, ⟨mem, rfl⟩, rfl⟩

/-- The continuation of a captured call. An uncertain reply cannot supply
evidence of success. -/
def tally (prior nop : Bool) (v : Verdict) : Bool :=
  prior || (nop && decide (v = .returned))

/-- A rejected proposal occupies a slot but has no verdict to deliver. -/
def countCall (prior : Bool) (c : Call) : Bool :=
  match c.result with
  | none => prior
  | some v => tally prior (c.name == "nop") v

theorem fold_tally_iff (calls : List Call) (prior : Bool) :
    calls.foldl countCall prior = true ↔
      prior = true ∨ ⟨"nop", some .returned⟩ ∈ calls := by
  induction calls generalizing prior with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, List.mem_cons, eq_comm (b := c)]
    rcases c with ⟨name, _ | v⟩ <;> simp [countCall, tally, or_assoc]

/-- Folding the individual handoffs gives exactly the batch decision,
including when the cap cuts off a later successful nop. -/
theorem tally_eq_burst (limit cap : Nat) (p : Pace) (v : Cycle) :
    (v.calls.take cap).foldl countCall false = (advance limit cap p v).burst := by
  rw [Bool.eq_iff_iff, fold_tally_iff, burst_iff]
  simp

/-- The exact difference from the pinned implementation, for any starting
clock, signal, call cap and batch. All other pacing states are identical. -/
theorem changes_iff (limit cap : Nat) (p : Pace) (v : Cycle) :
    advance limit cap p v ≠ next limit cap p v ↔
      (∃ c ∈ v.calls.take cap, c.name = "nop") ∧
      (⟨"nop", some .returned⟩ : Call) ∉ v.calls.take cap := by
  have old : calledNop cap v.calls = true ↔ ∃ c ∈ v.calls.take cap, c.name = "nop" := by
    simp [calledNop]
  have new : calledNop cap (observed cap v).calls = true ↔
      (⟨"nop", some .returned⟩ : Call) ∈ v.calls.take cap := burst_iff limit cap p v
  have subset : calledNop cap (observed cap v).calls = true → calledNop cap v.calls = true :=
    fun h => old.mpr ⟨_, new.mp h, rfl⟩
  rw [← old, ← new]
  have sameClock : full limit p (observed cap v) = full limit p v := rfl
  have sameSignal : (observed cap v).signal = v.signal := rfl
  cases a : calledNop cap v.calls <;> cases b : calledNop cap (observed cap v).calls <;>
    simp_all [advance, next, rest, used]

/-- Even at the pace limit, a failed nop alone cannot leave the user task.
The pause is still due. -/
theorem pause_only (limit cap : Nat) (p : Pace) (v : Cycle)
    (due : full limit p v = true) (missing : (⟨"nop", some .returned⟩ : Call) ∉ v.calls.take cap) :
    rest limit cap p (observed cap v) = true ∧ advance limit cap p v = next limit cap p ⟨v.signal, []⟩ := by
  have no : calledNop cap (observed cap v).calls = false :=
    Bool.eq_false_iff.mpr (mt (burst_iff limit cap p v).mp missing)
  have due' : full limit p (observed cap v) = true := due
  have due'' : full limit p ⟨v.signal, []⟩ = true := due
  have empty : calledNop cap [] = false := by simp [calledNop]
  simp [advance, next, rest, no, empty, due', due'', show (observed cap v).signal = v.signal from rfl]

/-- Start at the most recent user task and include its own batch. The next
quiet poll continues that task exactly when no retained nop returned. -/
theorem focus_since_task (limit cap : Nat) (p : Pace) (calls : List Call) (vs : List Cycle)
    (quiet : ∀ v ∈ vs, v.signal ≠ .user) :
    let turns := (⟨.user, calls⟩ : Cycle) :: vs
    prompt (turns.foldl (advance limit cap) p) .quiet = .prepare .continue false false ↔
      ∀ v ∈ turns, (⟨"nop", some .returned⟩ : Call) ∉ v.calls.take cap := by
  intro turns
  have q : ∀ v ∈ vs.map (observed cap), v.signal ≠ .user := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact quiet w hw
  have law := Upstream.focus_since_task limit cap p (observed cap ⟨.user, calls⟩).calls _ q
  change prompt ((turns.map (observed cap)).foldl (next limit cap) p) .quiet =
    .prepare .continue false false ↔ ∀ v ∈ turns.map (observed cap), calledNop cap v.calls = false at law
  rw [List.foldl_map] at law
  refine law.trans ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' fun v => forall_congr' fun _ =>
    Bool.eq_false_iff.trans (not_congr (burst_iff limit cap p v))

#print axioms burst_iff
#print axioms fold_tally_iff
#print axioms tally_eq_burst
#print axioms changes_iff
#print axioms pause_only
#print axioms focus_since_task

end Mettapedia.Machines.IterController.SuccessfulNop

namespace Mettapedia.Machines.IterController.CheckedTask

open Upstream

/-- In a run with an external completion check, a retained nop requests
the same pause as a full burst. This projects the host's two bits into
Iter's existing finish rules. A failed or interrupted check resumes from
the saved state. A passing check stops the runner outside this relation. -/
def finish (nop full checked : Bool) : Instruction :=
  if checked && nop then .finish false true else .finish nop full

theorem pause_unchanged (nop full checked : Bool) (s : Layers) :
    step (finish nop full checked) s =
      some (.boundary (nop || full) (nop && !checked) (nop || full), s) := by
  cases checked <;> cases nop <;> cases full <;> rfl

/-- The host can apply the completion check after Iter decides how to
pace the turn. Only the signal to pick a new task can change. -/
def keepTask (checked : Bool) : Answer → Answer
  | .boundary rest fresh reset => .boundary rest (fresh && !checked) reset
  | other => other

theorem after_finish (nop full checked : Bool) (s : Layers) :
    (step (.finish nop full) s).map (Prod.map (keepTask checked) id) =
      step (finish nop full checked) s := by
  cases checked <;> cases nop <;> rfl

/-- A completed batch saved just before checking the task. -/
def saved (limit cap : Nat) (p : Pace) (v : Cycle) : Pace :=
  { next limit cap p v with burst := false }

theorem saved_step (limit cap : Nat) (p : Pace) (v : Cycle) (s : Layers) :
    let q := saved limit cap p v
    step (finish (calledNop cap v.calls) (full limit p v) true) s =
      some (.boundary (rest limit cap p v) q.burst (rest limit cap p v), s) ∧
    q.count = (if rest limit cap p v then 0 else used p v) ∧
    q.post = (if v.signal = .user then false else p.burst || p.post) := by
  dsimp only
  rw [pause_unchanged]
  exact ⟨by simp [rest, saved], rfl, rfl⟩

theorem keeps_focus (limit cap : Nat) (turns : List Cycle) (p : Pace)
    (fresh : p.burst = false) (busy : p.post = false) :
    let q := turns.foldl (saved limit cap) p
    q.burst = false ∧ q.post = false := by
  induction turns generalizing p with
  | nil => exact ⟨fresh, busy⟩
  | cons v vs ih =>
    apply ih (saved limit cap p v) rfl
    simp [saved, next, fresh, busy]

/-- At every resume point after receiving a task, a quiet poll continues
that task, independently of call outcomes, clock limits and pauses. -/
theorem resume (limit cap : Nat) (p : Pace) (calls : List Call) (rest : List Cycle) :
    let q := (⟨.user, calls⟩ :: rest).foldl (saved limit cap) p
    prompt q .quiet = .prepare .continue false false := by
  let first := saved limit cap p ⟨.user, calls⟩
  obtain ⟨fresh, busy⟩ := keeps_focus limit cap rest first rfl rfl
  change prepare .quiet (rest.foldl (saved limit cap) first).burst
    (rest.foldl (saved limit cap) first).post = _
  rw [fresh, busy]
  rfl

/-- The restarted owner may have new grants and a different tool purse.
Only the recorded remaining model count must survive. Each admitted retry
is an issue of its own, regardless of whether a reply ever arrives. -/
theorem model_balance_across_restart (before after : List Instruction)
    (s mid resumed last : Layers) (first : run before s = some mid)
    (kept : resumed.funds.count .model = mid.funds.count .model)
    (second : run after resumed = some last) :
    s.funds.count .model = (before.flatMap charge).count .model +
      (after.flatMap charge).count .model + last.funds.count .model := by
  have a := (conservation before s mid first).2.1
  have b := (conservation after resumed last second).2.1
  rw [a, List.count_append, ← kept, b, List.count_append, Nat.add_assoc]

#print axioms pause_unchanged
#print axioms after_finish
#print axioms saved_step
#print axioms resume
#print axioms model_balance_across_restart

end Mettapedia.Machines.IterController.CheckedTask

namespace Mettapedia.Machines.IterController.Suspension

/-! The owner sends a request and keeps a continuation. A reply is allowed
to finish that occurrence even if the original grant has expired. We
observe both the returned answer and the remaining account. The request
identity and the classification of the verdict belong to the owner. -/

variable {α : Type}

/-- What crosses a wait. The function can close over the prior burst flag
or the prompt for the next request. -/
abbrev Pending (α : Type) := (Verdict → α) × Layers

def complete (o : Operation) (p : Pending α) (v : Verdict) : Option (α × Layers) :=
  (step (.report o v) {p.2 with grants := []}).map fun result => (p.1 v, result.2)

/-- The report sees one outcome. Agreement there imposes exactly one
equation on the continuation. Older receipts and funds remain observable. -/
theorem complete_iff (o : Operation) (p : Pending α) (v : Verdict) (a : α)
    (tail : List Operation) (past : List Mark) :
    complete o p v = some (a, ⟨[], tail, .result o v :: past⟩) ↔
      p.1 v = a ∧ p.2.funds = tail ∧ p.2.history = .sent o :: past := by
  rcases p with ⟨k, g, f, h⟩
  cases h with
  | nil => simp [complete, step]
  | cons m ms =>
    cases m <;> simp [complete, step, and_assoc, and_left_comm, and_comm]

/-- A handoff can forget permission to issue. What it must preserve to
agree for every possible reply is exactly the continuation, the unspent
tail and the history including this reservation. -/
theorem handoff_iff (o : Operation) (p : Pending α) (k : Verdict → α)
    (tail : List Operation) (past : List Mark) :
    (∀ v, complete o p v = some (k v, ⟨[], tail, .result o v :: past⟩)) ↔
      p.1 = k ∧ p.2.funds = tail ∧ p.2.history = .sent o :: past := by
  simp only [complete_iff]
  exact ⟨fun h => ⟨funext fun v => (h v).1, (h .returned).2⟩,
    fun ⟨same, rest⟩ v => ⟨congrFun same v, rest⟩⟩

def issueAndWait (o : Operation) (k : Verdict → α) (s : Layers)
    (park : Pending α → Pending α) (v : Verdict) : Option (α × Layers) := do
  let (_, held) ← step (.issue o) s
  complete o (park (k, held)) v

/-- Compose through an arbitrary handoff. A grant without the correct
credit, a lost tail and a changed answer each defeat this specification. -/
theorem compose_iff (o : Operation) (k : Verdict → α) (s : Layers)
    (park : Pending α → Pending α) :
    let resumed := park (k, {s with funds := s.funds.tail, history := .sent o :: s.history})
    (∀ v, issueAndWait o k s park v =
      some (k v, ⟨[], s.funds.tail, .result o v :: s.history⟩)) ↔
      s.grants.head? = some (.spend o) ∧ s.funds.head? = some o ∧
        resumed.1 = k ∧ resumed.2.funds = s.funds.tail ∧
        resumed.2.history = .sent o :: s.history := by
  dsimp only
  by_cases ok : s.grants.head? = some (.spend o) ∧ s.funds.head? = some o
  · have issued : step (.issue o) s =
        some (.issued o, {s with funds := s.funds.tail, history := .sent o :: s.history}) := by
      simp [step, ok]
    simp only [issueAndWait, issued, ok.1, ok.2, true_and]
    exact handoff_iff o (park (k, {s with funds := s.funds.tail, history := .sent o :: s.history}))
        k s.funds.tail s.history
  · have refused : step (.issue o) s = none := by simp [step, ok]
    exact ⟨fun h => by simpa [issueAndWait, refused] using h .returned,
      fun h => (ok ⟨h.1, h.2.1⟩).elim⟩

/-- Keeping only the pending receipt passes a test with an empty history.
The first older receipt separates it from the correct handoff. -/
theorem head_only_iff (o : Operation) (k : Verdict → α)
    (g : List Grant) (tail : List Operation) (past : List Mark) :
    let s : Layers := ⟨.spend o :: g, o :: tail, past⟩
    let drop : Pending α → Pending α := fun p => (p.1, {p.2 with history := p.2.history.take 1})
    (∀ v, issueAndWait o k s drop v = some (k v, ⟨[], tail, .result o v :: past⟩)) ↔
      past = [] := by
  dsimp only
  simp [issueAndWait, step, complete, eq_comm]
  exact ⟨fun h => h .uncertain, fun h _ => h⟩

#print axioms complete_iff
#print axioms handoff_iff
#print axioms compose_iff
#print axioms head_only_iff

end Mettapedia.Machines.IterController.Suspension
