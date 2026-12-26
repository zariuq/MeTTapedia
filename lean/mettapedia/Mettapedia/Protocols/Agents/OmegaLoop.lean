module

public import Mathlib.Tactic

/-!
# Omega's main loop: input, budget, wake-ups and tool-call accounting

A model of one iteration of the main loop of Omega (upstream main 88c84bee21,
`src/loop.metta`), the PeTTa agent framework whose Python helpers are being
ported to MeTTa. Each iteration receives a message, decides whether it is new,
spends or refills a loop budget, and runs at most one model turn. A turn sends
the context and the conversation to a model provider and executes the tool
calls in its response, appending one tool message per call.

Proved here:
* a message is new exactly when it is non-empty and differs from the previous
  one; a repeated or empty message never refills the budget;
* without new input and without a wake-up, a run of iterations makes at most as
  many turns as the budget it started with, so one input buys at most
  `maxNewInputLoops` turns;
* a wake-up refills the budget only after `wakeupInterval` has passed since the
  last turn; before that an exhausted, uninformed agent stays quiet;
* after a turn, the tool messages answer exactly the response's tool calls, in
  order, provided the two views of the response (its call list and its parsed
  commands) list the same call ids; that agreement is a contract on the
  provider helpers, which the port must keep.

Boundaries: messages are strings and time is a natural number of seconds; the
prompt, history, memory and the effects of commands are outside the model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.Agents.OmegaLoop

/-- The loop's settings: `maxNewInputLoops`, `maxWakeLoops`, `wakeupInterval`. -/
structure Settings where
  newInputLoops : ℕ
  wakeLoops : ℕ
  wakeInterval : ℕ

/-- What the loop keeps between iterations. -/
structure State where
  loops : ℤ
  prevMsg : String
  nextWakeAt : ℕ

/-- A received message is new when it is non-empty and differs from the previous one. -/
def isNew (s : State) (msg : String) : Bool :=
  decide (msg ≠ "") && decide (msg ≠ s.prevMsg)

/-- One iteration after the first: decrement, read the message, refill on new input, and
either take a turn (setting the next wake-up) or, when the budget is spent, wake up if
the wake-up time has passed. Returns the new state and whether a turn ran. -/
def step (cfg : Settings) (s : State) (msg : String) (now : ℕ) : State × Bool :=
  let loops0 := s.loops - 1
  let fresh := isNew s msg
  let prev := if msg ≠ "" then msg else s.prevMsg
  let loops1 := if fresh then (cfg.newInputLoops : ℤ) else loops0
  if 0 < loops1 then
    (⟨loops1, prev, now + cfg.wakeInterval⟩, true)
  else if s.nextWakeAt < now then
    (⟨1 + cfg.wakeLoops, prev, s.nextWakeAt⟩, false)
  else
    (⟨loops1, prev, s.nextWakeAt⟩, false)

/-- **New input is non-empty and different.** -/
theorem isNew_iff (s : State) (msg : String) :
    isNew s msg = true ↔ msg ≠ "" ∧ msg ≠ s.prevMsg := by
  simp [isNew]

/-- **A repeated message refills nothing.** -/
theorem repeat_not_new (s : State) : isNew s s.prevMsg = false := by
  simp [isNew]

/-- An iteration that is neither new input nor a due wake-up lowers the budget by one,
and runs a turn only if budget remained. -/
theorem quiet_step (cfg : Settings) (s : State) (msg : String) (now : ℕ)
    (hn : isNew s msg = false) (hw : ¬ s.nextWakeAt < now ∨ 0 < s.loops - 1) :
    (step cfg s msg now).1.loops = s.loops - 1 ∧
      ((step cfg s msg now).2 = true ↔ 0 < s.loops - 1) := by
  unfold step
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  by_cases h : 0 < s.loops - 1
  · have h1 : 1 < s.loops := by omega
    simp [h1]
  · have hw' : ¬ s.nextWakeAt < now := by
      rcases hw with hw | hw
      · exact hw
      · exact absurd hw h
    have h1 : ¬ 1 < s.loops := by omega
    simp [h1, hw']

/-- Run iterations on a list of (message, time) inputs; count the turns. -/
def run (cfg : Settings) : State → List (String × ℕ) → State × ℕ
  | s, [] => (s, 0)
  | s, (msg, now) :: rest =>
    let r := step cfg s msg now
    let tail := run cfg r.1 rest
    (tail.1, tail.2 + if r.2 then 1 else 0)

/-- No input in the run is new, and no iteration finds a wake-up due. -/
def Quiet (cfg : Settings) : State → List (String × ℕ) → Prop
  | _, [] => True
  | s, (msg, now) :: rest =>
    isNew s msg = false ∧ ¬ s.nextWakeAt < now ∧ Quiet cfg (step cfg s msg now).1 rest

/-- **A budget bounds the turns**: a quiet run makes at most `max 0 (loops - 1)` turns,
so at most as many as the budget it starts with. -/
theorem quiet_turns_le (cfg : Settings) :
    ∀ (inputs : List (String × ℕ)) (s : State), Quiet cfg s inputs →
      ((run cfg s inputs).2 : ℤ) ≤ max 0 (s.loops - 1) := by
  intro inputs
  induction inputs with
  | nil => intro s _; simp [run]
  | cons x rest ih =>
    intro s hq
    obtain ⟨msg, now⟩ := x
    obtain ⟨hn, hw, hrest⟩ := hq
    have hs := quiet_step cfg s msg now hn (Or.inl hw)
    have ht := ih _ hrest
    rw [hs.1] at ht
    simp only [run]
    by_cases h : 0 < s.loops - 1
    · have hturn : (step cfg s msg now).2 = true := hs.2.mpr h
      simp only [hturn, ↓reduceIte]
      push_cast
      omega
    · have hturn : (step cfg s msg now).2 = false := by
        cases hb : (step cfg s msg now).2
        · rfl
        · exact absurd (hs.2.mp hb) h
      simp only [hturn, Bool.false_eq_true, ↓reduceIte]
      push_cast
      omega

/-- After new input the budget is `maxNewInputLoops`. -/
theorem new_input_refills (cfg : Settings) (s : State) (msg : String) (now : ℕ)
    (hn : isNew s msg = true) (hpos : 0 < cfg.newInputLoops) :
    (step cfg s msg now).2 = true ∧ (step cfg s msg now).1.loops = cfg.newInputLoops := by
  unfold step
  simp [hn, hpos]

/-- **One input buys at most `maxNewInputLoops` turns** while nothing new arrives and no
wake-up is due: the turn it triggers, and at most `maxNewInputLoops - 1` more. -/
theorem turns_per_input (cfg : Settings) (s : State) (msg : String) (now : ℕ)
    (rest : List (String × ℕ)) (hn : isNew s msg = true) (hpos : 0 < cfg.newInputLoops)
    (hq : Quiet cfg (step cfg s msg now).1 rest) :
    (run cfg s ((msg, now) :: rest)).2 ≤ cfg.newInputLoops := by
  have h1 := new_input_refills cfg s msg now hn hpos
  have h2 := quiet_turns_le cfg rest _ hq
  rw [h1.2] at h2
  simp only [run, h1.1, ↓reduceIte]
  have : ((run cfg (step cfg s msg now).1 rest).2 : ℤ) ≤ cfg.newInputLoops - 1 := by
    have : (0 : ℤ) < cfg.newInputLoops := by exact_mod_cast hpos
    omega
  omega

/-- **A turn sets the next wake-up one interval later.** -/
theorem turn_sets_wake (cfg : Settings) (s : State) (msg : String) (now : ℕ)
    (h : (step cfg s msg now).2 = true) :
    (step cfg s msg now).1.nextWakeAt = now + cfg.wakeInterval := by
  unfold step at h ⊢
  by_cases h1 : 0 < (if isNew s msg = true then (cfg.newInputLoops : ℤ) else s.loops - 1)
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte] at h
    split_ifs at h

/-- **No early wake-up**: with the budget spent and nothing new, no turn runs and the
budget stays spent until the wake-up time has passed. -/
theorem quiet_before_wake (cfg : Settings) (s : State) (msg : String) (now : ℕ)
    (hn : isNew s msg = false) (hspent : s.loops ≤ 1) (hearly : now ≤ s.nextWakeAt) :
    (step cfg s msg now).2 = false ∧ (step cfg s msg now).1.loops ≤ 0 := by
  have hw : ¬ s.nextWakeAt < now := by omega
  have h := quiet_step cfg s msg now hn (Or.inl hw)
  refine ⟨?_, by omega⟩
  cases hb : (step cfg s msg now).2
  · rfl
  · have := h.2.mp hb
    omega

/-! ## Tool-call accounting -/

/-- Conversation entries the loop appends after a model response. -/
inductive Entry
  | assistant (callIds : List String)
  | tool (callId : String) (content : String)
  deriving DecidableEq

/-- The entries appended after a response: the assistant's tool-call message (when the
response is not empty) and one tool message per parsed command, in order. -/
def appended (callIds : List String) (parsed : List (String × String))
    (result : String → String) : List Entry :=
  (if callIds = [] then [] else [Entry.assistant callIds]) ++
    parsed.map (fun c => Entry.tool c.1 (result c.2))

/-- The call ids answered by tool messages. -/
def answered : List Entry → List String
  | [] => []
  | Entry.tool i _ :: rest => i :: answered rest
  | Entry.assistant _ :: rest => answered rest

theorem answered_map (parsed : List (String × String)) (result : String → String) :
    answered (parsed.map (fun c => Entry.tool c.1 (result c.2))) = parsed.map Prod.fst := by
  induction parsed with
  | nil => rfl
  | cons c rest ih => simp [answered, ih]

/-- **Every tool call is answered once, in order**, when the response's call list and its
parsed commands agree on the call ids. -/
theorem tool_calls_answered (callIds : List String) (parsed : List (String × String))
    (result : String → String) (agree : parsed.map Prod.fst = callIds) :
    answered (appended callIds parsed result) = callIds := by
  unfold appended
  split_ifs with h
  · simp only [List.nil_append]
    rw [answered_map, agree]
  · simp only [List.singleton_append, answered]
    rw [answered_map, agree]

/-- **Without that agreement the accounting breaks**: a parsed command list that drops a
call leaves it unanswered. -/
theorem disagreement_leaves_unanswered :
    answered (appended ["a", "b"] [("a", "cmd")] id) ≠ ["a", "b"] := by
  decide

end Mettapedia.Protocols.Agents.OmegaLoop
