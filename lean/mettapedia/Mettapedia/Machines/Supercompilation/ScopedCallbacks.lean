module

public import Mettapedia.Machines.Supercompilation.Driving

/-!
# Specialization of a scoped operation with a borrowed callback

A question may wait for its owner. Waiting can be interrupted before any
share is retained. Each visit can then install a temporary callback. The
private binding ends before the next visit, and the gate opens before a
last share is released. A host action can have effects even when it fails.

The source is a dialogue with higher-order continuations. Specialization
drives the static choice of capture, compiles the remaining tests to binary
branches and fuses returns with their continuations. Dynamic polls remain
distinct requests. Equality of dialogues observes every reply path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Supercompilation.Scoped

variable {Owner Effect World : Type}

inductive Status where
  | done | interrupted | refused | unavailable
  deriving DecidableEq, Repr

inductive Step (Effect : Type) where
  | poll
  | perform (effect : Effect)
  deriving DecidableEq, Repr

inductive Request (Owner Effect : Type) where
  | attempt
  | poll (owner : Owner)
  | install (owner : Owner)
  | perform (effect : Effect)
  deriving DecidableEq, Repr

inductive Action (Owner : Type) where
  | retain (owner : Owner)
  | clear (owner : Owner)
  | unlock
  | release (owner : Owner)
  deriving DecidableEq, Repr

inductive Dialogue (Owner Effect : Type) where
  | finish (status : Status)
  | ask (request : Request Owner Effect) (next : Bool → Dialogue Owner Effect)
  | act (action : Action Owner) (next : Dialogue Owner Effect)

namespace Dialogue

def bind : Dialogue Owner Effect → (Status → Dialogue Owner Effect) → Dialogue Owner Effect
  | .finish s, k => k s
  | .ask q next, k => .ask q fun b => (next b).bind k
  | .act a next, k => .act a (next.bind k)

theorem bind_assoc (d : Dialogue Owner Effect) (f g : Status → Dialogue Owner Effect) :
    (d.bind f).bind g = d.bind (fun s => (f s).bind g) := by
  induction d with
  | finish => rfl
  | ask q next ih => simp only [bind, ih]
  | act a next ih => simp only [bind, ih]

end Dialogue

/-- An operation runs through the first failing step, inclusive. -/
def body (owner : Option Owner) : List (Step Effect) → Dialogue Owner Effect
  | [] => .finish .done
  | .perform e :: more =>
    .ask (.perform e) fun ok => if ok then body owner more else .finish .refused
  | .poll :: more =>
    match owner with
    | none => body none more
    | some x => .ask (.poll x) fun stop => if stop then .finish .interrupted else body owner more

/-- Setup can fail without installing anything. Every completed installation
has a matching clear, irrespective of how execution leaves the body. -/
def visit (owner : Option Owner) (steps : List (Step Effect)) : Dialogue Owner Effect :=
  match owner with
  | none => body none steps
  | some x => .ask (.install x) fun installed =>
    if installed then (body owner steps).bind fun s => .act (.clear x) (.finish s)
    else .finish .unavailable

def visits (owner : Option Owner) : List (List (Step Effect)) → Dialogue Owner Effect
  | [] => .finish .done
  | row :: rest => (visit owner row).bind fun s =>
    if s = .done then visits owner rest else .finish s

/-- The budget bounds attempts to enter. It never limits execution once
the gate has been obtained. Waiting polls use the caller's borrow. -/
def enter (owner : Option Owner) : Nat → Dialogue Owner Effect
  | 0 => .finish .unavailable
  | n+1 =>
    let tryGate := Dialogue.ask .attempt fun ok => if ok then .finish .done else enter owner n
    match owner with
    | none => tryGate
    | some x => .ask (.poll x) fun stop => if stop then .finish .interrupted else tryGate

def inside (owner : Option Owner) (rows : List (List (Step Effect))) : Dialogue Owner Effect :=
  match owner with
  | none => (visits none rows).bind fun s => .act .unlock (.finish s)
  | some x => .act (.retain x) ((visits owner rows).bind fun s =>
      .act .unlock (.act (.release x) (.finish s)))

def source (owner : Option Owner) (attempts : Nat) (rows : List (List (Step Effect))) :
    Dialogue Owner Effect :=
  (enter owner attempts).bind fun s => if s = .done then inside owner rows else .finish s

/-- Closed residual control contains no optional callbacks and no operation
for constructing or applying a host continuation. -/
inductive Code (Owner Effect : Type) where
  | halt (status : Status)
  | branch (q : Request Owner Effect) (yes no : Code Owner Effect)
  | emit (a : Action Owner) (next : Code Owner Effect)

def Code.meaning : Code Owner Effect → Dialogue Owner Effect
  | .halt s => .finish s
  | .emit a k => .act a k.meaning
  | .branch q l r => .ask q fun b => if b then l.meaning else r.meaning

abbrev Exit (Owner Effect : Type) := Status → Code Owner Effect

def lowerBody (owner : Option Owner) (k : Exit Owner Effect) :
    List (Step Effect) → Code Owner Effect
  | [] => k .done
  | .perform e :: more => .branch (.perform e) (lowerBody owner k more) (k .refused)
  | .poll :: more =>
    match owner with
    | none => lowerBody none k more
    | some x => .branch (.poll x) (k .interrupted) (lowerBody owner k more)

def lowerVisit (owner : Option Owner) (k : Exit Owner Effect) (row : List (Step Effect)) :
    Code Owner Effect :=
  match owner with
  | none => lowerBody none k row
  | some x =>
    let close := fun s => Code.emit (.clear x) (k s)
    .branch (.install x) (lowerBody owner close row) (k .unavailable)

def lowerVisits (owner : Option Owner) (k : Exit Owner Effect) :
    List (List (Step Effect)) → Code Owner Effect
  | [] => k .done
  | row :: rest =>
    let next := lowerVisits owner k rest
    lowerVisit owner (fun s => if s = .done then next else k s) row

def lowerEntry (owner : Option Owner) (success : Code Owner Effect) : Nat → Code Owner Effect
  | 0 => .halt .unavailable
  | n+1 =>
    let attempt := Code.branch .attempt success (lowerEntry owner success n)
    match owner with
    | none => attempt
    | some x => .branch (.poll x) (.halt .interrupted) attempt

def compile (owner : Option Owner) (attempts : Nat) (rows : List (List (Step Effect))) :
    Code Owner Effect :=
  let release := fun s =>
    match owner with
    | none => Code.halt s
    | some x => .emit (.release x) (.halt s)
  let work := lowerVisits owner (fun s => .emit .unlock (release s)) rows
  lowerEntry owner (match owner with | none => work | some x => .emit (.retain x) work) attempts

theorem lowerBody_correct (owner : Option Owner) (k : Exit Owner Effect) (row : List (Step Effect)) :
    (lowerBody owner k row).meaning = (body owner row).bind (fun s => (k s).meaning) := by
  induction row with
  | nil => rfl
  | cons step more ih =>
    cases step <;> cases owner <;>
      simp only [lowerBody, body, Code.meaning, Dialogue.bind, ih] <;>
      congr 1 <;> funext b <;> cases b <;> rfl

theorem lowerVisit_correct (owner : Option Owner) (k : Exit Owner Effect) (row : List (Step Effect)) :
    (lowerVisit owner k row).meaning = (visit owner row).bind (fun s => (k s).meaning) := by
  cases owner with
  | none => exact lowerBody_correct none k row
  | some x =>
    simp only [lowerVisit, visit, Code.meaning, Dialogue.bind]
    congr 1
    funext b
    cases b <;> simp [lowerBody_correct, Dialogue.bind_assoc, Dialogue.bind, Code.meaning]

theorem lowerVisits_correct (owner : Option Owner) (k : Exit Owner Effect)
    (rows : List (List (Step Effect))) :
    (lowerVisits owner k rows).meaning = (visits owner rows).bind (fun s => (k s).meaning) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [lowerVisits, lowerVisit_correct, visits, Dialogue.bind_assoc]
    congr 1
    funext s
    split <;> simp only [ih, Dialogue.bind]

theorem lowerEntry_correct (owner : Option Owner) (success : Code Owner Effect) (n : Nat) :
    (lowerEntry owner success n).meaning = (enter owner n).bind
      (fun s => if s = .done then success.meaning else .finish s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases owner <;> simp only [lowerEntry, Code.meaning, enter, Dialogue.bind, ih] <;>
      congr 1 <;> funext b <;> cases b <;> simp [Dialogue.bind]
    funext answer
    cases answer <;> rfl

theorem compile_correct (owner : Option Owner) (attempts : Nat) (rows : List (List (Step Effect))) :
    (compile owner attempts rows).meaning = source owner attempts rows := by
  unfold compile source
  rw [lowerEntry_correct]
  cases owner <;> simp only [Code.meaning, lowerVisits_correct, inside]

/-! ## Observations in an effectful world -/

inductive Event (Owner Effect : Type) where
  | reply (request : Request Owner Effect) (response : Bool)
  | action (a : Action Owner)
  deriving DecidableEq, Repr

structure Host (Owner Effect World : Type) where
  ask : Request Owner Effect → World → Bool × World
  act : Action Owner → World → World

structure Report (Owner Effect World : Type) where
  status : Status
  world : World
  trace : List (Event Owner Effect)
  deriving DecidableEq, Repr

variable (h : Host Owner Effect World)

def Report.prepend (e : Event Owner Effect) (r : Report Owner Effect World) :=
  { r with trace := e :: r.trace }

def play : Dialogue Owner Effect → World → Report Owner Effect World
  | .finish s, w => ⟨s,w,[]⟩
  | .act a next, w => (play next (h.act a w)).prepend (.action a)
  | .ask q next, w =>
    let reply := h.ask q w
    (play (next reply.1) reply.2).prepend (.reply q reply.1)

/-- A forward executor accumulates events in reverse, avoiding append in each branch. -/
def execute : Code Owner Effect → World → List (Event Owner Effect) → Report Owner Effect World
  | .halt s, w, rev => ⟨s,w,rev.reverse⟩
  | .emit a k, w, rev => execute k (h.act a w) (.action a :: rev)
  | .branch q l r, w, rev =>
    let reply := h.ask q w
    let rev' := Event.reply q reply.1 :: rev
    if reply.1 then execute l reply.2 rev' else execute r reply.2 rev'

theorem execute_meaning (c : Code Owner Effect) (w : World) (rev : List (Event Owner Effect)) :
    execute h c w rev =
      let r := play h c.meaning w
      { r with trace := rev.reverse ++ r.trace } := by
  induction c generalizing w rev with
  | halt => simp [execute, Code.meaning, play]
  | emit a k ih => simp [execute, ih, Code.meaning, play, Report.prepend]
  | branch q l r yes no =>
    cases answer : (h.ask q w).1 <;>
      simp [execute, Code.meaning, play, Report.prepend, answer, yes, no]

theorem execution (owner : Option Owner) (attempts : Nat) (rows : List (List (Step Effect)))
    (w : World) :
    execute h (compile owner attempts rows) w [] = play h (source owner attempts rows) w := by
  simp [execute_meaning, compile_correct]

/-- Descriptors may depend on the caller, method, active captures and their revisions.
Only their selection uses the pure driving graph. The selected operation still
interacts with the live world at each dynamic request. -/
structure Operation (Owner Effect : Type) where
  owner : Option Owner
  attempts : Nat
  rows : List (List (Step Effect))

theorem guarded_execution {Authority Config Key Value : Type}
    [DecidableEq Config] [DecidableEq Authority] [DecidableEq Value]
    (describe : Authority → Description Config Key Value (Operation Owner Effect))
    (built : Authority) (blocks : Graph (describe built))
    (current : Authority) (memory : Key → Value) (config : Config) (w : World) :
    let chosen := (dispatch describe built blocks current memory config).answer.view
    let requested := (ReadOnlyQuery.run memory (describe current config)).answer.view
    execute h (compile chosen.owner chosen.attempts chosen.rows) w [] =
      play h (source requested.owner requested.attempts requested.rows) w := by
  rw [dispatch_exact]
  exact execution _ _ _ _ _

end Mettapedia.Machines.Supercompilation.Scoped
