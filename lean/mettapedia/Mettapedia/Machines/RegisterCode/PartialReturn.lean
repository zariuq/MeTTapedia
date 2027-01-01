module

public import Mettapedia.Machines.RegisterCode

/-!
# A second return for register code

An admitted producer can finish with one answer or with no answer.
A decline is a different observation. A suspended producer has made
none of these observations. The latter distinction is why there is no
rule concluding absence from a bound on execution.

The semantic account uses nested calls. The machine groups pending
continuations by their nearest handler. A failed search can then
discard an entire segment in one transfer. A successful return pops
the handler *before* selecting the ordinary arm. Both continuations
capture their own live inputs.

This is the two-continuation account of success and failure for a
deterministic fragment. See also Hutton and Wright, *Compiling
Exceptions Correctly* (2004), on separate exits from a protected
expression and administrative stack unwinding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.Partial

variable {V K : Type}

inductive Reply (V : Type) where
  | decline
  | empty
  | one (v : V)
  deriving DecidableEq

/-- Only completed results publish a bag. An error that is a value
of the source dialect is still a value. -/
def Reply.report : Reply V → Option (List V)
  | .decline => none
  | .empty => some []
  | .one v => some [v]

theorem Reply.report_injective : Function.Injective (@Reply.report V) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [report]

/-- Classifying a completed list requires seeing its end. Multiple
answers require the full search mechanism. -/
def classify : List V → Reply V
  | [] => .empty
  | [v] => .one v
  | _ :: _ :: _ => .decline

theorem classify_iff (xs : List V) :
    (classify xs).report = some xs ↔ xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp [classify, Reply.report]
  | _ :: _ :: _ => simp [classify, Reply.report]

/-- A return address for a value and an optional handler for
completed absence. A handler is in scope only over the producer. -/
structure Frame (V K : Type) where
  value : V → K
  absent : Option K

def Frame.next (frame : Frame V K) : Reply V → Option K
  | .decline => none
  | .empty => frame.absent
  | .one v => some (frame.value v)

inductive Action (V K : Type) where
  | finish (result : Reply V)
  | tail (entry : K)
  | ask (entry : K) (frame : Frame V K)

abbrev Flow (V K : Type) := K → Action V K

/-- Independent call-tree semantics. Count one control transfer per
visited entry, including jumps and the two kinds of return. A block
can have an additional, separate internal instruction cost. -/
inductive Returns (act : Flow V K) : K → Reply V → ℕ → Prop where
  | finish {k r} : act k = .finish r → Returns act k r 1
  | tail {k x r n} : act k = .tail x → Returns act x r n → Returns act k r (n+1)
  | escape {k x f r n} : act k = .ask x f → Returns act x r n → f.next r = none →
      Returns act k r (n+1)
  | resume {k x f mid y r n m} : act k = .ask x f → Returns act x mid n →
      f.next mid = some y → Returns act y r m → Returns act k r (n+m+1)

/-- Ordinary return addresses up to the nearest protected producer.
An outer segment is saved only by an entry with an absence handler. -/
inductive Stack (V K : Type) where
  | root (ordinary : List (V → K))
  | guard (ordinary : List (V → K)) (pass : V → K) (miss : K) (outer : Stack V K)

namespace Stack

def push (s : Stack V K) (f : Frame V K) : Stack V K :=
  match f.absent with
  | some absent => .guard [] f.value absent s
  | none =>
    match s with
    | .root more => .root (f.value :: more)
    | .guard more hit miss outer => .guard (f.value :: more) hit miss outer

def ordinary : Stack V K → List (V → K)
  | .root xs | .guard xs .. => xs

def handler : Stack V K → Option (K × Stack V K)
  | .root _ => none
  | .guard _ _ miss outer => some (miss,outer)

/-- A saved failure link is unchanged by arbitrarily many ordinary
calls, even when they have nonempty normal continuations. -/
theorem nearest (s : Stack V K) (calls : List (V → K)) :
    (calls.foldl (fun t k => t.push ⟨k,none⟩) s).handler = s.handler ∧
    (calls.foldl (fun t k => t.push ⟨k,none⟩) s).ordinary = calls.reverse ++ s.ordinary := by
  induction calls generalizing s with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    cases s <;> simp [handler,ordinary,push]

end Stack

inductive State (V K : Type) where
  | run (entry : K) (stack : Stack V K)
  | done (result : Reply V)

/-- The only reads for absence are the current failure link and the
handler's saved entry. Ordinary return slots are not traversed. -/
def route (s : Stack V K) : Reply V → State V K
  | .decline => .done .decline
  | .empty =>
    match s.handler with
    | none => .done .empty
    | some (handler,outer) => .run handler outer
  | .one v =>
    match s with
    | .root [] => .done (.one v)
    | .root (k :: ks) => .run (k v) (.root ks)
    | .guard [] go _ outer => .run (go v) outer
    | .guard (k :: ks) go miss outer => .run (k v) (.guard ks go miss outer)

theorem route_push (s : Stack V K) (f : Frame V K) (r : Reply V) :
    route (s.push f) r =
      match f.next r with
      | none => route s r
      | some x => .run x s := by
  obtain ⟨go, _ | miss⟩ := f <;> cases s <;> cases r <;> rfl

theorem unwind (s : Stack V K) (calls : List (V → K)) (go : V → K) (miss : K) :
    route (calls.foldl (fun t k => t.push ⟨k,none⟩) (s.push ⟨go,some miss⟩)) .empty =
      .run miss s := by
  rw [route, (Stack.nearest ..).1]
  rfl

def advance (act : Flow V K) (k : K) (s : Stack V K) : State V K :=
  match act k with
  | .finish r => route s r
  | .tail x => .run x s
  | .ask x f => .run x (s.push f)

def machine (act : Flow V K) : MachineCore K where
  State := State V K
  load k := .run k (.root [])
  step
    | .run k s => some (advance act k s)
    | .done _ => none

end Mettapedia.Machines.RegisterCode.Partial
