module

public import Mettapedia.GSLT.Parsing.ScopedGrammarPatch

/-!
# Named sections with two undo logs

The reference semantics saves all tables on entry. Its frame
projection uses the existing explicit local boundaries. The executable
grammar state keeps one log of displaced production buckets and one
of displaced priority classes per open section. Closing a section
consults only the innermost name and records the restoration cost.
A fresh file drops the open sections while retaining their entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar

variable {N P : Type}

inductive Event (N P : Type)
  | enter (name : N)
  | leave (name : N)
  | add (declaration : Declaration N P)
  | newFile
  deriving DecidableEq, Repr

structure Snapshot (N P : Type) where
  current : Source N P
  saved : List (N × Source N P) := []

structure Machine (N P : Type) where
  current : Stacks N P
  logs : List (N × Patch N) := []

namespace Snapshot

def enter (s : Snapshot N P) (name : N) : Snapshot N P :=
  ⟨s.current,(name,s.current) :: s.saved⟩

def leave [DecidableEq N] (s : Snapshot N P) (name : N) : Except (Fault N) (Snapshot N P) :=
  match s.saved with
  | [] => .error (.noSection name)
  | (n,old) :: rest =>
    if n = name then .ok ⟨old,rest⟩ else .error (.wrongEnd n name)

def add [DecidableEq N] (s : Snapshot N P) (d : Declaration N P) : Snapshot N P :=
  {s with current := sourceWrite s.current d}

def next [DecidableEq N] (g : Limits) (s : Snapshot N P) :
    Event N P → Except (Fault N) (Snapshot N P)
  | .enter n => .ok (s.enter n)
  | .leave n => s.leave n
  | .newFile => .ok ⟨s.current,[]⟩
  | .add d =>
    match sourceError g s.current d with
    | none => .ok (s.add d)
    | some e => .error e

/-- Only explicit local frames occur in this fragment. Section
names are matched on the separate named stack. -/
def grammar (s : Snapshot N P) :
    ScopedGrammarState.State N (Declaration N P) (Source N P) :=
  { ScopedGrammarState.initial s.current with
    frames := (s.current :: s.saved.map Prod.snd).map fun x => ⟨x,[],true⟩ }

theorem entered (s : Snapshot N P) (n : N) :
    (s.enter n).grammar = ScopedGrammarState.push s.grammar := rfl

theorem declared [DecidableEq N] (s : Snapshot N P) (d : Declaration N P) :
    (s.add d).grammar = ScopedGrammarState.localEntry sourceWrite d s.grammar := rfl

theorem closed [DecidableEq N] {s r : Snapshot N P} {n : N} (ok : s.leave n = .ok r) :
    r.grammar = ScopedGrammarState.pop s.grammar := by
  obtain ⟨cur,stack⟩ := s
  cases stack with
  | nil => contradiction
  | cons top rest =>
    obtain ⟨name,previous⟩ := top
    by_cases h : name = n
    · simp [leave,h] at ok
      cases ok
      rfl
    · simp [leave,h] at ok

end Snapshot

namespace Machine

def enter (s : Machine N P) (name : N) : Machine N P :=
  {s with logs := (name,{}) :: s.logs}

variable [DecidableEq N]

def close (s : Machine N P) (name : N) : Except (Fault N) (Machine N P × Nat) :=
  match s.logs with
  | [] => .error (.noSection name)
  | (n,old) :: rest =>
    if n = name then
      let restored := Patch.restore s.current old
      .ok (⟨restored.1,rest⟩,restored.2)
    else .error (.wrongEnd n name)

def add (s : Machine N P) (d : Declaration N P) : Machine N P :=
  match s.logs with
  | [] => ⟨publish s.current d,[]⟩
  | (n,old) :: rest =>
    let change := Patch.capture s.current old d
    ⟨change.1,(n,change.2) :: rest⟩

def next (g : Limits) (s : Machine N P) : Event N P → Except (Fault N) (Machine N P)
  | .enter n => .ok (s.enter n)
  | .leave n => (s.close n).map Prod.fst
  | .newFile => .ok ⟨s.current,[]⟩
  | .add d =>
    match error g s.current.observe d with
    | none => .ok (s.add d)
    | some e => .error e

/-- Recover the sequence of saved tables by successive restorations.
The updater itself never runs this reconstruction. -/
def snapshots : Stacks N P → List (N × Patch N) → List (N × Source N P)
  | _,[] => []
  | t,(name,undo) :: rest =>
    let prior := (Patch.restore t undo).1
    (name,expand prior.observe) :: snapshots prior rest

def view (s : Machine N P) : Snapshot N P := ⟨expand s.current.observe,snapshots s.current s.logs⟩

theorem current_add (s : Machine N P) (d : Declaration N P) :
    (s.add d).current = publish s.current d := by
  obtain ⟨t,stack⟩ := s
  cases stack with
  | nil => rfl
  | cons top rest => exact Patch.captured t top.2 d

theorem saved_add (s : Machine N P) (d : Declaration N P) :
    (s.add d).view.saved = s.view.saved := by
  obtain ⟨t,stack⟩ := s
  cases stack <;> simp only [view,add,snapshots,Patch.previous]

theorem view_add (s : Machine N P) (d : Declaration N P) : (s.add d).view = s.view.add d := by
  have kept := saved_add s d
  change Snapshot.mk (expand (s.add d).current.observe) (s.add d).view.saved =
    Snapshot.mk (sourceWrite (expand s.current.observe) d) s.view.saved
  rw [current_add,publishes,kept]

theorem view_enter (s : Machine N P) (name : N) :
    (s.enter name).view = s.view.enter name := rfl

theorem view_close (s : Machine N P) (name : N) :
    (s.close name).map (fun r => r.1.view) = s.view.leave name := by
  obtain ⟨t,stack⟩ := s
  cases stack with
  | nil => rfl
  | cons top rest =>
    obtain ⟨n,old⟩ := top
    by_cases eq : n = name <;> simp [close,Snapshot.leave,view,snapshots,eq,Except.map]

theorem view_next (g : Limits) (s : Machine N P) (e : Event N P) :
    (next g s e).map view = Snapshot.next g s.view e := by
  cases e with
  | enter | newFile => rfl
  | leave n =>
    rw [next,Snapshot.next,← view_close]
    cases s.close n <;> rfl
  | add d =>
    rw [next,Snapshot.next,show s.view.current = expand s.current.observe from rfl,← error_exact]
    cases error g s.current.observe d with
    | none => exact congrArg Except.ok (view_add s d)
    | some => rfl

end Machine
end Mettapedia.GSLT.Parsing.ScopedGrammar
