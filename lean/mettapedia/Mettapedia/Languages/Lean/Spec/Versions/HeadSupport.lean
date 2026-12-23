module

public import Mettapedia.Languages.Lean.Spec.Versions.HeadRepair
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionReplay

/-!
# From a declaration journal to a safe head computation

Record the names contributed by each kind of replay event. Changing
one declaration can affect its symbol at every universe instantiation.
The environment profile, universe context and safety are fixed. The
word covers head reads only. It cannot certify conversion or typing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Head

open _root_.Lean (Name DefinitionSafety)
open Core Theory
open Mettapedia.Machines SupportWord SparseOccupancy

def declared (v : Revision) : Event → List ConstInfo
  | .constant ci => [ci]
  | .simultaneous U s ds => mutualInfos U s ds
  | .quotient => v.quotientConstants
  | .family r => r.records

def names (v : Revision) (log : List Event) : List Name :=
  log.flatMap fun e => (declared v e).map ConstInfo.name

private theorem next_revision (t : Theory) (e : Event) :
    (e.next t).revision = t.revision := by cases e <;> rfl

private theorem next_lookup (t : Theory) (e : Event) (n : Name)
    (miss : n ∉ (declared t.revision e).map ConstInfo.name) :
    (e.next t).env.lookup n = t.env.lookup n := by
  rw [Event.next_eq]
  have h := Env.lookup_foldl_extend_of_not_mem (E := t.env) miss
  cases e <;> exact h

theorem unchanged (t : Theory) (log : List Event) (n : Name)
    (miss : n ∉ names t.revision log) :
    (Core.result t log).visible.lookup n = t.visible.lookup n := by
  induction log generalizing t with
  | nil => rfl
  | cons e more ih =>
    simp only [names,List.flatMap_cons,List.mem_append,not_or] at miss
    change (Core.result (e.next t) more).visible.lookup n = _
    rw [ih (e.next t) (by rw [next_revision]; exact miss.2)]
    rw [Theory.visible,Theory.visible,next_revision]
    cases t.revision with
    | v436 => exact next_lookup t e n miss.1
    | v438 => exact congrArg (Option.map ConstInfo.hideProof) (next_lookup t e n miss.1)

variable (lane : Lane Name)

def byName : Lane Key := fun k => lane k.1

def writes (v : Revision) (log : List Event) : Word :=
  summarize lane (names v log)

/-- New definitions, simultaneous groups, quotient installation and the
whole inductive record vector all use the same test. An absent observation
counts as a read of the name as well. -/
theorem covers_events (t : Theory) (U : Nat) (s : DefinitionSafety) (log : List Event) :
    Changes (byName lane) (symbol t U s) (symbol (Core.result t log) U s)
      (writes lane t.revision log) := by
  intro k changed
  apply covers lane (names t.revision log) k.1
  by_contra miss
  exact changed (symbol_depends (unchanged t log k.1 miss).symm)

def cached (t : Theory) (U : Nat) (s : DefinitionSafety) (n : Nat) (q : Residual) :=
  service.machine.prepare (byName lane) (symbol t U s) n q

theorem after_events (t : Theory) (U : Nat) (s : DefinitionSafety) (log : List Event)
    (n m : Nat) (q : Residual) :
    let later := Core.result t log
    service.machine.refresh (byName lane) (symbol later U s) m q
        (writes lane t.revision log) (cached lane t U s n q) =
      (cached lane later U s m q, (repair later U s m (checkpoint t U s n q)).2) :=
  service.machine.refresh_exact (byName lane) (covers_events lane t U s log) n m q

theorem after_events_answer (t : Theory) (U : Nat) (s : DefinitionSafety) (log : List Event)
    (n m : Nat) (q : Residual) :
    let later := Core.result t log
    let refreshed := service.machine.refresh (byName lane) (symbol later U s) m q
      (writes lane t.revision log) (cached lane t U s n q)
    status m refreshed.1.reply.answer = answer later U s m q := by
  dsimp only
  rw [after_events,cached,AdaptiveSlice.Machine.prepare_reply]
  rfl

/-- Replacing a suffix of a log retracts the names of the old suffix
and installs those of the new one. The common prefix contributes no bits.
Opaque visibility is computed at the same revision on both sides. -/
theorem covers_replacement (base : Theory) (U : Nat) (s : DefinitionSafety)
    (left right : List Event) :
    Changes (byName lane) (symbol (Core.result base left) U s)
      (symbol (Core.result base right) U s)
      (writes lane base.revision left ||| writes lane base.revision right) :=
  (covers_events lane base U s left).symm.then_change (covers_events lane base U s right)

theorem after_replacement (base : Theory) (U : Nat) (s : DefinitionSafety)
    (left right : List Event) (n m : Nat) (q : Residual) :
    let prior := Core.result base left
    let later := Core.result base right
    service.machine.refresh (byName lane) (symbol later U s) m q
        (writes lane base.revision left ||| writes lane base.revision right)
        (cached lane prior U s n q) =
      (cached lane later U s m q, (repair later U s m (checkpoint prior U s n q)).2) :=
  service.machine.refresh_exact (byName lane)
    (covers_replacement lane base U s left right) n m q

end Mettapedia.Languages.Lean.Spec.Revision.Head
