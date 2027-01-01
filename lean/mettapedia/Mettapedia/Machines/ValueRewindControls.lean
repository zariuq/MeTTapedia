module

public import Mettapedia.Machines.ValueRewindIndex
public import Mettapedia.Machines.TypeMemoCalls

/-!
# Controls for temporary values and optional type rows

These small stores distinguish immutable edges, cached answers,
references in the keys of comparisons, recycled generations and
the two separate pools of values. The last examples compare real
demand with syntax used as a prediction of repeated computation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ValueRewind.Examples

inductive Pool where
  | immediate
  | suspended
  | item
  deriving DecidableEq

def mark : Pool → Nat
  | .immediate => 5
  | .suspended => 2
  | .item => 7

abbrev Address := Location Pool
abbrev Memo := Entry Address Bool

def eligible : Memo := ⟨[(.immediate, 4)], [(.suspended, 1)], true⟩
def staleAnswer : Memo := ⟨[(.immediate, 4)], [(.suspended, 2)], true⟩
def staleKey : Memo := ⟨[(.item, 7)], [(.immediate, 4)], false⟩

theorem separate_pools :
    fits (below mark) eligible = true ∧ fits (below mark) staleAnswer = false ∧
    fits (below mark) staleKey = false ∧ below mark (.immediate, 2) = true := by decide

inductive Field where
  | type
  | head
  | pair
  deriving DecidableEq

def row : Row Address Field Bool :=
  ⟨[(.item, 6)], fun
    | .type => some eligible
    | .head => some staleAnswer
    | .pair => some staleKey⟩

theorem after :
    (prune (below mark) row).memo .type = some eligible ∧
    (prune (below mark) row).memo .head = none ∧
    (prune (below mark) row).memo .pair = none := ⟨rfl, rfl, rfl⟩

theorem epoch_alone :
    ¬Closed edges (fun _ => {row with memo := fun i =>
      if i = .pair then none else row.memo i}) (below mark) := by
  intro valid
  have wrong := valid (.immediate, 1) rfl (.suspended, 2)
    (.inr ⟨.head, staleAnswer, rfl, by decide⟩)
  contradiction

/-- Keeping a decoded row without its arguments cannot be repaired
merely by suppressing optional links. -/
theorem forgotten_items :
    ¬∃ repaired, Subtable (below mark) repaired
        (fun _ => {row with fixed := [(.item, 7)]}) ∧ Closed edges repaired (below mark) := by
  intro possible
  have wrong := (safe_repair_iff.mp possible) (.immediate, 1) rfl (.item, 7) List.mem_cons_self
  contradiction

/-- Reusing an old tag without clearing the table revives a private
key. The regular invalidation operation clears before wrap. -/
theorem wrapped :
    let cache : GenerationInvalidation.State Bool Memo :=
      ⟨2, fun _ => some ⟨1, staleKey⟩⟩
    GenerationInvalidation.project {cache with generation := 1} true = some staleKey ∧
    GenerationInvalidation.project (GenerationInvalidation.invalidate 2 cache) true = none := by
  simp [GenerationInvalidation.project, GenerationInvalidation.invalidate, GenerationInvalidation.initial]

end Mettapedia.Machines.ValueRewind.Examples

namespace Mettapedia.Machines.TypeMemo.Examples

open ReadOnlyQuery

def oddCheck : Procedure Nat Nat Nat Bool :=
  afterInference (fun n => if n = 0 then .error false else .ok (n+1))
    (fun n _ => if n % 2 = 1 then none else some true) (fun n => n * 3)

def both (key : Nat) : Routine Nat Nat Nat Bool (Reply Bool Nat Nat × Reply Bool Nat Nat) :=
  .read ⟨key, false, false⟩ fun guess =>
    .read ⟨key, true, false⟩ fun verified => .pure (guess,verified)

def never : Retain Nat Nat Nat := fun _ _ => false
def always : Retain Nat Nat Nat := fun _ _ => true
def vacant : Table Nat Nat Nat := fun _ => none

theorem unchecked_is_insufficient :
    (execute oddCheck always vacant (both 2)).result = (.ok (3, none), .error true) ∧
    (execute oddCheck never vacant (both 2)).result = (.ok (3, none), .error true) ∧
    (execute oddCheck always vacant (both 0)).result = (.error false, .error false) := by
  exact ⟨rfl, rfl, rfl⟩

def repeated : Nat → Routine Nat Nat Nat Bool Bool
  | 0 => .pure true
  | n+1 => .read ⟨3, true, false⟩ fun reply =>
    match reply with
    | .error _ => .pure false
    | .ok _ => repeated n

/-- One key, arbitrarily many tasks. Always skipping a row may repeat
all inference although no client ever needs a value. -/
theorem direct (n : Nat) : (execute oddCheck never vacant (repeated n)).searches = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + (execute oddCheck never vacant (repeated n)).searches = n + 1
    rw [ih, Nat.add_comm]

def remembered := (resolve oddCheck vacant ⟨3,true,false⟩ true).table

theorem reuse (n : Nat) : (execute oddCheck always remembered (repeated n)).searches = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + (execute oddCheck always remembered (repeated n)).searches = 0
    rw [ih]

theorem one_search_many_requests (n : Nat) :
    (execute oddCheck always vacant (repeated (n+1))).searches = 1 := by
  change 1 + (execute oddCheck always remembered (repeated n)).searches = 1
  rw [reuse]

end Mettapedia.Machines.TypeMemo.Examples
