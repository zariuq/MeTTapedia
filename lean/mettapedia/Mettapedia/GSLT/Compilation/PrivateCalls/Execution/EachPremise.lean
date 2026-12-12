module

public import Mathlib.Data.List.Basic

/-!
# A retained collection premise

For one active clause, each requested table supplies its available reply
prefix. The member cursor charges once for opening a member and once per
tested candidate. It saves the reply position within the member and the
unvisited suffix of the carrier. Table wakeups start another activation
with newly available replies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.EachPremise

variable {Member Reply : Type}

def select (answers : Member → List Reply) (accepts : Member → Reply → Bool) :
    List Member → Option (List Reply)
  | [] => some []
  | member :: later => do
    let reply ← (answers member).find? (accepts member)
    let rest ← select answers accepts later
    return reply :: rest

theorem select_isSome (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    (members : List Member) :
    (select answers accepts members).isSome ↔
      ∀ member ∈ members, ∃ reply ∈ answers member, accepts member reply := by
  induction members with
  | nil => simp [select]
  | cons member later ih =>
    have chosen := List.find?_isSome (xs := answers member) (p := accepts member)
    simp only [select, List.forall_mem_cons, ← chosen, ← ih]
    generalize (answers member).find? (accepts member) = current
    generalize select answers accepts later = rest
    cases current <;> cases rest <;> simp

inductive Cursor (Member Reply : Type) where
  | openMember (next : Member) (later : List Member) (reversed : List Reply)
  | candidate (current : Member) (reply : Reply) (replies : List Reply)
      (later : List Member) (reversed : List Reply)
  | returned (witnesses : List Reply)
  | refused

def Cursor.begin (members : List Member) (reversed : List Reply) : Cursor Member Reply :=
  match members with
  | [] => .returned reversed.reverse
  | member :: later => .openMember member later reversed

def Cursor.search (member : Member) (replies : List Reply) (later : List Member)
    (reversed : List Reply) : Cursor Member Reply :=
  match replies with
  | [] => .refused
  | reply :: rest => .candidate member reply rest later reversed

def step (answers : Member → List Reply) (accepts : Member → Reply → Bool) :
    Cursor Member Reply → Option (Cursor Member Reply)
  | .openMember member later reversed => some (Cursor.search member (answers member) later reversed)
  | .candidate member reply replies later reversed =>
    if accepts member reply then some (Cursor.begin later (reply :: reversed))
    else some (Cursor.search member replies later reversed)
  | .returned _ | .refused => none

def advance (answers : Member → List Reply) (accepts : Member → Reply → Bool) :
    Nat → Cursor Member Reply → Cursor Member Reply × Nat
  | 0, cursor => (cursor, 0)
  | work + 1, cursor =>
    match step answers accepts cursor with
    | none => (cursor, 0)
    | some next =>
      let out := advance answers accepts work next
      (out.1, out.2 + 1)

theorem advance_stopped (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    (cursor : Cursor Member Reply) (work : Nat) (stopped : step answers accepts cursor = none) :
    advance answers accepts work cursor = (cursor, 0) := by
  cases work <;> simp [advance, stopped]

theorem advance_split (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    (cursor : Cursor Member Reply) (first more : Nat) :
    advance answers accepts (first + more) cursor =
      let part := advance answers accepts first cursor
      let rest := advance answers accepts more part.1
      (rest.1, part.2 + rest.2) := by
  induction first generalizing cursor with
  | zero => simp [advance]
  | succ first ih =>
    rw [Nat.succ_add]
    cases moved : step answers accepts cursor with
    | none => simp [advance, moved, advance_stopped answers accepts cursor more moved]
    | some next =>
      simp only [advance, moved, ih next, Prod.mk.injEq, true_and]
      omega

def meaning (answers : Member → List Reply) (accepts : Member → Reply → Bool) :
    Cursor Member Reply → Option (List Reply)
  | .openMember member later reversed =>
    (select answers accepts (member :: later)).map (reversed.reverse ++ ·)
  | .candidate member reply replies later reversed => do
    let winner ← (reply :: replies).find? (accepts member)
    let rest ← select answers accepts later
    return reversed.reverse ++ winner :: rest
  | .returned witnesses => some witnesses
  | .refused => none

private theorem meaning_begin (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    (members : List Member) (reversed : List Reply) :
    meaning answers accepts (Cursor.begin members reversed) =
      (select answers accepts members).map (reversed.reverse ++ ·) := by
  cases members <;> simp [meaning, Cursor.begin, select]

private theorem meaning_search (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    (member : Member) (replies : List Reply) (later : List Member) (reversed : List Reply) :
    meaning answers accepts (Cursor.search member replies later reversed) = do
      let reply ← replies.find? (accepts member)
      let rest ← select answers accepts later
      return reversed.reverse ++ reply :: rest := by
  cases replies <;> simp [meaning, Cursor.search]

theorem step_preserves (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    {cursor next : Cursor Member Reply} (moved : step answers accepts cursor = some next) :
    meaning answers accepts next = meaning answers accepts cursor := by
  cases cursor with
  | openMember member later reversed =>
    have direct : Cursor.search member (answers member) later reversed = next :=
      Option.some.inj moved
    rw [← direct, meaning_search]
    simp only [meaning, select]
    generalize (answers member).find? (accepts member) = current
    generalize select answers accepts later = rest
    cases current <;> cases rest <;> rfl
  | candidate member reply replies later reversed =>
    by_cases valid : accepts member reply
    · have direct : Cursor.begin later (reply :: reversed) = next := by
        simpa [step, valid] using moved
      rw [← direct, meaning_begin]
      simp only [meaning, List.find?_cons, valid]
      generalize select answers accepts later = rest
      cases rest with
      | none => rfl
      | some witnesses => simp [List.reverse_cons, List.append_assoc]
    · have direct : Cursor.search member replies later reversed = next := by
        simpa [step, valid] using moved
      rw [← direct, meaning_search]
      simp [meaning, valid]
  | returned _ => simp [step] at moved
  | refused => simp [step] at moved

theorem advance_preserves (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    (work : Nat) (cursor : Cursor Member Reply) :
    meaning answers accepts (advance answers accepts work cursor).1 = meaning answers accepts cursor := by
  induction work generalizing cursor with
  | zero => rfl
  | succ work ih =>
    cases moved : step answers accepts cursor with
    | none => simp [advance, moved]
    | some next => simpa [advance, moved, ih] using step_preserves answers accepts moved

def memberBudget (answers : Member → List Reply) (members : List Member) : Nat :=
  (members.map fun member => (answers member).length + 1).sum

def Cursor.remaining (answers : Member → List Reply) : Cursor Member Reply → Nat
  | .openMember member later _ => memberBudget answers (member :: later)
  | .candidate _ _ replies later _ => replies.length + 1 + memberBudget answers later
  | .returned _ | .refused => 0

private theorem remaining_begin (answers : Member → List Reply) (members : List Member) (rs : List Reply) :
    (Cursor.begin members rs).remaining answers = memberBudget answers members := by
  cases members <;> simp [Cursor.begin, Cursor.remaining, memberBudget]

private theorem remaining_search (answers : Member → List Reply) (member : Member)
    (replies : List Reply) (later : List Member) (rs : List Reply) :
    (Cursor.search member replies later rs).remaining answers ≤ replies.length + memberBudget answers later := by
  cases replies <;> simp [Cursor.search, Cursor.remaining]

theorem step_uses_budget (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    {cursor next : Cursor Member Reply} (moved : step answers accepts cursor = some next) :
    next.remaining answers < cursor.remaining answers := by
  cases cursor with
  | openMember member later rs =>
    have direct : Cursor.search member (answers member) later rs = next := Option.some.inj moved
    rw [← direct]
    have bound := remaining_search answers member (answers member) later rs
    simp only [Cursor.remaining, memberBudget, List.map_cons, List.sum_cons] at bound ⊢
    omega
  | candidate member reply replies later rs =>
    by_cases good : accepts member reply
    · have direct : Cursor.begin later (reply :: rs) = next := by simpa [step, good] using moved
      rw [← direct, remaining_begin]
      simp [Cursor.remaining]
    · have direct : Cursor.search member replies later rs = next := by simpa [step, good] using moved
      rw [← direct]
      have bound := remaining_search answers member replies later rs
      change (Cursor.search member replies later rs).remaining answers <
        replies.length + 1 + memberBudget answers later
      omega
  | returned _ => simp [step] at moved
  | refused => simp [step] at moved

theorem done_by_budget (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    (work : Nat) (cursor : Cursor Member Reply) (enough : cursor.remaining answers ≤ work) :
    step answers accepts (advance answers accepts work cursor).1 = none := by
  induction work generalizing cursor with
  | zero =>
    simp only [advance]
    cases moved : step answers accepts cursor with
    | none => rfl
    | some next => have less := step_uses_budget answers accepts moved; omega
  | succ work ih =>
    cases moved : step answers accepts cursor with
    | none => simp [advance, moved]
    | some next =>
      simp only [advance, moved]
      have less := step_uses_budget answers accepts moved
      exact ih next (by omega)

/-- Every fixed collection is settled within its member and candidate
allowance. Its result checks exactly the authored member sequence. -/
theorem run_each (answers : Member → List Reply) (accepts : Member → Reply → Bool)
    (members : List Member) :
    let cursor := Cursor.begin members []
    let out := advance answers accepts (memberBudget answers members) cursor
    step answers accepts out.1 = none ∧ meaning answers accepts out.1 = select answers accepts members := by
  dsimp only
  constructor
  · exact done_by_budget answers accepts _ _ (by simp [remaining_begin])
  · rw [advance_preserves, meaning_begin]
    simp

/-- A successful direct leaf scan pays one member charge and one leaf
charge per occurrence. A direct leaf supplies exactly one Boolean check. -/
theorem direct_checks_charge (accepts : Member → Bool) (members : List Member) (reversed : List Bool)
    (valid : ∀ member ∈ members, accepts member = true) :
    (advance (fun member => [accepts member]) (fun _ result => result)
      (2 * members.length) (Cursor.begin members reversed)).2 = 2 * members.length := by
  induction members generalizing reversed with
  | nil => rfl
  | cons member later ih =>
    have head := valid member (by simp)
    have tail := ih (true :: reversed) (fun m inside => valid m (by simp [inside]))
    simp only [List.length_cons, Nat.mul_succ, advance, Cursor.begin, step, Cursor.search, head,
      ite_true]
    change (advance (fun m => [accepts m]) (fun _ result => result)
      (2 * later.length) (Cursor.begin later (true :: reversed))).2 + 1 + 1 = 2 * later.length + 2
    omega

example : (advance (fun n : Nat => [0,n]) (· == ·) 9 (Cursor.begin [1,2,1] [])).2 = 9 := rfl

example : (advance (fun n : Nat => [0,n]) (· == ·) 9 (Cursor.begin [1,2,1] [])).1 =
    .returned [1,2,1] := rfl

example : (advance (fun _ : Nat => [0]) (· == ·) 9 (Cursor.begin [1,2,1] [])).1 =
    .refused := rfl

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.EachPremise
