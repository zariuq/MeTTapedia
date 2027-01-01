module

public import Mettapedia.Machines.GenerationInvalidation

/-!
# A finite generation word for reusable storage

Every word value is available for a live generation, including zero.
The word resets when it reaches its maximum. The reference erases
on every invalidation. The physical algorithm releases storage only
at wrap and allocates new cells on demand. A failure to allocate a
cell can be represented by omitting the optional publication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GenerationInvalidation.FiniteWord

variable {Slot Payload : Type} {bits : Nat}

abbrev Tag (bits : Nat) := Fin (2 ^ bits)

structure Bank (bits : Nat) (Slot Payload : Type) where
  current : Tag bits
  rows : Slot → Option (Tag bits × Payload)

def empty : Bank bits Slot Payload := ⟨⟨0,Nat.two_pow_pos _⟩,fun _ => none⟩

def see (bank : Bank bits Slot Payload) (i : Slot) : Option Payload :=
  (bank.rows i).bind fun cell => if cell.1 = bank.current then some cell.2 else none

def advance (bank : Bank bits Slot Payload) : Bank bits Slot Payload :=
  if ready : bank.current.val + 1 < 2 ^ bits then
    {bank with current := ⟨bank.current.val+1,ready⟩}
  else empty

/-- Generation one of the positive-numbered model corresponds to
machine word zero. Absence of an entry has its own representation. -/
def decode (bank : Bank bits Slot Payload) : State Slot Payload :=
  ⟨bank.current.val+1,fun k => (bank.rows k).map fun cell => ⟨cell.1.val+1,cell.2⟩⟩

theorem observation (bank : Bank bits Slot Payload) : project (decode bank) = see bank := by
  funext k
  cases h : bank.rows k with
  | none => simp [project,decode,see,h]
  | some p => simp [project,decode,see,h,Fin.ext_iff]

theorem advance_eq (bank : Bank bits Slot Payload) :
    decode (advance bank) = invalidate (2 ^ bits) (decode bank) := by
  rw [advance,invalidate]
  have lt := bank.current.isLt
  split
  next room =>
    rw [ite_eq_right (by change bank.current.val + 1 ≠ _; omega)]
    rfl
  next last =>
    rw [ite_eq_left (by change bank.current.val + 1 = _; omega)]
    rfl

theorem advance_tag (bank : Bank bits Slot Payload) :
    (advance bank).current.val = (bank.current.val + 1) % 2^bits := by
  rw [advance]
  split
  next room => exact (Nat.mod_eq_of_lt room).symm
  next last =>
    have lt := bank.current.isLt
    rw [show bank.current.val + 1 = 2^bits by omega,Nat.mod_self]
    rfl

theorem before_wrap (bank : Bank bits Slot Payload) (earlier : bank.current.val + 1 < 2^bits) :
    (advance bank).rows = bank.rows := by rw [advance,dite_eq_left earlier]

theorem at_wrap (bank : Bank bits Slot Payload) (last : bank.current.val + 1 = 2^bits) :
    (advance bank).rows = fun _ => none := by
  rw [advance,dite_eq_right (by omega)]
  rfl

variable [DecidableEq Slot]

def step (bank : Bank bits Slot Payload) : Event Slot Payload → Bank bits Slot Payload
  | .publish k x => {bank with rows := Function.update bank.rows k (some (bank.current,x))}
  | .invalidate => advance bank

theorem change (bank : Bank bits Slot Payload) (event : Event Slot Payload) :
    decode (step bank event) = targetStep (2^bits) (decode bank) event := by
  cases event with
  | invalidate => exact advance_eq bank
  | publish k x =>
    simp only [decode,step,targetStep,publish,State.mk.injEq,true_and]
    funext j
    by_cases hit : j = k <;> simp [hit]

theorem sequence (bank : Bank bits Slot Payload) (events : List (Event Slot Payload)) :
    decode (events.foldl step bank) = runTarget (2^bits) (decode bank) events := by
  induction events generalizing bank with
  | nil => rfl
  | cons a rest ih => rw [List.foldl_cons,ih,change,runTarget]

theorem equivalent (bits : Nat) (events : List (Event Slot Payload)) :
    see (events.foldl step (empty (bits := bits))) = runReference (fun _ => none) events := by
  rw [← observation,sequence]
  exact trace_refines_clear (2^bits) events initial (initial_wellFormed _ (Nat.two_pow_pos _))

/-- The first entry remains present in storage under other epochs.
Only resetting its tag would make it visible again. -/
theorem boundary :
    let first : Bank 32 Nat Nat := step empty (.publish 5 7)
    let last := {first with current := ⟨4294967295,by decide⟩}
    see first 5 = some 7 ∧ see last 5 = none ∧
    see {last with current := first.current} 5 = some 7 ∧
    see (advance last) 5 = none ∧
    see (step (advance last) (.publish 5 8)) 5 = some 8 := by
  decide +kernel

end Mettapedia.Machines.GenerationInvalidation.FiniteWord
