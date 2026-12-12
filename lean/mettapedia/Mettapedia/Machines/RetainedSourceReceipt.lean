module

public import Mathlib.Data.List.GetD
public import Mathlib.Tactic

/-!
# A retained source is read at its original slot

A partial receipt book can forget an occurrence, but it cannot replace
one by an equal-looking neighbor. A compact projection reads the same
occurrences as the shared catalogue with its selection. Allocation
addresses are only lookup keys for live owner generations; recycling
an address cannot make a former generation's evidence readable again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RetainedSourceReceipt

abbrev Read (α : Type*) := Nat → Option α

def Partial {α : Type*} (held exact : Read α) : Prop :=
  ∀ i value, held i = some value → exact i = some value

def shared {α : Type*} (source : Read α) (selection : List Nat) (i : Nat) : Option α :=
  selection[i]?.bind source

def compact {α : Type*} (source : Read α) (selection : List Nat) : Read α :=
  fun i => ((selection.map source)[i]?).join

theorem compact_exact {α : Type*} (source : Read α) (selection : List Nat) (i : Nat) :
    compact source selection i = shared source selection i := by
  cases at_ : selection[i]? <;> simp [compact,shared,List.getElem?_map,Option.join,at_]

/-- This allows a missed capture or later eviction. Every present
certificate still names the projection's original source position. -/
theorem compact_partial {α : Type*} {held exact : Read α} (evidence : Partial held exact)
    (selection : List Nat) :
    Partial (compact held selection) (shared exact selection) := by
  intro i value found
  rw [compact_exact] at found
  cases at_ : selection[i]? with
  | none => simp [shared,at_] at found
  | some original =>
    exact by simpa [shared,at_] using evidence original value (by simpa [shared,at_] using found)

theorem observed_original {α : Type*} {held exact : Read α} (evidence : Partial held exact)
    (selection : List Nat) {i : Nat} {value : α} (found : compact held selection i = some value) :
    ∃ src, selection[i]? = some src ∧ exact src = some value := by
  have current := compact_partial evidence selection i value found
  cases at_ : selection[i]? with
  | none => simp [shared,at_] at current
  | some src => exact ⟨src,rfl,by simpa [shared,at_] using current⟩

structure Owners (α : Type*) where
  last : Nat
  live : Nat → Option Nat
  word : Nat → Read α

def Owners.read {α : Type*} (owners : Owners α) (address i : Nat) : Option α :=
  (owners.live address).bind (fun generation => owners.word generation i)

def Owners.forget {α : Type*} (owners : Owners α) (address : Nat) : Owners α :=
  {owners with live := Function.update owners.live address none}

def Owners.install {α : Type*} (owners : Owners α) (address : Nat) (evidence : Read α) : Owners α :=
  ⟨owners.last + 1,
    Function.update owners.live address (some (owners.last + 1)),
    Function.update owners.word (owners.last + 1) evidence⟩

theorem forget_only_owner {α : Type*} (owners : Owners α) (address : Nat) :
    (∀ i, (owners.forget address).read address i = none) ∧
      ∀ other ≠ address, ∀ i, (owners.forget address).read other i = owners.read other i := by
  constructor
  · intro i
    simp [Owners.forget,Owners.read]
  · intro other distinct i
    simp [Owners.forget,Owners.read,distinct]

/-- Kept scalar evidence from the old owner need not be cleared to ensure
safety. The same address consults a new generation, which is not the old
receipt table. This assertion does not depend on the syntax in either word. -/
theorem reused_address_new_evidence {α : Type*} (owners : Owners α) (address : Nat)
    (old : Nat) (older : old ≤ owners.last) (evidence : Read α) :
    let replaced := (owners.forget address).install address evidence
    (∀ i, replaced.read address i = evidence i) ∧
      replaced.word old = owners.word old := by
  have distinct : old ≠ owners.last + 1 := by omega
  constructor
  · intro i
    simp [Owners.install,Owners.forget,Owners.read]
  · simp [Owners.install,Owners.forget,distinct]

/-- Releasing and replacing a catalogue need not re-witness a projection.
Its read is still at the original ordinal, not at a new occupant of the
catalogue's address. -/
theorem projection_after_replacement {α : Type*} (owners : Owners α)
    {catalogue projection : Nat} (separate : projection ≠ catalogue)
    (selection : List Nat) (replacement : Read α) (i : Nat) :
    let captured := owners.install projection (compact (owners.read catalogue) selection)
    let moved := (captured.forget catalogue).install catalogue replacement
    moved.read projection i = shared (owners.read catalogue) selection i := by
  simp [Owners.install,Owners.forget,Owners.read,separate,compact_exact]

structure ReadMark where
  world : Nat
  revision : Nat
  prefixEpoch : Nat
  deriving DecidableEq

/-- A diagnostic may mint a receipt from a currently witnessed revision.
Prefix stability suffices for some live reads, but not for minting a
certificate about a revision the observer did not read. -/
def capture {α : Type*} (claimed witnessed : ReadMark) (atoms : List α) (slot : Nat) :
    Option α :=
  if claimed = witnessed then atoms[slot]? else none

theorem capture_uses_witnessed_revision {α : Type*} {claimed witnessed : ReadMark}
    {atoms : List α} {slot : Nat} {atom : α}
    (captured : capture claimed witnessed atoms slot = some atom) :
    claimed = witnessed ∧ atoms[slot]? = some atom := by
  by_cases same : claimed = witnessed
  · exact ⟨same,by simpa [capture,same] using captured⟩
  · simp [capture,same] at captured

namespace Controls

structure Occurrence where
  coordinate : Nat
  body : List Nat
  deriving DecidableEq, Repr

def one : Occurrence := ⟨2,[100,200]⟩
def two : Occurrence := ⟨3,[100,200]⟩
def catalogue : Read Occurrence
  | 0 => some one
  | 4 => some two
  | _ => none

theorem equal_syntax_is_not_the_next_occurrence :
    one.body = two.body ∧ compact catalogue [0,4] 0 = some one ∧
      compact catalogue [0,4] 1 = some two ∧ compact catalogue [0,4] 1 ≠ some one := by
  decide_cbv

def initial : Owners Occurrence := ⟨0,fun _ => none,fun _ _ => none⟩
def before := initial.install 7 catalogue
def projected := before.install 3 (compact catalogue [0,4])
def overwritten := (projected.forget 7).install 7 (fun _ => none)

theorem replacement_keeps_the_projection_but_not_its_old_source_address :
    overwritten.read 7 0 = none ∧ overwritten.read 3 0 = some one ∧
      overwritten.read 3 1 = some two := by
  decide_cbv

theorem append_preserves_prefix_without_backdating_membership :
    let before : ReadMark := ⟨6,27,3⟩
    let after : ReadMark := ⟨6,28,3⟩
    let early := [one]
    let later := early ++ [two]
    before.world = after.world ∧ before.prefixEpoch = after.prefixEpoch ∧
      early[1]? = none ∧ later[1]? = some two ∧ capture before after later 1 = none := by
  decide_cbv

end Controls
end Mettapedia.Machines.RetainedSourceReceipt
