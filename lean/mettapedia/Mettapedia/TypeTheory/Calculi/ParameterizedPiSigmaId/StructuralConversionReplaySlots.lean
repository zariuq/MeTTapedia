module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionReplayFrontier

/-!
# Checked slot allocation for conversion replay

An address records the original row and its allocated slot. Validation
tracks slot owners by row identity. Executing a validated placement uses
the compact endpoint array directly, with no owner array in the evaluator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace StructuralConversionCode.ConversionRow

structure Address where
  row : Nat
  slot : Nat

inductive Addressed (Head : Type) (RootCode : Nat → Type) (n : Nat) where
  | single (step : StepCode Head RootCode n)
  | refl (term : Tm Head n)
  | symm (input : Address)
  | trans (first second : Address)

variable {Head : Type} {RootCode : Nat → Type} {n : Nat}

def Addressed.toRow (key : Address → Nat) : Addressed Head RootCode n → ConversionRow Head RootCode n
  | .single step => .single step
  | .refl term => .refl term
  | .symm input => .symm (key input)
  | .trans first second => .trans (key first) (key second)

def Addressed.inputs : Addressed Head RootCode n → List Address
  | .single _ | .refl _ => []
  | .symm input => [input]
  | .trans first second => [first, second]

structure PlacedRow (Head : Type) (RootCode : Nat → Type) (n : Nat) where
  code : Addressed Head RootCode n
  destination : Nat

structure Placement (Head : Type) (RootCode : Nat → Type) (n : Nat) where
  width : Nat
  rows : List (PlacedRow Head RootCode n)
  outputs : List Address

def owns (owners : Array (Option Nat)) (address : Address) : Bool :=
  decide (owners[address.slot]? = some (some address.row))

def checkPlacement (outputs : List Address) :
    List (PlacedRow Head RootCode n) → Nat → Array (Option Nat) → Bool
  | [], next, owners =>
      outputs.all fun address => if address.row < next then owns owners address else true
  | entry :: rest, next, owners =>
      decide (entry.destination < owners.size) &&
      (entry.code.inputs.all (owns owners) &&
      checkPlacement outputs rest (next + 1) (owners.setIfInBounds entry.destination (some next)))

def Placement.valid (p : Placement Head RootCode n) : Bool :=
  checkPlacement p.outputs p.rows 0 (Array.replicate p.width none)

def Placement.original (p : Placement Head RootCode n) : List (ConversionRow Head RootCode n) :=
  p.rows.map (fun entry => entry.code.toRow Address.row)

def Placement.check? (p : Placement Head RootCode n) :
    Option {placement : Placement Head RootCode n // placement.valid = true} :=
  if valid : p.valid = true then some ⟨p, valid⟩ else none

/-- The row addresses still observable in this suffix, including requested outputs. -/
def futureAddresses (outputs : List Address) (rows : List (PlacedRow Head RootCode n)) : List Address :=
  rows.flatMap (fun entry => entry.code.inputs) ++ outputs

/-- A later write cannot recreate the owner of an earlier logical row. A
validated suffix must already own the slots of its reads from the prefix. -/
theorem owns_before_future_read {outputs : List Address} {rows : List (PlacedRow Head RootCode n)}
    {next : Nat} {owners : Array (Option Nat)} (valid : checkPlacement outputs rows next owners = true)
    {address : Address} (used : address ∈ futureAddresses outputs rows) (earlier : address.row < next) :
    owns owners address = true := by
  induction rows generalizing next owners with
  | nil =>
      have member : address ∈ outputs := by simpa [futureAddresses] using used
      have allowed := List.all_eq_true.mp valid address member
      simpa only [ite_eq_left earlier] using allowed
  | cons entry rest ih =>
      simp only [checkPlacement, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
      obtain ⟨fits, readNow, restValid⟩ := valid
      have cases : address ∈ entry.code.inputs ∨ address ∈ futureAddresses outputs rest := by
        simpa [futureAddresses, List.append_assoc] using used
      rcases cases with now | later
      · exact readNow address now
      · have retained := ih restValid later (Nat.lt_succ_of_lt earlier)
        unfold owns at retained ⊢
        by_cases destination : entry.destination = address.slot
        · have atSlot : (owners.setIfInBounds entry.destination (some next))[address.slot]? =
              some (some address.row) := of_decide_eq_true retained
          rw [← destination, Array.getElem?_setIfInBounds_self_of_lt fits] at atSlot
          exact (Nat.ne_of_lt earlier (Option.some.inj (Option.some.inj atSlot)).symm).elim
        · simpa only [Array.getElem?_setIfInBounds_ne destination] using retained

/-- Distinct earlier logical rows read by a valid suffix require distinct
slots at this cut, regardless of the allocator's choice of slot numbers. -/
theorem width_ge_live_reads {outputs : List Address} {rows : List (PlacedRow Head RootCode n)}
    {next : Nat} {owners : Array (Option Nat)} (valid : checkPlacement outputs rows next owners = true)
    (live : List Address) (distinct : (live.map Address.row).Nodup)
    (observable : ∀ address ∈ live, address ∈ futureAddresses outputs rows ∧ address.row < next) :
    live.length ≤ owners.size := by
  have owned (address : Address) (member : address ∈ live) :
      owners[address.slot]? = some (some address.row) :=
    of_decide_eq_true (owns_before_future_read valid (observable address member).1
      (observable address member).2)
  have distinctRows : List.Pairwise (fun left right => left.row ≠ right.row) live :=
    List.pairwise_map.mp distinct
  have distinctSlots : (live.map Address.slot).Nodup := by
    apply List.pairwise_map.mpr
    apply distinctRows.imp_of_mem
    intro left right leftMem rightMem different same
    apply different
    have old := owned left leftMem
    rw [same, owned right rightMem] at old
    exact (Option.some.inj (Option.some.inj old)).symm
  have fits : live.map Address.slot ⊆ List.range owners.size := by
    intro slot member
    obtain ⟨address, inLive, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (Array.getElem?_eq_some_iff.mp (owned address inLive)).1
  simpa only [List.length_map, List.length_range] using distinctSlots.length_le_of_subset fits

private theorem validatedSuffix {outputs : List Address}
    (front rest : List (PlacedRow Head RootCode n)) {next : Nat} {owners : Array (Option Nat)}
    (valid : checkPlacement outputs (front ++ rest) next owners = true) :
    ∃ atCut : Array (Option Nat), atCut.size = owners.size ∧
      checkPlacement outputs rest (next + front.length) atCut = true := by
  induction front generalizing next owners with
  | nil => exact ⟨owners, rfl, by simpa using valid⟩
  | cons entry front ih =>
      simp only [List.cons_append, checkPlacement, Bool.and_eq_true] at valid
      obtain ⟨atCut, size, passed⟩ := ih valid.2.2
      have count : (next + 1) + front.length = next + (entry :: front).length := by
        simp only [List.length_cons]
        omega
      exact ⟨atCut, size.trans (by simp), count ▸ passed⟩

private theorem futureAddressRows (outputs : List Address) (rows : List (PlacedRow Head RootCode n)) :
    (futureAddresses outputs rows).map Address.row =
      (rows.map (fun entry => entry.code.toRow Address.row)).flatMap references ++
        outputs.map Address.row := by
  induction rows with
  | nil => simp [futureAddresses]
  | cons entry rows ih =>
      have code : entry.code.inputs.map Address.row = references (entry.code.toRow Address.row) := by
        cases entry.code <;> rfl
      simp only [futureAddresses, List.flatMap_cons, List.map_cons, List.map_append, List.append_assoc] at ih ⊢
      rw [code, ih]

private theorem liftRowAddresses {available : List Address} (rows : List Nat)
    (present : rows ⊆ available.map Address.row) :
    ∃ chosen : List Address, chosen.map Address.row = rows ∧ chosen ⊆ available := by
  induction rows with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons row rest ih =>
      obtain ⟨address, member, name⟩ := List.mem_map.mp (present (List.mem_cons_self ..))
      obtain ⟨others, names, fromAvailable⟩ := ih
        (fun _ found => present (List.mem_cons_of_mem _ found))
      exact ⟨address :: others, by simp only [List.map_cons, name, names],
        fun _ found => (List.mem_cons.mp found).elim (fun eq => eq ▸ member)
          (fun h => fromAvailable h)⟩

/-- In the fixed original row order, a cut with this many distinct earlier
rows still read later or requested at output needs at least this width. This
bound ranges over all valid slot assignments, not just the greedy allocator. -/
theorem Placement.width_ge_cut_reads (p : Placement Head RootCode n) (valid : p.valid = true)
    (cut : Nat) (live : List Nat) (distinct : live.Nodup)
    (used : ∀ row ∈ live, row < (p.rows.take cut).length ∧
      row ∈ (p.original.drop cut).flatMap references ++ p.outputs.map Address.row) :
    live.length ≤ p.width := by
  have split : checkPlacement p.outputs (p.rows.take cut ++ p.rows.drop cut) 0
      (Array.replicate p.width none) = true := by
    rw [List.take_append_drop]
    exact valid
  obtain ⟨owners, size, passed⟩ := validatedSuffix (p.rows.take cut) (p.rows.drop cut) split
  let available := futureAddresses p.outputs (p.rows.drop cut)
  have covers : live ⊆ available.map Address.row := by
    intro row member
    simpa [available, futureAddressRows, Placement.original, List.map_drop] using (used row member).2
  obtain ⟨addresses, names, found⟩ := liftRowAddresses live covers
  have need := width_ge_live_reads passed addresses (by rwa [names]) (fun address usedAddress =>
    ⟨found usedAddress, by
      have inLive : address.row ∈ live := names ▸ List.mem_map_of_mem usedAddress
      simpa using (used address.row inLive).1⟩)
  have sameCount : addresses.length = live.length := by
    simpa only [List.length_map] using congrArg List.length names
  rw [← sameCount]
  simpa only [size, Array.size_replicate] using need

variable [DecidableEq Head] (headEq : Head → Head → Prop) [DecidableRel headEq]
  (decodeRoot : {scope : Nat} → RootCode scope → Option (Tm Head scope × Tm Head scope))

def evaluatePlacedFrom (outputs : List Address) :
    List (PlacedRow Head RootCode n) → Nat → Array (Verdict Head n) →
      Option (List (Option (Verdict Head n)))
  | [], next, values =>
      some (outputs.map fun address => if address.row < next then values[address.slot]? else none)
  | entry :: rest, next, values => do
      let value ← evaluateReading headEq decodeRoot (fun key => values[key]?) (entry.code.toRow Address.slot)
      evaluatePlacedFrom outputs rest (next + 1) (values.setIfInBounds entry.destination value)

def evaluatePlaced (p : {placement : Placement Head RootCode n // placement.valid = true}) :
    Option (List (Option (Verdict Head n))) :=
  evaluatePlacedFrom headEq decodeRoot p.val.outputs p.val.rows 0 (Array.replicate p.val.width none)

private theorem addressed_agrees (code : Addressed Head RootCode n)
    {slots dense : Array (Verdict Head n)}
    (same : ∀ address ∈ code.inputs, slots[address.slot]? = dense[address.row]?) :
    evaluateReading headEq decodeRoot (fun key => slots[key]?) (code.toRow Address.slot) =
      evaluate headEq decodeRoot dense (code.toRow Address.row) := by
  cases code with
  | single _ | refl _ => rfl
  | symm index =>
    simp only [Addressed.toRow, evaluateReading, evaluate, same index (by simp [Addressed.inputs])]
  | trans first second =>
    simp only [Addressed.toRow, evaluateReading, evaluate, same first (by simp [Addressed.inputs]),
      same second (by simp [Addressed.inputs])]

private structure SlotAgreement (owners : Array (Option Nat))
    (slots dense : Array (Verdict Head n)) : Prop where
  width : slots.size = owners.size
  entry : ∀ slot row : Nat, owners[slot]? = some (some row) →
    row < dense.size ∧ slots[slot]? = dense[row]?

omit [DecidableEq Head] in
private theorem SlotAgreement.write {owners : Array (Option Nat)}
    {slots dense : Array (Verdict Head n)} (agreement : SlotAgreement owners slots dense)
    {destination : Nat} (fits : destination < owners.size) (value : Verdict Head n) :
    SlotAgreement (owners.setIfInBounds destination (some dense.size))
      (slots.setIfInBounds destination value) (dense.push value) := by
  refine ⟨by simpa using agreement.width, ?_⟩
  intro slot row owned
  by_cases same : destination = slot
  · subst slot
    rw [Array.getElem?_setIfInBounds_self_of_lt fits] at owned
    have latest : dense.size = row := Option.some.inj (Option.some.inj owned)
    subst row
    rw [Array.getElem?_setIfInBounds_self_of_lt (by rwa [agreement.width]), Array.getElem?_push_size]
    simp
  · rw [Array.getElem?_setIfInBounds_ne same] at owned
    obtain ⟨earlier, accurate⟩ := agreement.entry slot row owned
    refine ⟨by simpa [Array.size_push] using Nat.lt_succ_of_lt earlier, ?_⟩
    rw [Array.getElem?_setIfInBounds_ne same, Array.getElem?_push_lt earlier, accurate]
    exact Array.getElem?_eq_getElem earlier

private theorem evaluatePlacedFrom_agrees (outputs : List Address) (rows : List (PlacedRow Head RootCode n))
    (dense slots : Array (Verdict Head n)) (owners : Array (Option Nat))
    (valid : checkPlacement outputs rows dense.size owners = true)
    (agreement : SlotAgreement owners slots dense) :
    evaluatePlacedFrom headEq decodeRoot outputs rows dense.size slots =
      (evaluateTable headEq decodeRoot (rows.map (fun p => p.code.toRow Address.row)) dense).map
        (fun table => outputs.map (fun address => table[address.row]?)) := by
  induction rows generalizing dense slots owners with
  | nil =>
    simp only [checkPlacement, List.all_eq_true] at valid
    simp only [evaluatePlacedFrom, List.map_nil, evaluateTable, List.foldlM_nil, pure, Option.map_some]
    congr 1
    apply List.map_congr_left
    intro address member
    by_cases present : address.row < dense.size
    · have owned := valid address member
      simp only [ite_eq_left present, owns, decide_eq_true_eq] at owned
      simpa only [ite_eq_left present] using (agreement.entry address.slot address.row owned).2
    · simp [present]
  | cons entry rest ih =>
    simp only [checkPlacement, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
    obtain ⟨fits, reads, remaining⟩ := valid
    have step := addressed_agrees headEq decodeRoot entry.code (slots := slots) (dense := dense)
      fun address member => (agreement.entry address.slot address.row
        (of_decide_eq_true (reads address member))).2
    simp only [evaluatePlacedFrom, step, evaluateTable, List.map_cons, List.foldlM_cons]
    cases evaluated : evaluate headEq decodeRoot dense (entry.code.toRow Address.row) with
    | none => rfl
    | some value =>
      have tail := ih (dense.push value) (slots.setIfInBounds entry.destination value)
        (owners.setIfInBounds entry.destination (some dense.size))
        (by simpa only [Array.size_push] using remaining) (agreement.write fits value)
      change evaluatePlacedFrom headEq decodeRoot outputs rest (dense.size + 1)
          (slots.setIfInBounds entry.destination value) =
        (evaluateTable headEq decodeRoot (rest.map (fun p => p.code.toRow Address.row))
          (dense.push value)).map (fun table => outputs.map (fun address => table[address.row]?))
      simpa only [Array.size_push] using tail

/-- Every output address reads the original row. Its slot number can be
reused as soon as the placement validator permits another owner. -/
theorem evaluatePlaced_agrees (p : {placement : Placement Head RootCode n // placement.valid = true}) :
    evaluatePlaced headEq decodeRoot p =
      (evaluateTable headEq decodeRoot p.val.original #[]).map
        (fun table => p.val.outputs.map (fun address => table[address.row]?)) := by
  apply evaluatePlacedFrom_agrees headEq decodeRoot p.val.outputs p.val.rows #[]
    (Array.replicate p.val.width none) (Array.replicate p.val.width none) p.property
  refine ⟨by simp, ?_⟩
  intro slot row impossible
  rw [Array.getElem?_replicate] at impossible
  split at impossible <;> cases impossible

theorem evaluatePlaced_replays (p : {placement : Placement Head RootCode n // placement.valid = true})
    (original : Array (Code Head RootCode n)) (expanded : expandTable p.val.original #[] = some original) :
    evaluatePlaced headEq decodeRoot p =
      some (p.val.outputs.map (fun address => original[address.row]?.map (Code.decode headEq decodeRoot))) := by
  have table := evaluateTable_expandTable headEq decodeRoot p.val.original (#[] : Array (Code Head RootCode n))
  rw [Array.map_empty, expanded, Option.map_some] at table
  rw [evaluatePlaced_agrees, table]
  simp only [Option.map_some, Array.getElem?_map]

private def emptyRoot {scope : Nat} (code : Empty) : Verdict Unit scope := nomatch code
private abbrev TestPlacement := Placement Unit (fun _ => Empty) 2

private def reused : TestPlacement where
  width := 1
  rows := [⟨.refl (.var 0), 0⟩, ⟨.trans ⟨0, 0⟩ ⟨0, 0⟩, 0⟩]
  outputs := [⟨1, 0⟩, ⟨3, 42⟩, ⟨1, 0⟩]

private theorem reused_valid : reused.valid = true := by decide +kernel

example : evaluatePlaced (· = ·) @emptyRoot ⟨reused, reused_valid⟩ =
    some [some (some (.var 0, .var 0)), none, some (some (.var 0, .var 0))] := by
  rw [evaluatePlaced_agrees]
  rfl

/-- The slot contains the same reflexive conversion, with a different owner. -/
example : ({reused with outputs := [⟨0, 0⟩]} : TestPlacement).valid = false := by decide +kernel

example : ({reused with width := 0} : TestPlacement).valid = false := by decide +kernel

end StructuralConversionCode.ConversionRow
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
