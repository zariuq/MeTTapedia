module

public import Mettapedia.Machines.GenerationInvalidation

/-!
# Sharing a generation stamp across cache slots

In a table of equally sized stripes, a single generation tag can stand
for every slot in a stripe. After invalidation the first write to a stale
stripe clears all its slots. Further writes preserve the other slots.

The count of current stripes permits skipping the tag read when the
entire table is current. A new zero-filled table can start in this mode
without initializing any tags to the current generation. On generation
reuse only the tags need clearing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StripeInvalidation

open GenerationInvalidation (Event referenceStep runReference)

variable {Stripe Offset Payload : Type} [Fintype Stripe]

structure State (Stripe Offset Payload : Type) where
  generation : Nat
  tag : Stripe → Nat
  count : Nat
  cells : Stripe → Offset → Option Payload

def marked (s : State Stripe Offset Payload) : Finset Stripe :=
  Finset.univ.filter fun i => s.tag i = s.generation

/-- While some stripes are still cold, the counter is exact. Once the
whole bank is warm its tags can be ignored until invalidation. -/
structure Valid (limit : Nat) (s : State Stripe Offset Payload) : Prop where
  positive : 0 < s.generation
  bounded : s.generation ≤ limit
  prior : ∀ i, s.tag i ≤ s.generation
  tracked : s.count ≠ Fintype.card Stripe → s.count = (marked s).card

def initial : State Stripe Offset Payload :=
  ⟨1, fun _ => 0, Fintype.card Stripe, fun _ _ => none⟩

def live (s : State Stripe Offset Payload) (i : Stripe) : Bool :=
  s.count == Fintype.card Stripe || s.tag i == s.generation

def project (s : State Stripe Offset Payload) (slot : Stripe × Offset) : Option Payload :=
  if live s slot.1 then s.cells slot.1 slot.2 else none

def invalidate (limit : Nat) (s : State Stripe Offset Payload) : State Stripe Offset Payload :=
  if s.generation = limit then ⟨1, fun _ => 0, 0, s.cells⟩
  else { s with generation := s.generation + 1, count := 0 }

variable {limit : Nat} {s : State Stripe Offset Payload}

theorem initial_valid (pos : 0 < limit) :
    Valid limit (initial : State Stripe Offset Payload) :=
  ⟨Nat.zero_lt_one, pos, fun _ => Nat.zero_le _, fun h => (h rfl).elim⟩

theorem initial_empty : project (initial : State Stripe Offset Payload) = fun _ => none := by
  funext slot
  simp [project,initial,live]

omit [Fintype Stripe] in
theorem invalidate_storage (limit : Nat) (s : State Stripe Offset Payload) :
    (invalidate limit s).cells = s.cells := by
  unfold invalidate
  split <;> rfl

theorem reset (ok : Valid limit s) :
    0 < (invalidate limit s).generation ∧ (invalidate limit s).generation ≤ limit ∧
    (invalidate limit s).count = 0 ∧
    ∀ i, (invalidate limit s).tag i < (invalidate limit s).generation := by
  have pos := ok.positive
  have bound := ok.bounded
  unfold invalidate
  split
  · exact ⟨Nat.zero_lt_one, by dsimp; omega, rfl, fun _ => Nat.zero_lt_one⟩
  · exact ⟨Nat.zero_lt_succ _, by dsimp; omega, rfl, fun i => Nat.lt_succ_of_le (ok.prior i)⟩

theorem invalidate_valid (ok : Valid limit s) : Valid limit (invalidate limit s) := by
  obtain ⟨pos, bound, zero, old⟩ := reset ok
  refine ⟨pos, bound, fun i => (old i).le, fun _ => ?_⟩
  have empty : marked (invalidate limit s) = ∅ := by
    ext i
    simp [marked, (old i).ne]
  rw [zero, empty, Finset.card_empty]

theorem invalidate_empty (ok : Valid limit s) :
    project (invalidate limit s) = fun _ => none := by
  funext slot
  have positive := Fintype.card_pos_iff.mpr (Nonempty.intro slot.1)
  obtain ⟨_, _, zero, old⟩ := reset ok
  simp [project,live,zero,positive.ne, (old slot.1).ne]

variable [DecidableEq Stripe]

/-- First write to a stale stripe. This operation itself publishes no
new fact. It prepares the stripe for a single-slot write. -/
def prepare (s : State Stripe Offset Payload) (i : Stripe) : State Stripe Offset Payload :=
  if live s i then s else
  { s with
    tag := Function.update s.tag i s.generation
    count := s.count + 1
    cells := Function.update s.cells i (fun _ => none) }

variable {i : Stripe}

omit [DecidableEq Stripe] in
theorem cold (h : live s i = false) :
    s.count ≠ Fintype.card Stripe ∧ i ∉ marked s := by
  simpa [live, marked] using h

theorem mark (h : live s i = false) :
    marked (prepare s i) = insert i (marked s) := by
  ext j
  by_cases same : j = i
  · subst j
    simp [marked,prepare,h]
  · simp [marked,prepare,h,same]

theorem counted (ok : Valid limit s) (h : live s i = false) :
    (prepare s i).count = (marked (prepare s i)).card := by
  obtain ⟨incomplete, stale⟩ := cold h
  rw [mark h, Finset.card_insert_of_notMem stale]
  simp only [prepare, h, Bool.false_eq_true, ↓reduceIte]
  exact congrArg Nat.succ (ok.tracked incomplete)

theorem prepare_valid (ok : Valid limit s) (i : Stripe) : Valid limit (prepare s i) := by
  cases h : live s i with
  | true => simpa [prepare,h] using ok
  | false =>
    refine ⟨?_, ?_, ?_, fun _ => counted ok h⟩
    · simpa [prepare,h] using ok.positive
    · simpa [prepare,h] using ok.bounded
    · intro j
      by_cases same : j = i
      · simp [prepare,h,same]
      · simpa [prepare,h,same] using ok.prior j

/-- Reaching the last cold stripe enables the fast path only once
every tag in the current refill has been written. -/
theorem warmed (ok : Valid limit s) (h : live s i = false)
    (final : (prepare s i).count = Fintype.card Stripe) (j : Stripe) :
    (prepare s i).tag j = (prepare s i).generation := by
  have full : marked (prepare s i) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← counted ok h, final]
  have present : j ∈ marked (prepare s i) := by rw [full]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp present).2

theorem prepare_live (ok : Valid limit s) (i j : Stripe) :
    live (prepare s i) j = true ↔ j = i ∨ live s j = true := by
  cases h : live s i with
  | true =>
    rw [show prepare s i = s by simp [prepare,h]]
    exact ⟨Or.inr, fun z => z.elim (fun eq => eq.symm ▸ h) id⟩
  | false =>
    have coldCount := (cold h).1
    have stamped : live (prepare s i) j = true ↔
        (prepare s i).tag j = (prepare s i).generation := by
      simp only [live, Bool.or_eq_true, beq_iff_eq]
      exact ⟨fun z => z.elim (fun final => warmed ok h final j) id, Or.inr⟩
    rw [stamped]
    by_cases same : j = i
    · simp [prepare,h,same]
    · simp only [prepare,h,Bool.false_eq_true,↓reduceIte]
      simp [same,live,coldCount]

theorem prepare_project (ok : Valid limit s) (i : Stripe) :
    project (prepare s i) = project s := by
  funext slot
  obtain ⟨j,o⟩ := slot
  cases h : live s i with
  | true => rw [show prepare s i = s by simp [prepare,h]]
  | false =>
    by_cases same : j = i
    · subst j
      simp [project,prepare,h]
    · have eq : live (prepare s i) j = live s j := by
        apply Bool.eq_iff_iff.mpr
        rw [prepare_live ok, or_iff_right same]
      simp only [project, eq]
      have keep : (prepare s i).cells j = s.cells j := by simp [prepare,h,same]
      rw [keep]

variable [DecidableEq Offset]

def publish (s : State Stripe Offset Payload) (slot : Stripe × Offset) (value : Payload) :
    State Stripe Offset Payload :=
  let p := prepare s slot.1
  { p with cells := Function.update p.cells slot.1 (Function.update (p.cells slot.1) slot.2 (some value)) }

theorem publish_valid (ok : Valid limit s) (slot : Stripe × Offset) (v : Payload) :
    Valid limit (publish s slot v) := by
  have inv := prepare_valid ok slot.1
  exact ⟨inv.positive, inv.bounded, inv.prior, inv.tracked⟩

theorem publish_project (ok : Valid limit s) (slot : Stripe × Offset) (v : Payload) :
    project (publish s slot v) = Function.update (project s) slot (some v) := by
  obtain ⟨i,o⟩ := slot
  rw [← prepare_project ok i]
  funext seen
  obtain ⟨j,r⟩ := seen
  have active := (prepare_live ok i i).mpr (.inl rfl)
  by_cases same : j = i
  · subst j
    by_cases here : r = o
    · subst r
      simp only [project, publish, Function.update_self]
      exact ite_eq_left active
    · have diff : (i,r) ≠ (i,o) := by simp [here]
      simp only [project,publish,Function.update_of_ne diff,Function.update_self,Function.update_of_ne here]
      rfl
  · have diff : (j,r) ≠ (i,o) := by simp [same]
    simp only [project,publish,Function.update_of_ne diff,Function.update_of_ne same]
    rfl

def step (limit : Nat) (s : State Stripe Offset Payload) :
    Event (Stripe × Offset) Payload → State Stripe Offset Payload
  | .publish slot payload => publish s slot payload
  | .invalidate => invalidate limit s

theorem preserves (ok : Valid limit s) (e : Event (Stripe × Offset) Payload) :
    Valid limit (step limit s e) ∧ project (step limit s e) = referenceStep (project s) e := by
  cases e with
  | publish slot v => exact ⟨publish_valid ok slot v, publish_project ok slot v⟩
  | invalidate => exact ⟨invalidate_valid ok, invalidate_empty ok⟩

/-- Extensional refinement of physical clearing, including every
interleaving of partial fills and generation wraparounds. -/
theorem refines_clear (ok : Valid limit s) (ops : List (Event (Stripe × Offset) Payload)) :
    Valid limit (ops.foldl (step limit) s) ∧
    project (ops.foldl (step limit) s) = runReference (project s) ops := by
  induction ops generalizing s with
  | nil => exact ⟨ok,rfl⟩
  | cons e rest ih =>
    obtain ⟨valid,eq⟩ := preserves ok e
    simpa only [List.foldl_cons, runReference, eq] using ih valid

/-- The same probe order, duplicate occurrences and collisions give
the same answers as the independently defined flat table. -/
theorem exact_lookup {Stamp Key Fact : Type} [DecidableEq Stamp] [DecidableEq Key]
    {start : State Stripe Offset (RevisionedQueryFacts.Entry Stamp Key Fact)}
    (ok : Valid limit start)
    (ops : List (Event (Stripe × Offset) (RevisionedQueryFacts.Entry Stamp Key Fact)))
    (slots : List (Stripe × Offset)) (stamp : Stamp) (key : Key) :
    RevisionedQueryFacts.lookup stamp key
        (slots.filterMap (project (ops.foldl (step limit) start))) =
      RevisionedQueryFacts.lookup stamp key
        (slots.filterMap (runReference (project start) ops)) := by
  rw [(refines_clear ok ops).2]

/-- Every first write since the last invalidation consumes one cold
stripe. A hit in an already current stripe consumes none. -/
theorem change_count (ok : Valid limit s) (slot : Stripe × Offset) (v : Payload) :
    (publish s slot v).count = s.count + (if live s slot.1 then 0 else 1) ∧
    (publish s slot v).count ≤ Fintype.card Stripe := by
  constructor
  · cases h : live s slot.1 <;> simp [publish, prepare,h]
  · have valid := publish_valid ok slot v
    by_cases full : (publish s slot v).count = Fintype.card Stripe
    · exact full.le
    rw [valid.tracked full]
    exact Finset.card_le_univ _

/-- The accounting below applies between successive invalidations.
A request can repeat a slot or move between offsets of one stripe. -/
abbrev Write (Stripe Offset Payload : Type) := (Stripe × Offset) × Payload

def applyWrites (s : State Stripe Offset Payload) :
    List (Write Stripe Offset Payload) → State Stripe Offset Payload
  | [] => s
  | (slot,v) :: ws => applyWrites (publish s slot v) ws

def clears (s : State Stripe Offset Payload) : List (Write Stripe Offset Payload) → Nat
  | [] => 0
  | (slot,v) :: ws => (if live s slot.1 then 0 else 1) + clears (publish s slot v) ws

omit [Fintype Stripe] [DecidableEq Offset] in
def touched (ws : List (Write Stripe Offset Payload)) : Finset Stripe :=
  (ws.map fun item => item.1.1).toFinset

/-- The abstract set of accessible stripes accounts for the fast path
as well as the first writes after collection. -/
def current (s : State Stripe Offset Payload) : Finset Stripe :=
  Finset.univ.filter fun i => live s i = true

omit [DecidableEq Offset] [DecidableEq Stripe] in
theorem current_count (ok : Valid limit s) : (current s).card = s.count := by
  by_cases full : s.count = Fintype.card Stripe
  · simp [current,live,full]
  · have eq : current s = marked s := by
      ext i
      simp [current,live,full,marked]
    rw [eq,← ok.tracked full]

theorem after_write (ok : Valid limit s) (slot : Stripe × Offset) (v : Payload) :
    current (publish s slot v) = insert slot.1 (current s) := by
  ext j
  simp only [current, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact prepare_live ok slot.1 j

theorem coverage (ok : Valid limit s) (ws : List (Write Stripe Offset Payload)) :
    Valid limit (applyWrites s ws) ∧ current (applyWrites s ws) = current s ∪ touched ws ∧
    (applyWrites s ws).count = s.count + clears s ws := by
  induction ws generalizing s with
  | nil => simp [applyWrites, clears, touched, ok]
  | cons w ws ih =>
    obtain ⟨slot, v⟩ := w
    obtain ⟨valid,covered,count⟩ := ih (publish_valid ok slot v)
    refine ⟨valid, ?_, ?_⟩
    · rw [applyWrites, covered, after_write ok]
      simp only [touched, List.map_cons, List.toFinset_cons]
      ext j
      simp
    · rw [applyWrites, count, (change_count ok slot v).1, clears, Nat.add_assoc]

/-- Exactly one stripe is zeroed per distinct stripe touched after
invalidation. Repetition and order affect neither the count nor the
upper bound, even in the round that wraps. -/
theorem clear_cost (ok : Valid limit s) (ws : List (Write Stripe Offset Payload)) :
    clears (invalidate limit s) ws = (touched ws).card ∧
    clears (invalidate limit s) ws ≤ Fintype.card Stripe := by
  have coldStart := invalidate_valid ok
  have zero := (reset ok).2.2.1
  have none : current (invalidate limit s) = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [current_count coldStart, zero]
  obtain ⟨valid, seen, billed⟩ := coverage coldStart ws
  rw [none, Finset.empty_union] at seen
  rw [zero, Nat.zero_add, ← current_count valid, seen] at billed
  exact ⟨billed.symm, by rw [← billed]; exact Finset.card_le_univ _⟩

namespace Controls

def coldPair : State Bool Bool Nat :=
  ⟨2, fun _ => 1, 0, fun _ _ => some 7⟩

/-- Reusing a stale stripe after overwriting only one offset resurrects
a different old value. Clearing the stripe first prevents this. -/
theorem neighbors :
    let raised := { coldPair with
      tag := Function.update coldPair.tag false 2
      count := 1
      cells := Function.update coldPair.cells false
        (Function.update (coldPair.cells false) true (some 11)) }
    project raised (false,false) = some 7 ∧
    project (publish coldPair (false,true) 11) (false,false) = none ∧
    project (publish coldPair (false,true) 11) (false,true) = some 11 := by
  decide +kernel

/-- Reusing generation one must mask every old generation-one tag,
even when the old cells themselves stay allocated. -/
theorem rollover :
    project { coldPair with generation := 1 } (true,true) = some 7 ∧
    project (invalidate 2 coldPair) (true,true) = none ∧
    (invalidate 2 coldPair).cells true true = some 7 := by
  decide +kernel

end Controls

end Mettapedia.Machines.StripeInvalidation
