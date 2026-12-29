module

public import Mettapedia.InformationTheory.RelationStoreRentOrBuy

/-!
# Admission of composite postings during a projection

One read credits each candidate that an additional bound column refutes.
Opening another scan can spend that credit on the current price of building
the projection. Changing the bound columns discards the old credit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ProjectionRent

variable {Shape : Type}

structure Account (Shape : Type) where
  columns : Option Shape
  refuted : Nat
  deriving DecidableEq

inductive Event (Shape : Type) where
  | refute
  | scan (columns : Option Shape) (price : Nat)

def Event.refutations : Event Shape → Nat
  | .refute => 1
  | .scan _ _ => 0

def step [DecidableEq Shape] (account : Account Shape) :
    Event Shape → Account Shape × Nat
  | .refute => ({ account with refuted := account.refuted + 1 }, 0)
  | .scan columns price =>
    let refuted := if columns = account.columns then account.refuted else 0
    if columns.isSome ∧ 0 < refuted ∧ price ≤ refuted then
      (⟨columns, 0⟩, price)
    else (⟨columns, refuted⟩, 0)

def run [DecidableEq Shape] (account : Account Shape) :
    List (Event Shape) → Account Shape × Nat
  | [] => (account, 0)
  | event :: later =>
    let progressed := step account event
    let rest := run progressed.1 later
    (rest.1, progressed.2 + rest.2)

theorem step_account [DecidableEq Shape] (account : Account Shape) (event : Event Shape) :
    (step account event).1.refuted + (step account event).2 ≤
      account.refuted + event.refutations := by
  cases event with
  | refute => simp [step, Event.refutations]
  | scan columns price =>
    by_cases same : columns = account.columns
    · simp only [step, Event.refutations, ite_eq_left same, Nat.add_zero]
      split <;> simp_all
    · simp [step, Event.refutations, same]

/-- Every construction can be charged to refutations already observed.
Prices may change and a posting may be evicted between successive opens. -/
theorem construction_account [DecidableEq Shape] (account : Account Shape)
    (events : List (Event Shape)) :
    (run account events).1.refuted + (run account events).2 ≤
      account.refuted + (events.map Event.refutations).sum := by
  induction events generalizing account with
  | nil => simp [run]
  | cons event later ih =>
    have first := step_account account event
    have rest := ih (step account event).1
    simp only [run, List.map_cons, List.sum_cons]
    omega

theorem changed_columns_start_empty [DecidableEq Shape] (account : Account Shape)
    (columns : Option Shape) (price : Nat) (changed : columns ≠ account.columns) :
    step account (.scan columns price) = (⟨columns, 0⟩, 0) := by
  simp [step, changed]

/-- The retained account is sufficient to continue the next part of a scan
schedule, including its construction cost. -/
theorem run_append [DecidableEq Shape] (account : Account Shape)
    (before after : List (Event Shape)) :
    run account (before ++ after) =
      let earlier := run account before
      let later := run earlier.1 after
      (later.1, earlier.2 + later.2) := by
  induction before generalizing account with
  | nil => simp [run]
  | cons event rest ih => simp [run, ih, Nat.add_assoc]

/-- Keeping the same columns across a suspension does not determine the
next admission cost unless the executor retains the accrued credit. -/
theorem columns_do_not_determine_construction :
    let quiet : Account Nat := ⟨some 6, 0⟩
    let costly : Account Nat := ⟨some 6, 4⟩
    quiet.columns = costly.columns ∧
      (step quiet (.scan (some 6) 4)).2 ≠ (step costly (.scan (some 6) 4)).2 := by decide +kernel

example : run (⟨none, 0⟩ : Account Nat)
    [.scan (some 6) 2, .refute, .refute, .scan (some 6) 2, .refute] =
      (⟨some 6, 1⟩, 2) := by decide +kernel

example : run (⟨none, 0⟩ : Account Nat)
    [.scan (some 6) 1, .refute, .scan (some 7) 1] = (⟨some 7, 0⟩, 0) := by decide +kernel

section Construction

variable {Occurrence Entry : Type}

inductive Build (Occurrence Entry : Type) where
  | pending (revision : Nat) (visited : List Entry) (unread : List Occurrence)
  | published (entries : List Entry)
  | discarded
  deriving DecidableEq

/-- Collect the entry for one occurrence, or finalize a completed inventory.
The collected entries are kept in reverse visit order. -/
def Build.step (entry : Occurrence → Entry) (admit : List Entry → Bool) (live : Nat) :
    Build Occurrence Entry → Build Occurrence Entry
  | .pending revision visited unread =>
    if revision = live then
      match unread with
      | [] => if admit visited.reverse then .published visited.reverse else .discarded
      | occurrence :: rest => .pending revision (entry occurrence :: visited) rest
    else .discarded
  | result => result

def Build.advance (entry : Occurrence → Entry) (admit : List Entry → Bool) (live : Nat) :
    Nat → Build Occurrence Entry → Build Occurrence Entry × Nat
  | budget + 1, state@(.pending _ _ _) =>
    let remaining := advance entry admit live budget (state.step entry admit live)
    (remaining.1, remaining.2 + 1)
  | _, state => (state, 0)

theorem Build.advance_add (entry : Occurrence → Entry) (admit : List Entry → Bool)
    (live before after : Nat)
    (state : Build Occurrence Entry) :
    state.advance entry admit live (before + after) =
      let earlier := state.advance entry admit live before
      let later := earlier.1.advance entry admit live after
      (later.1, earlier.2 + later.2) := by
  induction before generalizing state with
  | zero => simp [Build.advance]
  | succ budget ih =>
    rw [Nat.succ_add]
    cases state with
    | pending revision visited unread =>
      simp only [Build.advance]
      rw [ih]
      simp [Nat.add_right_comm]
    | published entries => cases after <;> simp [Build.advance]
    | discarded => cases after <;> simp [Build.advance]

/-- A cut ending at the last source occurrence still leaves a private
inventory. The publication attempt consumes a further unit. -/
theorem Build.read_prefix (entry : Occurrence → Entry) (admit : List Entry → Bool) (live : Nat)
    (visited : List Entry) (unread : List Occurrence) (steps : Nat) (within : steps ≤ unread.length) :
    (pending live visited unread).advance entry admit live steps =
      (.pending live (((unread.take steps).map entry).reverse ++ visited) (unread.drop steps),
        steps) := by
  induction steps generalizing visited unread with
  | zero => simp [Build.advance]
  | succ steps ih =>
    cases unread with
    | nil => simp at within
    | cons occurrence rest =>
      have room : steps ≤ rest.length := by simpa using within
      have next := ih (entry occurrence :: visited) rest room
      have opened : (pending live visited (occurrence :: rest)).step entry admit live =
          pending live (entry occurrence :: visited) rest := by simp [Build.step]
      simp only [Build.advance, opened]
      rw [next]
      simp [List.reverse_cons, List.append_assoc]

theorem Build.finish (entry : Occurrence → Entry) (admit : List Entry → Bool) (live : Nat)
    (visited : List Entry) (unread : List Occurrence) :
    (pending live visited unread).advance entry admit live (unread.length + 1) =
      let entries := visited.reverse ++ unread.map entry
      (if admit entries then .published entries else .discarded, unread.length + 1) := by
  rw [advance_add, read_prefix entry admit live visited unread unread.length (Nat.le_refl _)]
  simp [Build.advance, Build.step]

theorem Build.revision_cancels (entry : Occurrence → Entry) (admit : List Entry → Bool)
    {revision live : Nat}
    (changed : revision ≠ live) (visited : List Entry) (unread : List Occurrence)
    (additional : Nat) :
    (pending revision visited unread).advance entry admit live (additional + 1) =
      (.discarded, 1) := by
  cases additional <;> simp [Build.advance, Build.step, changed]

def Build.visible : Build Occurrence Entry → Option (List Entry)
  | .published entries => some entries
  | _ => none

/-- The installed indexes alone cannot predict what one more unit admits. -/
theorem Build.visible_loses_frontier (entry : Occurrence → Entry) (revision : Nat)
    (occurrence : Occurrence) :
    let waiting := pending revision [] [occurrence]
    let prepared := pending revision [entry occurrence] ([] : List Occurrence)
    waiting.visible = prepared.visible ∧
      (waiting.advance entry (fun _ => true) revision 1).1.visible ≠
        (prepared.advance entry (fun _ => true) revision 1).1.visible := by
  simp [Build.visible, Build.advance, Build.step]

example : (Build.pending 1 [] [4, 5]).advance (· + 1) (fun _ => true) 1 3 =
    (.published [5, 6], 3) := by decide +kernel

example : (Build.pending 1 [] [4, 5]).advance (· + 1) (fun _ => false) 1 3 =
    (.discarded, 3) := by decide +kernel

example : (Build.pending 1 [6, 5] ([] : List Nat)).advance (· + 1) (fun _ => true) 2 1 =
    (.discarded, 1) := by decide +kernel

end Construction

section Refinement

/-- A resident projection may be extended by a bound field observed to
reject a candidate. The caller supplies the order and the physical
key layouts it can prepare. -/
def refine (resident required rejected : Finset Nat)
    (order : List Nat) (admitted : Finset Nat → Bool) : Finset Nat :=
  if resident ⊆ required then
    match order.find? (fun field => decide (field ∈ rejected ∧ field ∈ required ∧
      field ∉ resident) && admitted (insert field resident)) with
    | some field => insert field resident
    | none => required
  else required

theorem refine_cases (resident required rejected : Finset Nat)
    (order : List Nat) (admitted : Finset Nat → Bool) :
    refine resident required rejected order admitted = required ∨
      resident ⊆ required ∧ ∃ field ∈ rejected, field ∈ required ∧ field ∉ resident ∧
        admitted (insert field resident) = true ∧
        refine resident required rejected order admitted = insert field resident := by
  by_cases contained : resident ⊆ required
  · cases found : order.find? (fun field => decide (field ∈ rejected ∧ field ∈ required ∧
      field ∉ resident) && admitted (insert field resident)) with
    | none => exact Or.inl (by simp only [refine, ite_eq_left contained, found])
    | some field =>
      have reason : (field ∈ rejected ∧ field ∈ required ∧ field ∉ resident) ∧
          admitted (insert field resident) = true := by
        simpa using List.find?_some found
      exact Or.inr ⟨contained, field, reason.1.1, reason.1.2.1, reason.1.2.2, reason.2,
        by simp only [refine, ite_eq_left contained, found]⟩
  · exact Or.inl (by simp [refine, contained])

theorem refine_subset (resident required rejected : Finset Nat)
    (order : List Nat) (admitted : Finset Nat → Bool) :
    refine resident required rejected order admitted ⊆ required := by
  rcases refine_cases resident required rejected order admitted with full |
      ⟨contained, field, _, bound, _, _, picked⟩
  · rw [full]
  · rw [picked]
    exact Finset.insert_subset_iff.mpr ⟨bound, contained⟩

/-- The smaller posting offers every exact match under the requested key.
Checking the whole key on the offered occurrences preserves their order
and multiplicity. -/
theorem refine_filter {Occurrence Value : Type} [DecidableEq Value]
    (fields : Occurrence → Nat → Value) (wanted : Nat → Value)
    (resident required rejected : Finset Nat) (order : List Nat)
    (admitted : Finset Nat → Bool) (occurrences : List Occurrence) :
    ((occurrences.filter fun occurrence =>
        decide (∀ field ∈ refine resident required rejected order admitted,
          fields occurrence field = wanted field)).filter fun occurrence =>
        decide (∀ field ∈ required, fields occurrence field = wanted field)) =
      occurrences.filter fun occurrence =>
        decide (∀ field ∈ required, fields occurrence field = wanted field) := by
  rw [List.filter_filter]
  congr 1
  funext occurrence
  have contained := refine_subset resident required rejected order admitted
  simp
  exact fun same field belongs => same field (contained belongs)

example : refine {2} {2, 3, 5} {5} [5, 3, 2] (fun _ => true) = {2, 5} := by decide +kernel

example : refine {2} {2, 3, 5} {2} [5, 3, 2] (fun _ => true) = {2, 3, 5} := by decide +kernel

/-- Counting the observed columns cannot determine a paid refinement. -/
theorem observed_columns_determine_different_keys :
    let first : Finset Nat := {3}
    let second : Finset Nat := {5}
    first.card = second.card ∧
      refine {2} {2, 3, 5} first [5, 3, 2] (fun _ => true) ≠
        refine {2} {2, 3, 5} second [5, 3, 2] (fun _ => true) := by decide +kernel

end Refinement

namespace Scale

/-! A projection of an evolving relation can be dropped after a large
change in population. We charge materialisation in units of occurrences.
Maintaining an existing posting, testing its key and producing the answers
are separate costs. All intermediate lookups, including a lookup after a
drop, may request an arbitrary projection. The accounting is per key. -/

structure State where
  size : Nat
  resident : Option Nat

structure Visit where
  size : Nat
  requested : Bool

/-- Both growth and shrinkage matter. Renew the reference size on use. -/
def retain (reference current : Nat) : Bool :=
  decide (current < 2 * reference ∧ reference < 2 * current)

def moved (a b : Nat) : Nat := (a - b) + (b - a)

def remaining (s : State) (v : Visit) : Option Nat :=
  s.resident.filter (fun r => retain r v.size)

def after (s : State) (v : Visit) : State :=
  ⟨v.size, if v.requested then some v.size else remaining s v⟩

def price (s : State) (v : Visit) : Nat :=
  if v.requested && (remaining s v).isNone then v.size else 0

/-- A cold key may need one whole scan. A resident key accumulates
credit only as its population moves away from the last read. -/
def credit (s : State) : Nat :=
  match s.resident with
  | none => s.size
  | some r => 2 * moved r s.size

theorem single (s : State) (v : Visit) :
    price s v + credit (after s v) ≤ credit s + 2 * moved s.size v.size := by
  rcases s with ⟨a, anchor⟩
  rcases v with ⟨b, use⟩
  cases anchor with
  | none => cases use <;> simp [price, after, credit, remaining, moved] <;> omega
  | some r =>
    by_cases h : b < 2 * r ∧ r < 2 * b <;> cases use <;>
      simp [price, after, credit, remaining, Option.filter, retain, moved, h] <;> omega

def cost : State → List Visit → Nat
  | _, [] => 0
  | s, v :: vs => price s v + cost (after s v) vs

def variation : Nat → List Visit → Nat
  | _, [] => 0
  | n, v :: vs => moved n v.size + variation v.size vs

/-- Over any schedule, an initial scan and twice the total population
variation suffice. A size-preserving replacement needs no rebuild if
its changed occurrences are maintained in the posting. -/
theorem amortized (vs : List Visit) (s : State) :
    cost s vs ≤ credit s + 2 * variation s.size vs := by
  induction vs generalizing s with
  | nil => simp [cost]
  | cons v vs ih =>
    have step := single s v
    have tail := ih (after s v)
    change cost (after s v) vs ≤ credit (after s v) + 2 * variation v.size vs at tail
    rw [cost, variation]
    omega

/-- With this retirement rule the multiplier cannot be lowered. Read
once, grow by exactly the initial population and ask for the key again. -/
theorem sharp (n : Nat) (positive : 0 < n) :
    let visits : List Visit := [⟨n, true⟩, ⟨2 * n, true⟩]
    cost ⟨n, none⟩ visits = n + 2 * variation n visits ∧
      n + variation n visits < cost ⟨n, none⟩ visits := by
  simp [cost, price, after, remaining, retain, variation, moved, Option.filter]
  omega

example : cost ⟨4, none⟩ [⟨4, true⟩, ⟨5, false⟩, ⟨6, true⟩, ⟨6, true⟩] = 4 := by
  decide +kernel

example : cost ⟨4, none⟩ [⟨4, true⟩, ⟨2, false⟩, ⟨3, true⟩] = 7 := by
  decide +kernel

end Scale

end Mettapedia.Machines.Cursor.ProjectionRent
