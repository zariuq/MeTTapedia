module

public import Mettapedia.Languages.MeTTa.Bridges.RetainedMeasure
public import Mettapedia.GSLT.Memo.ReuseEconomics
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fintype.Powerset

/-!
# Complete queries against an installed measurement

A scheduler may choose another clause order at every depth. A caller of
a complete query sees a sorted list with multiplicities. Selection and
delivery both check the record. A refusal at delivery can withhold an
answer even when its evaluation already incurred a charge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Bridges.InstalledMeasure

open Mettapedia.Algebra.NaturalPolynomialLinearity
open Mettapedia.Machines
open Mettapedia.Languages.MeTTa.Relay.LinkedEquations.Arithmetic
open ReadOnlyQuery ReadCertifiedQueryReuse
open MeasuredRows FactoredMeasure RetainedMeasure

variable {α V T : Type}

/-- The schedule controls the order of alternatives at each recursive call. -/
def scheduled (q : Producer) (order : Nat → List Clause) : List α → List (Row α)
  | [] => List.replicate q.bases ([], [])
  | x :: xs => (order xs.length).flatMap (Clause.run x xs (scheduled q order xs))

theorem rows_perm (q : Producer) (order : Nat → List Clause)
    (reorders : ∀ i, (order i).Perm q.clauses) (xs : List α) :
    (scheduled q order xs).Perm (q.rows xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [scheduled, Producer.rows]
    refine (reorders xs.length).flatMap (fun c _ => ?_)
    unfold Clause.run
    split
    · exact ih.map _
    · exact List.Perm.refl _

/-- Reversing the alternatives at every call reverses the complete stream,
including repeated rows and the children of recursive clauses. -/
theorem reverse_order (q : Producer) (xs : List α) :
    scheduled q (fun _ => q.clauses.reverse) xs = (q.rows xs).reverse := by
  induction xs with
  | nil => simp [scheduled, Producer.rows]
  | cons x xs ih =>
    rw [scheduled, Producer.rows, List.reverse_flatMap, ih]
    congr 1
    funext c
    simp only [Function.comp_apply, Clause.run]
    split <;> simp [List.map_reverse]

open SplitMeasure

/-- Relate the two producer clauses to all decompositions of a fixed result. -/
theorem split_stream (xs : List α) :
    splitRows.rows xs = (Cut.rows xs).map (fun c => (c.left, c.right)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Producer.rows, ih, Cut.rows]
    simp [splitRows, Clause.run, Piece.read, Cut.prepend, List.map_map, Function.comp_def]

theorem split_iff (xs l r : List α) :
    (l, r) ∈ splitRows.rows xs ↔ l ++ r = xs := by
  rw [split_stream, List.mem_map]
  constructor
  · rintro ⟨c, _, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact c.reconstruct
  · intro h
    exact ⟨⟨l, r, h⟩, Cut.rows_complete _, rfl⟩

/-! ### Reusing the result of a recursive traversal

The original operand traverses the rotation right ++ left. A client
observing all cuts can distinguish a change to any one of these values.
A replacement may use the input itself or just its length. -/

namespace Traversal

open Cursor Cursor.LetMemoization Cursor.LetRowInvariant

/-- It suffices to check a fold's step at reachable accumulator values.
Conversely each such value is reached by a repeated list. -/
theorem fold_iff (step : α → V → V) (base : V) (g : ℕ → V) :
    (∀ xs : List α, xs.foldr step base = g xs.length) ↔
    base = g 0 ∧ ∀ x n, step x (g n) = g (n+1) := by
  constructor
  · intro h
    refine ⟨h [], fun x n => ?_⟩
    have e := h (x :: List.replicate n x)
    simpa only [List.foldr_cons, h (List.replicate n x), List.length_cons,
      List.length_replicate] using e
  · rintro ⟨first, next⟩ xs
    induction xs with
    | nil => exact first
    | cons x xs ih => rw [List.foldr_cons, ih, next, List.length_cons]

/-- Every pair l,r is a cut of l ++ r. A single shared observation
must therefore agree with the reference at every rotation. -/
theorem rotated_iff (observe build : List α → V) :
    (∀ xs : List α,
      ∃ h : Hom (memoized (Row := {p // p ∈ splitRows.rows xs}) (fun _ => build xs))
                (perRow (fun p => observe (p.val.2 ++ p.val.1))),
        ∀ rows : List {p // p ∈ splitRows.rows xs},
          h.map (base := ()) (index := ()) (start _ rows) = rows) ↔
    ∀ l r, observe (r ++ l) = build (l ++ r) := by
  simp only [reuse_iff]
  constructor
  · intro h l r
    exact h (l ++ r) ⟨(l, r), (split_iff _ _ _).mpr rfl⟩
  · rintro h xs ⟨⟨l,r⟩, seen⟩
    change observe (r ++ l) = build xs
    rw [h, (split_iff _ _ _).mp seen]

/-- A single move from the front to the back generates every rotation.
The observer need not commute with arbitrary permutations. -/
theorem one_move_iff (observe : List α → V) :
    (∀ l r, observe (r ++ l) = observe (l ++ r)) ↔
    ∀ x xs, observe (x :: xs) = observe (xs ++ [x]) := by
  constructor
  · intro h x xs
    simpa using h xs [x]
  · intro h l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro r
      rw [List.cons_append, h]
      simpa using ih (r ++ [x])

/-! Each requested occurrence delivers an operand. Even an expression
using only the original input can yield several distinct values.
The first successful call supplies the saved value. A different
operand retires it for the rest of the stream. The second projection
records the actual arguments on which the pure operation is used. -/

variable {K : Type} [DecidableEq K]

def afterFirst (score : K → V) (key : K) (value : V) : List K → List V × List K
  | [] => ([], [])
  | k :: ks =>
      if k = key then
        let more := afterFirst score key value ks
        (value :: more.1, more.2)
      else ((k :: ks).map score, k :: ks)

def onDemand (score : K → V) : List K → List V × List K
  | [] => ([], [])
  | key :: keys =>
      let value := score key
      let more := afterFirst score key value keys
      (value :: more.1, key :: more.2)

theorem afterFirst_exact (score : K → V) (key : K) (keys : List K) :
    afterFirst score key (score key) keys =
      (keys.map score, keys.dropWhile (fun k => decide (k = key))) := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : k = key
    · subst k
      simp [afterFirst, ih]
    · simp [afterFirst, h]

theorem onDemand_exact (score : K → V) (keys : List K) :
    onDemand score keys = (keys.map score,
      match keys with
      | [] => []
      | k :: rest => k :: rest.dropWhile (fun j => decide (j = k))) := by
  cases keys <;> simp [onDemand, afterFirst_exact]

/-- Every input occurrence is kept, including repeated cuts. No
request forces a score before an operand has been delivered. -/
theorem paid_rotation (observe : List α → K) (score : K → V)
    (slide : ∀ x xs, observe (x :: xs) = observe (xs ++ [x]))
    (xs : List α) (rows : List (Row α))
    (seen : ∀ p ∈ rows, p ∈ splitRows.rows xs) :
    onDemand score (rows.map (fun _ => observe xs)) =
      (rows.map (fun p => score (observe (p.2 ++ p.1))),
       if rows.isEmpty then [] else [observe xs]) := by
  have invariant (p : Row α) (hp : p ∈ rows) : observe (p.2 ++ p.1) = observe xs := by
    have same := (split_iff xs p.1 p.2).mp (seen p hp)
    rw [(one_move_iff observe).mpr slide, same]
  rw [onDemand_exact]
  refine Prod.ext ?_ ?_
  · simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun p hp => congrArg score (invariant p hp).symm
  · cases rows <;> simp

theorem changed_operand (score : ℕ → V) :
    onDemand score [2,2,3,2,2] =
      ([score 2, score 2, score 3, score 2, score 2], [2,3,2,2]) := by
  rw [onDemand_exact]
  rfl

#print axioms one_move_iff
#print axioms onDemand_exact
#print axioms paid_rotation
#print axioms changed_operand

/-- The extra constraint imposed by replacing the input with a fixed
representative of the same length. This equivalence concerns the
observed value, which can be coarser than the intermediate result. -/
theorem by_length_iff (observe : List α → V) (sample : ℕ → List α)
    (size : ∀ n, (sample n).length = n) :
    (∀ l r, observe (r ++ l) = observe (sample (l ++ r).length)) ↔
    ∃ g : ℕ → V, ∀ xs, observe xs = g xs.length := by
  constructor
  · intro h
    exact ⟨observe ∘ sample, fun xs => by simpa using h [] xs⟩
  · rintro ⟨g, h⟩ l r
    rw [h, h (sample _), size, List.length_append, List.length_append, Nat.add_comm]

/-- Sum survives rotation, yet no fixed list at length one can
represent all one-element sums. -/
theorem sum_separates :
    (∀ l r : List ℕ, (r ++ l).sum = (l ++ r).sum) ∧
    ¬ ∃ g : ℕ → ℕ, ∀ xs : List ℕ, xs.sum = g xs.length := by
  constructor
  · intro l r
    rw [List.sum_append, List.sum_append, Nat.add_comm]
  · rintro ⟨g,h⟩
    have e : [0].sum = [1].sum := (h [0]).trans (h [1]).symm
    contradiction

/-- Every list, even the empty one, has an end cut. Hence a complete
query pays exactly once, while an empty demand pays nothing. -/
theorem sum_calls (score : ℕ → V) (xs : List ℕ) :
    onDemand score ((splitRows.rows xs).map (fun _ => xs.sum)) =
      ((splitRows.rows xs).map (fun p => score (p.2 ++ p.1).sum), [xs.sum]) := by
  have hit : (xs, []) ∈ splitRows.rows xs := (split_iff xs xs []).mpr (List.append_nil _)
  have nonempty : (splitRows.rows xs).isEmpty = false := by
    cases h : splitRows.rows xs with
    | nil => simp [h] at hit
    | cons => rfl
  have slide := (one_move_iff (fun l : List ℕ => l.sum)).mp sum_separates.1
  simpa only [nonempty, Bool.false_eq_true, ↓reduceIte] using
    paid_rotation _ score slide xs (splitRows.rows xs) (fun _ h => h)

#print axioms sum_calls

/-! ### Repeated complete requests

The installation is paid once. Every request starts with an empty
score cache. The input, price of one score and per-request costs
can change between calls. No assumption of equal-priced calls across
different inputs is needed. -/

open Mettapedia.GSLT.Memo.ReuseEconomics.Batch

structure QueryCost where
  items : List ℕ
  prices : Prices

namespace QueryCost

def direct (j : QueryCost) := j.prices.plain (splitRows.rows j.items).length

def shared (score : ℕ → V) (j : QueryCost) :=
  let rows := splitRows.rows j.items
  let calls := (onDemand score (rows.map (fun _ => j.items.sum))).2
  j.prices.cost rows.length calls.length .reuse

def overhead (j : QueryCost) :=
  let p := j.prices
  let n := j.items.length
  p.setup + (n + 1) * p.inspect + p.keep + n * p.hit

def avoided (j : QueryCost) := j.items.length * j.prices.body

theorem balance (score : ℕ → V) (j : QueryCost) :
    shared score j + avoided j = direct j + overhead j := by
  have count : (splitRows.rows j.items).length = j.items.length + 1 := by
    rw [split_stream, List.length_map]
    simpa using congrArg List.length (Cut.positions j.items)
  simp only [shared, direct, sum_calls, List.length_singleton, count, Prices.cost,
    Prices.remaining, Prices.plain, overhead, avoided, Nat.succ_sub_one, Nat.succ_mul]
  omega

/-- All per-query answers, in order, and the precise break-even test.
An empty batch cannot amortize a proof. Equality of prices is a tie. -/
theorem series (score : ℕ → V) (install : ℕ) (jobs : List QueryCost) :
    (jobs.map (fun j => (onDemand score ((splitRows.rows j.items).map
      (fun _ => j.items.sum))).1)) =
      jobs.map (fun j => (splitRows.rows j.items).map (fun p => score (p.2 ++ p.1).sum)) ∧
    (install + (jobs.map (shared score)).sum < (jobs.map direct).sum ↔
      install + (jobs.map overhead).sum < (jobs.map avoided).sum) := by
  constructor
  · exact List.map_congr_left fun j _ => congrArg Prod.fst (sum_calls score j.items)
  · have total : (jobs.map (shared score)).sum + (jobs.map avoided).sum =
        (jobs.map direct).sum + (jobs.map overhead).sum := by
      induction jobs with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, List.sum_cons]
        have := balance score j
        omega
    omega

#print axioms balance
#print axioms series

end QueryCost

/-- When all that is known about the producer is conservation of
total length, a length law suffices even for reordered or repeated
outputs. The builder retains the very same fold as the reference. -/
def shareFold {q : Producer} (ok : q.check = true)
    (sample : ℕ → List α) (size : ∀ n, (sample n).length = n)
    (step : α → V → V) (base : V) (g : ℕ → V)
    (law : ∀ xs : List α, xs.foldr step base = g xs.length)
    (score : V → T) (xs : List α) :
    Hom (memoized (Row := {p // p ∈ q.rows xs})
          (fun _ => score ((sample xs.length).foldr step base)))
        (perRow (fun p => score ((p.val.2 ++ p.val.1).foldr step base))) :=
  reuse _ _ fun p => congrArg score (by
    rw [law, law, size, List.length_append, Nat.add_comm,
      Producer.conserves ok xs p.val p.property])

/-- Positions remain distinct when their contents coincide. -/
theorem subsets (xs : List α) :
    xs.foldr (fun _ n => 2 * n) 1 = Fintype.card (Set (Fin xs.length)) := by
  rw [Fintype.card_set, Fintype.card_fin]
  exact (fold_iff (fun _ : α => fun n => 2 * n) 1 (fun n => 2 ^ n)).mpr
    ⟨by decide, fun _ n => by simp [pow_succ, Nat.mul_comm]⟩ xs

#print axioms fold_iff
#print axioms rotated_iff
#print axioms by_length_iff
#print axioms sum_separates
#print axioms shareFold
#print axioms subsets

end Traversal

/-- Each position occurs once, even if all the elements coincide. -/
theorem split_positions (xs : List α) :
    (scheduled splitRows (fun _ => splitRows.clauses.reverse) xs).map
      (fun p => p.1.length) = (List.range (xs.length + 1)).reverse := by
  rw [reverse_order, split_stream, List.map_reverse, List.map_map]
  exact congrArg List.reverse (Cut.positions xs)

/-- Length transport suffices for a score. Testing the whole destination
against the receiver's join requires precisely that it distinguish lists. -/
theorem inverse_transport_iff {β : Type} (R : Reading α β) :
    (∀ xs l r, (l, r) ∈ splitRows.rows xs ↔
      R.join (R.send l) (R.send r) = R.send xs) ↔ Function.Injective R.send := by
  simp only [split_iff, ← R.send_join]
  constructor
  · intro h l r eq
    exact (h r [] l).mpr eq
  · intro h xs l r
    exact h.eq_iff.symm

open Mettapedia.GSLT.Dynamics.MemoizationObserver

/-- Reading a batch of lists exactly through an index and testing cuts
through a receiving join require the very same separation property. -/
theorem exact_batch_iff {β : Type} [DecidableEq β] (R : Reading α β) :
    (∀ rows, (batch R.send id Table.empty rows).1 = rows) ↔
      ∀ xs l r, (l, r) ∈ splitRows.rows xs ↔ R.join (R.send l) (R.send r) = R.send xs := by
  rw [inverse_transport_iff]
  have h := batch_iff (key := R.send) (obs := id)
  simp only [List.map_id_fun, id_eq] at h
  rw [h]
  exact ⟨fun sound _ _ => sound _ _, fun inject x y e => inject e⟩

/-- The observer may score the length of the doubled list without ever
retaining its elements in the key. An arbitrary score follows the length. -/
theorem shared_width {β : Type} (R : Reading α β) (score : Nat → V)
    (rows : List (List α)) :
    (batch (fun xs => R.size (R.send xs)) (fun xs => score (xs ++ xs).length)
      Table.empty rows).1 = rows.map (fun xs => score (xs.length + xs.length)) := by
  have sound : SoundKey (fun xs => R.size (R.send xs))
      (fun xs => score (xs ++ xs).length) := by
    intro x y e
    simp only [R.size_send] at e
    simp only [List.length_append, e]
  rw [batch_observations sound (coherent_empty _ _)]
  simp only [List.length_append]

theorem difference_lists_reflect : Function.Injective (differences α).send := by
  have recover (xs : List α) : (differences α).send xs [] = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  intro l r e
  exact (recover l).symm.trans ((congrFun e []).trans (recover r))

/-- Forgetting the payload satisfies every size equation but adds false cuts. -/
theorem size_alone_adds_a_cut :
    let R : Reading Nat Nat := ⟨0, fun _ n => n + 1, Nat.add, id,
      Nat.zero_add, fun _ _ _ => Nat.succ_add _ _, rfl, fun _ _ => rfl⟩
    R.join (R.send [2]) (R.send [1]) = R.send [1, 2] ∧
      ([2], [1]) ∉ splitRows.rows [1, 2] := by
  exact ⟨rfl, by rw [split_iff]; decide⟩

/-- Two legal schedules can disagree about the very first answer. -/
theorem first_changes :
    ((scheduled splitRows (fun _ => splitRows.clauses.reverse) [1]).map
      (fun p => p.1.length)).head? = some 1 ∧
    ((splitRows.rows [1]).map (fun p => p.1.length)).head? = some 0 := by
  decide

variable [LinearOrder T]

def canonical (ys : List T) := ys.mergeSort (fun a b => decide (a ≤ b))

theorem canonical_iff (xs ys : List T) :
    canonical xs = canonical ys ↔ xs.Perm ys := by
  have x : (canonical xs).Perm xs := List.mergeSort_perm _ _
  have y : (canonical ys).Perm ys := List.mergeSort_perm _ _
  constructor
  · intro eq
    rw [eq] at x
    exact x.symm.trans y
  · intro p
    exact (x.trans (p.trans y.symm)).eq_of_pairwise'
      (List.pairwise_mergeSort' (· ≤ ·) xs) (List.pairwise_mergeSort' (· ≤ ·) ys)

variable {Authority Query Key Value : Type}
variable [DecidableEq Authority] [DecidableEq Query] [DecidableEq Value]

/-- Keep the attempted operands even if the caller loses permission.
The first actual row supplies the operand. No row means no evaluation. -/
def request (record : Record Authority Query Key Value)
    (before after : Visit Authority Query Key Value) (factor : Context (Nat → Nat))
    (score : Nat → V) (emit : Row α → V → T) (rows : List (Row α)) :
    List Nat × Option (List T) :=
  if permits record before then
    let finish := fun ys => if permits record after then some (canonical ys) else none
    match rows with
    | [] => ([], finish [])
    | p :: ps =>
      let input := scalar factor (p.1.length + p.2.length)
      let value := score input
      ([input], finish ((p :: ps).map fun r => emit r value))
  else ([], none)

/-- The successful bag agrees with evaluation of the current definition
at delivery. A revoked, stale or work-observing visit gets no optimized
answer. A caller may then open a fresh ordinary query. -/
theorem delivery {q : Producer} (ok : q.check = true)
    (order : Nat → List Clause) (reorders : ∀ i, (order i).Perm q.clauses)
    (resolve : Authority → Query → Program Key Value (Context Map₂))
    {record : Record Authority Query Key Value} (history : Recorded resolve record)
    (before after : Visit Authority Query Key Value) (factor : Context (Nat → Nat))
    (law : ∀ l r, receiver record.value.answer l r = receiver factor (plus l r))
    (score : Nat → V) (emit : Row α → V → T) (xs : List α) :
    let result := request record before after factor score emit (scheduled q order xs)
    let live := (run after.store (resolve record.authority after.query)).answer
    result.1 = (if permits record before && !(q.rows xs).isEmpty then
        [scalar factor xs.length] else []) ∧
    result.2 = (if permits record before && permits record after then
        some (canonical ((q.rows xs).map fun r =>
          emit r (score (scalar live r.1.length r.2.length)))) else none) := by
  dsimp only
  have perm := rows_perm q order reorders xs
  cases h : scheduled q order xs with
  | nil =>
    rw [h] at perm
    have empty := perm.symm.eq_nil
    rw [empty]
    cases hb : permits record before <;> simp [request, hb]
  | cons p ps =>
    rw [h] at perm
    have first := perm.mem_iff.mp List.mem_cons_self
    have nonempty : (q.rows xs).isEmpty = false := by
      cases he : q.rows xs with
      | nil => simp [he] at first
      | cons => rfl
    have length := Producer.conserves ok xs p first
    cases hb : permits record before
    · simp [request, hb]
    cases ha : permits record after
    · simp [request, hb, ha, nonempty, length]
    have same := current resolve history after ha
    simp only [request, hb, ha, nonempty, length, same, Bool.not_false, Bool.and_true,
      ↓reduceIte, true_and, Option.some.injEq]
    apply (canonical_iff _ _).mpr
    refine (perm.map (fun r => emit r (score (scalar factor xs.length)))).trans ?_
    apply List.Perm.of_eq
    refine List.map_congr_left (fun r hr => ?_)
    rw [lowered _ _ law, Producer.conserves ok xs r hr]

open Mettapedia.GSLT.Memo.ReuseEconomics.Batch

/-- For every scheduling of the split clauses, a permitted query saves
one body call per input cell. The price test compares those savings with
checking, reading every key, keeping the result and serving the hits.
Delivery still needs current permission, even after the call was paid for. -/
theorem priced_delivery (p : Prices)
    (order : Nat → List Clause) (reorders : ∀ i, (order i).Perm splitRows.clauses)
    (resolve : Authority → Query → Program Key Value (Context Map₂))
    {record : Record Authority Query Key Value} (history : Recorded resolve record)
    (before after : Visit Authority Query Key Value) (start : permits record before = true)
    (factor : Context (Nat → Nat))
    (law : ∀ l r, receiver record.value.answer l r = receiver factor (plus l r))
    (score : Nat → V) (emit : Row α → V → T) (xs : List α) :
    let rows := scheduled splitRows order xs
    let result := request record before after factor score emit rows
    let live := (run after.store (resolve record.authority after.query)).answer
    rows.length = xs.length + 1 ∧ result.1 = [scalar factor xs.length] ∧
    (p.choose rows.length result.1.length true = .reuse ↔
      p.setup + (xs.length + 1) * p.inspect + p.keep + xs.length * p.hit < xs.length * p.body) ∧
    result.2 = (if permits record after then
        some (canonical ((splitRows.rows xs).map fun r =>
          emit r (score (scalar live r.1.length r.2.length)))) else none) := by
  have count : (splitRows.rows xs).length = xs.length + 1 := by
    rw [split_stream, List.length_map]
    simpa using congrArg List.length (Cut.positions xs)
  have size := (rows_perm splitRows order reorders xs).length_eq.trans count
  have present : (splitRows.rows xs).isEmpty = false := by
    cases h : splitRows.rows xs with
    | nil => simp [h] at count
    | cons => rfl
  obtain ⟨calls, answer⟩ := delivery (q := splitRows) (by decide)
    order reorders resolve history before after factor law score emit xs
  simp only [start, present, Bool.not_false, Bool.true_and, ↓reduceIte] at calls answer
  refine ⟨size, calls, ?_, answer⟩
  rw [size, calls, List.length_singleton, Prices.one_key]
  split <;> simp_all

#print axioms priced_delivery

/-- A new reader of the same interpretation can use the proof. Its grant
does not reactivate the old reader. Selection and delivery are separate,
so even this new reader can lose its right to publish during a call. -/
theorem reissued_delivery {Edition : Type} (edition : Authority → Edition)
    (resolve : Edition → Query → Program Key Value (Context Map₂))
    {record : Record Authority Query Key Value}
    (history : Recorded (fun a => resolve (edition a)) record)
    (fresh : Authority) (different : fresh ≠ record.authority)
    (same : edition record.authority = edition fresh)
    (before after : Visit Authority Query Key Value)
    (start : permits { record with authority := fresh } before = true)
    (factor : Context (Nat → Nat))
    (law : ∀ l r, receiver record.value.answer l r = receiver factor (plus l r))
    (order : Nat → List Clause) (reorders : ∀ i, (order i).Perm splitRows.clauses)
    (score : Nat → V) (emit : Row α → V → T) (xs : List α) :
    let rows := scheduled splitRows order xs
    let issued := { record with authority := fresh }
    let live := (run after.store (resolve (edition fresh) after.query)).answer
    request record before after factor score emit rows = ([], none) ∧
    request issued before after factor score emit rows =
      ([scalar factor xs.length],
        if permits issued after then
           some (canonical ((splitRows.rows xs).map fun r =>
              emit r (score (scalar live r.1.length r.2.length)))) else none) := by
  have renewed := reissue_same_edition edition resolve fresh same history
  have denied : permits record before = false := by
    have active : before.grant = some fresh := ((permits_iff _ _).mp start).1
    apply Bool.eq_false_iff.mpr
    intro ok
    exact different (Option.some.inj (active.symm.trans ((permits_iff _ _).mp ok).1))
  have present : (splitRows.rows xs).isEmpty = false := by
    have mem : ([], xs) ∈ splitRows.rows xs := (split_iff xs [] xs).mpr (List.nil_append _)
    cases h : splitRows.rows xs with
    | nil => simp [h] at mem
    | cons => rfl
  obtain ⟨calls, answer⟩ := delivery (q := splitRows) (by decide)
    order reorders (fun a => resolve (edition a)) renewed before after factor law score emit xs
  simp only [start, present, Bool.not_false, Bool.true_and, ↓reduceIte] at calls answer
  constructor
  · simp [request, denied]
  · exact Prod.ext calls answer

#print axioms reissued_delivery

end Mettapedia.Languages.MeTTa.Bridges.InstalledMeasure
