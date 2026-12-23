module

public import Mettapedia.GSLT.Dynamics.OrderedOccurrenceBodyAlgebra
public import Mettapedia.GSLT.Dynamics.RegionRecipes
public import Mettapedia.Util.ListBuckets
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Dedup

/-!
# Candidate discovery and occurrence order

An index can discover slots in any order, with several paths to one slot.
A module member reads its own slots, then its imported prefix. The two
groups are in slot order. Equal payloads at distinct slots must survive.

The segment of a slot includes matching the original pattern, with its
bindings and a separately freshened occurrence. Candidates that do not
produce answers are harmless. The argument is for this finite ordered
observation. It does not erase the cost of a failed attempt.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.OrderedCandidateRead

open OrderedOccurrenceBodyAlgebra

def uniqueSlots (hits : List Nat) := (hits.mergeSort (· ≤ ·)).dedup

def grouped (imported : Nat) (slots : List Nat) :=
  slots.filter (fun i => decide (imported ≤ i)) ++
  slots.filter (fun i => decide (i < imported))

def rotate (imported : Nat) (slots : List Nat) :=
  let earlier := fun i => decide (i < imported)
  ((slots.takeWhile earlier).reverse ++ (slots.dropWhile earlier).reverse).reverse

def readOrder (imported : Nat) (hits : List Nat) := rotate imported (uniqueSlots hits)

private theorem parts (imported : Nat) {slots : List Nat} (sorted : slots.Pairwise (· ≤ ·)) :
    slots.takeWhile (fun i => decide (i < imported)) =
        slots.filter (fun i => decide (i < imported)) ∧
    slots.dropWhile (fun i => decide (i < imported)) =
        slots.filter (fun i => decide (imported ≤ i)) := by
  induction slots with
  | nil => exact ⟨rfl,rfl⟩
  | cons i tail ih =>
    obtain ⟨le,rest⟩ := List.pairwise_cons.mp sorted
    by_cases earlier : i < imported
    · obtain ⟨low,high⟩ := ih rest
      simp [earlier,Nat.not_le.mpr earlier,low,high]
    · have high := Nat.le_of_not_gt earlier
      have all : ∀ j ∈ tail, imported ≤ j := fun j mem => high.trans (le j mem)
      have upper : tail.filter (fun j => decide (imported ≤ j)) = tail :=
        List.filter_eq_self.mpr fun j mem => decide_eq_true (all j mem)
      have lower : tail.filter (fun j => decide (j < imported)) = [] :=
        List.filter_eq_nil_iff.mpr fun j mem => by simp [Nat.not_lt.mpr (all j mem)]
      simp [earlier,high,upper,lower]

theorem rotation (imported : Nat) {slots : List Nat} (sorted : slots.Pairwise (· ≤ ·)) :
    rotate imported slots = grouped imported slots := by
  obtain ⟨low,high⟩ := parts imported sorted
  simp only [rotate,grouped,low,high,List.reverse_append,List.reverse_reverse]

/-- Every in-range slot appears at most once. The result is a stable
subsequence of a complete scan even if the index repeated a slot. -/
theorem slots (n imported : Nat) {hits : List Nat} (bounds : ∀ i ∈ hits, i < n) :
    readOrder imported hits =
      (grouped imported (List.range n)).filter fun i => hits.contains i := by
  have asc : (uniqueSlots hits).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort' (· ≤ ·) hits).sublist (List.dedup_sublist _)
  have byIndex : uniqueSlots hits = (List.range n).filter (fun i => hits.contains i) := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·))
      (fun a b _ _ => Nat.le_antisymm) asc
      ((List.pairwise_lt_range.imp Nat.le_of_lt).filter _) ?_
    apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_range.filter _)).mpr
    intro i
    simp only [List.mem_dedup,List.mem_mergeSort,List.mem_filter,List.mem_range,
      List.contains_iff_mem]
    exact ⟨fun h => ⟨bounds i h,h⟩,And.right⟩
  rw [readOrder,rotation imported asc,byIndex]
  simp only [grouped,List.filter_append,List.filter_filter]
  simp only [Bool.and_comm]

variable {A B : Type}

private theorem filtered (body : Segment Nat A) (kept : Nat → Bool) (xs : List Nat) :
    run body (xs.filter kept) = run body xs ↔
      ∀ i ∈ xs, body i ≠ [] → kept i = true := by
  unfold run
  induction xs with
  | nil => simp
  | cons i tail ih =>
    cases h : kept i with
    | true => simp [h,ih]
    | false =>
      have short := ((List.filter_sublist (p := kept) (l := tail)).flatMap body).length_le
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,List.flatMap_cons]
      constructor
      · intro same
        have len := congrArg List.length same
        rw [List.length_append] at len
        have empty : body i = [] := List.length_eq_zero_iff.mp (by omega)
        rw [empty,List.nil_append] at same
        rintro j member produces
        rcases List.mem_cons.mp member with rfl | later
        · exact (produces empty).elim
        · exact ih.mp same j later produces
      · intro ok
        have empty : body i = [] := by
          by_contra any
          exact Bool.false_ne_true (h.symm.trans (ok i List.mem_cons_self any))
        rw [empty,List.nil_append]
        exact ih.mpr fun j mem => ok j (List.mem_cons_of_mem _ mem)

def complete (n : Nat) (body : Segment Nat A) (hits : List Nat) : Prop :=
  ∀ i, i < n → body i ≠ [] → i ∈ hits

theorem answers_iff (n imported : Nat) (body : Segment Nat A)
    {hits : List Nat} (bounds : ∀ i ∈ hits, i < n) :
    run body (readOrder imported hits) = run body (grouped imported (List.range n)) ↔
      complete n body hits := by
  rw [slots n imported bounds, filtered]
  have member (i : Nat) : i ∈ grouped imported (List.range n) ↔ i < n := by
    simp only [grouped,List.mem_append,List.mem_filter,List.mem_range,decide_eq_true_eq]
    omega
  simp only [complete,member,List.contains_iff_mem]

theorem count_iff (n imported : Nat) (body : Segment Nat A)
    {hits : List Nat} (bounds : ∀ i ∈ hits, i < n) :
    (run body (readOrder imported hits)).length =
        (run body (grouped imported (List.range n))).length ↔ complete n body hits := by
  rw [← answers_iff n imported body bounds, slots n imported bounds]
  exact ⟨(List.filter_sublist.flatMap body).eq_of_length,congrArg List.length⟩

/-- Later lookups depend on bindings delivered by the first leg. Only
reachable bindings need a completeness proof for their own candidate list. -/
theorem join (n imported : Nat) (firstLeg : Segment Nat B)
    (secondLeg : B → Segment Nat A) (outer : List Nat) (inner : B → List Nat)
    (bounds : ∀ i ∈ outer, i < n) (covers : complete n firstLeg outer)
    (later : ∀ b ∈ run firstLeg (grouped imported (List.range n)),
      (∀ i ∈ inner b, i < n) ∧ complete n (secondLeg b) (inner b)) :
    (run firstLeg (readOrder imported outer)).flatMap
        (fun b => run (secondLeg b) (readOrder imported (inner b))) =
      run (thenSegment firstLeg (fun b => run (secondLeg b) (grouped imported (List.range n))))
        (grouped imported (List.range n)) := by
  rw [(answers_iff n imported firstLeg bounds).mpr covers,← run_thenSegment]
  exact List.flatMap_congr fun b member =>
    (answers_iff n imported (secondLeg b) (later b member).1).mpr (later b member).2

open ObservationQualified ObservationQualified.Applicability ObservationQualified.RegionRecipes
open Mettapedia.GSLT.Contracts.OccurrenceObservers

variable {Retained : Type}

/-- Retaining the surrounding store or continuation is a separate
obligation. This read only changes which positions are examined. -/
def execute (slots : List Nat) (input : Segment Nat A × Retained) :
    Mettapedia.GSLT.Contracts.OccurrenceObservers.Trace A × Retained :=
  (slots.map input.1,input.2)

theorem plans (n imported : Nat) (d : Demand) (reads : d = .ordered ∨ d = .count)
    (possible : Set (Segment Nat A × Retained))
    {hits : List Nat} (bounds : ∀ i ∈ hits, i < n) :
    let source := execute (A := A) (Retained := Retained) (grouped imported (List.range n))
    hits ∈ available (fun xs => execute (readOrder imported xs)) source
        (boundary source d).future possible ↔
      ∀ input ∈ possible, complete n input.1 hits := by
  dsimp only
  constructor
  · intro valid input mem
    have self : covers d d = true := (determines_iff d d).mp (fun _ _ h => h)
    have seen := congrArg Prod.fst (valid mem ⟨d,self⟩)
    rcases reads with rfl | rfl
    · apply (answers_iff n imported input.1 bounds).mp
      rw [run,run,List.flatMap_def,List.flatMap_def]
      exact seen
    · apply (count_iff n imported input.1 bounds).mp
      rw [run,run,List.flatMap_def,List.flatMap_def]
      exact seen
  · intro ok input mem
    apply (boundary (execute (A := A) (Retained := Retained)
      (grouped imported (List.range n))) d).sufficient
    have same := (answers_iff n imported input.1 bounds).mpr (ok input mem)
    rw [run,run,List.flatMap_def,List.flatMap_def] at same
    rcases reads with rfl | rfl <;>
      simp only [boundary,summarize,observe,execute,same]

namespace Controls

def answer (i : Nat) := [if i = 2 then 9 else 4]

theorem reordered :
    let branchOrder := [2,0,1]
    let ordinary := grouped 0 (List.range 3)
    let early := branchOrder.map answer
    let expected := ordinary.map answer
    observe .count early = observe .count expected ∧
    observe .first early ≠ observe .first expected ∧
    run answer (readOrder 0 [2,0,2,1]) = [4,4,9] ∧
    run answer (readOrder 1 [2,0,2,1]) = [4,9,4] := by
  dsimp only
  have within : ∀ i ∈ [2,0,2,1], i < (3 : Nat) := by simp
  rw [slots 3 0 within,slots 3 1 within]
  decide +kernel

/-- An empty answer segment still costs one position in this trace. -/
theorem skipped_failure :
    let body : Segment Nat Nat := fun i => if i = 0 then [] else [i]
    let full := (grouped 0 (List.range 2)).map body
    let pruned := (readOrder 0 [1]).map body
    observe .ordered full = observe .ordered pruned ∧ atFuel 1 full ≠ atFuel 1 pruned := by
  dsimp only
  rw [slots 2 0 (hits := [1]) (by simp)]
  decide +kernel

end Controls

/-! ## Selecting a bucket without ordering the payloads

Number the input rows before discarding any ineligible keys. A bucket
occupies an interval of ranks, one rank per position. Sorting these
integers keeps each bucket consecutive even when the language orders
compound values by their size. The payload remains at its input position.
-/

namespace Bucket

open Mettapedia.Util

def rank (width slot i : Nat) := slot * width + i

def ranked (width : Nat) (slot : Nat → Nat) (input : List Nat) :=
  (width * width :: input.map fun i => rank width (slot i) i).mergeSort (· ≤ ·)

def window (width k : Nat) (ranks : List Nat) :=
  (ranks.dropWhile fun r => decide (r < k * width)).takeWhile
    fun r => decide (r < (k + 1) * width)

def positions (width : Nat) (slot : Nat → Nat) (input : List Nat) (k : Nat) :=
  (window width k (ranked width slot input)).map (· % width)

theorem recover {width i : Nat} (fits : i < width) (k : Nat) :
    rank width k i % width = i ∧ rank width k i / width = k := by
  constructor
  · rw [rank,Nat.mul_comm, Nat.mul_add_mod,Nat.mod_eq_of_lt fits]
  · apply Nat.div_eq_of_lt_le
    · exact Nat.le_add_right _ _
    · rw [rank,Nat.add_mul,Nat.one_mul]
      exact Nat.add_lt_add_left fits _

private theorem between {width i : Nat} (fits : i < width) (a k : Nat) :
    (k * width ≤ rank width a i ∧ rank width a i < (k + 1) * width) ↔ a = k := by
  constructor
  · rintro ⟨lo,hi⟩
    exact (recover fits a).2.symm.trans (Nat.div_eq_of_lt_le lo hi)
  · rintro rfl
    rw [rank,Nat.add_mul,Nat.one_mul]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left fits _⟩

private theorem scan (width k : Nat) {ranks : List Nat} (sorted : ranks.Pairwise (· ≤ ·)) :
    window width k ranks =
      ranks.filter fun r => decide (k * width ≤ r ∧ r < (k + 1) * width) := by
  unfold window
  rw [(parts _ sorted).2,(parts _ (sorted.filter _)).1,List.filter_filter]
  simp [Bool.and_comm]

/-- The scan carries the first unused rank across the boundary between
consecutive buckets. -/
theorem advance (width k : Nat) {ranks : List Nat} (sorted : ranks.Pairwise (· ≤ ·)) :
    ranks.dropWhile (fun r => decide (r < k * width)) =
      window width k ranks ++ ranks.dropWhile (fun r => decide (r < (k + 1) * width)) := by
  let before := fun r => decide (r < k * width)
  let after := fun r => decide (r < (k + 1) * width)
  have rest : (ranks.dropWhile before).dropWhile after = ranks.dropWhile after := by
    unfold before after
    rw [(parts _ sorted).2,(parts _ (sorted.filter _)).2,(parts _ sorted).2,List.filter_filter]
    apply List.filter_congr
    intro i _
    have bound : k * width ≤ (k + 1) * width := Nat.mul_le_mul_right width (Nat.le_succ _)
    by_cases large : (k + 1) * width ≤ i
    · simp [large,bound.trans large]
    · simp [large]
  change ranks.dropWhile before = (ranks.dropWhile before).takeWhile after ++ ranks.dropWhile after
  rw [← rest,List.takeWhile_append_dropWhile]

/-- Every input rank precedes the final bound. After all buckets are read
the only remaining rank is that bound, so it is never decoded as a row. -/
theorem end_marker {width : Nat} {input : List Nat} {slot : Nat → Nat}
    (fit : ∀ i ∈ input, i < width) (valid : ∀ i ∈ input, slot i < width) :
    (ranked width slot input).dropWhile (fun r => decide (r < width * width)) =
      [width * width] := by
  let code := fun i => rank width (slot i) i
  let past := fun r => decide (width * width ≤ r)
  have asc : (ranked width slot input).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) _
  rw [(parts _ asc).2]
  have rest : (input.map code).filter past = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have low := ((between (fit i hi) (slot i) (slot i)).mpr rfl).2
    have high : (slot i + 1) * width ≤ width * width :=
      Nat.mul_le_mul_right _ (valid i hi)
    simp [past,code,Nat.not_le.mpr (lt_of_lt_of_le low high)]
  have perm := (List.mergeSort_perm (width * width :: input.map code) (· ≤ ·)).filter past
  have stop : past (width * width) = true := by simp [past]
  rw [List.filter_cons,ite_eq_left stop,rest] at perm
  exact List.Perm.eq_of_pairwise' (asc.filter past) (by simp) perm

/-- Every position of the bucket is delivered in its original order.
The input may already exclude non-string keys, so its positions need
not be consecutive. -/
theorem stable {width : Nat} {input : List Nat}
    (ordered : input.Pairwise (· ≤ ·)) (fit : ∀ i ∈ input, i < width)
    (slot : Nat → Nat) (k : Nat) (available : k < width) :
    positions width slot input k = input.filter (fun i => slot i == k) := by
  let code := fun i => rank width (slot i) i
  let inside := fun r => decide (k * width ≤ r ∧ r < (k + 1) * width)
  let keep := fun i => slot i == k
  have asc : (ranked width slot input).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) _
  have byBucket : (ranked width slot input).filter inside = (input.filter keep).map code := by
    refine List.Perm.eq_of_pairwise' (asc.filter inside) ?_ ?_
    · apply List.pairwise_map.mpr
      refine (ordered.filter keep).imp_of_mem ?_
      intro i j hi hj le
      have ei : slot i = k := beq_iff_eq.mp (List.mem_filter.mp hi).2
      have ej : slot j = k := beq_iff_eq.mp (List.mem_filter.mp hj).2
      simp only [code,rank,ei,ej]
      exact Nat.add_le_add_left le _
    · have perm := (List.mergeSort_perm (width * width :: input.map code) (· ≤ ·)).filter inside
      have stop : inside (width * width) = false := by
        have bound : (k + 1) * width ≤ width * width := Nat.mul_le_mul_right _ available
        simp [inside,Nat.not_lt.mpr bound]
      simp only [List.filter_cons,stop,Bool.false_eq_true,ite_false,List.filter_map] at perm
      have select : input.filter (inside ∘ code) = input.filter keep := by
        apply List.filter_congr
        intro i hi
        change decide (k * width ≤ rank width (slot i) i ∧
          rank width (slot i) i < (k + 1) * width) = (slot i == k)
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,beq_iff_eq]
        exact between (fit i hi) (slot i) k
      rw [select] at perm
      exact perm
  unfold positions
  rw [scan _ _ asc,byBucket,List.map_map]
  calc
    _ = (input.filter keep).map id := by
      apply List.map_congr_left
      intro i hi
      exact (recover (fit i (List.mem_filter.mp hi).1) (slot i)).1
    _ = _ := List.map_id _

/-- Agreement with the fold-based array construction at every slot. -/
theorem materialize {width : Nat} {input : List Nat}
    (ordered : input.Pairwise (· ≤ ·)) (fit : ∀ i ∈ input, i < width) (slot : Nat → Nat) :
    Array.ofFn (fun k : Fin width => positions width slot input k.val) =
      ListBuckets.build slot width input := by
  rw [ListBuckets.build_eq]
  exact congrArg Array.ofFn (funext fun k : Fin width => stable ordered fit slot k.val k.isLt)

def lookup {K : Type} [DecidableEq K] (width : Nat) (bucket : K → Nat)
    (key : Nat → K) (input : List Nat) (asked : K) :=
  (positions width (bucket ∘ key) input (bucket asked)).filter fun i => decide (key i = asked)

/-- A bucket hit is only a candidate. The original key is checked
before reading its payload, so collisions never become answers. -/
theorem lookup_exact {K : Type} [DecidableEq K] {width : Nat} {input : List Nat}
    (ordered : input.Pairwise (· ≤ ·)) (fit : ∀ i ∈ input, i < width)
    (bucket : K → Nat) (key : Nat → K) (asked : K) (existsSlot : bucket asked < width) :
    lookup width bucket key input asked = input.filter (fun i => decide (key i = asked)) := by
  rw [lookup,stable ordered fit _ _ existsSlot,List.filter_filter]
  apply List.filter_congr
  intro i _
  by_cases same : key i = asked <;> simp [same]

section Groups

variable {K V : Type} [DecidableEq K]

/-- A bucket stores one reversed list per key during construction.
Reversing each list once at the end restores input order. -/
def push (k : K) (v : V) : List (K × List V) → List (K × List V)
  | [] => [(k,[v])]
  | (key,values) :: tail =>
    if k = key then (key,v :: values) :: tail
    else (key,values) :: push k v tail

def get (q : K) : List (K × List V) → List V
  | [] => []
  | (k,values) :: rest => if q = k then values else get q rest

def finish (groups : List (K × List V)) := groups.map fun g => (g.1,g.2.reverse)

private theorem push_get (q k : K) (v : V) (groups : List (K × List V)) :
    get q (push k v groups) = if q = k then v :: get q groups else get q groups := by
  induction groups with
  | nil => simp [push,get]
  | cons g rest ih =>
    obtain ⟨key,vs⟩ := g
    by_cases same : k = key
    · subst k
      by_cases present : q = key <;> simp [push,get,present]
    · by_cases present : q = key
      · subst q
        simp [push,get,same,Ne.symm same]
      · simp [push,get,same,present,ih]

private theorem finish_get (q : K) (groups : List (K × List V)) :
    get q (finish groups) = (get q groups).reverse := by
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨k,vs⟩ := g
    by_cases eq : q = k <;> simp [finish,get,eq] at ih ⊢
    exact ih

def collect (key : Nat → K) (value : Nat → V) (input : List Nat)
    (groups : List (K × List V)) :=
  input.foldl (fun g i => push (key i) (value i) g) groups

theorem collect_exact (key : Nat → K) (value : Nat → V) (input : List Nat)
    (groups : List (K × List V)) (q : K) :
    get q (finish (collect key value input groups)) =
      (get q groups).reverse ++ (input.filter (fun i => decide (key i = q))).map value := by
  induction input generalizing groups with
  | nil => simp [collect,finish_get]
  | cons i rest ih =>
    change get q (finish (collect key value rest (push (key i) (value i) groups))) = _
    rw [ih,push_get]
    by_cases same : key i = q
    · simp [same]
    · simp [same, Ne.symm same]

/-- Materializing the bucket and looking up the key gives precisely the
payloads of a direct scan. Equal payloads from distinct positions survive. -/
theorem deliver {width : Nat} {input : List Nat} (ordered : input.Pairwise (· ≤ ·))
    (fit : ∀ i ∈ input, i < width) (bucket : K → Nat) (key : Nat → K)
    (value : Nat → V) (q : K) (existsSlot : bucket q < width) :
    let rows := positions width (bucket ∘ key) input (bucket q)
    get q (finish (collect key value rows [])) =
      (input.filter (fun i => decide (key i = q))).map value := by
  dsimp only
  rw [collect_exact]
  change [] ++ (lookup width bucket key input q).map value = _
  rw [lookup_exact ordered fit bucket key q existsSlot,List.nil_append]

end Groups

namespace Controls

theorem repeated :
    let names := fun i : Nat => if i = 1 then "b" else "a"
    let bucket := fun _ : String => 2
    let ids := lookup 4 bucket names [0,1,2] "a"
    ids = [0,2] ∧ ids.map (fun _ => 7) = [7,7] ∧
      lookup 4 bucket names [0,1,2] "b" = [1] ∧
      lookup 4 bucket names [0,1,2] "c" = [] := by
  dsimp only
  have asc : ([0,1,2] : List Nat).Pairwise (· ≤ ·) := by decide
  have fits : ∀ i ∈ [0,1,2], i < (4 : Nat) := by simp
  simp only [lookup_exact asc fits (fun _ : String => 2) _ _ (by decide)]
  decide +kernel

theorem order_and_bounds :
    window 4 0 [rank 4 1 1,rank 4 0 0] = [] ∧
    window 4 0 [rank 4 0 0,rank 4 1 1] = [0] ∧
    rank 2 0 2 = rank 2 1 0 ∧ rank 2 0 2 % 2 ≠ 2 := by
  decide +kernel

end Controls

end Bucket

end Mettapedia.GSLT.Dynamics.OrderedCandidateRead
