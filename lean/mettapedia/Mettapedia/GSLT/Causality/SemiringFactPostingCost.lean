module

public import Mettapedia.GSLT.Causality.SemiringFactPostings
public import Mathlib.Data.List.Perm.Subperm

/-! # Price a posting before choosing whether to scan it
A resident bucket keeps one conservative tariff for its whole contents:
full-key comparisons, possible hits (including repeat insert attempts),
and per-rule work. Collisions and overlap only increase this ceiling.
The choice itself reads one scalar per changed key; its cost is separate
from the chosen route. These are counts at named prices, not CPU cycles. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Postings.Cost
open Mettapedia.Util.ListBuckets (build_eq)
variable {R : Type} [DecidableEq R] {w : Nat}

structure Tariff where
  probe : Nat
  compareKey : Nat
  collectOrdinal : Nat
  consultSummary : Nat
  deriving Repr

def mass {A : Type} (f : A → Nat) (xs : List A) := (xs.map f).sum
def scanned (key : R → Fin w) (idx : Index R) (changes : List R) :=
  changes.flatMap (inspect key idx)
def qualified (key : R → Fin w) (idx : Index R) (changes : List R) :=
  changes.flatMap (read key idx)
def work (t : Tariff) (cost : Nat → Nat) (key : R → Fin w) (idx : Index R) (xs : List R) :=
  xs.length*t.probe + (scanned key idx xs).length*t.compareKey +
  (qualified key idx xs).length*t.collectOrdinal + mass cost (visits key idx xs)

/-- Each stored scalar charges all entries in its bucket, including
entries that will fail the query's full-key test. -/
def summaries (t : Tariff) (cost : Nat → Nat) (idx : Index R) :=
  idx.map (fun ls => ls.length*(t.compareKey+t.collectOrdinal) + mass (fun a => cost a.2) ls)
def ceiling (t : Tariff) (key : R → Fin w) (summary : Array Nat) (xs : List R) :=
  xs.length*t.probe + mass (fun r => summary[(key r).val]?.getD 0) xs

private theorem read_part (key : R → Fin w) (idx : Index R) (r : R) :
    (read key idx r).Sublist ((inspect key idx r).map Prod.snd) := by
  unfold read
  induction inspect key idx r with
  | nil => exact .slnil
  | cons p rest ih =>
    cases p with | mk a i =>
      by_cases h : a=r
      · simpa [h] using ih.cons_cons i
      · simpa [h] using ih.cons i

private theorem inspected (key : R → Fin w) (idx : Index R) (xs : List R) :
    (qualified key idx xs).Sublist ((scanned key idx xs).map Prod.snd) := by
  induction xs with
  | nil => exact .slnil
  | cons r rs ih => simpa [qualified,scanned] using (read_part key idx r).append ih

private theorem le_mass {A : Type} (c : A → Nat) {as_ bs : List A} (h : as_.Sublist bs) :
    mass c as_ ≤ mass c bs := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [mass,List.map_cons,List.sum_cons] at ih ⊢; omega
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

private theorem no_duplicate_work (c : Nat → Nat) (key : R → Fin w) (idx : Index R) (xs : List R) :
    mass c (visits key idx xs) ≤ mass c (qualified key idx xs) := by
  have nd : (visits key idx xs).Nodup := by
    simpa only [visits,qualified,List.nodup_iff_pairwise_ne,beq_eq_false_iff_ne] using
      (Std.HashSet.ofList (qualified key idx xs)).distinct_toList
  have sub : visits key idx xs ⊆ qualified key idx xs := by
    intro i mem; simpa [visits,qualified,Std.HashSet.mem_toList,Std.HashSet.mem_ofList] using mem
  obtain ⟨ys,perm,inside⟩ := List.subperm_iff.mp (nd.subperm sub)
  exact (le_mass c inside).trans_eq ((perm.map c).sum_eq)

omit [DecidableEq R] in
private theorem summary_entry (t : Tariff) (c : Nat → Nat) (idx : Index R) (key : R → Fin w) (r : R) :
    (summaries t c idx)[(key r).val]?.getD 0 =
      (inspect key idx r).length*(t.compareKey+t.collectOrdinal) + mass (fun a => c a.2) (inspect key idx r) := by
  simp only [summaries,Array.getElem?_map,inspect]
  cases idx[(key r).val]? <;> simp [mass]

omit [DecidableEq R] in
private theorem summary_total (t : Tariff) (c : Nat → Nat) (key : R → Fin w) (idx : Index R) (xs : List R) :
    ceiling t key (summaries t c idx) xs = xs.length*t.probe +
      (scanned key idx xs).length*(t.compareKey+t.collectOrdinal) + mass (fun a => c a.2) (scanned key idx xs) := by
  induction xs with
  | nil => simp [ceiling,scanned,mass]
  | cons r rest ih =>
    simp only [ceiling,mass,List.map_cons,List.sum_cons,scanned,List.flatMap_cons,
      List.length_append,List.map_append,List.sum_append,summary_entry] at ih ⊢
    simp only [List.length_cons,Nat.succ_mul,Nat.add_mul] at *
    omega

theorem upper (t : Tariff) (c : Nat → Nat) (key : R → Fin w) (idx : Index R) (xs : List R) :
    work t c key idx xs ≤ ceiling t key (summaries t c idx) xs := by
  rw [summary_total]
  have sub := inspected key idx xs
  have num : (qualified key idx xs).length ≤ (scanned key idx xs).length := by simpa using sub.length_le
  have perf := (no_duplicate_work c key idx xs).trans (le_mass c sub)
  simp only [mass,List.map_map,Function.comp_def] at perf
  unfold work; rw [Nat.mul_add]
  have charge := Nat.mul_le_mul_right t.collectOrdinal num
  simp only [mass] at *; omega

/-- Conservative admission. A false result means use the dense route, not
that the sparse route could not have been cheaper. With no warm metadata
its construction and maintenance must be charged before using this law. -/
def admitted (t : Tariff) (key : R → Fin w) (sum_ : Array Nat) (changes : List R) (dense : Nat) :=
  decide (changes.length*t.consultSummary + ceiling t key sum_ changes ≤ dense)

theorem admitted_pays (t : Tariff) (c : Nat → Nat) (key : R → Fin w) (idx : Index R) (xs : List R) (dense : Nat)
    (yes : admitted t key (summaries t c idx) xs dense=true) :
    xs.length*t.consultSummary + work t c key idx xs ≤ dense :=
  (Nat.add_le_add_left (upper t c key idx xs) _).trans (of_decide_eq_true yes)

end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Postings.Cost
