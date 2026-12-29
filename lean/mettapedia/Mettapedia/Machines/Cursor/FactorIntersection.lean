module

public import Mettapedia.GSLT.Dynamics.RelationalCardinality

/-!
# Intersecting columns of occurrence bags

A query consists of factors and an ordered selection of columns. A
factor may omit a column entirely. On the chosen column a key survives
if each factor has a row that omits it or displays that key. Restrict
the factors independently before considering the next coordinate.

The proof compares this navigator with the explicit Cartesian product
of physical occurrences. It works for cyclic queries and repeated
rows. A leaf multiplies the remaining lengths. No tree decomposition,
global assignment list or set semantics for the factors is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.FactorIntersection

open Mettapedia.GSLT.Dynamics.RelationalCardinality

variable {R A : Type}

/-- Every complete choice uses a row from each factor. -/
theorem picked {xs : List R} {rows : List (List R)} (hit : xs ∈ occurrenceProduct rows) :
    (∀ x ∈ xs, x ∈ rows.flatten) ∧ (∀ leg ∈ rows, ∃ x ∈ xs, x ∈ leg) := by
  induction rows generalizing xs with
  | nil => simp [occurrenceProduct] at hit; subst xs; simp
  | cons leg legs ih =>
    obtain ⟨x,here,used⟩ := List.mem_flatMap.mp hit
    obtain ⟨tail,rest,rfl⟩ := List.mem_map.mp used
    obtain ⟨all,one⟩ := ih rest
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|later
      · exact List.mem_append_left _ here
      · exact List.mem_append_right _ (all _ later)
    · intro row member
      rcases List.mem_cons.mp member with rfl|later
      · exact ⟨x,by simp,here⟩
      · obtain ⟨y,hit,member⟩ := one row later
        exact ⟨y,List.mem_cons_of_mem _ hit,member⟩

/-- Filtering every factor before taking a product preserves the
order and every copy of every surviving witness. -/
theorem pushed (p : R → Bool) (rows : List (List R)) :
    occurrenceProduct (rows.map (List.filter p)) =
      (occurrenceProduct rows).filter (fun t => t.all p) := by
  induction rows with
  | nil => rfl
  | cons leg legs ih =>
    simp only [List.map_cons,occurrenceProduct,List.filter_flatMap,ih]
    induction leg with
    | nil => simp
    | cons x xs rest =>
      cases h : p x <;>
        simp [h,List.filter_map,Function.comp_def,rest]

abbrev Key (R A : Type) := R → Option A

/-- At least one factor assigns this variable on every row. An
empty such factor has no complete tuple. -/
def Supplied (c : Key R A) (rows : List (List R)) :=
  ∃ leg ∈ rows, ∀ x ∈ leg, ∃ v, c x = some v

theorem Supplied.cut {c : Key R A} {rows : List (List R)}
    (h : Supplied c rows) (p : R → Bool) : Supplied c (rows.map (List.filter p)) := by
  obtain ⟨leg,mem,all⟩ := h
  exact ⟨_,List.mem_map_of_mem mem, fun x hit => all x (List.mem_filter.mp hit).1⟩

variable [DecidableEq A]

def permits (c : Key R A) (v : A) (r : R) : Bool :=
  (c r).all fun w => decide (w = v)

def uniform (c : Key R A) (t : List R) : Bool :=
  (t.filterMap c).all fun v => t.all (permits c v)

theorem permits_iff {c : Key R A} {v : A} {r : R} :
    permits c v r ↔ ∀ w, c r = some w → w = v := by
  cases h : c r <;> simp [permits,h]

theorem uniform_iff (c : Key R A) (t : List R) :
    uniform c t ↔ ∀ x ∈ t, ∀ y ∈ t, ∀ a b, c x = some a → c y = some b → a = b := by
  simp only [uniform,List.all_eq_true, List.mem_filterMap,permits_iff]
  constructor
  · intro all x hx y hy a b ha hb
    exact all b ⟨y,hy,hb⟩ x hx a ha
  · rintro all b ⟨y,hy,hb⟩ x hx a ha
    exact all x hx y hy a b ha hb

def domain (c : Key R A) (rows : List (List R)) : Finset A :=
  (rows.flatten.filterMap c).toFinset.filter fun v =>
    rows.all fun leg => leg.any (permits c v)

/-- Exact partition at one coordinate. Every successful tuple
determines a unique branch even if its key occurs many times. -/
theorem split_weight (c : Key R A) (rows : List (List R)) (h : Supplied c rows)
    (t : List R) (hit : t ∈ occurrenceProduct rows) (ok : Bool) :
    (∑ v ∈ domain c rows, if ok && t.all (permits c v) then 1 else 0 : Nat) =
      if ok && uniform c t then 1 else 0 := by
  obtain ⟨all,each⟩ := picked hit
  obtain ⟨leg,mem,supplied⟩ := h
  obtain ⟨x,hx,hleg⟩ := each leg mem
  obtain ⟨v,hv⟩ := supplied x hleg
  have unique (w : A) (agree : t.all (permits c w) = true) : v = w :=
    permits_iff.mp (List.all_eq_true.mp agree x hx) _ hv
  have equiv : uniform c t = t.all (permits c v) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro same
      exact List.all_eq_true.mp same v (List.mem_filterMap.mpr ⟨x,hx,hv⟩)
    · intro same
      rw [uniform_iff]
      intro a ha b hb u w au bw
      exact (permits_iff.mp (List.all_eq_true.mp same a ha) _ au).trans
        (permits_iff.mp (List.all_eq_true.mp same b hb) _ bw).symm
  have present (agree : t.all (permits c v) = true) : v ∈ domain c rows := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨x,all x hx,hv⟩),List.all_eq_true.mpr ?_⟩
    intro leg mem
    obtain ⟨a,ha,hl⟩ := each leg mem
    exact List.any_eq_true.mpr ⟨a,hl,List.all_eq_true.mp agree a ha⟩
  rw [equiv,Finset.sum_eq_single v]
  · intro w _ ne
    exact ite_eq_right (by simp only [Bool.and_eq_true]; exact fun a => ne (unique _ a.2).symm)
  · intro absent
    exact ite_eq_right (by simp only [Bool.and_eq_true]; exact fun a => absent (present a.2))

def count : List (Key R A) → List (List R) → Nat
  | [], rows => leafMultiplicity rows
  | c :: cs, rows => ∑ v ∈ domain c rows, count cs (rows.map (List.filter (permits c v)))

def compatible (cs : List (Key R A)) (t : List R) : Bool :=
  cs.all fun c => uniform c t

theorem partition_count (rows : List (List R)) (c : Key R A) (h : Supplied c rows)
    (p : List R → Bool) (ts : List (List R)) (sub : ts ⊆ occurrenceProduct rows) :
    (∑ v ∈ domain c rows, ts.countP (fun t => p t && t.all (permits c v))) =
      ts.countP (fun t => p t && uniform c t) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib]
    rw [ih (fun _ m => sub (List.mem_cons_of_mem t m)),split_weight c rows h t (sub (by simp))]

theorem count_exact (cs : List (Key R A)) (rows : List (List R))
    (supplied : ∀ c ∈ cs, Supplied c rows) :
    count cs rows = (occurrenceProduct rows).countP (compatible cs) := by
  induction cs generalizing rows with
  | nil =>
    have all : compatible ([] : List (Key R A)) = fun _ => true := by funext t; rfl
    simp [count,all,List.countP_eq_length_filter,occurrenceProduct_length]
  | cons c cs ih =>
    rw [count]
    calc
      _ = ∑ v ∈ domain c rows, (occurrenceProduct rows).countP
              (fun t => compatible cs t && t.all (permits c v)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ih _ (fun x mem => (supplied x (List.mem_cons_of_mem _ mem)).cut _),
          pushed,List.countP_filter]
      _ = _ := by
        rw [partition_count rows c (supplied c (by simp)) _ _ (by exact List.Subset.refl _)]
        have step : compatible (c :: cs) = fun t => compatible cs t && uniform c t := by
          funext t
          exact Bool.and_comm _ _
        rw [step]

end Mettapedia.Machines.Cursor.FactorIntersection
