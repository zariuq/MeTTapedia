module

public import Mettapedia.SetTheory.Profiles.OrderedRows
import Mathlib.Data.List.Forall2
import Batteries.Data.List.Lemmas

/-!
# When a finite relation is the graph of a sequence

The rows can be emitted in any order, with arbitrary positive
multiplicities. Query each position below the size of the support.
A single value at every such position also rules out all extra pairs.
This criterion says which sequence a table represents. It cannot say
that a producer has finished emitting rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Profiles.InitialSegmentGraph

universe u

variable {α : Type u}

/-- The domain is part of the specification, including the empty case. -/
def Presents (ps : List (ℕ × α)) (xs : List α) : Prop :=
  ∀ i x, (i,x) ∈ ps ↔ xs[i]? = some x

def number (xs : List α) : List (ℕ × α) := xs.zipIdx.map Prod.swap

variable {xs ys : List α} {ps qs : List (ℕ × α)}

theorem numbered (xs : List α) : Presents (number xs) xs := by
  intro i x
  simp [number,List.mem_zipIdx_iff_getElem?]

theorem Presents.unique (h : Presents ps xs) (g : Presents ps ys) : xs = ys := by
  apply List.ext_getElem?
  intro i
  have both : ∀ x, xs[i]? = some x ↔ ys[i]? = some x := fun x => (h i x).symm.trans (g i x)
  cases eq : xs[i]? with
  | some x => exact ((both x).mp eq).symm
  | none =>
    cases e : ys[i]? with
    | none => rfl
    | some y => have := (both y).mpr e; simp [eq] at this

variable [DecidableEq α]

theorem Presents.size (h : Presents ps xs) : ps.toFinset.card = xs.length := by
  rw [← Finset.card_range xs.length]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨i,x⟩ hi
    exact Finset.mem_range.mpr
      (List.getElem?_eq_some_iff.mp ((h i x).mp (List.mem_toFinset.mp hi))).choose
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy (e : i = j)
    subst j
    have a := (h i x).mp (List.mem_toFinset.mp hx)
    have b := (h i y).mp (List.mem_toFinset.mp hy)
    rw [Option.some.inj (a.symm.trans b)]
  · intro i hi
    have lt := Finset.mem_range.mp hi
    exact ⟨(i,xs[i]),List.mem_toFinset.mpr ((h ..).mpr (List.getElem?_eq_getElem lt)),rfl⟩

/-- Read one column after discarding repeated pairs, not repeated values
at different positions. -/
def column (ps : List (ℕ × α)) (i : ℕ) :=
  ps.dedup.filter fun p => p.1 == i

def uniqueAt (ps : List (ℕ × α)) (i : ℕ) : Option α :=
  match column ps i with
  | [p] => some p.2
  | _ => none

def decode (ps : List (ℕ × α)) :=
  (List.range ps.toFinset.card).mapM (uniqueAt ps)

theorem mem_column {i j : ℕ} {x : α} : (j,x) ∈ column ps i ↔ (j,x) ∈ ps ∧ j = i := by
  simp [column]

theorem uniqueAt_in {i : ℕ} {x : α} (e : uniqueAt ps i = some x) : (i,x) ∈ ps := by
  unfold uniqueAt at e
  split at e
  · rename_i p h
    obtain ⟨j,y⟩ := p
    have := (mem_column (ps := ps) (i := i) (j := j) (x := y)).mp (by simp [h])
    simpa [← Option.some.inj e,← this.2] using this.1
  · contradiction

theorem Presents.uniqueAt_eq (h : Presents ps xs) {i : ℕ} (p : i < xs.length) :
    uniqueAt ps i = some xs[i] := by
  have one : (i,xs[i]) ∈ column ps i :=
    mem_column.mpr ⟨(h ..).mpr (List.getElem?_eq_getElem p),rfl⟩
  have all : ∀ a ∈ column ps i, a = (i,xs[i]) := by
    rintro ⟨j,y⟩ hy
    obtain ⟨row,rfl⟩ := mem_column.mp hy
    have E := (h j y).mp row
    rw [List.getElem?_eq_getElem p] at E
    rw [Option.some.inj E]
  have nodup : (column ps i).Nodup := (List.nodup_dedup _).filter _
  unfold uniqueAt
  cases hc : column ps i with
  | nil => simp [hc] at one
  | cons a rest =>
    rw [hc] at all nodup
    have ea := all a (by simp)
    cases rest with
    | nil => simp [ea]
    | cons b tail =>
      have eb := all b (by simp)
      simp [ea,eb] at nodup

theorem decode_iff : decode ps = some xs ↔ Presents ps xs := by
  rw [decode,List.mapM_eq_some_iff_forall₂,List.forall₂_iff_get]
  simp only [List.length_range,List.get_eq_getElem,List.getElem_range]
  constructor
  · rintro ⟨len,read⟩
    have le : (number xs).toFinset ⊆ ps.toFinset := by
      rintro ⟨i,x⟩ e
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp
        (((numbered xs) i x).mp (List.mem_toFinset.mp e))
      exact List.mem_toFinset.mpr (uniqueAt_in (read i (by omega) lt))
    have same := Finset.eq_of_subset_of_card_le le (by rw [(numbered xs).size,len])
    intro i x
    rw [← List.mem_toFinset,← same,List.mem_toFinset]
    exact numbered xs i x
  · intro h
    exact ⟨h.size,fun _ _ lt => h.uniqueAt_eq lt⟩

theorem roundtrip (xs : List α) : decode (number xs) = some xs :=
  decode_iff.mpr (numbered xs)

theorem invariant (same : ∀ p, p ∈ ps ↔ p ∈ qs) : decode ps = decode qs := by
  have one : ∀ xs, decode ps = some xs ↔ decode qs = some xs := by
    intro xs
    rw [decode_iff,decode_iff]
    simp only [Presents,same]
  cases hx : decode ps with
  | none =>
    cases hy : decode qs with
    | none => rfl
    | some ys => have := (one ys).mpr hy; simp [hx] at this
  | some xs => exact ((one xs).mp hx).symm

section Renumber

omit [DecidableEq α]

def mirror (n : ℕ) (rows : List (ℕ × α)) :=
  rows.map fun p => (n - 1 - p.1,p.2)

def join (n : ℕ) (r s : List (ℕ × α)) :=
  r ++ s.map fun p => (n+p.1,p.2)

theorem Presents.mirror (h : Presents ps xs) :
    Presents (InitialSegmentGraph.mirror xs.length ps) xs.reverse := by
  intro i x
  constructor
  · intro hx
    obtain ⟨⟨j,y⟩,row,e⟩ := List.mem_map.mp hx
    change (xs.length - 1 - j,y) = (i,x) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have read := (h j y).mp row
    have lt := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.getElem?_reverse (by omega),show xs.length - 1 - (xs.length - 1 - j) = j by omega]
    exact read
  · intro hx
    have lt := (List.getElem?_eq_some_iff.mp hx).choose
    rw [List.length_reverse] at lt
    rw [List.getElem?_reverse lt] at hx
    refine List.mem_map.mpr ⟨(_,x),(h ..).mpr hx,?_⟩
    exact Prod.ext (show xs.length - 1 - (xs.length - 1 - i) = i by omega) rfl

theorem Presents.join (h : Presents ps xs) (g : Presents qs ys) :
    Presents (InitialSegmentGraph.join xs.length ps qs) (xs ++ ys) := by
  intro i x
  rw [InitialSegmentGraph.join,List.mem_append,List.mem_map,h,List.getElem?_append]
  by_cases lt : i < xs.length
  · simp only [ite_eq_left lt]
    refine or_iff_left ?_
    rintro ⟨⟨j,y⟩,_,e⟩
    have : xs.length+j=i := (Prod.mk.inj e).1
    omega
  · rw [ite_eq_right lt,List.getElem?_eq_none (by omega)]
    simp only [reduceCtorEq,false_or]
    constructor
    · rintro ⟨⟨j,y⟩,row,e⟩
      change (xs.length+j,y) = (i,x) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [Nat.add_sub_cancel_left]
      exact (g ..).mp row
    · intro read
      exact ⟨(_,x),(g ..).mpr read,Prod.ext (show xs.length+(i-xs.length)=i by omega) rfl⟩

end Renumber

open ProfileGraphReadout.Presentations
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open NaturalOrdinalModel (ordinal)

variable {m n : ℕ} (r : OrderedRows.Rows m) (s : OrderedRows.Rows n)

theorem graph_iff (vs : List ℕ) :
    decode (OrderedRows.values r) = some vs ↔
      ∀ i x, HSet.kpair (ordinal i) (ordinal x) ∈ material (OrderedRows.picture r) ↔
        vs[i]? = some x := by
  simp only [decode_iff,Presents,OrderedRows.lookup]

theorem same_graph (eq : material (OrderedRows.picture r) = material (OrderedRows.picture s)) :
    decode (OrderedRows.values r) = decode (OrderedRows.values s) :=
  invariant ((OrderedRows.relation_eq r s).mp eq)

theorem same_iff {a b : List ℕ} (left : decode (OrderedRows.values r) = some a)
    (right : decode (OrderedRows.values s) = some b) :
    material (OrderedRows.picture r) = material (OrderedRows.picture s) ↔ a = b := by
  constructor
  · intro eq
    exact Option.some.inj (left.symm.trans ((same_graph r s eq).trans right))
  · rintro rfl
    rw [OrderedRows.relation_eq]
    rintro ⟨i,x⟩
    exact ((decode_iff.mp left) i x).trans ((decode_iff.mp right) i x).symm

theorem repeated : decode [(1,3),(0,2),(1,3)] = some [2,3] := by decide
theorem conflict : decode [(0,2),(0,3)] = none := by decide
theorem gap : decode [(2,3),(0,2),(2,3)] = none := by decide

end Mettapedia.SetTheory.Profiles.InitialSegmentGraph
