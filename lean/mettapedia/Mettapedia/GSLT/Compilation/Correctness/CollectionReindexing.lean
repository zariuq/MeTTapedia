module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionSelectionTransport

/-!
# Reindexing collection matches by their live positions

The source proof identifies a physical occurrence at each use. Rank
these occurrences in the target order. A bag gives every copy its own
rank. A set gives equal images the same rank.

For each field, merge the dispositions of adjacent equal ranks to
obtain the emitted mask, and retain the individual unspent source
slots for the next field. This separates the computation of target
digits from the definition by images of sets of positions.

For bags, `StableOrder.compose_iff` characterizes when sorting a
second time agrees on all proof addresses with sorting once using
the composite key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)

namespace StableOrder

variable {α : Type*} [LinearOrder α]

def ordered (key : ℕ → α) (xs : List ℕ) : List ℕ :=
  xs.mergeSort fun i j => decide (key i ≤ key j)

abbrev number (xs : List ℕ) : ℕ → ℕ := fun i => xs.idxOf i

variable {xs : List ℕ}

theorem order_perm (key : ℕ → α) (xs : List ℕ) : (ordered key xs).Perm xs :=
  List.mergeSort_perm ..

theorem ordinals (nd : xs.Nodup) : xs.map (number xs) = List.range xs.length := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [List.getElem_map,List.getElem_range]
    exact nd.idxOf_getElem _ (by simpa using hj)

theorem ordered_pairwise (key : ℕ → α) (xs : List ℕ) :
    (ordered key xs).Pairwise (fun i j => key i ≤ key j) := by
  simpa [ordered] using List.pairwise_mergeSort (le := fun i j => decide (key i ≤ key j))
    (fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
    (fun a b => by simpa using le_total (key a) (key b)) xs

end StableOrder

namespace Reindex

abbrev Row := ℕ × ℕ

/-- 0 skips, 1 consumes and 2 selects and retains. -/
def join (a b : ℕ) := if a = b then a else 2

def add (x : Row) : List Row → List Row
  | [] => [x]
  | y :: ys => if x.1 = y.1 then (x.1,join x.2 y.2) :: ys else x :: y :: ys

def merge : List Row → List Row
  | [] => []
  | x :: xs => add x (merge xs)

theorem join_ne {i : ℕ} (bound : i ≤ 1) (a b : ℕ) :
    join a b ≠ i ↔ a ≠ i ∨ b ≠ i := by
  unfold join
  split <;> omega

theorem mem_add (a : Row) (xs : List Row) (k : ℕ) :
    k ∈ (add a xs).map Prod.fst ↔ k = a.1 ∨ k ∈ xs.map Prod.fst := by
  cases xs with
  | nil => simp [add]
  | cons y ys =>
    by_cases e : a.1 = y.1 <;> simp [add,e]

theorem mem_merge (xs : List Row) (k : ℕ) :
    k ∈ (merge xs).map Prod.fst ↔ k ∈ xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [merge,mem_add,ih,List.map_cons,List.mem_cons]

def has (xs : List Row) (k i : ℕ) : Prop := ∃ x ∈ xs, x.1 = k ∧ x.2 ≠ i

theorem has_cons (x : Row) (xs : List Row) (k i : ℕ) :
    has (x :: xs) k i ↔ (x.1 = k ∧ x.2 ≠ i) ∨ has xs k i := by
  simp [has]

theorem has_merge (xs : List Row) (k i : ℕ) (bound : i ≤ 1) :
    has (merge xs) k i ↔ has xs k i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [merge,has_cons,← ih]
    cases merge xs with
    | nil => exact has_cons ..
    | cons y ys =>
      by_cases e : x.1 = y.1
      · simp only [add,e,ite_true,has_cons,join_ne bound]
        tauto
      · simp only [add,e,ite_false,has_cons]

theorem strict {xs : List Row} (ordered : (xs.map Prod.fst).Pairwise (· ≤ ·)) :
    ((merge xs).map Prod.fst).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [merge]
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ordered
    have later := ih tail
    have bound : ∀ j ∈ (merge xs).map Prod.fst, x.1 ≤ j :=
      fun j h => le j ((mem_merge ..).mp h)
    rw [merge]
    cases e : merge xs with
    | nil => simp [add]
    | cons y ys =>
      rw [e] at later bound
      by_cases eq : x.1 = y.1
      · simpa only [add,eq,ite_true,List.map_cons] using later
      · have lt := lt_of_le_of_ne (bound y.1 List.mem_cons_self) eq
        simp only [add,eq,ite_false,List.map_cons]
        refine List.pairwise_cons.mpr ⟨?_,later⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact lt
        · exact lt.trans ((List.pairwise_cons.mp later).1 _ h)

/-- The target rank of each live source slot is known. The list
contains exactly the original positions still available. -/
structure Order (m : Placement) (p : Pool) (xs : List ℕ) : Prop where
  live : xs.toFinset = p
  sorted : (xs.map m.position).Pairwise (· ≤ ·)

def rows (m : Placement) (xs : List ℕ) (a : Split) : List Row :=
  xs.map fun x => (m.position x,a.action x)

variable {m : Placement} {p : Pool} {xs : List ℕ} {a : Split}

theorem ranks (order : Order m p xs) (a : Split) :
    (merge (rows m xs a)).map Prod.fst = positions (p.image m.position) := by
  let keys := (merge (rows m xs a)).map Prod.fst
  have increasing : keys.Pairwise (· < ·) := by
    apply strict
    simpa [rows,Function.comp_def] using order.sorted
  have domain : keys.toFinset = p.image m.position := by
    ext k
    simp only [keys,List.mem_toFinset,mem_merge,rows,List.map_map,Function.comp_def]
    simp [← order.live]
  rw [← domain]
  exact ((List.toFinset_sort _ (increasing.imp (fun h => ne_of_lt h))).mpr (increasing.imp le_of_lt)).symm

theorem bounded {r : Row} {ys : List Row} (inList : r ∈ merge ys)
    (bound : ∀ a ∈ ys, a.2 ≤ 2) : r.2 ≤ 2 := by
  induction ys with
  | nil => contradiction
  | cons a ys ih =>
    have first := bound _ List.mem_cons_self
    specialize ih (bound := fun x h => bound x (List.mem_cons_of_mem _ h))
    rw [merge] at inList
    cases e : merge ys with
    | nil =>
      rw [e] at inList
      exact (List.mem_singleton.mp inList) ▸ first
    | cons b tail =>
      rw [e] at inList ih
      by_cases eq : a.1 = b.1
      · simp only [add,eq,ite_true,List.mem_cons] at inList
        rcases inList with rfl | mem
        · unfold join
          split <;> omega
        · exact ih (List.mem_cons_of_mem _ mem)
      · simp only [add,eq,ite_false] at inList
        rcases List.mem_cons.mp inList with rfl | mem
        · exact first
        · exact ih mem

theorem action_picked (a : Split) (x : ℕ) : a.action x ≠ 0 ↔ x ∈ a.picked := by
  simp only [Split.action]
  split_ifs <;> simp_all

theorem action_rest {shared} (ok : a.covers shared p) {x : ℕ} (here : x ∈ p) :
    a.action x ≠ 1 ↔ x ∈ a.rest := by
  have inside := Finset.mem_union.mp (ok.1.symm ▸ here : x ∈ a.picked ∪ a.rest)
  unfold Split.action
  split_ifs <;> simp_all

theorem mask_mem (xs : List ℕ) (k i : ℕ) (bound : i ≤ 1) :
    has (merge (rows m xs a)) k i ↔ ∃ x ∈ xs, m.position x = k ∧ a.action x ≠ i := by
  rw [has_merge _ _ _ bound]
  simp [has,rows]

theorem local_action {r : Row} (order : Order m p xs)
    (entry : r ∈ merge (rows m xs a)) (i : ℕ) :
    has (merge (rows m xs a)) r.1 i ↔ r.2 ≠ i := by
  have nd : ((merge (rows m xs a)).map Prod.fst).Nodup := by
    rw [ranks order]
    exact Finset.sort_nodup ..
  constructor
  · rintro ⟨x,hx,eq,ne⟩
    exact (List.inj_on_of_nodup_map nd hx entry eq : x = r) ▸ ne
  · exact fun ne => ⟨r,entry,rfl,ne⟩

theorem mask_correct {shared} (order : Order m p xs)
    (ok : a.covers shared p) (plain : m.extra = ∅) :
    (merge (rows m xs a)).map Prod.snd = (positions (m.pool p)).map (m.move a).action := by
  have source : ∀ i, i ∈ xs ↔ i ∈ p := fun i => by rw [← order.live,List.mem_toFinset]
  have target : m.pool p = p.image m.position := by simp [Placement.pool,plain]
  rw [target,← ranks order a,List.map_map]
  apply List.map_congr_left
  intro r h
  have bound : r.2 ≤ 2 := by
    refine bounded h ?_
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    simp only [Split.action]
    split_ifs <;> decide
  have picked : r.2 ≠ 0 ↔ r.1 ∈ (m.move a).picked := by
    rw [← local_action order h 0,mask_mem _ _ _ (by decide)]
    constructor
    · rintro ⟨x,_,eq,hit⟩
      exact Finset.mem_image.mpr ⟨x,(action_picked ..).mp hit,eq⟩
    · intro hr
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hr
      have here : x ∈ p := ok.1 ▸ Finset.mem_union_left _ hx
      exact ⟨x,(source x).mpr here,eq,(action_picked ..).mpr hx⟩
  have kept : r.2 ≠ 1 ↔ r.1 ∈ (m.move a).rest := by
    rw [← local_action order h 1,mask_mem _ _ _ (by decide)]
    change _ ↔ r.1 ∈ m.pool a.rest
    rw [Placement.pool,plain,Finset.union_empty]
    constructor
    · rintro ⟨x,hx,eq,rest⟩
      exact Finset.mem_image.mpr ⟨x,(action_rest ok ((source x).mp hx)).mp rest,eq⟩
    · intro hr
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hr
      have here : x ∈ p := ok.1 ▸ Finset.mem_union_right _ hx
      exact ⟨x,(source x).mpr here,eq,(action_rest ok here).mpr hx⟩
  simp only [Function.comp_apply,Split.action,← picked,← kept]
  split_ifs <;> omega

/-- Drop a consumed source slot, even if an equal image is retained
by another slot. Sorting is stable under this deletion. -/
def next (xs : List ℕ) (a : Split) : List ℕ := xs.filter fun x => decide (a.action x ≠ 1)

theorem order_next {shared} (order : Order m p xs) (ok : a.covers shared p) :
    Order m a.rest (next xs a) := by
  refine ⟨?_,order.sorted.sublist ((List.filter_sublist ..).map _)⟩
  ext i
  simp only [next,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hi,rest⟩
    exact (action_rest ok (by rw [← order.live,List.mem_toFinset]; exact hi)).mp rest
  · intro h
    have here : i ∈ p := ok.1 ▸ Finset.mem_union_right _ h
    exact ⟨by rw [← order.live,List.mem_toFinset] at here; exact here,(action_rest ok here).mpr h⟩

#print axioms mask_correct

/-- Number of single-member alternatives per live position. -/
def width (shared : Bool) : ℕ := if shared then 2 else 1

/-- Count the alternatives preceding the first selected member. In
a set the retaining alternative follows the consuming one. -/
def rank (shared : Bool) : Word → ℕ
  | [] => 0
  | d :: ds => if d = 0 then width shared + rank shared ds else if d = 2 then 1 else 0

theorem point_rank (shared : Bool) (domain : ∀ i ∈ xs, i ∈ p) (nd : xs.Nodup)
    (h : a ∈ xs.flatMap (points shared p)) :
    rank shared (xs.map a.action) = (xs.flatMap (points shared p)).idxOf a := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    have here := domain x List.mem_cons_self
    have away : p.erase x ≠ p := fun e => Finset.notMem_erase x p (e.symm ▸ here)
    have diff : (⟨{x},p.erase x⟩ : Split) ≠ ⟨{x},p⟩ := fun e => away (congrArg Split.rest e)
    rw [List.flatMap_cons] at h ⊢
    rcases List.mem_append.mp h with head | tail
    · cases shared
      · simp [points] at head
        subst a
        simp [rank,Split.action,points]
      · simp [points] at head
        rcases head with rfl | rfl
        · simp [rank,Split.action,points]
        · simp [rank,Split.action,points,here,diff]
    · have skipped : x ∉ a.picked := by
        obtain ⟨y,hy,member⟩ := List.mem_flatMap.mp tail
        have ne : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (e ▸ hy)
        cases shared <;> simp [points] at member
        · subst a; simpa using ne
        · rcases member with rfl | rfl <;> simpa using ne
      have consume : a ≠ ⟨{x},p.erase x⟩ := by rintro rfl; exact skipped (by simp)
      have keep : a ≠ ⟨{x},p⟩ := by rintro rfl; exact skipped (by simp)
      have zero : a.action x = 0 := by simp [Split.action,skipped]
      have later := ih (fun i hi => domain i (List.mem_cons_of_mem _ hi)) (List.nodup_cons.mp nd).2 tail
      cases shared <;>
        simp only [List.map_cons,rank,zero,ite_true,later] <;>
        simp [points,Ne.symm consume,Ne.symm keep,width] <;> omega

theorem hits {shared} (ok : a.covers shared p) :
    (((positions p).map a.action).filter (· != 0)).length = a.picked.card := by
  let chosen := (positions p).filter (fun i => a.action i != 0)
  have noDup := (Finset.sort_nodup p (· ≤ ·)).filter (fun i => a.action i != 0)
  have eq : chosen.toFinset = a.picked := by
    ext x
    simp only [chosen,List.mem_toFinset,List.mem_filter,positions,Finset.mem_sort,
      bne_iff_ne,action_picked]
    exact and_iff_right_of_imp fun h => ok.1 ▸ Finset.mem_union_left _ h
  rw [← eq,List.toFinset_card_of_nodup noDup,List.filter_map,List.length_map]
  rfl

#print axioms point_rank
#print axioms hits

def kind (shared : Bool) : CollType := if shared then .hashSet else .hashBag

theorem single_list (s : Bool) (p : Pool) :
    singles (kind s) p = (positions p).flatMap (points s p) := by cases s <;> rfl

theorem single_size (s : Bool) (p : Pool) :
    (singles (kind s) p).length = width s * p.card := by
  have length (xs : List ℕ) :
      (xs.flatMap (points s p)).length = width s * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      cases s <;> simp [width,points] <;> omega
  rw [single_list,length,Finset.length_sort]

/-- Emit digits from a mask in target order. A singleton exposed by
merging set members switches from the group to the member branch. -/
def emit (s : Bool) (f : Field) (mask : Word) : Word :=
  let n := width s * mask.length
  match f with
  | .group => mask
  | .member => if n = 1 then [] else [rank s mask]
  | .nested =>
    if n > 1 then
      if (mask.filter (· != 0)).length = 1 then [rank s mask] else n :: mask
    else mask

theorem cover {s : Bool} (h : (allGroups (kind s) p).admits a) : a.covers s p := by
  cases s <;> exact h

theorem emit_correct (s : Bool) (f : Field) (ok : (field (kind s) p f).admits a) :
    emit s f ((positions p).map a.action) = (field (kind s) p f).path a := by
  obtain ⟨valid,rigid⟩ := (field_iff ..).mp ok
  have index (member : a ∈ singles (kind s) p) :
      rank s ((positions p).map a.action) = (singles (kind s) p).idxOf a := by
    rw [single_list] at member ⊢
    exact point_rank s (fun _ h => (Finset.mem_sort ..).mp h) (Finset.sort_nodup ..) member
  have mask : (allGroups (kind s) p).path a = (positions p).map a.action := by cases s <;> rfl
  cases f with
  | group => exact mask.symm
  | member =>
    have inside := mem_singles.mpr ⟨valid,rigid rfl⟩
    simp only [emit,field,Search.listed,Search.index,List.length_map,Finset.length_sort,
      single_size,index inside]
  | nested =>
    simp only [emit,field,List.length_map,Finset.length_sort,← single_size]
    split
    · rename_i multiple
      have positive : (singles (kind s) p).length + 1 ≠ 1 := by omega
      simp only [Search.prioritize,Search.index,positive,ite_false,hits (cover valid)]
      by_cases point : a.picked.card = 1
      · have member := mem_singles.mpr ⟨valid,point⟩
        simp [point,member,index member]
      · have outside : a ∉ singles (kind s) p := fun h => point (mem_singles.mp h).2
        simp [point,outside,mask]
    · exact mask.symm

#print axioms emit_correct

variable {s : Bool} {closed : Bool} {fs : List Field} {as : List Split}

/-- Process fields in pattern order. The remaining source slots
determine the next mask. No target endpoint or proof search is used. -/
def write (m : Placement) (s closed : Bool) : List ℕ → List Field → List Split → Word
  | xs,f :: fs,a :: as =>
    let mode := atField (kind s) closed xs.toFinset f fs
    emit s mode ((merge (rows m xs a)).map Prod.snd) ++ write m s closed (next xs a) fs as
  | _,_,_ => []

theorem atField_move (plain : m.extra = ∅) (ok : m.Fits (kind s) closed p) (f : Field) :
    atField (kind s) closed p f fs = atField (kind s) closed (m.pool p) f fs := by
  cases s
  · have size : (m.pool p).card = p.card := by
      rw [Placement.pool,plain,Finset.union_empty,Finset.card_image_of_injOn (ok.distinct (by decide))]
    simp only [atField,size]
  · simp [atField,kind]

/-- Reclassify after projection. A set can turn several slots into
one. Only the receiving alignment needs to satisfy the new widths. -/
theorem write_to {gs : List Field} (plain : m.extra = ∅) (order : Order m p xs)
    (ok : m.Fits (kind s) closed p) (old : Aligns (kind s) closed fs p as)
    (valid : Aligns (kind s) closed gs (m.pool p) (as.map m.move)) :
    write m s closed xs gs as =
      (align (kind s) closed gs (m.pool p)).path (as.map m.move) := by
  induction gs generalizing xs p as fs with
  | nil =>
    have empty := List.map_eq_nil_iff.mp valid.1
    subst as
    rfl
  | cons g gs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      cases fs with
      | nil => exact False.elim (List.cons_ne_nil _ _ old.1)
      | cons f fs =>
        have chosen := (align_iff ..).mpr valid
        change ((field (kind s) (m.pool p) (atField (kind s) closed (m.pool p) g gs)).admits
          (m.move a) ∧ _) at chosen
        obtain ⟨⟨one,_⟩,tail⟩ := old
        have parent := cover one
        rw [write,order.live,atField_move plain ok,mask_correct order parent plain,
            emit_correct _ _ chosen.1, ih (order_next order parent)
              (ok.smaller (Placement.rest_subset one)) tail valid.2]
        rfl

theorem write_correct (plain : m.extra = ∅) (order : Order m p xs)
    (ok : m.Fits (kind s) closed p) (valid : Aligns (kind s) closed fs p as) :
    write m s closed xs fs as =
      (align (kind s) closed fs (m.pool p)).path (as.map m.move) :=
  write_to plain order ok valid (ok.aligns valid)

/-- Reading a proof by original positions and writing the merged
dispositions agrees with translating the entire decoded address. -/
theorem translate_iff (plain : m.extra = ∅) (order : Order m p xs)
    (ok : m.Fits (kind s) closed p) {ds : Word}
    (read : (align (kind s) closed fs p).finish ds = some as) (es : Word) :
    m.translate (kind s) closed fs p ds = some es ↔ write m s closed xs fs as = es := by
  rw [write_correct plain order ok (positions_iff.mp read).1]
  simp [Placement.translate,read]

#print axioms write_correct
#print axioms translate_iff

/-- A bag's target rank is its ordinal in the order of the
original slots. This keeps equal copies separate. -/
def bagPlacement (xs : List ℕ) : Placement := ⟨StableOrder.number xs,∅⟩

theorem bag_order (xs : List ℕ) (nd : xs.Nodup) :
    Order (bagPlacement xs) xs.toFinset xs ∧
    (bagPlacement xs).Fits .hashBag closed xs.toFinset := by
  have ordinal : xs.map (bagPlacement xs).position = List.range xs.length :=
    StableOrder.ordinals nd
  refine ⟨⟨rfl,?_⟩,fun _ => rfl,?_,fun _ => Finset.disjoint_empty_right _,by simp,by simp⟩
  · rw [ordinal]
    exact (List.pairwise_lt_range).imp le_of_lt
  · intro _ i hi j hj eq
    change xs.idxOf i = xs.idxOf j at eq
    have mem := List.getElem?_idxOf (List.mem_toFinset.mp hi)
    rw [eq,List.getElem?_idxOf (List.mem_toFinset.mp hj)] at mem
    exact (Option.some.inj mem).symm

/-- Sorting by an arbitrary target key suffices for sets. Equal
keys can occur any number of times in the original slot list. -/
theorem by_key (key : ℕ → ℕ) (xs : List ℕ) :
    Order ⟨key,∅⟩ xs.toFinset (StableOrder.ordered key xs) := by
  refine ⟨?_,List.pairwise_map.mpr (StableOrder.ordered_pairwise key xs)⟩
  ext
  simp [StableOrder.ordered]

theorem set_write (key : ℕ → ℕ) (valid : Aligns .hashSet closed fs p as) :
    let plan : Placement := ⟨key,∅⟩
    write plan true closed (StableOrder.ordered key (positions p)) fs as =
      (align .hashSet closed fs (p.image key)).path (as.map plan.move) := by
  intro plan
  have fit : plan.Fits (kind true) closed p :=
    ⟨fun _ => rfl,by simp [kind],by simp [kind],by simp [kind],by simp [kind]⟩
  have order : Order plan p (StableOrder.ordered key (positions p)) := by
    simpa [positions,plan] using by_key key (positions p)
  rw [write_correct rfl order fit valid]
  simp [kind,Placement.pool,plan]

/-- In a bag the old second copy moves from rank 1 to rank 2.
In a set where both positions coalesce, consuming one and then the
other must select with retention before the final consumption. -/
theorem examples :
    write (bagPlacement [2,0,1]) false false [2,0,1] [.member] [⟨{1},{0,2}⟩] = [2] ∧
    write ⟨fun _ => 0,∅⟩ true true [0,1] [.member,.member] [⟨{0},{1}⟩,⟨{1},∅⟩] = [1,0] ∧
    write ⟨fun _ => 0,∅⟩ true true [0,1] [.nested] [⟨{0,1},∅⟩] = [0] := by
  decide +kernel

#print axioms bag_order
#print axioms set_write
#print axioms examples

/-- A previously supplied value can itself become a pattern. Its
fields may move too. Given the ordered choices of original slots,
recompute the successive remainders in that field order. -/
def visits : Pool → List ℕ → List Split
  | _,[] => []
  | pool,i :: tail => ⟨{i},pool.erase i⟩ :: visits (pool.erase i) tail

theorem visits_valid (s : Bool) (nd : xs.Nodup) (arity : fs.length = xs.length) :
    Aligns (kind s) true fs xs.toFinset (visits xs.toFinset xs) := by
  induction xs generalizing fs with
  | nil => simp at arity; simp [arity,visits,Aligns]
  | cons i tail ih =>
    cases fs with
    | nil => simp at arity
    | cons f fs =>
      have away : i ∉ tail.toFinset := by simpa using (List.nodup_cons.mp nd).1
      rw [visits,List.toFinset_cons,Finset.erase_insert away]
      refine ⟨⟨?_,fun _ => Finset.card_singleton i⟩,
        ih (List.nodup_cons.mp nd).2 (by simpa using arity)⟩
      cases s <;> simp [kind,allGroups,groups,Split.covers,away]

theorem visits_image (plain : m.extra = ∅)
    (inj : Set.InjOn m.position (↑xs.toFinset : Set ℕ)) (nd : xs.Nodup) :
    (visits xs.toFinset xs).map m.move =
      visits (m.pool xs.toFinset) (xs.map m.position) := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    have away : i ∉ tail.toFinset := by simpa using (List.nodup_cons.mp nd).1
    have smaller : tail.toFinset ⊆ (i :: tail).toFinset := by simp
    have out : m.position i ∉ tail.toFinset.image m.position := by
      intro h
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
      exact away (inj (smaller hj) (by simp) e ▸ hj)
    specialize ih (inj.mono smaller) (List.nodup_cons.mp nd).2
    rw [visits,List.map_cons,List.map_cons,visits,List.toFinset_cons,Finset.erase_insert away,ih]
    simp [Placement.move,Placement.pool,plain,out]

/-- Recomputing residuals is essential when the new field order
disagrees with the old one. This statement gives the whole sequence
of target choices, including the last forced one. -/
theorem reordered {prior later : List ℕ} (nd : prior.Nodup) (same : prior.Perm later)
    (order : Order m prior.toFinset xs) (plain : m.extra = ∅)
    (inj : Set.InjOn m.position (↑prior.toFinset : Set ℕ)) (s : Bool)
    (arity : fs.length = prior.length) :
    let word := write m s true xs fs (visits prior.toFinset later)
    (align (kind s) true fs (m.pool prior.toFinset)).finish word =
      some (visits (m.pool prior.toFinset) (later.map m.position)) := by
  have fit : m.Fits (kind s) true prior.toFinset :=
    ⟨fun _ => plain,fun _ => inj,by simp [plain],by cases s <;> simp [kind],by simp [plain]⟩
  have domain : prior.toFinset = later.toFinset := by ext; simp [same.mem_iff]
  have ok := visits_valid s (same.nodup_iff.mp nd) (arity.trans same.length_eq)
  have mapped := visits_image (m := m) plain (by rw [← domain];exact inj) (same.nodup_iff.mp nd)
  rw [← domain] at ok
  rw [← domain] at mapped
  intro word
  rw [← mapped]
  exact positions_iff.mpr ⟨fit.aligns ok,write_correct plain order fit ok⟩

/-- Two equal copies may be exchanged in a repeated input. Moving
both orders sends the transposition to a different digit at the
second field. Reordering just the returned value gives the wrong
choice even though all three members are still present. -/
theorem move_both_sides :
    let old := [0,1,2]
    let fresh := [2,0,1]
    let fields := List.replicate 3 Field.member
    write (bagPlacement old) false true old fields (visits {0,1,2} [1,0,2]) = [1,0] ∧
    write (bagPlacement fresh) false true fresh fields (visits {0,1,2} [2,1,0]) = [0,1] ∧
    write (bagPlacement fresh) false true fresh fields (visits {0,1,2} [1,0,2]) = [2,1] := by
  decide +kernel

#print axioms reordered
#print axioms move_both_sides

namespace Contributions

/- The occurrence set `w` is taken after removing units and
flattening, before identifying equal set members. An origin can
have any number of occurrences above it, including zero. -/
variable {w : Pool} {origin : ℕ → ℕ} {k : CollType}

/-- All contributions from a selected group. -/
def over (w : Pool) (origin : ℕ → ℕ) (g : Pool) : Pool :=
  w.filter fun i => origin i ∈ g

def expand (w : Pool) (origin : ℕ → ℕ) (a : Split) : Split :=
  ⟨over w origin a.picked, over w origin a.rest⟩

theorem action (a : Split) {i : ℕ} (hi : i ∈ w) :
    (expand w origin a).action i = a.action (origin i) := by
  simp [expand,Split.action,over,hi]

theorem covers (w : Pool) (origin : ℕ → ℕ) (ok : a.covers s p) :
    (expand w origin a).covers s (over w origin p) := by
  refine ⟨?_,?_⟩
  · ext i
    simp [expand,over,← ok.1]
    tauto
  · rcases ok.2 with shared | disjoint
    · exact .inl shared
    · exact .inr (Finset.disjoint_left.mpr fun _ l r => Finset.disjoint_left.mp disjoint
        (Finset.mem_filter.mp l).2 (Finset.mem_filter.mp r).2)

theorem mem_image {t : Pool} (plain : m.extra = ∅) (u : ℕ) :
    u ∈ m.pool (over w origin t) ↔ ∃ i ∈ w, origin i ∈ t ∧ m.position i = u := by
  simp only [Placement.pool,over,plain,Finset.union_empty,Finset.mem_image,Finset.mem_filter]
  exact exists_congr fun _ => and_assoc

/-- A vector uses intervals in source order. Equal origins give a
contiguous run of occurrences. -/
def Ordered (w : Pool) (origin : ℕ → ℕ) (k : CollType) :=
  k = .vec → MonotoneOn origin (↑w)

theorem vector (ord : MonotoneOn origin (↑w)) (p : Pool) (d : ℕ) :
    let a := expand w origin (segment p d)
    a.picked.card ≤ (over w origin p).card ∧
    a = segment (over w origin p) a.picked.card := by
  intro a
  have increasing (t : Pool) : (positions t).Pairwise (· < ·) :=
    (Finset.sortedLT_sort t).pairwise
  have split := increasing p
  rw [← List.take_append_drop d (positions p), List.pairwise_append] at split
  have earlier : ∀ i ∈ positions a.picked, ∀ j ∈ positions a.rest, i < j := by
    intro i hi j hj
    obtain ⟨il,l⟩ := Finset.mem_filter.mp ((Finset.mem_sort ..).mp hi : i ∈ a.picked)
    obtain ⟨jr,r⟩ := Finset.mem_filter.mp ((Finset.mem_sort ..).mp hj : j ∈ a.rest)
    exact lt_of_not_ge fun back => (split.2.2 _ (List.mem_toFinset.mp l) _
      (List.mem_toFinset.mp r)).not_ge (ord jr il back)
  have joined : (positions a.picked ++ positions a.rest).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨increasing _,increasing _,earlier⟩
  have union : (positions a.picked ++ positions a.rest).toFinset = over w origin p := by
    have parts : (segment p d).picked ∪ (segment p d).rest = p := by
      simp only [segment,← List.toFinset_append,List.take_append_drop,positions,Finset.sort_toFinset]
    rw [List.toFinset_append,Finset.sort_toFinset,Finset.sort_toFinset]
    rw [← parts]
    ext i
    simp [a,expand,over]
    tauto
  have shape : positions (over w origin p) = positions a.picked ++ positions a.rest := by
    rw [← union]
    exact (List.toFinset_sort _ (joined.imp fun h => ne_of_lt h)).mpr (joined.imp le_of_lt)
  have len := congrArg List.length shape
  simp only [List.length_append,positions,Finset.length_sort] at len
  refine ⟨by omega,?_⟩
  rw [segment,shape]
  have size : a.picked.card = (positions a.picked).length := (Finset.length_sort ..).symm
  rw [size,List.take_left,List.drop_left,Finset.sort_toFinset,Finset.sort_toFinset]

theorem aligns (ord : Ordered w origin k) (groups : ∀ f ∈ fs, f = .group)
    (ok : Aligns k closed fs p as) :
    Aligns k closed fs (over w origin p) (as.map (expand w origin)) := by
  induction fs generalizing p as with
  | nil =>
    obtain ⟨rfl,z⟩ := ok
    exact ⟨rfl,fun c => by simp [z c,over]⟩
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨⟨one,_⟩,tail⟩ := ok
      rw [groups _ List.mem_cons_self,List.map_cons]
      refine ⟨⟨?_,by simp⟩,ih (fun g hg => groups _ (List.mem_cons_of_mem _ hg)) tail⟩
      cases k with
      | hashSet => exact covers w origin (show a.covers true p from one)
      | hashBag => exact covers w origin (show a.covers false p from one)
      | vec =>
        obtain ⟨d,_,rfl⟩ : ∃ d ≤ p.card, a = segment p d := one
        exact ⟨_,vector (ord rfl) p d⟩

/-- Pull the choices back to the occurrences contributed by each
slot. Then map them to the receiving ranks. Identifying set members
uses the same rank for every contribution in the class. -/
theorem replay (ord : Ordered w origin k) (groups : ∀ f ∈ fs, f = .group)
    (ok : Aligns k closed fs p as) (fit : m.Fits k closed (over w origin p)) :
    let read := align k closed fs (m.pool (over w origin p))
    let dst := (as.map (expand w origin)).map m.move
    read.finish (read.path dst) = some dst :=
  positions_iff.mpr ⟨fit.aligns (aligns ord groups ok),rfl⟩

#print axioms replay

/-- Executable group encoding. A repeated origin repeats its action
for each contribution. A source unit supplies no action at all. -/
def masks (m : Placement) (origin : ℕ → ℕ) (xs : List ℕ) : List Split → Word
  | [] => []
  | a :: as =>
    let rows := xs.map fun i => (m.position i,a.action (origin i))
    (merge rows).map Prod.snd ++
      masks m origin (xs.filter fun i => decide (a.action (origin i) ≠ 1)) as

theorem masks_eq (groups : ∀ f ∈ fs, f = .group)
    (ok : Aligns (kind s) closed fs p as) (inside : ∀ i ∈ xs, i ∈ w) :
    masks m origin xs as = write m s closed xs fs (as.map (expand w origin)) := by
  induction fs generalizing p as xs with
  | nil => simp [ok.1,masks,write]
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      have row : rows m xs (expand w origin a) = xs.map (fun i => (m.position i,a.action (origin i))) :=
        List.map_congr_left fun i hi => by rw [action a (inside _ hi)]
      have rest : next xs (expand w origin a) = xs.filter (fun i => decide (a.action (origin i) ≠ 1)) :=
        List.filter_congr fun i hi => by rw [action a (inside _ hi)]
      rw [masks,List.map_cons,write,groups _ List.mem_cons_self,row,rest,
          ih (fun g hg => groups _ (List.mem_cons_of_mem _ hg)) ok.2
            (fun _ hi => inside _ (List.mem_filter.mp hi).1)]
      simp [atField,emit]

theorem masks_correct (plain : m.extra = ∅) (groups : ∀ f ∈ fs, f = .group)
    (ok : Aligns (kind s) closed fs p as)
    (fit : m.Fits (kind s) closed (over w origin p))
    (ordered : Order m (over w origin p) xs) :
    (align (kind s) closed fs (m.pool (over w origin p))).finish (masks m origin xs as) =
      some ((as.map (expand w origin)).map m.move) := by
  have ord : Ordered w origin (kind s) := by cases s <;> simp [kind,Ordered]
  have sub (i : ℕ) (hi : i ∈ xs) : i ∈ w := by
    have mem : i ∈ over w origin p := by rw [← ordered.live];exact List.mem_toFinset.mpr hi
    exact (Finset.mem_filter.mp mem).1
  rw [masks_eq groups ok sub,write_correct plain ordered fit (aligns ord groups ok)]
  exact replay ord groups ok fit

#print axioms masks_correct

/-- The receiving vector records prefix lengths. A prefix is
forced only when the residual vector is empty. -/
def prefixes (w : Pool) (origin : ℕ → ℕ) (p : Pool) : List Split → Word
  | [] => []
  | a :: as =>
    (if (over w origin p).card = 0 then [] else [(over w origin a.picked).card]) ++
      prefixes w origin a.rest as

theorem prefixes_eq (plain : m.extra = ∅) (groups : ∀ f ∈ fs, f = .group)
    (ok : Aligns .vec closed fs p as) (fit : m.Fits .vec closed (over w origin p)) :
    prefixes w origin p as = (align .vec closed fs (m.pool (over w origin p))).path
      ((as.map (expand w origin)).map m.move) := by
  induction fs generalizing p as with
  | nil => simp [ok.1,prefixes,align,Search.stop]
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      have mono {u v : Pool} (sub : u ⊆ v) : over w origin u ⊆ over w origin v := by
        intro i hi
        obtain ⟨hw,hu⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hw,sub hu⟩
      have inj := fit.distinct (by decide)
      have picked := inj.mono (show (↑(over w origin a.picked) : Set ℕ) ⊆ ↑(over w origin p)
        from mono (Placement.picked_subset ok.1.1))
      have tail := ih (fun g hg => groups _ (List.mem_cons_of_mem _ hg)) ok.2
        (fit.smaller (mono (Placement.rest_subset ok.1.1)))
      rw [prefixes,groups _ List.mem_cons_self,List.map_cons,List.map_cons,align,tail]
      simp [atField,field,allGroups,segments,Search.index,Search.cons,Placement.pool,plain,
        Placement.move,expand,Finset.card_image_of_injOn inj,Finset.card_image_of_injOn picked]

theorem prefixes_correct (plain : m.extra = ∅) (ord : MonotoneOn origin (↑w))
    (groups : ∀ f ∈ fs, f = .group)
    (ok : Aligns .vec closed fs p as) (fit : m.Fits .vec closed (over w origin p)) :
    (align .vec closed fs (m.pool (over w origin p))).finish (prefixes w origin p as) =
      some ((as.map (expand w origin)).map m.move) := by
  rw [prefixes_eq plain groups ok fit]
  exact replay (fun _ => ord) groups ok fit

/-- Slot zero expands to both target members and slot one is the
unit. The size stays two. Reusing the old digits would instead
select one member at each field. -/
theorem equal_sizes :
    let a : List Split := [⟨{1},{0}⟩,⟨{0},∅⟩]
    let b : List Split := [⟨{0},{1}⟩,⟨{1},∅⟩]
    masks Placement.identity id [0,1] a = [0,1,1] ∧
    masks Placement.identity (fun _ => 0) [0,1] a = [0,0,1,1] ∧
    masks Placement.identity (fun _ => 0) [0,1] b = [1,1] ∧
    masks Placement.identity (fun _ => 0) [] b = [] ∧
    prefixes {0,1} (fun _ => 0) {0,1} b = [2] := by
  decide +kernel

#print axioms prefixes_correct
#print axioms equal_sizes

/-- Reclassifying the fields of a valid alignment preserves its
geometry. Each new single-member field must still pick one position. -/
theorem roles_iff {gs : List Field} (old : Aligns k closed fs p as) :
    Aligns k closed gs p as ↔
      List.Forall₂ (fun f a => f = .member → a.picked.card = 1) gs as := by
  induction fs generalizing p as gs with
  | nil =>
    obtain ⟨rfl,last⟩ := old
    cases gs with
    | nil => exact ⟨fun _ => .nil,fun _ => ⟨rfl,last⟩⟩
    | cons => exact ⟨fun a => False.elim a,fun h => nomatch h⟩
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      obtain ⟨⟨step,_⟩,tail⟩ := old
      cases gs with
      | nil => exact ⟨fun h => False.elim (List.cons_ne_nil _ _ h.1),fun h => nomatch h⟩
      | cons g gs =>
        constructor
        · rintro ⟨⟨_,width⟩,rest⟩
          exact .cons width ((ih tail).mp rest)
        · intro good
          cases good with
          | cons narrow later => exact ⟨⟨step,narrow⟩,(ih tail).mpr later⟩

private theorem dropped (old : Aligns k closed fs p as) :
    Aligns k closed (fs.map (fun _ => .group)) p as := by
  induction fs generalizing p as with
  | nil => exact old
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a as => exact ⟨⟨old.1.1,by simp⟩,ih old.2⟩

theorem expanded (ord : Ordered w origin k) (old : Aligns k closed fs p as) :
    Aligns k closed (fs.map (fun _ => .group)) (over w origin p) (as.map (expand w origin)) :=
  aligns ord (by simp) (dropped old)

/-- A declaration may mix open pattern variables, nested patterns
and fields supplied by earlier premises. First expand occurrences.
Then choose the modes of the receiving declaration. -/
theorem unordered_iff {gs : List Field}
    (plain : m.extra = ∅) (order : Order m (over w origin p) xs)
    (fit : m.Fits (kind s) closed (over w origin p)) (old : Aligns (kind s) closed fs p as) :
    let contributions := as.map (expand w origin)
    let target := contributions.map m.move
    (align (kind s) closed gs (m.pool (over w origin p))).finish
      (write m s closed xs gs contributions) = some target ↔
    List.Forall₂ (fun f a => f = .member → a.picked.card = 1) gs target := by
  intro contributions target
  have ord : Ordered w origin (kind s) := by cases s <;> simp [kind,Ordered]
  have holds := expanded ord old
  rw [positions_iff,← roles_iff (fit.aligns holds)]
  exact ⟨And.left,fun h => ⟨h,write_to plain order fit holds h⟩⟩

#print axioms unordered_iff

/-- A vector prefix contributes its length unless it is forced. The
test uses the remaining declarations including their nested status. -/
def vectorWord (closed : Bool) : List Field → Pool → List Split → Word
  | f :: fs,p,a :: as =>
    (if atField .vec closed p f fs = .member ∨ p.card = 0 then [] else [a.picked.card]) ++
      vectorWord closed fs a.rest as
  | _,_,_ => []

theorem vectorWord_eq (h : Aligns .vec closed fs p as) :
    vectorWord closed fs p as = (align .vec closed fs p).path as := by
  induction fs generalizing p as with
  | nil => obtain ⟨rfl,_⟩ := h; rfl
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      have valid := (align_iff ..).mpr h
      change ((field .vec p (atField .vec closed p f fs)).admits a ∧ _) at valid
      rw [vectorWord,align,ih h.2]
      simp only [Search.cons]
      congr 1
      have head := valid.1
      cases eq : atField .vec closed p f fs with
      | member =>
        rw [eq] at head
        have nz : p.card ≠ 0 := by
          intro zero
          simp [field,Search.listed,singles,zero] at head
        simp [field,Search.listed,singles,nz,Search.index]
      | group | nested =>
        by_cases z : p.card = 0 <;> simp [field,singles,z,allGroups,segments,Search.index]

theorem vector_iff {gs : List Field} (mono : MonotoneOn origin (↑w))
    (fit : m.Fits .vec closed (over w origin p)) (old : Aligns .vec closed fs p as) :
    let pool := m.pool (over w origin p)
    let target := (as.map (expand w origin)).map m.move
    (align .vec closed gs pool).finish (vectorWord closed gs pool target) = some target ↔
      List.Forall₂ (fun f a => f = .member → a.picked.card = 1) gs target := by
  intro pool target
  rw [positions_iff,← roles_iff (fit.aligns (expanded (fun _ => mono) old))]
  exact ⟨And.left,fun h => ⟨h,vectorWord_eq h⟩⟩

#print axioms vector_iff

theorem first_two : positions {0,1} = [0,1] := by
  have pair : ([0,1] : List ℕ).toFinset = {0,1} := by simp
  unfold positions
  rw [← pair]
  exact (List.toFinset_sort _ (by decide : ([0,1] : List ℕ).Nodup)).mpr (by decide)

/-- The first field of a closed two-member vector uses its length
digit exactly when the second nested field could vary. Both actual
matches still pick one member apiece. -/
theorem vector_tail :
    let p : Pool := {0,1}
    let first := segment p 1
    let both := [first,segment first.rest 1]
    let mixed := align .vec true [.nested,.nested] p
    let fixed := align .vec true [.nested,.member] p
    mixed.finish [1] = some both ∧ fixed.finish [] = some both ∧
    mixed.finish [] = none ∧ fixed.finish [1] = none := by
  have one : positions {1} = [1] := by simp [positions]
  simp [Search.finish,align,Search.cons,Search.followedBy,Search.stop,atField,field,
    singles,allGroups,segments,Search.index,Search.listed,segment,first_two,one]

/-- After the head is sent to the unit, its image selects zero of
the remaining members. A proof with no choices can gain a digit. -/
theorem vector_unit :
    let p : Pool := {0,1}
    let take := segment p 1
    let remain : Pool := {1}
    let image := expand remain id take
    (align .vec false [.member] p).finish [] = some [take] ∧
    (align .vec false [.group] remain).finish [0] = some [image] ∧
    (align .vec false [.group] remain).finish [] = none := by
  have one : positions {1} = [1] := by simp [positions]
  simp [Search.finish,align,Search.cons,Search.followedBy,Search.stop,atField,field,
    singles,allGroups,segments,Search.index,Search.listed,segment,first_two,one,expand,over]
  decide +kernel

#print axioms vector_tail
#print axioms vector_unit

end Contributions

end Reindex

namespace StableOrder

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
    {p : Pool} {first : ℕ → α} {last : ℕ → β} {m n d : ℕ → ℕ}

/-- The keys and both rankings are indexed by the original physical
slots. Ties use the immediately preceding order. -/
def Ranked (p : Pool) (key : ℕ → α) (previous now : ℕ → ℕ) : Prop :=
  ∀ i ∈ p, ∀ j ∈ p,
    now i < now j ↔ key i < key j ∨ key i = key j ∧ previous i < previous j

/-- On each final equality class the intermediate key must be
nondecreasing in the original order. -/
def NoInversion (p : Pool) (first : ℕ → α) (last : ℕ → β) : Prop :=
  ∀ i ∈ p, ∀ j ∈ p, i < j → last i = last j → first i ≤ first j

theorem two_sorts (one : Ranked p first id m) (two : Ranked p last m n) :
    Ranked p last id n ↔ NoInversion p first last := by
  constructor
  · intro direct i hi j hj lt eq
    have mapped := (direct i hi j hj).mpr (.inr ⟨eq,lt⟩)
    have mid := ((two i hi j hj).mp mapped).resolve_left (not_lt_of_ge eq.ge)
    exact le_of_lt_or_eq (((one i hi j hj).mp mid.2).imp_right And.left)
  · intro same i hi j hj
    rw [two i hi j hj]
    by_cases tied : last i = last j
    · have equiv : m i < m j ↔ i < j := by
        rw [one i hi j hj]
        constructor
        · rintro (lt | ⟨_,lt⟩)
          · exact lt_of_not_ge (fun ge => (not_le_of_gt lt)
              (if e : i = j then e ▸ le_refl _ else same j hj i hi (lt_of_le_of_ne ge (Ne.symm e)) tied.symm))
          · exact lt
        · intro lt
          rcases (same i hi j hj lt tied).lt_or_eq with h | h
          · exact .inl h
          · exact .inr ⟨h,lt⟩
      rw [equiv]
      rfl
    · simp [tied]

/-- In a dense enumeration, order determines the actual slot number. -/
def Dense (p : Pool) (f : ℕ → ℕ) : Prop :=
  Set.InjOn f (↑p : Set ℕ) ∧ p.image f = Finset.range p.card

theorem Dense.rank (full : Dense p m) {i : ℕ} (hi : i ∈ p) :
    (p.filter (fun j => m j < m i)).card = m i := by
  have within : m i < p.card := Finset.mem_range.mp (full.2 ▸ Finset.mem_image_of_mem m hi)
  have image : (p.filter (fun j => m j < m i)).image m = Finset.range (m i) := by
    ext x
    rw [Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact (Finset.mem_filter.mp h).2
    · intro lt
      have inside : x ∈ p.image m := by rw [full.2,Finset.mem_range];exact lt.trans within
      obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp inside
      exact ⟨j,Finset.mem_filter.mpr ⟨h,lt⟩,rfl⟩
  rw [← Finset.card_image_of_injOn (f := m) (full.1.mono (Finset.filter_subset _ _)),image,
    Finset.card_range]

/-- A direct stable sort and the two-leg route give exactly the same
physical addresses if and only if the middle leg introduces no
inversion between slots tied at the end. -/
theorem direct_iff (one : Ranked p first id m) (two : Ranked p last m n)
    (direct : Ranked p last id d) (via : Dense p n) (here : Dense p d) :
    Set.EqOn n d (↑p : Set ℕ) ↔ NoInversion p first last := by
  rw [← two_sorts one two]
  constructor
  · intro eq i hi j hj
    rw [eq hi,eq hj]
    exact direct i hi j hj
  · intro order i hi
    have counts : p.filter (fun j => n j < n i) = p.filter (fun j => d j < d i) := by
      ext j
      simp only [Finset.mem_filter]
      exact and_congr_right fun hj => (order j hj i hi).trans (direct j hj i hi).symm
    rw [← via.rank hi,← here.rank hi,counts]

#print axioms direct_iff

/-- Any assignment of physical positions that depends only on the
member map faces a two-element obstruction. Swapping the two labels
of a bag of distinct values must swap its two positions. A later
identification makes the composite label map constant. -/
theorem no_action :
    ¬ ∃ act : (Bool → Bool) → Bool → Bool,
      (∀ f, Function.Injective (act f)) ∧
      (∀ f, Function.Bijective f → act f = f) ∧
      ∀ f g, act (g ∘ f) = act g ∘ act f := by
  rintro ⟨act,inj,perm,comp⟩
  have flip : Function.Involutive Bool.not := fun b => Bool.not_not b
  let collapse := fun _ : Bool => false
  have square := congrFun (comp Bool.not collapse) false
  rw [perm Bool.not flip.bijective] at square
  exact Bool.false_ne_true (inj collapse square)

#print axioms no_action

open List (Sublist)

variable {xs : List ℕ} {i j : ℕ}

theorem number_dense (nd : xs.Nodup) : Dense xs.toFinset (number xs) := by
  have fit := (Reindex.bag_order (closed := true) xs nd).2
  refine ⟨fit.distinct (by decide),?_⟩
  ext i
  rw [Finset.mem_image,Finset.mem_range,List.toFinset_card_of_nodup nd]
  have h : i ∈ xs.map (number xs) ↔ i < xs.length := by rw [ordinals nd,List.mem_range]
  simpa only [List.mem_map,List.mem_toFinset] using h

theorem sublist_of_lt (hi : i ∈ xs) (hj : j ∈ xs)
    (lt : number xs i < number xs j) : Sublist [i,j] xs := by
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    by_cases xi : x = i
    · subst x
      have ne : j ≠ i := fun e => (Nat.lt_irrefl _ (e ▸ lt))
      have mem : j ∈ tail := (List.mem_cons.mp hj).resolve_left ne
      exact .cons_cons i (List.singleton_sublist.mpr mem)
    · have xj : x ≠ j := by
        intro e
        subst x
        simp [number] at lt
      have later : number tail i < number tail j := by simpa [number,xi,xj] using lt
      exact .cons x (ih ((List.mem_cons.mp hi).resolve_left (Ne.symm xi))
        ((List.mem_cons.mp hj).resolve_left (Ne.symm xj)) later)

theorem lt_of_sublist (nd : xs.Nodup) (h : Sublist [i,j] xs) : number xs i < number xs j := by
  have orderedPairs : (xs.map (number xs)).Pairwise (· < ·) := by
    rw [ordinals nd]
    exact List.pairwise_lt_range
  exact (List.pairwise_map.mp orderedPairs).forall_sublist h

/-- Stability is used on pairs of equal keys. A general permutation of
each group of equal keys would not suffice. -/
theorem rank_sort (key : ℕ → α) (nd : xs.Nodup) :
    Ranked xs.toFinset key (number xs) (number (ordered key xs)) := by
  let ys := ordered key xs
  have perm : ys.Perm xs := order_perm key xs
  have sorted : ys.Pairwise (fun i j => key i ≤ key j) := ordered_pairwise key xs
  have nd' : ys.Nodup := perm.nodup_iff.mpr nd
  have keep {a b : ℕ} (h : Sublist [a,b] xs) (le : key a ≤ key b) : number ys a < number ys b := by
    apply lt_of_sublist nd'
    exact List.pair_sublist_mergeSort (le := fun i j => decide (key i ≤ key j))
      (fun _ _ _ r t => decide_eq_true (le_trans (of_decide_eq_true r) (of_decide_eq_true t)))
      (fun x y => by simpa using le_total (key x) (key y)) (decide_eq_true le) h
  have compare {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (lt : key a < key b) :
      number ys a < number ys b := by
    rcases lt_trichotomy (number ys a) (number ys b) with h | h | h
    · exact h
    · have same := (number_dense nd').1 (List.mem_toFinset.mpr (perm.mem_iff.mpr ha))
        (List.mem_toFinset.mpr (perm.mem_iff.mpr hb)) h
      exact (lt.ne (congrArg key same)).elim
    · have wrong := sublist_of_lt (perm.mem_iff.mpr hb) (perm.mem_iff.mpr ha) h
      exact (lt.not_ge (sorted.forall_sublist wrong)).elim
  intro i hi j hj
  have a := List.mem_toFinset.mp hi
  have b := List.mem_toFinset.mp hj
  constructor
  · intro lt
    have le := sorted.forall_sublist (sublist_of_lt (perm.mem_iff.mpr a) (perm.mem_iff.mpr b) lt)
    rcases le.lt_or_eq with h | h
    · exact .inl h
    · refine .inr ⟨h,lt_of_not_ge ?_⟩
      intro back
      rcases back.lt_or_eq with rev | eq
      · exact lt.not_ge (keep (sublist_of_lt b a rev) h.ge).le
      · have same : j = i := (number_dense nd).1 hj hi eq
        exact (lt.ne (congrArg (number ys) same.symm))
  · rintro (lt | ⟨eq,lt⟩)
    · exact compare a b lt
    · exact keep (sublist_of_lt a b lt) eq.le

theorem number_original (hi : i ∈ p) (hj : j ∈ p) :
    number (positions p) i < number (positions p) j ↔ i < j := by
  have a : i ∈ positions p := (Finset.mem_sort ..).mpr hi
  have b : j ∈ positions p := (Finset.mem_sort ..).mpr hj
  have asc : (positions p).Pairwise (· ≤ ·) := Finset.pairwise_sort ..
  constructor
  · intro lt
    exact lt_of_le_of_ne (asc.forall_sublist (sublist_of_lt a b lt))
      (fun e => lt.ne (congrArg (number (positions p)) e))
  · intro lt
    apply lt_of_not_ge
    intro ge
    rcases ge.lt_or_eq with rev | eq
    · exact lt.not_ge (asc.forall_sublist (sublist_of_lt b a rev))
    · have nd : (positions p).Nodup := Finset.sort_nodup ..
      exact lt.ne ((number_dense nd).1 (List.mem_toFinset.mpr b) (List.mem_toFinset.mpr a) eq).symm

theorem rank_initial (p : Pool) (key : ℕ → α) :
    Ranked p key id (number (ordered key (positions p))) := by
  have nd : (positions p).Nodup := Finset.sort_nodup ..
  have r := rank_sort key nd
  rw [show (positions p).toFinset = p by simp [positions]] at r
  intro i hi j hj
  rw [r i hi j hj,number_original hi hj]
  rfl

/-- Stable sorting of the source positions by their target keys. -/
def plan (p : Pool) (key : ℕ → α) :=
  Reindex.bagPlacement (ordered key (positions p))

theorem plan_dense (p : Pool) (key : ℕ → α) : Dense p (plan p key).position := by
  have nd : (positions p).Nodup := Finset.sort_nodup ..
  have full := number_dense ((order_perm key _).nodup_iff.mpr nd)
  rw [show (ordered key (positions p)).toFinset = p by ext; simp [ordered,positions]] at full
  exact full

theorem Dense.fits (h : Dense p m) (closed : Bool) :
    (Placement.mk m ∅).Fits .hashBag closed p :=
  ⟨fun _ => rfl,fun _ => h.1,by simp,by simp,by simp⟩

theorem Dense.comp (first : Dense p m) (second : Dense (p.image m) n) :
    Dense p (n ∘ m) := by
  refine ⟨?_,?_⟩
  · intro i hi j hj eq
    exact first.1 hi hj (second.1 (Finset.mem_image_of_mem m hi) (Finset.mem_image_of_mem m hj) eq)
  · rw [← Finset.image_image, second.2,Finset.card_image_of_injOn first.1]

/-- A proof translation observes exactly the rank function. Even
open one-member matches are enough to recover every rank. -/
theorem addresses_iff (left : Dense p m) (right : Dense p n) :
    (∀ closed fs ds,
      (Placement.mk m ∅).translate .hashBag closed fs p ds =
      (Placement.mk n ∅).translate .hashBag closed fs p ds) ↔
    Set.EqOn m n (↑p : Set ℕ) := by
  let l : Placement := ⟨m,∅⟩
  let r : Placement := ⟨n,∅⟩
  have domain : l.pool p = r.pool p := by simp [Placement.pool,l,r,left.2,right.2]
  constructor
  · intro same i hi
    have lf : l.Fits .hashBag false p := left.fits _
    have rf : r.Fits .hashBag false p := right.fits _
    let a : Split := ⟨{i},p.erase i⟩
    let q := align .hashBag false [.member] p
    have good : Aligns .hashBag false [.member] p [a] := by
      have here : i ∈ p := hi
      simp [Aligns,allGroups,groups,Split.covers,a,here]
    have read : q.finish (q.path [a]) = some [a] := positions_iff.mpr ⟨good,rfl⟩
    have eq := same false [.member] (q.path [a])
    change l.translate .hashBag false [.member] p _ =
      r.translate .hashBag false [.member] p _ at eq
    simp only [Placement.translate,show (align .hashBag false [.member] p).finish (q.path [a]) =
      some [a] from read,Option.map_some,Option.some.injEq,domain] at eq
    have both := lf.recode read
    rw [domain,eq,rf.recode read] at both
    have sel := congrArg (fun xs => xs.map Split.picked) (Option.some.inj both)
    simpa [Placement.move,a,l,r] using sel.symm
  · intro eq closed fs ds
    have moves {xs : List Split} {u : Pool} (sub : u ⊆ p)
        (good : Aligns .hashBag closed fs u xs) : xs.map l.move = xs.map r.move := by
      induction fs generalizing xs u with
      | nil => simp [good.1]
      | cons f fs ih =>
        cases xs with
        | nil => contradiction
        | cons a xs =>
          obtain ⟨⟨h,_⟩,t⟩ := good
          have picked : a.picked ⊆ u := h.1 ▸ Finset.subset_union_left
          have rest := Finset.Subset.trans (Placement.rest_subset h) sub
          have e : l.move a = r.move a := by
            simp only [l,r,Placement.move,Placement.pool,
              Finset.image_congr (eq.mono (Finset.Subset.trans picked sub)),
              Finset.image_congr (eq.mono rest)]
          rw [List.map_cons,List.map_cons,e,ih rest t]
    change l.translate _ _ _ _ _ = r.translate _ _ _ _ _
    unfold Placement.translate
    cases h : (align .hashBag closed fs p).finish ds with
    | none => rfl
    | some xs =>
      rw [domain,Option.map_some,Option.map_some,moves (Finset.Subset.refl p) (positions_iff.mp h).1]

/-- The second key is given on the intermediate slots, just as
for a second stage read independently. The direct key is its pullback
to the source. Equality of *all* translated proof words has exactly
one obstruction, a pair that swaps before it ties. -/
theorem compose_iff (p : Pool) (first : ℕ → α) (second : ℕ → β) :
    let a := plan p first
    let b := plan (a.pool p) second
    let last := second ∘ a.position
    (∀ closed fs ds,
      (a.translate .hashBag closed fs p ds).bind
        (b.translate .hashBag closed fs (a.pool p)) =
      (plan p last).translate .hashBag closed fs p ds) ↔ NoInversion p first last := by
  intro a b last
  have initial : Dense p a.position := plan_dense p first
  have mid : Dense (a.pool p) b.position := plan_dense _ second
  have endRank : Ranked p last a.position (b.position ∘ a.position) := by
    intro i hi j hj
    exact rank_initial (a.pool p) second _ (a.into hi) _ (a.into hj)
  have both : Dense p (b.position ∘ a.position) :=
    initial.comp (by simpa [Placement.pool, show a.extra = ∅ from rfl] using mid)
  have extra : (a.thenPlace b).extra = ∅ := by
    simp [Placement.thenPlace,Placement.pool,show a.extra = ∅ from rfl,show b.extra = ∅ from rfl]
  have shape : a.thenPlace b = ⟨b.position ∘ a.position,∅⟩ :=
    congrArg (Placement.mk _) extra
  have via (closed : Bool) (fs : List Field) (ds : Word) :
      (a.translate .hashBag closed fs p ds).bind
        (b.translate .hashBag closed fs (a.pool p)) =
      (Placement.mk (b.position ∘ a.position) ∅).translate .hashBag closed fs p ds := by
    have ok : a.Fits .hashBag closed p := initial.fits _
    rw [← Placement.translate_comp ok,shape]
  simp only [via]
  exact (addresses_iff both (plan_dense p last)).trans
    (direct_iff (rank_initial p first) endRank (rank_initial p last) both (plan_dense p last))

#print axioms compose_iff

/-- Swap before identifying the labels of two members. Both routes
still have two valid addresses, but they exchange the two witnesses.
Sorting by a constant at both stages keeps the first copy first. -/
theorem two_copies :
    let p : Pool := {0,1}
    let swap := plan p (fun i => 1 - i)
    let collapse := plan p (fun _ => 0)
    let ask (m : Placement) := m.translate .hashBag false [.member] p
    ask collapse [0] = some [0] ∧
    ((ask swap [0]).bind (ask collapse)) = some [1] ∧
    ((ask swap [1]).bind (ask collapse)) = some [0] ∧
    ((ask collapse [0]).bind (ask collapse)) = some [0] := by
  have p : positions {0,1} = [0,1] := by simp [positions, Finset.sort_insert]
  have asc : ordered (fun _ => (0 : ℕ)) (positions {0,1}) = [0,1] := by
    simp [ordered,p]
  have desc : ordered (fun i => 1 - i) (positions {0,1}) = [1,0] := by
    simp [ordered,p]
  dsimp only [plan]
  rw [asc,desc]
  obtain ⟨before,after⟩ := Placement.Bag.pair_reads
  have path0 := (positions_iff.mp before).2.symm
  have path1 := (positions_iff.mp after).2.symm
  simp [Finset.pair_comm] at path0 path1
  simp only [Placement.translate,before,after,Option.map_some]
  simp [Placement.pool,Placement.move,Reindex.bagPlacement,number,Finset.pair_comm,path0,path1]
  simp [Finset.pair_comm] at before after
  simp only [Placement.translate,before,after,Option.map_some,Option.some.injEq]
  simp [Placement.pool,Placement.move,number,path0,path1]

#print axioms two_copies

end StableOrder

end Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
