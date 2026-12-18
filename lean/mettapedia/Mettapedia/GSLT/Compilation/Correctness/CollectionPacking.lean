module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionReindexing

/-!
# The argument partition of a packed operation

An ordered application fixes the contribution of every argument. A
collection rule can admit many more partitions at the same endpoint.
A receipt of this particular match must select the image of each
argument, including repeated positions of a bag and any shared
positions of a set. Binder contents play no role in the argument
partition once their contributions have been identified.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Reindex Reindex.Contributions

variable {k : CollType} {p q w : Pool} {a : Split} {fs gs : List Field}
  {as bs : List Split} {slots order : List ℕ} {origin : ℕ → ℕ} {m : Placement}

theorem union (h : (allGroups k p).admits a) : a.picked ∪ a.rest = p := by
  cases k with
  | hashSet | hashBag => exact h.1
  | vec =>
    obtain ⟨i,_,rfl⟩ : ∃ i ≤ p.card, a = segment p i := h
    simp only [segment,← List.toFinset_append,List.take_append_drop,positions,Finset.sort_toFinset]

/-- At a closed application the later picks determine each remainder.
The proof also works for overlapping picks. -/
theorem closed_unique (h : Aligns k true fs p as) (g : Aligns k true gs q bs)
    (same : as.map Split.picked = bs.map Split.picked) : as = bs ∧ p = q := by
  induction fs generalizing as gs p q bs with
  | nil =>
    obtain ⟨rfl,z⟩ := h
    cases bs with
    | nil =>
      cases gs with
      | nil => exact ⟨rfl,(z rfl).trans (g.2 rfl).symm⟩
      | cons => contradiction
    | cons => simp at same
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      cases bs with
      | nil => simp at same
      | cons b bs =>
        cases gs with
        | nil => exact False.elim (List.cons_ne_nil _ _ g.1)
        | cons e gs =>
          simp only [List.map_cons,List.cons.injEq] at same
          obtain ⟨rfl,rest⟩ := ih h.2 g.2 same.2
          have head : a = b := by cases a; cases b; simp_all only
          exact ⟨by rw [head],(union h.1.1).symm.trans (by rw [head,union g.1.1])⟩

/-- Each contribution retains its origin before equal keys of a set
are identified. An argument erased by the unit contributes no slots. -/
def partition (m : Placement) (w : Pool) (origin : ℕ → ℕ) (slots : List ℕ) : List Pool :=
  slots.map fun x => (w.filter fun i => origin i = x).image m.position

def pieces (w : Pool) (origin : ℕ → ℕ) (slots : List ℕ) : List Split :=
  (visits slots.toFinset slots).map (expand w origin)

theorem picked (w : Pool) (origin : ℕ → ℕ) (m : Placement) (nd : slots.Nodup) :
    ((pieces w origin slots).map m.move).map Split.picked = partition m w origin slots := by
  induction slots with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp nd
    have outside : i ∉ xs.toFinset := by simpa using away
    simp only [pieces,List.toFinset_cons,visits,Finset.erase_insert outside,List.map_cons]
    rw [show (((visits xs.toFinset xs).map (expand w origin)).map m.move).map Split.picked =
        partition m w origin xs from ih tail]
    simp [partition,expand,over,Placement.move]

theorem ordered_fields (sorted : slots.Pairwise (· < ·)) :
    Aligns k true (slots.map fun _ => .group) slots.toFinset (visits slots.toFinset slots) := by
  cases k with
  | hashSet => exact visits_valid true (sorted.imp ne_of_lt) (by simp)
  | hashBag => exact visits_valid false (sorted.imp ne_of_lt) (by simp)
  | vec =>
    induction slots with
    | nil => simp [visits,Aligns]
    | cons x xs ih =>
      have away : x ∉ xs.toFinset := by
        simpa using (List.nodup_cons.mp (sorted.imp ne_of_lt)).1
      have eq : positions (insert x xs.toFinset) = x :: xs := by
        rw [← List.toFinset_cons]
        exact (List.toFinset_sort _ (sorted.imp ne_of_lt)).mpr (sorted.imp le_of_lt)
      rw [List.toFinset_cons,visits,Finset.erase_insert away,List.map_cons]
      refine ⟨⟨?_,by simp⟩,ih (List.pairwise_cons.mp sorted).2⟩
      exact ⟨1,by simp [Finset.card_insert_of_notMem away],by simp [segment,eq]⟩


/-- The receiving observation forgets intermediate remainders. -/
def receives (k : CollType) (fs : List Field) (p : Pool) (ds : Word) : Option (List Pool) :=
  ((align k true fs p).finish ds).map (List.map Split.picked)

/-- Unordered fields read masks in rank order. Ordered fields read
prefix lengths. Both start with the argument partition, independently
of the value that an enclosing rewrite returns. -/
def address (k : CollType) (m : Placement) (w : Pool) (origin : ℕ → ℕ)
    (slots order : List ℕ) (gs : List Field) : Word :=
  let chunks := pieces w origin slots
  match k with
  | .hashBag => write m false true order gs chunks
  | .hashSet => write m true true order gs chunks
  | .vec => vectorWord true gs (m.pool (over w origin slots.toFinset)) (chunks.map m.move)

variable {ds : Word}

theorem address_iff (sorted : slots.Pairwise (· < ·))
    (ord : Ordered w origin k)
    (ranks : k ≠ .vec → Order m (over w origin slots.toFinset) order)
    (fit : m.Fits k true (over w origin slots.toFinset)) :
    let source := pieces w origin slots
    let dest := source.map m.move
    let target := align k true gs (m.pool (over w origin slots.toFinset))
    target.finish (address k m w origin slots order gs) = some dest ↔
      List.Forall₂ (fun f a => f = .member → a.picked.card = 1) gs dest := by
  cases k with
  | hashBag => exact unordered_iff (s := false) (fit.complete rfl) (ranks (by decide)) fit (ordered_fields sorted)
  | hashSet => exact unordered_iff (s := true) (fit.complete rfl) (ranks (by decide)) fit (ordered_fields sorted)
  | vec => exact vector_iff (ord rfl) fit (ordered_fields sorted)

/-- The only word that carries all the arguments is the one emitted
from their contributions. It exists precisely when every required
single-member field has one receiving position. -/
theorem receives_iff (sorted : slots.Pairwise (· < ·))
    (ord : Ordered w origin k)
    (ranks : k ≠ .vec → Order m (over w origin slots.toFinset) order)
    (fit : m.Fits k true (over w origin slots.toFinset)) :
    receives k gs (m.pool (over w origin slots.toFinset)) ds = some (partition m w origin slots) ↔
      List.Forall₂ (fun f (group : Pool) => f = .member → group.card = 1) gs
        (partition m w origin slots) ∧ ds = address k m w origin slots order gs := by
  have spec := address_iff (gs := gs) sorted ord ranks fit
  have ready := fit.aligns (expanded ord (ordered_fields sorted))
  rw [← picked w origin m (sorted.imp ne_of_lt),List.forall₂_map_right_iff]
  unfold receives
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨received,checked,same⟩
    obtain ⟨valid,path⟩ := positions_iff.mp checked
    have eq := (closed_unique valid ready same).1
    rw [eq] at valid path
    have width := (roles_iff ready).mp valid
    exact ⟨width,path.trans (positions_iff.mp (spec.mpr width)).2.symm⟩
  · rintro ⟨width,rfl⟩
    exact ⟨_,spec.mpr width,rfl⟩

#print axioms closed_unique
#print axioms address_iff
#print axioms receives_iff

/-- Exactly one word carries the prescribed partition when every
required field has a single contribution. Arbitrary
group fields impose no such restriction. -/
theorem exists_unique_iff (sorted : slots.Pairwise (· < ·))
    (ord : Ordered w origin k)
    (ranks : k ≠ .vec → Order m (over w origin slots.toFinset) order)
    (fit : m.Fits k true (over w origin slots.toFinset)) :
    (∃! ds, receives k gs (m.pool (over w origin slots.toFinset)) ds =
      some (partition m w origin slots)) ↔
      List.Forall₂ (fun f (group : Pool) => f = .member → group.card = 1) gs
        (partition m w origin slots) := by
  constructor
  · rintro ⟨ds,h,_⟩
    exact ((receives_iff sorted ord ranks fit).mp h).1
  · intro valid
    exact ⟨_,(receives_iff sorted ord ranks fit).mpr ⟨valid,rfl⟩,
      fun _ h => ((receives_iff sorted ord ranks fit).mp h).2⟩

#print axioms exists_unique_iff

/-! ## How many alternatives the argument partition distinguishes -/

private theorem take_all (k : CollType) (p : Pool) :
    (allGroups k p).admits ⟨p,∅⟩ := by
  cases k with
  | hashBag | hashSet => simp [allGroups,groups,Split.covers]
  | vec =>
    refine ⟨p.card,le_rfl,?_⟩
    have size : (positions p).length = p.card := Finset.length_sort ..
    have tail : (positions p).drop p.card = [] := List.drop_eq_nil_of_le (le_of_eq size)
    rw [segment,tail,List.take_of_length_le (le_of_eq size),Finset.sort_toFinset]
    rfl

def completePair (a : Split) : List Split := [a,⟨a.rest,∅⟩]

theorem two_groups (k : CollType) (p : Pool) :
    plans k true [.group,.group] p = (splits k p).image completePair := by
  ext pairs
  rw [mem_plans,Finset.mem_image]
  constructor
  · intro ok
    match pairs with
    | [] => contradiction
    | [_] => exact False.elim ok.2
    | a :: b :: more =>
      obtain ⟨⟨first,_⟩,⟨second,_⟩,rfl,ends⟩ := ok
      refine ⟨a,(mem_splits ..).mpr first,?_⟩
      have empty := ends rfl
      have take := union second
      rw [empty,Finset.union_empty] at take
      cases b
      simp_all only [completePair]
  · rintro ⟨a,step,rfl⟩
    exact ⟨⟨(mem_splits ..).mp step,by simp⟩,⟨take_all _ _,by simp⟩,rfl,fun _ => rfl⟩

theorem splits_step (s : Bool) {i : ℕ} (away : i ∉ p) :
    (splits (kind s) (insert i p)).card = (splits (kind s) p).card * Split.choices s := by
  let pairs := splits (kind s) p ×ˢ Finset.range (Split.choices s)
  let send (u : Split × ℕ) := u.1.add i u.2
  have allowed (u : Split × ℕ) (h : u ∈ pairs) :=
    Split.added (cover ((mem_splits ..).mp (Finset.mem_product.mp h).1)) away
      (Finset.mem_range.mp (Finset.mem_product.mp h).2)
  have byKind {a : Split} {p : Pool} (h : a.covers s p) : a ∈ splits (kind s) p := by
    apply (mem_splits ..).mpr
    cases s <;> exact h
  have eq : splits (kind s) (insert i p) = pairs.image send := by
    ext a
    rw [Finset.mem_image]
    constructor
    · intro h
      obtain ⟨rest,hi,same⟩ := Split.kept (cover ((mem_splits ..).mp h)) away
      exact ⟨(a.drop i,a.action i),Finset.mem_product.mpr ⟨byKind rest,Finset.mem_range.mpr hi⟩,same⟩
    · rintro ⟨u,h,rfl⟩
      exact byKind (allowed u h).1
  have inj : Set.InjOn send (↑pairs : Set (Split × ℕ)) := by
    intro x hx y hy same
    exact Prod.ext ((allowed x hx).2.2.symm.trans ((congrArg (fun a => a.drop i) same).trans
      (allowed y hy).2.2)) ((allowed x hx).2.1.symm.trans ((congrArg (fun a => a.action i) same).trans
        (allowed y hy).2.1))
  rw [eq,Finset.card_image_of_injOn inj]
  simp [pairs]

theorem unordered_count (s : Bool) (p : Pool) :
    (splits (kind s) p).card = Split.choices s ^ p.card := by
  induction p using Finset.induction_on with
  | empty => cases s <;> decide +kernel
  | @insert i p fresh ih => rw [splits_step s fresh,Finset.card_insert_of_notMem fresh,pow_succ,ih]

theorem vector_count (p : Pool) : (splits .vec p).card = p.card + 1 := by
  have inj : Set.InjOn (segment p) (↑(Finset.range (p.card + 1)) : Set ℕ) := by
    intro i hi j hj eq
    have size := congrArg (fun a : Split => a.picked.card) eq
    exact (segment_size (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm.trans
      (size.trans (segment_size (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  rw [splits,Finset.card_image_of_injOn inj,Finset.card_range]

/-- Number of syntactically valid local addresses of two arbitrary
groups. Other conditions of a rule can exclude particular addresses. -/
theorem binary_count (k : CollType) (p : Pool) :
    (layer k true [.group,.group] p).paths.card =
      match k with
      | .vec => p.card + 1
      | .hashBag => 2 ^ p.card
      | .hashSet => 3 ^ p.card := by
  rw [Menu.count]
  change (plans k true [.group,.group] p).card = _
  have unique : Function.Injective completePair := by
    intro x y same
    exact (List.cons.inj same).1
  rw [two_groups,Finset.card_image_of_injective _ unique]
  cases k with
  | vec => exact vector_count p
  | hashBag => exact unordered_count false p
  | hashSet => exact unordered_count true p

#print axioms binary_count

/-- Four choices behind a constant answer. Splitting
the two copies between the arguments and giving both to the right
are both legal. Only the former preserves the original two uses. -/
theorem two_copies :
    let fs := [Field.group,.group]
    let p : Pool := {0,1}
    let read := receives .hashBag fs p
    (layer .hashBag true fs p).paths.card = 4 ∧
    read [1,0,1] = some [{0},{1}] ∧
    read [0,1,1] = some [{1},{0}] ∧
    read [0,0,1,1] = some [∅,{0,1}] ∧
    read [1,1] = some [{0,1},∅] ∧ read [1,0,0] = none := by
  dsimp only
  rw [binary_count]
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  have empty : positions ∅ = [] := by simp [positions]
  simp [receives,Search.finish,align,Search.cons,Search.followedBy,Search.stop,atField,field,
    allGroups,groups,assign,first_two,single,empty,Split.choices,Split.add,guard]

#print axioms two_copies

/-- Reindex an already packed application. Later changes of rank apply
to the contributions selected at each port. -/
theorem later {n : Placement} {es : Word}
    (valid : n.Fits k true (m.pool (over w origin slots.toFinset)))
    (read : receives k gs (m.pool (over w origin slots.toFinset)) ds =
      some (partition m w origin slots))
    (move : n.translate k true gs (m.pool (over w origin slots.toFinset)) ds = some es) :
    receives k gs ((m.thenPlace n).pool (over w origin slots.toFinset)) es =
      some (partition (m.thenPlace n) w origin slots) := by
  obtain ⟨parts,checked,selected⟩ := Option.map_eq_some_iff.mp read
  have act := valid.read_image checked move
  have eq := congrArg (List.map fun t : Pool => t.image n.position) selected
  simp only [partition,List.map_map,Function.comp_def,Finset.image_image] at eq
  rw [receives,Placement.pool_comp,act,Option.map_some]
  simpa only [partition,Placement.move,Placement.thenPlace,List.map_map,Function.comp_def,
    Option.some.injEq] using eq

/-- At fixed argument roles the direct address for the composite
agrees with recoding the matched word. This uses the given placement
of each copy at both stages. -/
theorem compose {n : Placement} (sorted : slots.Pairwise (· < ·))
    (ord : Ordered w origin k)
    (ranks : k ≠ .vec → Order (m.thenPlace n) (over w origin slots.toFinset) order)
    (fit : m.Fits k true (over w origin slots.toFinset))
    (valid : n.Fits k true (m.pool (over w origin slots.toFinset)))
    (read : receives k gs (m.pool (over w origin slots.toFinset)) ds =
      some (partition m w origin slots)) :
    n.translate k true gs (m.pool (over w origin slots.toFinset)) ds =
      some (address k (m.thenPlace n) w origin slots order gs) := by
  obtain ⟨parts,checked,_⟩ := Option.map_eq_some_iff.mp read
  have move : n.translate k true gs (m.pool (over w origin slots.toFinset)) ds =
      some ((align k true gs (n.pool (m.pool (over w origin slots.toFinset)))).path
        (parts.map n.move)) := by rw [Placement.translate,checked]; rfl
  have arrival := later valid read move
  exact move.trans (congrArg some ((receives_iff sorted ord ranks (fit.comp valid)).mp arrival).2)

/-- A different legal word cannot turn into the specified image in
a bag or vector. Sets can identify positions. -/
theorem reflects {n : Placement} {es : Word} {other : List Split} (linear : k ≠ .hashSet)
    (valid : n.Fits k true (m.pool (over w origin slots.toFinset)))
    (read : receives k gs (m.pool (over w origin slots.toFinset)) ds =
      some (partition m w origin slots))
    (alt : (align k true gs (m.pool (over w origin slots.toFinset))).finish es = some other) :
    n.translate k true gs (m.pool (over w origin slots.toFinset)) es =
      n.translate k true gs (m.pool (over w origin slots.toFinset)) ds ↔ es = ds := by
  obtain ⟨_,checked,_⟩ := Option.map_eq_some_iff.mp read
  exact valid.faithful linear alt checked

#print axioms later
#print axioms compose
#print axioms reflects

/-- Both assignments to two initially distinct set members coalesce
when the members coincide. The first field retains the common member
for the second. Its address differs from that of a bag with two copies. -/
theorem shared_image :
    let fs := [Field.group,.group]
    let p : Pool := {0,1}
    let join : Placement := ⟨fun _ => 0,∅⟩
    let send := join.translate .hashSet true fs p
    (layer .hashSet true fs p).paths.card = 9 ∧
    receives .hashSet fs p [1,0,1] = some [{0},{1}] ∧
    receives .hashSet fs p [0,1,1] = some [{1},{0}] ∧
    send [1,0,1] = some [2,1] ∧ send [0,1,1] = some [2,1] ∧
    receives .hashSet fs {0} [2,1] = some [{0},{0}] := by
  dsimp only
  rw [binary_count]
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  simp [receives,Search.finish,align,Search.cons,Search.followedBy,Search.stop,atField,field,
    allGroups,groups,assign,first_two,single,Split.choices,Split.add,guard,
    Placement.translate,Placement.move,Placement.pool,Split.action]

#print axioms shared_image

end Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing
