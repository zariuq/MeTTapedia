module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.List.Nodup
public import Mettapedia.OSLF.MeTTaIL.Syntax.Surface

/-!
# Addresses of nested collection selections

Number positions in canonical order, including distinct occurrences
of equal bag members. A field takes either a single position or a
group. A set can share a position with the remainder. The next menu
depends on the actual remainder, and a nested match can depend on
the selected terms. Only a genuine choice contributes a digit.

These addresses classify position selections at fixed carriers and
places. A match still has to satisfy scoping, repeated variables,
premises and formation. These conditions can distinguish selections
with identical printed values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)

abbrev Word := List ℕ

/-- A choice tree whose successful paths are prefix free. -/
structure Search (α : Type) where
  admits : α → Prop
  path : α → Word
  select : Word → Option (α × Word)
  exact_path : ∀ a ds tail, select ds = some (a,tail) ↔ admits a ∧ ds = path a ++ tail

namespace Search

variable {α β : Type}

theorem unique (s : Search α) {a b : α} (ha : s.admits a) (hb : s.admits b)
    {u v : Word} (eq : s.path a ++ u = s.path b ++ v) : a = b ∧ u = v := by
  have x := (s.exact_path a _ u).mpr ⟨ha,rfl⟩
  rw [eq,(s.exact_path b _ v).mpr ⟨hb,rfl⟩] at x
  exact Prod.mk.inj (Option.some.inj x.symm)

/-- Read the outer selection before producing the inner problem. -/
def followedBy (s : Search α) (next : α → Search β) : Search (α × β) where
  admits ab := s.admits ab.1 ∧ (next ab.1).admits ab.2
  path ab := s.path ab.1 ++ (next ab.1).path ab.2
  select ds := do
    let (a,ds) ← s.select ds
    let (b,tail) ← (next a).select ds
    return ((a,b),tail)
  exact_path := by
    rintro ⟨a,b⟩ ds tail
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,List.append_assoc]
    constructor
    · rintro ⟨⟨a,ns⟩,h,⟨b,t⟩,k,⟨rfl,rfl⟩,rfl⟩
      obtain ⟨ha,eq⟩ := (s.exact_path ..).mp h
      obtain ⟨hb,eq'⟩ := ((next _).exact_path ..).mp k
      exact ⟨⟨ha,hb⟩, eq.trans (congrArg (s.path a ++ ·) eq')⟩
    · rintro ⟨⟨ha,hb⟩,rfl⟩
      exact ⟨(a,_),(s.exact_path ..).mpr ⟨ha,rfl⟩,(b,tail),
        ((next a).exact_path ..).mpr ⟨hb,rfl⟩,⟨rfl,rfl⟩,rfl⟩

/-- Discharge a semantic constraint on a selection without changing
the identities of any surviving choices. -/
def restrict (s : Search α) (p : α → Prop) [DecidablePred p] : Search α where
  admits a := s.admits a ∧ p a
  path := s.path
  select ds := (s.select ds).filter (fun x => decide (p x.1))
  exact_path a ds tail := by
    simp [Option.filter_eq_some_iff,s.exact_path,and_assoc,and_comm]

def finish (s : Search α) (ds : Word) : Option α := do
  let (a,[]) ← s.select ds | none
  return a

theorem finish_iff (s : Search α) (ds : Word) (a : α) :
    s.finish ds = some a ↔ s.admits a ∧ ds = s.path a := by
  unfold finish
  cases h : s.select ds with
  | none => simpa [h] using s.exact_path a ds []
  | some p =>
    obtain ⟨b,tail⟩ := p
    have e := s.exact_path a ds []
    cases tail <;> simpa [h] using e

def index (n : ℕ) : Search ℕ where
  admits i := i < n
  path i := if n = 1 then [] else [i]
  select ds :=
    if n = 1 then some (0,ds) else
    match ds with
    | [] => none
    | i :: tail => if i < n then some (i,tail) else none
  exact_path i ds tail := by
    by_cases h : n = 1
    · simp [h, Nat.lt_one_iff, eq_comm]
    · cases ds with
      | nil => simp [h]
      | cons j ds =>
        by_cases k : j < n
        · simp [h,k]
          grind
        · simp [h,k]
          grind

variable [DecidableEq α]

def listed (xs : List α) (nd : xs.Nodup) : Search α where
  admits a := a ∈ xs
  path a := (index xs.length).path (xs.idxOf a)
  select ds := do
    let (i,tail) ← (index xs.length).select ds
    let x ← xs[i]?
    return (x,tail)
  exact_path a ds rest := by
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i,tail⟩,found,x,hit,rfl,rfl⟩
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hit
      have e : xs.idxOf xs[i] = i := nd.idxOf_getElem _ hi
      exact ⟨List.getElem_mem hi, by rw [e]; exact ((index xs.length).exact_path ..).mp found |>.2⟩
    · rintro ⟨hit,rfl⟩
      exact ⟨(xs.idxOf a,rest),((index xs.length).exact_path ..).mpr
        ⟨List.idxOf_lt_length_iff.mpr hit,rfl⟩,a,List.getElem?_idxOf hit,rfl,rfl⟩

/-- Keep the old indices of a list of common choices. The last
branch explores exactly the complement inside the full search. -/
def prioritize (s : Search α) (xs : List α) (nd : xs.Nodup)
    (allowed : ∀ a ∈ xs, s.admits a) : Search α where
  admits := s.admits
  path a := (index (xs.length + 1)).path (xs.idxOf a) ++ if a ∈ xs then [] else s.path a
  select ds := do
    let (i,ns) ← (index (xs.length + 1)).select ds
    match xs[i]? with
    | some a => return (a,ns)
    | none => (s.restrict (· ∉ xs)).select ns
  exact_path a ds rest := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, List.append_assoc]
    constructor
    · rintro ⟨⟨i,tail⟩,head,next⟩
      have ⟨hi,word⟩ := ((index (xs.length + 1)).exact_path ..).mp head
      change i < xs.length + 1 at hi
      dsimp only at next
      cases h : xs[i]? with
      | some x =>
        rw [h] at next
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj next)
        obtain ⟨inRange,rfl⟩ := List.getElem?_eq_some_iff.mp h
        have mem := List.getElem_mem inRange
        exact ⟨allowed _ mem,by rw [nd.idxOf_getElem _ inRange, ite_eq_left mem, List.nil_append,word]⟩
      | none =>
        rw [h] at next
        have outside := List.getElem?_eq_none_iff.mp h
        obtain ⟨⟨ok,absent⟩,tailEq⟩ := ((s.restrict (· ∉ xs)).exact_path ..).mp next
        have same : xs.idxOf a = i := (List.idxOf_eq_length_iff.mpr absent).trans (by omega)
        exact ⟨ok,by rw [word,same,ite_eq_right absent,tailEq];rfl⟩
    · rintro ⟨ok,rfl⟩
      have bound : xs.idxOf a < xs.length + 1 := Nat.lt_succ_of_le List.idxOf_le_length
      refine ⟨(xs.idxOf a,_),((index (xs.length+1)).exact_path ..).mpr ⟨bound,rfl⟩,?_⟩
      dsimp only
      split
      · rename_i x h
        obtain ⟨i,rfl⟩ := List.getElem?_eq_some_iff.mp h
        have mem := List.idxOf_lt_length_iff.mp i
        rw [ite_eq_left mem,List.getElem_idxOf i]
        rfl
      · rename_i h
        have absent : a ∉ xs := fun mem => by rw [List.getElem?_idxOf mem] at h; contradiction
        rw [ite_eq_right absent]
        exact ((s.restrict (· ∉ xs)).exact_path ..).mpr ⟨⟨ok,absent⟩,rfl⟩

end Search

abbrev Pool := Finset ℕ

/-- Two sets of positions relative to a fixed outer collection.
The selected and remaining positions both keep the original order. -/
structure Split where
  picked : Pool
  rest : Pool
  deriving DecidableEq

namespace Split

def covers (shared : Bool) (pool : Pool) (a : Split) : Prop :=
  a.picked ∪ a.rest = pool ∧ (shared = true ∨ Disjoint a.picked a.rest)

def action (a : Split) (x : ℕ) : ℕ :=
  if x ∈ a.picked then if x ∈ a.rest then 2 else 1 else 0

def drop (a : Split) (x : ℕ) : Split := ⟨a.picked.erase x,a.rest.erase x⟩

def add (a : Split) (x i : ℕ) : Split :=
  ⟨if i = 0 then a.picked else insert x a.picked, if i = 1 then a.rest else insert x a.rest⟩

def choices (shared : Bool) : ℕ := if shared then 3 else 2

variable {a : Split} {p : Pool} {x i y : ℕ} {shared : Bool}

theorem fresh (h : covers shared p a) (away : x ∉ p) :
    x ∉ a.picked ∧ x ∉ a.rest := by
  rw [← h.1,Finset.mem_union,not_or] at away
  exact away

theorem kept (h : covers shared (insert x p) a) (away : x ∉ p) :
    covers shared p (a.drop x) ∧ a.action x < choices shared ∧
      (a.drop x).add x (a.action x) = a := by
  have inside : x ∈ a.picked ∨ x ∈ a.rest := Finset.mem_union.mp (h.1.symm ▸ Finset.mem_insert_self x p)
  refine ⟨⟨?_,?_⟩,?_⟩
  · ext y
    have old := (Finset.ext_iff.mp h.1 y)
    simp only [drop,Finset.mem_union,Finset.mem_erase,Finset.mem_insert] at old ⊢
    grind
  · exact h.2.imp_right fun disjoint =>
      disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  · rcases a with ⟨left,right⟩
    change x ∈ left ∨ x ∈ right at inside
    by_cases hl : x ∈ left
    · by_cases hr : x ∈ right
      · have allow := h.2.resolve_right fun apart => Finset.disjoint_left.mp apart hl hr
        simp [action,drop,add,hl,hr,choices,allow]
      · cases shared <;> simp [action,drop,add,hl,hr,choices]
    · have hr := inside.resolve_left hl
      cases shared <;> simp [action,drop,add,hl,hr,choices]

theorem added (h : covers shared p a) (away : x ∉ p) (hi : i < choices shared) :
    covers shared (insert x p) (a.add x i) ∧ (a.add x i).action x = i ∧
    (a.add x i).drop x = a := by
  obtain ⟨l,r⟩ := fresh h away
  obtain ⟨union,disj⟩ := h
  have values : i = 0 ∨ i = 1 ∨ (i = 2 ∧ shared = true) := by
    cases shared <;> simp [choices] at hi ⊢ <;> omega
  rcases a with ⟨ps,rs⟩
  dsimp only at l r union disj
  rcases values with rfl | rfl | ⟨rfl,rfl⟩ <;>
    simp [covers,add,drop,action,l,r,union,disj,Finset.disjoint_insert_left,
      Finset.disjoint_insert_right,Finset.union_insert,Finset.insert_union]

theorem action_drop (ne : y ≠ x) (a : Split) : (a.drop x).action y = a.action y := by
  simp [action,drop,ne]

end Split

/-- One decision per currently live occurrence. A bag partitions
its occurrences. A set permits an occurrence on both sides. -/
def assign (shared : Bool) : List ℕ → Word → Option (Split × Word)
  | [], ds => some (⟨∅,∅⟩,ds)
  | _ :: _, [] => none
  | x :: xs, i :: ds => do
    guard (i < Split.choices shared)
    let (a,tail) ← assign shared xs ds
    return (a.add x i,tail)

theorem assign_iff {shared : Bool} {xs : List ℕ} (nd : xs.Nodup)
    {ds tail : Word} {a : Split} :
    assign shared xs ds = some (a,tail) ↔
      a.covers shared xs.toFinset ∧ ds = xs.map a.action ++ tail := by
  induction xs generalizing ds a with
  | nil =>
    rcases a with ⟨l,r⟩
    simp [assign,Split.covers,eq_comm]
    grind
  | cons x xs ih =>
    obtain ⟨new,unique⟩ := List.nodup_cons.mp nd
    have away : x ∉ xs.toFinset := by simpa
    cases ds with
    | nil => simp [assign]
    | cons i ds =>
      simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,List.toFinset_cons,List.map_cons,List.cons_append,List.cons.injEq,guard]
      constructor
      · rintro ⟨_,accepted,⟨b,rest⟩,found,rfl,rfl⟩
        have hi : i < Split.choices shared := by split at accepted <;> simp_all
        obtain ⟨ok,rfl⟩ := (ih unique).mp found
        obtain ⟨valid,letter,drop⟩ := Split.added ok away hi
        refine ⟨valid,letter.symm,congrArg (· ++ rest) (List.map_congr_left ?_)⟩
        intro y h
        have other := ne_of_mem_of_not_mem h new
        exact (congrArg (fun c : Split => c.action y) drop.symm).trans (Split.action_drop other _)
      · rintro ⟨ok,rfl,rfl⟩
        obtain ⟨valid,hi,same⟩ := Split.kept ok away
        have suffix : xs.map (a.drop x).action = xs.map a.action :=
          List.map_congr_left fun _ h => Split.action_drop (ne_of_mem_of_not_mem h new) _
        exact ⟨(),by simp [hi],(a.drop x,tail),(ih unique).mpr ⟨valid,by rw [suffix]⟩,same,rfl⟩

abbrev positions (p : Pool) := p.sort (· ≤ ·)

def groups (shared : Bool) (p : Pool) : Search Split where
  admits a := a.covers shared p
  path a := (positions p).map a.action
  select := assign shared (positions p)
  exact_path _ _ _ := by
    rw [assign_iff (Finset.sort_nodup _ _)]
    simp [positions]

/-- A vector can split only after an initial segment. -/
def segment (p : Pool) (i : ℕ) : Split :=
  ⟨((positions p).take i).toFinset, ((positions p).drop i).toFinset⟩

theorem segment_size {p : Pool} {i : ℕ} (bound : i ≤ p.card) :
    (segment p i).picked.card = i := by
  have nd := (Finset.sort_nodup p (· ≤ ·)).sublist (List.take_sublist i _)
  rw [segment, List.toFinset_card_of_nodup nd,List.length_take,Finset.length_sort,min_eq_left bound]

def segments (p : Pool) : Search Split where
  admits a := ∃ i ≤ p.card, a = segment p i
  path a := (Search.index (p.card + 1)).path a.picked.card
  select ds := do
    let (i,tail) ← (Search.index (p.card + 1)).select ds
    return (segment p i,tail)
  exact_path a ds rest := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i,tail⟩,hi,rfl,rfl⟩
      obtain ⟨bound,same⟩ := ((Search.index _).exact_path ..).mp hi
      have le : i ≤ p.card := Nat.le_of_lt_succ bound
      exact ⟨⟨i,le,rfl⟩, by rw [segment_size le]; exact same⟩
    · rintro ⟨⟨i,le,rfl⟩,rfl⟩
      exact ⟨(i,rest),((Search.index _).exact_path ..).mpr ⟨Nat.lt_succ_of_le le,by rw [segment_size le]⟩,rfl,rfl⟩

def allGroups (k : CollType) (p : Pool) : Search Split :=
  match k with
  | .vec => segments p
  | .hashBag => groups false p
  | .hashSet => groups true p

def points (shared : Bool) (p : Pool) (x : ℕ) : List Split :=
  ⟨{x},p.erase x⟩ :: if shared then [⟨{x},p⟩] else []

private theorem points_iff {p : Pool} {x : ℕ} {a : Split} {shared : Bool} :
    a ∈ points shared p x ↔
      a.picked = {x} ∧ (a.rest = p.erase x ∨ shared = true ∧ a.rest = p) := by
  cases a
  cases shared <;> simp [points]
  grind

private theorem points_nodup (shared : Bool) (p : Pool) :
    ((positions p).flatMap (points shared p)).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro x mem
    have inside : x ∈ p := by simpa [positions] using mem
    have smaller : p.erase x ≠ p := fun eq => (Finset.notMem_erase x p) (eq.symm ▸ inside)
    cases shared <;> simp [points,smaller]
  · apply (Finset.sort_nodup p (· ≤ ·)).imp
    intro x y ne a hx hy
    exact ne (Finset.singleton_inj.mp ((points_iff.mp hx).1.symm.trans (points_iff.mp hy).1))

private theorem points_cover {p : Pool} {shared : Bool} {a : Split} :
    a ∈ (positions p).flatMap (points shared p) ↔
      a.covers shared p ∧ a.picked.card = 1 := by
  simp only [List.mem_flatMap,points_iff,positions,Finset.mem_sort]
  rcases a with ⟨picked,rest⟩
  constructor
  · rintro ⟨x,h,rfl,rfl | ⟨rfl,rfl⟩⟩ <;> simp [Split.covers,h]
  · rintro ⟨⟨union,disj⟩,one⟩
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp one
    dsimp only at union disj
    subst p
    refine ⟨x,by simp,rfl,?_⟩
    by_cases h : x ∈ rest
    · exact .inr ⟨disj.resolve_right (by simp [h]),by simp [h]⟩
    · left
      ext y
      simp
      grind

/-- Single-member choices retain the input order. For a set,
each position offers consumption first and retention second. -/
def singles (k : CollType) (p : Pool) : List Split :=
  match k with
  | .vec => if p.card = 0 then [] else [segment p 1]
  | .hashBag => (positions p).flatMap (points false p)
  | .hashSet => (positions p).flatMap (points true p)

theorem singles_nodup (k : CollType) (p : Pool) : (singles k p).Nodup := by
  cases k with
  | vec => simp [singles]; split <;> simp
  | hashBag => exact points_nodup false p
  | hashSet => exact points_nodup true p

theorem mem_singles {k : CollType} {p : Pool} {a : Split} :
    a ∈ singles k p ↔ (allGroups k p).admits a ∧ a.picked.card = 1 := by
  cases k with
  | hashBag => exact points_cover (shared := false) (p := p) (a := a)
  | hashSet => exact points_cover (shared := true) (p := p) (a := a)
  | vec =>
    change a ∈ (if p.card = 0 then [] else [segment p 1]) ↔
      (∃ i ≤ p.card, a = segment p i) ∧ a.picked.card = 1
    constructor
    · intro h
      split at h
      · contradiction
      · rename_i ne
        obtain rfl := List.mem_singleton.mp h
        have le : 1 ≤ p.card := by omega
        exact ⟨⟨1,le,rfl⟩,segment_size le⟩
    · rintro ⟨⟨i,le,rfl⟩,h⟩
      obtain rfl : i = 1 := (segment_size le).symm.trans h
      simp [show p.card ≠ 0 by omega]

/-- A single member, an arbitrary group, or another carrier whose
unit or singleton laws can expose either. -/
inductive Field where
  | member
  | group
  | nested
  deriving DecidableEq

def field (k : CollType) (p : Pool) : Field → Search Split
  | .member => Search.listed (singles k p) (singles_nodup k p)
  | .group => allGroups k p
  | .nested =>
    if (singles k p).length > 1 then
      (allGroups k p).prioritize (singles k p) (singles_nodup k p) (fun _ h => (mem_singles.mp h).1)
    else allGroups k p

theorem field_iff (k : CollType) (p : Pool) (a : Split) (f : Field) :
    (field k p f).admits a ↔ (allGroups k p).admits a ∧ (f = .member → a.picked.card = 1) := by
  cases f with
  | member => simpa [field,Search.listed] using (mem_singles (k := k) (p := p) (a := a))
  | group => simp [field]
  | nested =>
    simp [field]
    split <;> rfl

theorem conserve {k : CollType} {p : Pool} {a : Split}
    (linear : k ≠ .hashSet) (h : (allGroups k p).admits a) :
    a.picked.card + a.rest.card = p.card := by
  cases k with
  | hashSet => contradiction
  | hashBag =>
    have c : a.covers false p := h
    exact (Finset.card_union_of_disjoint (c.2.resolve_left (by decide))).symm.trans (congrArg Finset.card c.1)
  | vec =>
    obtain ⟨i,le,rfl⟩ : ∃ i ≤ p.card, a = segment p i := h
    have nd := (Finset.sort_nodup p (· ≤ ·)).sublist (List.drop_sublist i _)
    rw [segment_size le]
    change i + ((positions p).drop i).toFinset.card = _
    rw [List.toFinset_card_of_nodup nd,List.length_drop,Finset.length_sort,Nat.add_sub_of_le le]

/-- Without a remainder, when every later field must take one
member, its length determines the current field's width. -/
theorem forced {k : CollType} {p : Pool} {a : Split} {later : ℕ} (linear : k ≠ .hashSet)
    (room : p.card = later + 1) (used : a.rest.card = later) :
    (field k p .nested).admits a ↔ (field k p .member).admits a := by
  simp only [field_iff]
  exact ⟨fun h => ⟨h.1,fun _ => by have eq := conserve linear h.1; omega⟩,
    fun h => ⟨h.1,fun e => nomatch e⟩⟩

#print axioms forced

namespace Search

variable {α : Type}

def stop (ok : Prop) [Decidable ok] : Search (List α) where
  admits as := as = [] ∧ ok
  path _ := []
  select ds := if ok then some ([],ds) else none
  exact_path as ds rest := by by_cases h : ok <;> simp [h,eq_comm]

def cons (s : Search α) (next : α → Search (List α)) : Search (List α) where
  admits
    | [] => False
    | a :: as => s.admits a ∧ (next a).admits as
  path
    | [] => []
    | a :: as => s.path a ++ (next a).path as
  select ds := do
    let ((a,as),rest) ← (s.followedBy next).select ds
    return (a :: as,rest)
  exact_path a ds rest := by
    cases a with
    | nil =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
      simp
    | cons h t =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
        List.cons.injEq]
      constructor
      · rintro ⟨⟨⟨x,xs⟩,tail⟩,found,⟨rfl,rfl⟩,rfl⟩
        exact ((s.followedBy next).exact_path ..).mp found
      · intro hit
        exact ⟨((h,t),rest),((s.followedBy next).exact_path ..).mpr hit,⟨rfl,rfl⟩,rfl⟩

end Search

/-- A semantic alignment. Fields share the remainder successively.
Only a declared rest parameter can absorb unused positions. -/
def Aligns (k : CollType) (closed : Bool) : List Field → Pool → List Split → Prop
  | [], p, as => as = [] ∧ (closed = true → p = ∅)
  | _ :: _, _, [] => False
  | f :: fs,p,a :: as =>
    ((allGroups k p).admits a ∧ (f = .member → a.picked.card = 1)) ∧ Aligns k closed fs a.rest as

theorem rigid_tail {k : CollType} {p : Pool} {fs : List Field} {as : List Split}
    (linear : k ≠ .hashSet) (rigid : ∀ f ∈ fs, f = .member)
    (ok : Aligns k true fs p as) : p.card = fs.length := by
  induction fs generalizing p as with
  | nil => simp [Aligns] at ok; simp [ok.2]
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      obtain ⟨⟨h,one⟩,tail⟩ := ok
      rw [← conserve linear h,one (rigid f List.mem_cons_self),
        ih (fun g hg => rigid g (List.mem_cons_of_mem _ hg)) tail, List.length_cons,Nat.add_comm]

/-- At the last variable-width position of a closed linear match,
a forced singleton uses only the single-member menu. -/
def atField (k : CollType) (closed : Bool) (p : Pool) (f : Field) (fs : List Field) : Field :=
  if f = .nested ∧ k ≠ .hashSet ∧ closed = true ∧ p.card = fs.length + 1 ∧
     (∀ g ∈ fs, g = .member) then .member else f

def align (k : CollType) (closed : Bool) : List Field → Pool → Search (List Split)
  | [],p => Search.stop (closed = true → p = ∅)
  | f :: fs,p => (field k p (atField k closed p f fs)).cons (fun a => align k closed fs a.rest)

theorem align_iff (k : CollType) (closed : Bool) (fs : List Field) (p : Pool) (as : List Split) :
    (align k closed fs p).admits as ↔ Aligns k closed fs p as := by
  induction fs generalizing p as with
  | nil => rfl
  | cons f fs ih =>
    cases as with
    | nil => exact Iff.rfl
    | cons a as =>
      change ((field k p (atField k closed p f fs)).admits a ∧ (align k closed fs a.rest).admits as) ↔ _
      rw [ih, Aligns, ← field_iff]
      refine and_congr_left fun tail => ?_
      unfold atField
      split
      · rename_i h
        obtain ⟨rfl,linear,rfl,room,rigid⟩ := h
        exact (forced linear room (rigid_tail linear rigid tail)).symm
      · rfl

theorem positions_iff {k : CollType} {closed : Bool} {fs : List Field} {p : Pool} {as : List Split} {ds : Word} :
    (align k closed fs p).finish ds = some as ↔
      Aligns k closed fs p as ∧ ds = (align k closed fs p).path as := by
  rw [Search.finish_iff,align_iff]

#print axioms positions_iff

/-- Enumerate by partitions, covers and prefix lengths independently
of the addresses. -/
def splits (k : CollType) (p : Pool) : Finset Split :=
  match k with
  | .vec => (Finset.range (p.card + 1)).image (segment p)
  | .hashBag => ((p.powerset ×ˢ p.powerset).filter (fun q => q.1 ∪ q.2 = p ∧ Disjoint q.1 q.2)).image
      (fun q => ⟨q.1,q.2⟩)
  | .hashSet => ((p.powerset ×ˢ p.powerset).filter (fun q => q.1 ∪ q.2 = p)).image
      (fun q => ⟨q.1,q.2⟩)

theorem mem_splits (k : CollType) (p : Pool) (a : Split) :
    a ∈ splits k p ↔ (allGroups k p).admits a := by
  rcases a with ⟨u,v⟩
  cases k with
  | vec =>
    simp [splits,allGroups,segments,Nat.lt_succ_iff,eq_comm]
  | hashBag =>
    simp [splits,allGroups,groups,Split.covers]
    grind
  | hashSet =>
    simp [splits,allGroups,groups,Split.covers]
    grind

def plans (k : CollType) (closed : Bool) : List Field → Pool → Finset (List Split)
  | [],p => if closed = true → p = ∅ then {[]} else ∅
  | f :: fs,p =>
    ((splits k p).filter (fun a => f = .member → a.picked.card = 1)).biUnion fun a =>
      (plans k closed fs a.rest).image (a :: ·)

theorem mem_plans (k : CollType) (closed : Bool) (fs : List Field) (p : Pool) (as : List Split) :
    as ∈ plans k closed fs p ↔ Aligns k closed fs p as := by
  induction fs generalizing p as with
  | nil => cases closed <;> by_cases h : p = ∅ <;> simp [plans,Aligns,h]
  | cons f fs ih =>
    cases as <;> simp [plans,Aligns,mem_splits,ih]

/-- A finite family of choices, independently enumerated and addressed. -/
structure Menu (α : Type) [DecidableEq α] extends Search α where
  choices : Finset α
  mem : ∀ a, a ∈ choices ↔ admits a

def layer (k : CollType) (closed : Bool) (fs : List Field) (p : Pool) : Menu (List Split) where
  toSearch := align k closed fs p
  choices := plans k closed fs p
  mem _ := (mem_plans ..).trans (align_iff ..).symm

namespace Menu

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The selected positions determine which nested members to inspect. -/
def descend (m : Menu α) (next : α → Menu β) : Menu (α × β) where
  toSearch := m.toSearch.followedBy (fun a => (next a).toSearch)
  choices := m.choices.biUnion fun a => (next a).choices.image (a,·)
  mem := by
    rintro ⟨a,b⟩
    simp [Search.followedBy,Menu.mem]

def whereValid (m : Menu α) (test : α → Prop) [DecidablePred test] : Menu α where
  toSearch := m.toSearch.restrict test
  choices := m.choices.filter test
  mem a := by simp [Search.restrict, m.mem]

theorem decode_iff (m : Menu α) (ds : Word) (a : α) :
    m.toSearch.finish ds = some a ↔ a ∈ m.choices ∧ ds = m.path a := by
  rw [Search.finish_iff,m.mem]

def paths (m : Menu α) : Finset Word := m.choices.image m.path

theorem mem_paths (m : Menu α) (ds : Word) :
    ds ∈ m.paths ↔ ∃ a, m.toSearch.finish ds = some a := by
  simp only [paths,Finset.mem_image,decode_iff]
  exact exists_congr fun _ => and_congr_right (fun _ => eq_comm)

theorem count (m : Menu α) : m.paths.card = m.choices.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb eq
  exact (m.unique ((m.mem _).mp ha) ((m.mem _).mp hb)
    (congrArg (· ++ ([] : Word)) eq)).1

theorem nested_count (m : Menu α) (next : α → Menu β) :
    (m.descend next).paths.card = ∑ a ∈ m.choices, (next a).paths.card := by
  rw [count]
  change (m.choices.biUnion fun a => (next a).choices.image (a,·)).card = _
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun a _ => (Finset.card_image_of_injective _
      (show Function.Injective (Prod.mk a : β → α × β) from fun _ _ h => (Prod.mk.inj h).2)).trans (count _).symm
  · intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro x h g
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,same⟩ := Finset.mem_image.mp g
    exact ne (Prod.mk.inj same).1.symm

#print axioms decode_iff
#print axioms nested_count

end Menu

/-- A completed choice tree rejects all continuations of a complete
path. This also covers a nested call whose final choice was forced. -/
theorem Search.extra {α : Type} (s : Search α) {a : α} (ha : s.admits a)
    {tail : Word} (more : tail ≠ []) : s.finish (s.path a ++ tail) = none := by
  cases h : s.finish (s.path a ++ tail) with
  | none => rfl
  | some b =>
    obtain ⟨hb,eq⟩ := (s.finish_iff ..).mp h
    exact (more (s.unique ha hb (eq.trans (List.append_nil _).symm)).2).elim

/-- A singleton already listed in the first alternatives cannot
take the longer branch for groups, even with more input available. -/
theorem Search.no_duplicate {α : Type} [DecidableEq α] (s : Search α) (xs : List α)
    (nd : xs.Nodup) (allowed : ∀ a ∈ xs, s.admits a) {a : α} (listed : a ∈ xs)
    (tail : Word) :
    (s.prioritize xs nd allowed).select
      ((index (xs.length + 1)).path xs.length ++ (s.path a ++ tail)) = none := by
  have branch := ((index (xs.length + 1)).exact_path xs.length _ (s.path a ++ tail)).mpr
    ⟨Nat.lt_succ_self _,rfl⟩
  have chosen := (s.exact_path a _ tail).mpr ⟨allowed a listed,rfl⟩
  simp [prioritize,branch,restrict,chosen,listed]

/-- Retention makes overlapping selections possible in a set. A
bag would have to invent a copy to accept the same partition. -/
theorem sharing :
    assign true [0,1] [2,0,9] = some (⟨{0},{0,1}⟩,[9]) ∧
    assign false [0,1] [2,0,9] = none ∧
    assign false [0,1] [1,0,9] = some (⟨{0},{1}⟩,[9]) := by
  decide +kernel

#print axioms Search.no_duplicate
#print axioms sharing

end Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
