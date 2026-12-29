module

public import Mettapedia.Machines.BindingTreeCancellation

/-!
# Closing all the prefixes of a telescope with one table

Read names in introduction order. A table stores a level for each key.
The same table serves every domain, provided a lookup first excludes
levels that have not yet been introduced. Inside a binder the index is
the local depth plus the distance from the last visible level.

The product former can carry a private tag or a symbol in an ordinary
field. Sequential abstraction also visits the symbols it has just
inserted. Building products after capture needs the corresponding
freshness fact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction.Prefix

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

variable {H K : Type} [DecidableEq K]

/-- An index only has to recover introduction levels. -/
def Levels (xs : List K) (table : K → Option Nat) : Prop :=
  ∀ k j, table k = some j ↔ xs[j]? = some k

omit [DecidableEq K] in
theorem distinct {xs : List K} {table : K → Option Nat} (ok : Levels xs table) : xs.Nodup := by
  refine List.nodup_iff_eq_of_getElem_eq.mpr ?_
  intro i j hi hj eq
  have one := (ok _ i).mpr (List.getElem?_eq_getElem hi)
  have two := (ok _ j).mpr ((List.getElem?_eq_getElem hj).trans (congrArg some eq.symm))
  exact Option.some.inj (one.symm.trans two)

def index (xs : List K) := (Frame.empty.enter xs.reverse).level

theorem index_iff (xs : List K) : Levels xs (index xs) ↔ xs.Nodup := by
  constructor
  · exact distinct
  intro unique key j
  have rep := Frame.from_names xs.reverse
  have size := rep.length.trans List.length_reverse
  have atKey := rep.locate key
  unfold Frame.place at atKey
  rw [size] at atKey
  constructor
  · intro hit
    have bound : j < xs.length := size ▸ rep.bound key j hit
    change index xs key = some j at hit
    unfold index at hit
    rw [hit,Option.map_some] at atKey
    have slot := find_slot atKey.symm
    rwa [List.getElem?_reverse' (j := j) (by omega)] at slot
  · intro hit
    have bound := (List.getElem?_eq_some_iff.mp hit).1
    have slot : xs.reverse[xs.length-1-j]? = some key := by
      rwa [List.getElem?_reverse' (j := j) (by omega)]
    have found := visible_of_distinct (List.nodup_reverse.mpr unique) _ key slot
    rw [found] at atKey
    obtain ⟨i,atLevel,rev⟩ := Option.map_eq_some_iff.mp atKey
    have inside : i < xs.length := size ▸ rep.bound key i atLevel
    have same : i = j := by omega
    exact same ▸ atLevel

def position (table : K → Option Nat) (width : Nat) (key : K) : Option Nat := do
  let j ← table key
  if j < width then some (width-1-j) else none

variable {table : K → Option Nat} {xs ys : List K}

/-- The suffix can already have entries in the index. None of its
keys can become a binder in the current domain. -/
theorem before (ok : Levels (xs ++ ys) table) (key : K) :
    position table xs.length key = find key xs.reverse := by
  cases h : find key xs.reverse with
  | none =>
    have missing : key ∉ xs := by simpa using (absent key xs.reverse).mp h
    cases t : table key with
    | none => simp [position,t]
    | some j =>
      have later : ¬ j < xs.length := by
        intro lt
        have atKey := (ok _ _).mp t
        rw [List.getElem?_append_left lt] at atKey
        exact missing (List.mem_of_getElem? atKey)
      simp [position,t,later]
  | some i =>
    have atKey := find_slot h
    have size : i < xs.length := by simpa using (List.getElem?_eq_some_iff.mp atKey).1
    have visible : xs.length-1-i < xs.length := by omega
    rw [List.getElem?_reverse size] at atKey
    have located := (ok key (xs.length-1-i)).mpr
      ((List.getElem?_append_left visible).trans atKey)
    simp [position,located,visible]
    omega

/- A plan for a domain is independent of the number of binders
inside its operands. -/
mutual
  def capture (table : K → Option Nat) (width depth : Nat) : Syntax H K → Syntax H K
    | .idx i => .idx (if i < depth then i else i + width)
    | .node (.inr k) .nil =>
      match position table width k with
      | none => free k
      | some i => .idx (depth+i)
    | .node (.inl h) fs => .node (.inl h) (captureFields table width depth fs)
    | .node (.inr k) (.cons n body rest) =>
      .node (.inr k) (.cons n (capture table width (depth+n) body) (captureFields table width depth rest))

  def captureFields (table : K → Option Nat) (width depth : Nat) :
      Children H K → Children H K
    | .nil => .nil
    | .cons n body rest =>
      .cons n (capture table width (depth+n) body) (captureFields table width depth rest)
end

mutual
  theorem agrees (ok : Levels (xs ++ ys) table) (d : Nat) : ∀ t : Syntax H K,
      capture table xs.length d t = close xs.reverse d t
    | .idx i => by simp [capture,close]
    | .node (.inr k) .nil => by
      rw [capture,close,resolve,before ok]
      cases find k xs.reverse <;> rfl
    | .node (.inl h) fs => by rw [capture,close,agreesFields ok d fs]
    | .node (.inr k) (.cons n body more) => by
      rw [capture,close,agrees ok (d+n) body,agreesFields ok d more]

  theorem agreesFields (ok : Levels (xs ++ ys) table) (d : Nat) : ∀ fs : Children H K,
      captureFields table xs.length d fs = closeFields xs.reverse d fs
    | .nil => rfl
    | .cons n body rest => by
      rw [captureFields,closeFields,agrees ok (d+n) body,agreesFields ok d rest]
end

theorem reopen_prefix (ok : Levels (xs ++ ys) table) (d : Nat) (t : Syntax H K) :
    fill (xs.reverse.map free) d (capture table xs.length d t) = t := by
  rw [agrees ok,reopen]

abbrev Binders (H K : Type) := List (K × Syntax H K)

def product (pair : H) (pi : H ⊕ K) (domain body : Syntax H K) : Syntax H K :=
  .node (.inl pair) (.cons 0 (.node pi .nil) (.cons 0 domain (.cons 1 body .nil)))

def serial (pair : H) (pi : H ⊕ K) (tail : Syntax H K) : Binders H K → Syntax H K
  | [] => tail
  | (key,domain) :: rest => product pair pi domain (close [key] 0 (serial pair pi tail rest))

def assemble (table : K → Option Nat) (pair : H) (pi : H ⊕ K) (tail : Syntax H K)
    (w : Nat) : Binders H K → Syntax H K
  | [] => capture table w 0 tail
  | (_,domain) :: rest => product pair pi (capture table w 0 domain)
      (assemble table pair pi tail (w+1) rest)

def Fresh (pi : H ⊕ K) (xs : List K) : Prop :=
  ∀ k ∈ xs, pi ≠ .inr k

theorem fixed {pi : H ⊕ K} (safe : Fresh pi xs) :
    close xs.reverse 0 (.node pi .nil) = .node pi .nil := by
  cases pi with
  | inl => rfl
  | inr k =>
    have away : k ∉ xs.reverse := by
      intro mem
      exact safe k (List.mem_reverse.mp mem) rfl
    simp [close,resolve,(absent _ _).mpr away,free]

theorem fixed_iff (pi : H ⊕ K) (xs : List K) :
    close xs.reverse 0 (.node pi .nil) = .node pi .nil ↔ Fresh pi xs := by
  refine ⟨?_,fixed⟩
  intro same k present sameHead
  subst pi
  rw [close,resolve] at same
  cases hit : find k xs.reverse with
  | none => exact (absent ..).mp hit (List.mem_reverse.mpr present)
  | some i => rw [hit] at same; contradiction

/-- Only names introduced strictly before the current product see
its head. In particular the last binder can have the same spelling
as the product former. -/
def Allowed (pi : H ⊕ K) (xs : List K) (bs : Binders H K) : Prop :=
  ∀ i, i < bs.length → Fresh pi (xs ++ (bs.map Prod.fst).take i)

omit [DecidableEq K] in
theorem allowed_cons (pi : H ⊕ K) (xs : List K) (key : K) (domain : Syntax H K)
    (rest : Binders H K) :
    Allowed pi xs ((key,domain) :: rest) ↔
      Fresh pi xs ∧ Allowed pi (xs ++ [key]) rest := by
  constructor
  · intro ok
    exact ⟨by simpa using ok 0 (by simp),
      fun i hi => by simpa using ok (i+1) (by simpa using hi)⟩
  · rintro ⟨clear,more⟩ (_ | i) range
    · simpa using clear
    · simpa using more i (by simpa using range)

theorem assemble_after_iff (pair : H) (pi : H ⊕ K) (tail : Syntax H K) (bs : Binders H K)
    (ok : Levels (xs ++ bs.map Prod.fst) table) :
    assemble table pair pi tail xs.length bs = close xs.reverse 0 (serial pair pi tail bs) ↔
      Allowed pi xs bs := by
  induction bs generalizing xs with
  | nil => simp [assemble,serial,agrees ok 0,Allowed]
  | cons binder rest ih =>
    obtain ⟨key,domain⟩ := binder
    have total : (xs ++ [key]) ++ rest.map Prod.fst =
        xs ++ ((key,domain) :: rest).map Prod.fst := by simp
    have later := ih (xs := xs ++ [key]) (total.symm ▸ ok)
    simp only [List.length_append,List.length_cons,List.length_nil,List.reverse_append,
      List.reverse_singleton,fuse [key] xs.reverse 0] at later
    rw [assemble,serial,product,product,close,closeFields,closeFields,closeFields,closeFields]
    simp only [Nat.zero_add,agrees ok 0 domain,Term.node.injEq,Fields.cons.injEq,
      and_true,true_and,later,allowed_cons]
    exact and_congr_left' (by rw [eq_comm,fixed_iff])

theorem assemble_iff (pair : H) (pi : H ⊕ K) (tail : Syntax H K) (bs : Binders H K)
    (unique : (bs.map Prod.fst).Nodup) :
    assemble (index (bs.map Prod.fst)) pair pi tail 0 bs = serial pair pi tail bs ↔
      Fresh pi (bs.map Prod.fst).dropLast := by
  have ok := (index_iff _).mpr unique
  have step := assemble_after_iff (xs := []) pair pi tail bs ok
  simp only [List.length_nil,List.reverse_nil,close_empty] at step
  rw [step,List.dropLast_eq_take,List.length_map]
  simp only [Allowed,List.nil_append]
  constructor
  · intro all
    by_cases empty : bs.length = 0
    · simp [empty,Fresh]
    · exact all _ (by omega)
  · intro safe i hi k hit
    exact safe k (List.take_subset_take_left _ (by omega : i ≤ bs.length - 1) hit)

theorem assemble_eq (pair : H) (pi : H ⊕ K) (tail : Syntax H K) (bs : Binders H K)
    (unique : (bs.map Prod.fst).Nodup) (fresh : Fresh pi (bs.map Prod.fst)) :
    assemble (index (bs.map Prod.fst)) pair pi tail 0 bs = serial pair pi tail bs := by
  apply (assemble_iff pair pi tail bs unique).mpr
  rw [List.dropLast_eq_take]
  exact fun k mem => fresh k (List.take_subset _ _ mem)

namespace Examples

def pair : Binders Nat Nat := [(4,free 5),(5,free 4)]

theorem late_key_stays_free : capture (index [4,5]) 1 0 (free (H := Nat) 5) = free 5 ∧
    capture (index [4,5]) 2 3 (free (H := Nat) 4) = .idx 4 := by decide

theorem shadow : position (index [4,4]) 1 4 = none ∧ find 4 [4] = some 0 := by decide

theorem last_alias : assemble (index [4,5]) 0 (.inr 5) (free 5) 0 pair =
    serial 0 (.inr 5) (free 5) pair := by decide

theorem captured_head : assemble (index [4,5]) 0 (.inr 4) (free 4) 0 pair ≠
    serial 0 (.inr 4) (free 4) pair := by decide

end Examples

#print axioms assemble_iff
#print axioms assemble_eq
#print axioms reopen_prefix

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction.Prefix
