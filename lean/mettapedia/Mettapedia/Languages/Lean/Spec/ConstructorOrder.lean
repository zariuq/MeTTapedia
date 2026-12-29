module

public import Mettapedia.Languages.Lean.Spec.ConstructorEquation

/-!
# Constructor addresses and method order

A local number identifies a constructor only together with its family.
A method occupies a position across the whole mutual block, including
the constructors of all earlier families. Empty families contribute
no method. The method and equation tables must use the same order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ConstructorOrder

open Expr InductDecl

structure Slot where
  family : Nat
  ordinal : Nat
  ctor : Constructor

def Slot.address (s : Slot) := (s.family,s.ordinal)
def Slot.entry (s : Slot) := (s.family,s.ctor)

def row (j : Nat) (cs : List Constructor) : List Slot :=
  cs.zipIdx.map fun p => ⟨j,p.2,p.1⟩

def table (d : InductDecl) : List Slot :=
  d.types.zipIdx.flatMap fun p => row p.2 p.1.ctors

def Separated (xs : List Slot) : Prop := xs.Pairwise fun s t => s.address ≠ t.address

theorem row_get {cs : List Constructor} {j i : Nat} {s : Slot} :
    (row j cs)[i]? = some s ↔ ∃ c, cs[i]? = some c ∧ s = ⟨j,i,c⟩ := by
  simp only [row,List.getElem?_map,List.getElem?_zipIdx,Option.map_map,Nat.zero_add,
    Function.comp_def,Option.map_eq_some_iff]
  constructor <;> rintro ⟨c,hit,e⟩ <;> exact ⟨c,hit,e.symm⟩

theorem row_mem {cs : List Constructor} {j i : Nat} {c : Constructor} :
    (⟨j,i,c⟩ : Slot) ∈ row j cs ↔ cs[i]? = some c := by
  rw [row,List.mem_map]
  constructor
  · rintro ⟨⟨x,n⟩,hit,eq⟩
    cases eq
    exact List.mk_mem_zipIdx_iff_getElem?.mp hit
  · exact fun hit => ⟨(c,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩

theorem member {d : InductDecl} {j i : Nat} {c : Constructor} :
    (⟨j,i,c⟩ : Slot) ∈ table d ↔ ∃ t, d.types[j]? = some t ∧ t.ctors[i]? = some c := by
  rw [table,List.mem_flatMap]
  constructor
  · rintro ⟨⟨t,n⟩,found,here⟩
    obtain ⟨⟨a,b⟩,hit,eq⟩ := List.mem_map.mp here
    cases eq
    exact ⟨t,List.mk_mem_zipIdx_iff_getElem?.mp found,List.mk_mem_zipIdx_iff_getElem?.mp hit⟩
  · rintro ⟨t,found,hit⟩
    exact ⟨(t,j),List.mk_mem_zipIdx_iff_getElem?.mpr found,row_mem.mpr hit⟩

theorem distinct (d : InductDecl) : Separated (table d) := by
  rw [Separated,table,List.pairwise_flatMap]
  constructor
  · intro p _
    apply List.pairwise_iff_getElem.mpr
    intro n m h k lt
    simp only [row,List.getElem_map,List.getElem_zipIdx,Slot.address,Nat.zero_add,
      ne_eq,Prod.mk.injEq,true_and]
    exact Nat.ne_of_lt lt
  · apply List.pairwise_iff_getElem.mpr
    intro n m h k lt s hs t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
    intro eq
    have same := congrArg Prod.fst eq
    simp only [Slot.address,List.getElem_zipIdx,Nat.zero_add] at same
    exact Nat.ne_of_lt lt same

theorem Separated.unique {xs : List Slot} (ok : Separated xs)
    {s t : Slot} {m n : Nat} (left : xs[m]? = some s) (right : xs[n]? = some t)
    (same : s.address = t.address) : m = n ∧ s = t := by
  obtain ⟨mi,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨ni,rfl⟩ := List.getElem?_eq_some_iff.mp right
  have cmp := List.pairwise_iff_getElem.mp ok
  have eq : m = n := by
    rcases Nat.lt_trichotomy m n with lt | eq | gt
    · exact (cmp _ _ mi ni lt same).elim
    · exact eq
    · exact (cmp _ _ ni mi gt same.symm).elim
  subst n
  exact ⟨rfl,rfl⟩

theorem erase_row (j : Nat) (cs : List Constructor) :
    (row j cs).map Slot.entry = cs.map (j,·) := by
  have written := congrArg (List.map (j,·)) (List.zipIdx_map_fst 0 cs)
  simpa only [row,List.map_map,Function.comp_def,Slot.entry] using written

theorem erase (d : InductDecl) : (table d).map Slot.entry = d.ctors := by
  simp only [table,List.map_flatMap,erase_row,ctors]

theorem length (d : InductDecl) : (table d).length = d.nminors :=
  (List.length_map (f := Slot.entry) (as := table d)).symm.trans (congrArg List.length (erase d))

theorem located {d : InductDecl} {s : Slot} {m : Nat} (here : (table d)[m]? = some s) :
    d.ctors[m]? = some s.entry := by
  rw [← erase,List.getElem?_map,here]
  rfl

theorem equation {d : InductDecl} {s : Slot} {m : Nat} (here : (table d)[m]? = some s) :
    d.iotaRules[m]? = some (d.iotaRule m s.family s.ctor) := by
  rw [iotaRules,List.getElem?_mapIdx,located here]
  rfl

theorem unlike {j k i : Nat} (neq : j ≠ k) (c d : Constructor) :
    (Slot.mk j i c).address ≠ (Slot.mk k i d).address :=
  fun eq => neq (congrArg Prod.fst eq)


def domains (d : InductDecl) (m : Nat) (xs : List Slot) : List Expr :=
  indepTel m (xs.map fun s => d.minorType s.family s.ctor)

theorem domains_table (d : InductDecl) : domains d 0 (table d) = d.minors := by
  rw [InductDecl.minors,← erase,List.map_map]
  rfl

theorem domains_next (d : InductDecl) (m : Nat) (s : Slot) (xs : List Slot) :
    domains d m (s :: xs) =
      (d.minorType s.family s.ctor).liftN m :: domains d (m+1) xs := rfl

theorem domains_append (d : InductDecl) (m : Nat) (xs ys : List Slot) :
    domains d m (xs ++ ys) = domains d m xs ++ domains d (m + xs.length) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons s xs ih =>
    rw [List.cons_append,domains_next,domains_next,ih,List.cons_append,List.length_cons]
    rw [show m + 1 + xs.length = m + (xs.length + 1) by omega]

theorem domains_at {d : InductDecl} {m : Nat} {s : Slot} (at_m : (table d)[m]? = some s) :
    d.minors[m]? = some ((d.minorType s.family s.ctor).liftN m) := by
  have locate (xs : List Slot) (n i : Nat) (found : xs[i]? = some s) :
      (domains d n xs)[i]? = some ((d.minorType s.family s.ctor).liftN (n+i)) := by
    induction xs generalizing n i with
    | nil => simp at found
    | cons x xs ih =>
      rw [domains_next]
      cases i with
      | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at found; subst x; rfl
      | succ i =>
        rw [List.getElem?_cons_succ] at found
        rw [List.getElem?_cons_succ,ih _ _ found,show n + 1 + i = n + (i+1) by omega]
  rw [← domains_table,locate _ _ _ at_m,Nat.zero_add]

end Mettapedia.Languages.Lean.Spec.ConstructorOrder
