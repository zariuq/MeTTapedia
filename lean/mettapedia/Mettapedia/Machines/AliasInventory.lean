module

public import Mettapedia.Machines.OrderedAliasPartition

/-!
# Discarding names on a terminal alias path

A reader may need the age or label of a name that no longer occurs in its
goals. Such a name can contribute only along aliases to a variable in the
inventory of some reader. A bounded inspection can disprove that possibility
without constructing the intermediate records.

The inventory includes suspended readers. A value in the present heap can
stand for a free variable at an earlier mark. The proof does not require the
alias graph to be acyclic or all readers to agree about its terminal cells.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AliasInventory

open OrderedCellHeap Relation

variable {Term Label Value : Type*} {h : Heap Term} {seen : Nat → Bool}
  {i j k steps : Nat}

/-- A finite certificate of an unobserved terminal path. Running out of
inspection steps leaves the ordinary lookup in charge. -/
def discard (h : Heap Term) (seen : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i =>
    if seen i then false
    else match h.read i with
      | some (.alias j) => discard h seen n j
      | _ => true

theorem reached_unseen (dead : discard h seen steps i = true)
    (path : ReflTransGen (Edge h) i j) : seen j = false := by
  induction steps generalizing i with
  | zero => cases dead
  | succ n ih =>
    cases now : seen i with
    | true => simp [discard, now] at dead
    | false =>
      obtain rfl | ⟨k, edge, rest⟩ := path.cases_head
      · exact now
      · unfold Edge at edge
        simp [discard, now, edge] at dead
        exact ih dead rest

theorem protected_path (path : ReflTransGen (Edge h) i j) (live : seen j = true) :
    discard h seen steps i = false := by
  cases eq : discard h seen steps i with
  | false => rfl
  | true => exact absurd (reached_unseen eq path) (by simp [live])

theorem resolves_path (path : Resolves h i j) : ReflTransGen (Edge h) i j := by
  induction path with
  | free | term => exact .refl
  | follow edge _ ih => exact .head edge ih

theorem protected_root (path : Resolves h i j) (live : seen j = true) :
    discard h seen steps i = false :=
  protected_path (resolves_path path) live

/-- Two inspections suffice for a private name pointing directly at a
private terminal. An alias in the terminal position prevents this shortcut. -/
theorem private_pair (first : Edge h i j) (left : seen i = false) (right : seen j = false)
    (stop : ∀ k, ¬Edge h j k) : discard h seen 2 i = true := by
  unfold Edge at first
  cases target : h.read j with
  | none => simp [discard, left, first, right, target]
  | some cell =>
    cases cell with
    | free | value => simp [discard, left, first, right, target]
    | «alias» k => exact absurd target (stop k)

theorem longer_chain (first : Edge h i j) (second : Edge h j k) :
    discard h seen 2 i = false := by
  unfold Edge at first second
  simp [discard, first, second]

/-- Every contribution from a labelled slot has a path to some reader's
inventory. A restriction on when a label can be lent may hide more paths. -/
def Supported (h : Heap Term) (seen : Nat → Bool)
    (offer : Nat × Label → Option Value) : Prop :=
  ∀ x result, offer x = some result → ∃ j, ReflTransGen (Edge h) x.1 j ∧ seen j = true

theorem offers_eq (offer : Nat × Label → Option Value) (ok : Supported h seen offer)
    (slots : List (Nat × Label)) (steps : Nat) :
    (slots.filter fun x => !(discard h seen steps x.1)).filterMap offer =
      slots.filterMap offer := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    cases dead : discard h seen steps x.1 with
    | false => simp [dead, List.filterMap_cons, ih]
    | true =>
      have absent : offer x = none := by
        cases e : offer x with
        | none => rfl
        | some v =>
          obtain ⟨j, path, live⟩ := ok x v e
          have keep := protected_path (steps := steps) path live
          simp [dead] at keep
      simp [dead, absent, ih]

/-- The order, multiplicities and labels of all contributions survive.
In particular the first eligible name and its rank can be selected later. -/
theorem all_readers {R : Type*} (readers : List R)
    (offer : R → Nat × Label → Option Value)
    (ok : ∀ r ∈ readers, Supported h seen (offer r))
    (slots : List (Nat × Label)) (steps : Nat) :
    readers.map (fun r => (slots.filter fun x => !(discard h seen steps x.1)).filterMap (offer r)) =
      readers.map (fun r => slots.filterMap (offer r)) := by
  exact List.map_congr_left fun r hr => offers_eq (offer r) (ok r hr) slots steps

def finished : Heap Nat :=
  (Heap.empty.allocate.allocate.write 1 (.alias 0)).write 0 (.value 7)

theorem unused_pair : discard finished (fun _ => false) 2 1 = true := by decide

/-- The current value of cell zero has hidden its earlier free state.
An older reader still needs the name at cell one for the same variable. -/
theorem retry_needs_name :
    discard finished (fun i => i == 0) 2 1 = false ∧
    derefFuel (finished.write 0 .free) 2 1 = some 0 ∧
    (finished.write 0 .free).read 0 = some .free := by decide

end Mettapedia.Machines.AliasInventory
