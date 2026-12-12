module

public import Mettapedia.Languages.MeTTa.SpaceKindTheories
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.Order.Hom.BoundedLattice

/-!
# The free kinds: the Boom hierarchy of space views

The adds of a history are a word in the free monoid on atoms (`adds`), and
concatenating histories multiplies words. Each kind's observable state after
an add history is the word's image in a free object of the Boom hierarchy,
and two add histories show the same state exactly when their
words are congruent under the variety's equations.

* **The log**: the free monoid. Its reads after an add history are the word
  itself (`log_reads_adds`), so distinct words read differently
  (`log_reads_eq_iff`). Its universal property is Mathlib's `FreeAddMonoid.lift`.
* **The bag**: the free commutative monoid. Its view after an add history is
  the word's image in the multisets (`bag_view_adds`), the homomorphism sending
  each atom to its singleton (`bag_view_adds_eq_lift`); two add histories have
  the same view exactly when their words are congruent under commutation
  (`bag_view_eq_iff`, `addConGen_commutation_iff`). Every assignment of atoms
  in a commutative monoid extends uniquely to the multisets (`multisetLift`).
* **The set**: the free commutative idempotent monoid. Its view after an add
  history is the word's support (`set_view_adds`); two add histories have the
  same view exactly when their words are congruent under commutation and
  idempotence (`set_view_eq_iff`, `addConGen_commutation_idempotence_iff`).
  In Mathlib's terms the finite sets are the free bounded join-semilattice: every
  assignment of atoms extends uniquely to a map preserving joins and the bottom
  (`finsetLift`).

**`match` factors through the free object.** On a bag, `match` is the unique
monoid homomorphism out of the multisets that single atoms determine
(`matchView_eq_multisetLift`, `matchView_unique`); on a set, its answers as a
set are the unique join-homomorphism out of the finite sets
(`matchView_toFinset`).

**Adds commute** (`addsCommute`) for every bag and every set
(`bag_addsCommute`, `set_addsCommute`). For a map, adds of different keys
always commute (`map_adds_commute_of_key_ne`), and adds commute exactly when
the resolution commutes and acts commutatively on each key
(`map_addsCommute_iff`); refusing and replacing maps commute exactly when the
key is injective (`map_refuse_addsCommute_iff`, `map_replace_addsCommute_iff`).
The log's reads commute only when there is at most one atom
(`log_reads_commute_iff`).

**The map is a quotient of the log by the key resolution.** When the
resolution is associative on each key, two add histories of a map have the
same view exactly when their words are congruent under two relations: atoms of
different keys commute, and two adjacent atoms of one key equal their
resolution (`map_view_eq_iff`). The views of a map's add histories form a
quotient monoid of the free monoid exactly when the resolution is associative
on each key (`map_view_congruence_iff`); refusal and replacement are
(`refuse_associative`, `replace_associative`). The map is not free: it identifies
two distinct atoms of one key with a single atom, which no free object of the
hierarchy does (`map_not_free`). Refusal and replacement commute two atoms of one
key only when the key is injective, while the set commutes them, so for a key
that identifies two atoms the map's quotient and the set's are incomparable
(`Controls.map_set_incomparable`, for refusal).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceKindFreeness

open Mettapedia.Languages.MeTTa.SpaceKinds
open Mettapedia.Languages.MeTTa.SpaceKindRefinement
open Mettapedia.Languages.MeTTa.SpaceKindTheories

universe u v

variable {α : Type u}

/-! ## Add histories -/

section Words

open FreeAddMonoid (of toList ofList)

/-- The history that adds the atoms of a word, in order. -/
def adds (w : FreeAddMonoid α) : List (Command α) := (toList w).map Command.add

@[simp] theorem adds_add (w w' : FreeAddMonoid α) : adds (w + w') = adds w ++ adds w' := by
  simp [adds, FreeAddMonoid.toList_add]

@[simp] theorem adds_of (x : α) : adds (of x) = [.add x] := rfl

@[simp] theorem adds_zero : adds (0 : FreeAddMonoid α) = [] := rfl

theorem adds_ofList (l : List α) : adds (ofList l) = l.map Command.add := rfl

end Words

/-! ## The free objects -/

section Free

variable {M : Type v}

/-- **The multisets are the free commutative monoid**: an assignment of atoms
in a commutative monoid extends to exactly one monoid homomorphism out of the
multisets. -/
def multisetLift [AddCommMonoid M] : (α → M) ≃ (Multiset α →+ M) where
  toFun f :=
    { toFun := fun s => (s.map f).sum
      map_zero' := by simp
      map_add' := fun s t => by simp }
  invFun g x := g {x}
  left_inv f := by
    funext x
    show (({x} : Multiset α).map f).sum = f x
    simp
  right_inv g := Multiset.addHom_ext fun x => by
    show (({x} : Multiset α).map fun y => g {y}).sum = g {x}
    simp

@[simp] theorem multisetLift_apply [AddCommMonoid M] (f : α → M) (s : Multiset α) :
    multisetLift f s = (s.map f).sum := rfl

/-- **The finite sets are the free commutative idempotent monoid**, in
Mathlib's terms the free bounded join-semilattice: an assignment of atoms in a
bounded join-semilattice extends to exactly one map out of the finite sets
preserving joins and the bottom. -/
def finsetLift [DecidableEq α] [SemilatticeSup M] [OrderBot M] :
    (α → M) ≃ SupBotHom (Finset α) M where
  toFun f := ⟨⟨fun s => s.sup f, fun _ _ => Finset.sup_union⟩, Finset.sup_empty (f := f)⟩
  invFun g x := g {x}
  left_inv f := by
    funext x
    show ({x} : Finset α).sup f = f x
    simp
  right_inv g := by
    ext s
    change s.sup (fun x => g {x}) = g s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, ← Finset.bot_eq_empty, map_bot]
    | insert a s _ ih =>
        rw [Finset.sup_insert, ih, Finset.insert_eq, ← Finset.sup_eq_union, map_sup]

@[simp] theorem finsetLift_apply [DecidableEq α] [SemilatticeSup M] [OrderBot M] (f : α → M)
    (s : Finset α) : finsetLift f s = s.sup f := rfl

end Free

/-! ## The bag and the set as quotients of the free monoid -/

section Presentations

open FreeAddMonoid (of toList ofList)

/-- **Commutation**: two adjacent atoms, and the same atoms swapped. -/
def commutation (w w' : FreeAddMonoid α) : Prop := ∃ x y, w = of x + of y ∧ w' = of y + of x

/-- **Idempotence**: a doubled atom, and the atom. -/
def idempotence (w w' : FreeAddMonoid α) : Prop := ∃ x, w = of x + of x ∧ w' = of x

/-- A congruence containing commutation relates every two permutations. -/
theorem addConGen_of_perm {r : FreeAddMonoid α → FreeAddMonoid α → Prop}
    (comm : ∀ w w', commutation w w' → r w w') {l l' : List α} (perm : l.Perm l') :
    addConGen r (ofList l) (ofList l') := by
  induction perm with
  | nil => exact (addConGen r).refl _
  | cons x _ ih => exact (addConGen r).add ((addConGen r).refl (of x)) ih
  | swap x y l =>
      exact (addConGen r).add (AddConGen.Rel.of _ _ (comm _ _ ⟨y, x, rfl, rfl⟩))
        ((addConGen r).refl (ofList l))
  | trans _ _ ih₁ ih₂ => exact (addConGen r).trans ih₁ ih₂

/-- **The bag is the free monoid modulo commutation**: two words have the same
image in the multisets exactly when commutation relates them. -/
theorem addConGen_commutation_iff (w w' : FreeAddMonoid α) :
    addConGen commutation w w' ↔ (toList w : Multiset α) = toList w' := by
  constructor
  · intro related
    change AddConGen.Rel commutation w w' at related
    induction related with
    | of _ _ h =>
        obtain ⟨x, y, rfl, rfl⟩ := h
        exact Multiset.coe_eq_coe.mpr (List.Perm.swap y x [])
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add _ _ ih₁ ih₂ => simp only [FreeAddMonoid.toList_add, ← Multiset.coe_add, ih₁, ih₂]
  · intro same
    exact addConGen_of_perm (fun _ _ h => h) (Multiset.coe_eq_coe.mp same)

/-- Commutation together with idempotence. -/
def commutationIdempotence (w w' : FreeAddMonoid α) : Prop := commutation w w' ∨ idempotence w w'

/-- A word is congruent to its list without repetitions under commutation and
idempotence. -/
theorem addConGen_dedup [DecidableEq α] (l : List α) :
    addConGen commutationIdempotence (ofList l) (ofList l.dedup) := by
  induction l with
  | nil => exact (addConGen _).refl _
  | cons a l ih =>
      by_cases member : a ∈ l
      · rw [List.dedup_cons_of_mem member]
        have spread := addConGen_of_perm (r := commutationIdempotence) (fun _ _ h => Or.inl h)
          ((List.perm_cons_erase member).cons a)
        have merged : addConGen commutationIdempotence (ofList (a :: a :: l.erase a))
            (ofList (a :: l.erase a)) :=
          (addConGen commutationIdempotence).add
            (AddConGen.Rel.of (of a + of a) (of a) (Or.inr ⟨a, rfl, rfl⟩))
            ((addConGen commutationIdempotence).refl (ofList (l.erase a)))
        have back := addConGen_of_perm (r := commutationIdempotence) (fun _ _ h => Or.inl h)
          (List.perm_cons_erase member).symm
        exact ((spread.trans merged).trans back).trans ih
      · rw [List.dedup_cons_of_notMem member]
        exact (addConGen commutationIdempotence).add
          ((addConGen commutationIdempotence).refl (of a)) ih

/-- **The set is the free monoid modulo commutation and idempotence**: two
words have the same support exactly when commutation and idempotence relate
them. -/
theorem addConGen_commutation_idempotence_iff [DecidableEq α] (w w' : FreeAddMonoid α) :
    addConGen commutationIdempotence w w' ↔ (toList w).toFinset = (toList w').toFinset := by
  constructor
  · intro related
    change AddConGen.Rel commutationIdempotence w w' at related
    induction related with
    | of _ _ h =>
        rcases h with ⟨x, y, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
        · exact List.toFinset_eq_of_perm _ _ (List.Perm.swap y x [])
        · change ([x, x] : List α).toFinset = [x].toFinset
          simp
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add _ _ ih₁ ih₂ => simp only [FreeAddMonoid.toList_add, List.toFinset_append, ih₁, ih₂]
  · intro same
    have perm := List.toFinset_eq_iff_perm_dedup.mp same
    exact ((addConGen_dedup (toList w)).trans
      (addConGen_of_perm (fun _ _ h => Or.inl h) perm)).trans
        ((addConGen_dedup (toList w')).symm)

end Presentations

/-! ## The kinds' add histories reach their free objects -/

section Kinds

open FreeAddMonoid (of toList ofList)

variable [DecidableEq α] {B : Behaviour α}

omit [DecidableEq α] in
theorem history_append_adds (history : List (Command α)) (x : α) (l : List α) :
    history ++ adds (ofList (x :: l)) = (history ++ [.add x]) ++ adds (ofList l) := by
  simp [adds]

/-- **The log reads the word**: after any history, an add history appends its
word to the read. -/
theorem log_reads_adds {removal : End} (log : (logTheory removal).Holds B)
    (history : List (Command α)) (w : FreeAddMonoid α) :
    B (history ++ adds w) = B history ++ toList w := by
  obtain ⟨order, bag⟩ := (logTheory_holds removal).mp log
  obtain ⟨-, -, add⟩ := bagTheory_holds.mp bag
  suffices ∀ (l : List α) (history : List (Command α)),
      B (history ++ adds (ofList l)) = B history ++ l from this (toList w) history
  intro l
  induction l with
  | nil => intro history; simp
  | cons x l ih =>
      intro history
      rw [history_append_adds, ih, order.1 history x (add history x), List.append_assoc,
        List.singleton_append]

/-- **The log's add histories are the free monoid**: two read alike exactly
when they are the same word. -/
theorem log_reads_eq_iff {removal : End} (log : (logTheory removal).Holds B)
    (w w' : FreeAddMonoid α) : B (adds w) = B (adds w') ↔ w = w' := by
  have empty : B [] = [] := (bagTheory_holds.mp ((logTheory_holds removal).mp log).2).1
  have reads : ∀ w, B (adds w) = toList w := fun w => by
    have := log_reads_adds log [] w
    rwa [List.nil_append, empty, List.nil_append] at this
  rw [reads, reads]
  exact FreeAddMonoid.toListEquiv.injective.eq_iff

/-- **The bag adds the word**: after any history, an add history adds its
word to the view. -/
theorem bag_view_adds (bag : bagTheory.Holds B) (history : List (Command α))
    (w : FreeAddMonoid α) : view B (history ++ adds w) = view B history + (toList w : Multiset α) := by
  obtain ⟨-, -, add⟩ := bagTheory_holds.mp bag
  suffices ∀ (l : List α) (history : List (Command α)),
      view B (history ++ adds (ofList l)) = view B history + (l : Multiset α) from
    this (toList w) history
  intro l
  induction l with
  | nil => intro history; simp
  | cons x l ih =>
      intro history
      rw [history_append_adds, ih, add, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]

/-- **The bag's view of an add history is the homomorphism from the free
monoid to the free commutative monoid sending each atom to its singleton.** -/
theorem bag_view_adds_eq_lift (bag : bagTheory.Holds B) (w : FreeAddMonoid α) :
    view B (adds w) = FreeAddMonoid.lift (fun x => ({x} : Multiset α)) w := by
  have empty := view_nil (bagTheory_holds.mp bag).1
  have := bag_view_adds bag [] w
  rw [List.nil_append, empty, zero_add] at this
  rw [this, FreeAddMonoid.lift_apply]
  induction toList w with
  | nil => rfl
  | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      rw [← Multiset.cons_coe, Multiset.singleton_add]

/-- **The bag's add histories are the free commutative monoid**: two have the
same view exactly when commutation relates their words. -/
theorem bag_view_eq_iff (bag : bagTheory.Holds B) (w w' : FreeAddMonoid α) :
    view B (adds w) = view B (adds w') ↔ addConGen commutation w w' := by
  have empty := view_nil (bagTheory_holds.mp bag).1
  rw [addConGen_commutation_iff, ← List.nil_append (adds w), ← List.nil_append (adds w'),
    bag_view_adds bag, bag_view_adds bag, empty, zero_add, zero_add]

/-- A set's view holds each atom once. -/
theorem set_view_nodup (set : setTheory.Holds B) (history : List (Command α)) :
    (view B history).Nodup := by
  rw [setTheory_eq_mapTheory_id] at set
  simpa using functionalDependency_of_map set history

/-- A set's view is its support. -/
theorem set_view_eq_toFinset (set : setTheory.Holds B) (history : List (Command α)) :
    view B history = (view B history).toFinset.val := by
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (set_view_nodup set history)]

/-- **The set adds the word's support**: after any history, an add history
joins its atoms to the view. -/
theorem set_view_adds (set : setTheory.Holds B) (history : List (Command α))
    (w : FreeAddMonoid α) :
    (view B (history ++ adds w)).toFinset = (view B history).toFinset ∪ (toList w).toFinset := by
  obtain ⟨-, -, fresh, idem⟩ := setTheory_holds.mp set
  suffices ∀ (l : List α) (history : List (Command α)),
      (view B (history ++ adds (ofList l))).toFinset = (view B history).toFinset ∪ l.toFinset from
    this (toList w) history
  intro l
  induction l with
  | nil => intro history; simp
  | cons x l ih =>
      intro history
      have one : (view B (history ++ [.add x])).toFinset = insert x (view B history).toFinset := by
        by_cases member : x ∈ view B history
        · rw [idem history x member, Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr member)]
        · rw [fresh history x (fun y inside same => member ((show y = x from same) ▸ inside)),
            Multiset.toFinset_cons]
      rw [history_append_adds, ih, one, List.toFinset_cons, Finset.insert_union,
        Finset.union_insert]

/-- **The set's add histories are the free commutative idempotent monoid**:
two have the same view exactly when commutation and idempotence relate their
words. -/
theorem set_view_eq_iff (set : setTheory.Holds B) (w w' : FreeAddMonoid α) :
    view B (adds w) = view B (adds w') ↔ addConGen commutationIdempotence w w' := by
  have empty : (view B []).toFinset = ∅ := by
    rw [view_nil (setTheory_holds.mp set).1]
    rfl
  have support : ∀ w, (view B (adds w)).toFinset = (toList w).toFinset := fun w => by
    have := set_view_adds set [] w
    rwa [List.nil_append, empty, Finset.empty_union] at this
  rw [addConGen_commutation_idempotence_iff]
  constructor
  · intro same
    rw [← support, ← support, same]
  · intro same
    rw [set_view_eq_toFinset set (adds w), set_view_eq_toFinset set (adds w'), support, support,
      same]

end Kinds

/-! ## `match` factors through the free object -/

section Match

variable {β : Type v}

/-- **`match` on a bag is the monoid homomorphism out of the free commutative
monoid that single atoms determine.** -/
theorem matchView_eq_multisetLift (answers : α → List β) (v : Multiset α) :
    matchView answers v = multisetLift (fun a => (answers a : Multiset β)) v := rfl

theorem matchView_add (answers : α → List β) (v v' : Multiset α) :
    matchView answers (v + v') = matchView answers v + matchView answers v' := by
  rw [matchView_eq_multisetLift, matchView_eq_multisetLift, matchView_eq_multisetLift, map_add]

/-- **`match` is the only such homomorphism**: a homomorphism out of the bags
with the answers of `match` on single atoms is `match`. -/
theorem matchView_unique (answers : α → List β) (g : Multiset α →+ Multiset β)
    (single : ∀ a, g {a} = answers a) (v : Multiset α) : g v = matchView answers v := by
  have lift : g = multisetLift (fun a => (answers a : Multiset β)) :=
    Multiset.addHom_ext fun a => by rw [single]; simp
  rw [lift, matchView_eq_multisetLift]

/-- **On a set, the answers of `match` as a set are the join-homomorphism out
of the free bounded join-semilattice that single atoms determine.** -/
theorem matchView_toFinset [DecidableEq α] [DecidableEq β] (answers : α → List β)
    (v : Multiset α) :
    (matchView answers v).toFinset = finsetLift (fun a => (answers a).toFinset) v.toFinset := by
  rw [finsetLift_apply]
  induction v using Multiset.induction_on with
  | empty => simp [SpaceKindTheories.matchView]
  | cons a v ih =>
      rw [Multiset.toFinset_cons, Finset.sup_insert, ← ih, ← Multiset.singleton_add, matchView_add,
        Multiset.toFinset_add, Finset.sup_eq_union]
      congr 1
      simp [SpaceKindTheories.matchView]

end Match

/-! ## Adds commute -/

section Commute

variable [DecidableEq α] {K : Type*}

/-- **Adds commute**: after every history, two adds in either order leave the
same view. -/
def addsCommute : Law α := fun B =>
  ∀ history x y, view B (history ++ [.add x, .add y]) = view B (history ++ [.add y, .add x])

variable {B : Behaviour α}

omit [DecidableEq α] in
theorem append_two (history : List (Command α)) (x y : α) :
    history ++ [.add x, .add y] = (history ++ [.add x]) ++ [.add y] := by simp

/-- **Every bag's adds commute.** -/
theorem bag_addsCommute (bag : bagTheory.Holds B) : addsCommute B := by
  obtain ⟨-, -, add⟩ := bagTheory_holds.mp bag
  intro history x y
  rw [append_two, append_two, add, add, add, add, Multiset.cons_swap]

/-- In a map, an add whose key differs from `k` keeps every row of key `k`
and holds no other row of that key. -/
theorem map_rows_of_key_ne {key : α → K} {ρ : Resolution key} (map : (mapTheory key ρ).Holds B)
    (history : List (Command α)) {x : α} {k : K} (different : key x ≠ k) (w : α) (keyed : key w = k) :
    w ∈ view B (history ++ [.add x]) ↔ w ∈ view B history := by
  obtain ⟨-, -, fresh, resolve⟩ := (mapTheory_holds key ρ).mp map
  have notX : w ≠ x := fun same => different ((congrArg key same).symm.trans keyed)
  by_cases free : ∀ y ∈ view B history, key y ≠ key x
  · rw [fresh history x free, Multiset.mem_cons, or_iff_right notX]
  · obtain ⟨z, member, held⟩ : ∃ z ∈ view B history, key z = key x := by simpa using free
    have notZ : w ≠ z := fun same =>
      different (held.symm.trans ((congrArg key same).symm.trans keyed))
    have notResolved : w ≠ ρ.resolve z x := fun same =>
      different ((ρ.key_resolve z x held).symm.trans ((congrArg key same).symm.trans keyed))
    rw [resolve history x z member held, Multiset.mem_cons, or_iff_right notResolved,
      Multiset.mem_erase_of_ne notZ]

/-- **Adds of different keys commute in every map.** -/
theorem map_adds_commute_of_key_ne {key : α → K} {ρ : Resolution key}
    (map : (mapTheory key ρ).Holds B) (history : List (Command α)) {x y : α}
    (different : key x ≠ key y) :
    view B (history ++ [.add x, .add y]) = view B (history ++ [.add y, .add x]) := by
  obtain ⟨-, -, fresh, resolve⟩ := (mapTheory_holds key ρ).mp map
  rw [append_two, append_two]
  have keepsY := map_rows_of_key_ne map history different
  have keepsX := map_rows_of_key_ne map history (Ne.symm different)
  by_cases freeX : ∀ w ∈ view B history, key w ≠ key x <;>
    by_cases freeY : ∀ w ∈ view B history, key w ≠ key y
  · have freeY' : ∀ w ∈ view B (history ++ [.add x]), key w ≠ key y := fun w inside same =>
      freeY w ((keepsY w same).mp inside) same
    have freeX' : ∀ w ∈ view B (history ++ [.add y]), key w ≠ key x := fun w inside same =>
      freeX w ((keepsX w same).mp inside) same
    rw [fresh _ y freeY', fresh _ x freeX', fresh _ x freeX, fresh _ y freeY, Multiset.cons_swap]
  · obtain ⟨zy, memberY, heldY⟩ : ∃ z ∈ view B history, key z = key y := by simpa using freeY
    have freeX' : ∀ w ∈ view B (history ++ [.add y]), key w ≠ key x := fun w inside same =>
      freeX w ((keepsX w same).mp inside) same
    have zyNotX : zy ≠ x := fun same => different ((congrArg key same).symm.trans heldY)
    rw [resolve _ y zy ((keepsY zy heldY).mpr memberY) heldY, fresh _ x freeX', fresh _ x freeX,
      resolve _ y zy memberY heldY, Multiset.erase_cons_tail _ (Ne.symm zyNotX),
      Multiset.cons_swap]
  · obtain ⟨zx, memberX, heldX⟩ : ∃ z ∈ view B history, key z = key x := by simpa using freeX
    have freeY' : ∀ w ∈ view B (history ++ [.add x]), key w ≠ key y := fun w inside same =>
      freeY w ((keepsY w same).mp inside) same
    have zxNotY : zx ≠ y := fun same => different (heldX.symm.trans (congrArg key same))
    rw [fresh _ y freeY', resolve _ x zx ((keepsX zx heldX).mpr memberX) heldX, fresh _ y freeY,
      resolve _ x zx memberX heldX, Multiset.erase_cons_tail _ (Ne.symm zxNotY),
      Multiset.cons_swap]
  · obtain ⟨zx, memberX, heldX⟩ : ∃ z ∈ view B history, key z = key x := by simpa using freeX
    obtain ⟨zy, memberY, heldY⟩ : ∃ z ∈ view B history, key z = key y := by simpa using freeY
    have resolvedX : ρ.resolve zx x ≠ zy := fun same =>
      different ((ρ.key_resolve zx x heldX).symm.trans ((congrArg key same).trans heldY))
    have resolvedY : ρ.resolve zy y ≠ zx := fun same =>
      different ((ρ.key_resolve zy y heldY).symm.trans ((congrArg key same).trans heldX)).symm
    rw [resolve _ y zy ((keepsY zy heldY).mpr memberY) heldY,
      resolve _ x zx ((keepsX zx heldX).mpr memberX) heldX, resolve _ x zx memberX heldX,
      resolve _ y zy memberY heldY, Multiset.erase_cons_tail _ resolvedX,
      Multiset.erase_cons_tail _ resolvedY, Multiset.erase_comm, Multiset.cons_swap]

/-- **A map's adds commute exactly when its resolution commutes and acts
commutatively on each key**: two atoms of one key resolve alike in either
order, alone or against a held row. -/
theorem map_addsCommute_iff {key : α → K} {ρ : Resolution key} (map : (mapTheory key ρ).Holds B) :
    addsCommute B ↔
      (∀ x y, key x = key y → ρ.resolve x y = ρ.resolve y x) ∧
        ∀ z x y, key z = key x → key x = key y →
          ρ.resolve (ρ.resolve z x) y = ρ.resolve (ρ.resolve z y) x := by
  obtain ⟨empty, -, fresh, resolve⟩ := (mapTheory_holds key ρ).mp map
  constructor
  · intro commute
    refine ⟨fun x y keyed => ?_, fun z x y first second => ?_⟩
    · have same := commute [] x y
      rw [List.nil_append, List.nil_append, view_add_add empty fresh keyed resolve,
        view_add_add empty fresh keyed.symm resolve] at same
      exact Multiset.singleton_inj.mp same
    · have same := commute [.add z] x y
      have three : ∀ a b, key z = key a → key a = key b →
          view B ([.add z] ++ [.add a, .add b]) = {ρ.resolve (ρ.resolve z a) b} := by
        intro a b za ab
        have two : view B [.add z, .add a] = {ρ.resolve z a} := view_add_add empty fresh za resolve
        have member : ρ.resolve z a ∈ view B [.add z, .add a] := by rw [two]; simp
        rw [show [Command.add z] ++ [.add a, .add b] = [.add z, .add a] ++ [.add b] from rfl,
          resolve _ b _ member ((ρ.key_resolve z a za).trans ab), two, Multiset.erase_singleton]
        rfl
      rw [three x y first second, three y x (first.trans second) second.symm] at same
      exact Multiset.singleton_inj.mp same
  · rintro ⟨pairs, triples⟩ history x y
    by_cases keyed : key x = key y
    · rw [append_two, append_two]
      by_cases free : ∀ w ∈ view B history, key w ≠ key x
      · have freeY : ∀ w ∈ view B history, key w ≠ key y := fun w inside same =>
          free w inside (same.trans keyed.symm)
        have memberX : x ∈ view B (history ++ [.add x]) := by
          rw [fresh _ x free]
          exact Multiset.mem_cons_self _ _
        have memberY : y ∈ view B (history ++ [.add y]) := by
          rw [fresh _ y freeY]
          exact Multiset.mem_cons_self _ _
        rw [resolve _ y x memberX keyed, resolve _ x y memberY keyed.symm, fresh _ x free,
          fresh _ y freeY, Multiset.erase_cons_head, Multiset.erase_cons_head, pairs x y keyed]
      · obtain ⟨z, member, held⟩ : ∃ z ∈ view B history, key z = key x := by simpa using free
        have heldY : key z = key y := held.trans keyed
        have memberX : ρ.resolve z x ∈ view B (history ++ [.add x]) := by
          rw [resolve _ x z member held]
          exact Multiset.mem_cons_self _ _
        have memberY : ρ.resolve z y ∈ view B (history ++ [.add y]) := by
          rw [resolve _ y z member heldY]
          exact Multiset.mem_cons_self _ _
        rw [resolve _ y _ memberX ((ρ.key_resolve z x held).trans keyed),
          resolve _ x _ memberY ((ρ.key_resolve z y heldY).trans keyed.symm),
          resolve _ x z member held, resolve _ y z member heldY, Multiset.erase_cons_head,
          Multiset.erase_cons_head, triples z x y held keyed]
    · exact map_adds_commute_of_key_ne map history keyed

/-- **A refusing map's adds commute exactly when its key is injective.** -/
theorem map_refuse_addsCommute_iff {key : α → K} (map : (mapTheory key (.refuse key)).Holds B) :
    addsCommute B ↔ Function.Injective key := by
  rw [map_addsCommute_iff map]
  exact ⟨fun conditions x y keyed => conditions.1 x y keyed,
    fun injective => ⟨fun x y keyed => injective keyed, fun _ _ _ _ _ => rfl⟩⟩

/-- **A replacing map's adds commute exactly when its key is injective.** -/
theorem map_replace_addsCommute_iff {key : α → K} (map : (mapTheory key (.replace key)).Holds B) :
    addsCommute B ↔ Function.Injective key := by
  rw [map_addsCommute_iff map]
  exact ⟨fun conditions x y keyed => (conditions.1 x y keyed).symm,
    fun injective => ⟨fun x y keyed => (injective keyed).symm,
      fun _ x y _ keyed => (injective keyed).symm⟩⟩

/-- **Every set's adds commute.** -/
theorem set_addsCommute (set : setTheory.Holds B) : addsCommute B := by
  rw [setTheory_eq_mapTheory_id] at set
  exact (map_refuse_addsCommute_iff set).mpr Function.injective_id

/-- **The log's reads commute only when there is at most one atom.** -/
theorem log_reads_commute_iff {removal : End} (log : (logTheory removal).Holds B) :
    (∀ history x y, B (history ++ [.add x, .add y]) = B (history ++ [.add y, .add x])) ↔
      ∀ x y : α, x = y := by
  constructor
  · intro commute x y
    have := commute [] x y
    rw [show ([] : List (Command α)) ++ [.add x, .add y] = adds (.ofList [x, y]) from rfl,
      show ([] : List (Command α)) ++ [.add y, .add x] = adds (.ofList [y, x]) from rfl,
      log_reads_eq_iff log] at this
    exact (List.cons.inj (FreeAddMonoid.toListEquiv.symm.injective this)).1
  · intro all history x y
    rw [all x y]

end Commute

/-! ## The map is the log modulo its key resolution -/

section MapQuotient

open FreeAddMonoid (of toList ofList)

variable [DecidableEq α] {K : Type*} [DecidableEq K]

/-- **The relations of a key resolution**: atoms of different keys commute,
and two adjacent atoms of one key equal their resolution. -/
def keyedRelations (key : α → K) (resolve : α → α → α) (w w' : FreeAddMonoid α) : Prop :=
  (∃ x y, key x ≠ key y ∧ w = of x + of y ∧ w' = of y + of x) ∨
    ∃ x y, key x = key y ∧ w = of x + of y ∧ w' = of (resolve x y)

/-- A resolution is **associative on each key** when resolving three atoms of
one key does not depend on the grouping. -/
def AssociativeOnKeys (key : α → K) (resolve : α → α → α) : Prop :=
  ∀ z x y, key z = key x → key x = key y → resolve (resolve z x) y = resolve z (resolve x y)

omit [DecidableEq α] [DecidableEq K] in
theorem refuse_associative (key : α → K) : AssociativeOnKeys key (Resolution.refuse key).resolve :=
  fun _ _ _ _ _ => rfl

omit [DecidableEq α] [DecidableEq K] in
theorem replace_associative (key : α → K) :
    AssociativeOnKeys key (Resolution.replace key).resolve :=
  fun _ _ _ _ _ => rfl

variable (key : α → K) (ρ : Resolution key)

/-- The rows after adding the atoms of a list to rows, as the reference map
keeps them. -/
def rowsAfter (rows : List α) (l : List α) : List α := l.foldl (mapAdd key ρ.resolve) rows

variable {key ρ}

theorem rowsAfter_keys_nodup {rows : List α} (nodup : (rows.map key).Nodup) (l : List α) :
    ((rowsAfter key ρ rows l).map key).Nodup := by
  induction l generalizing rows with
  | nil => exact nodup
  | cons x l ih => exact ih (mapAdd_keys_nodup ρ nodup x)

theorem rowsAfter_append (rows l l' : List α) :
    rowsAfter key ρ rows (l ++ l') = rowsAfter key ρ (rowsAfter key ρ rows l) l' := List.foldl_append

theorem mapMachine_run_adds (rows : List α) (l : List α) :
    (mapMachine key ρ).run (adds (ofList rows) ++ adds (ofList l)) =
      rowsAfter key ρ ((mapMachine key ρ).run (adds (ofList rows))) l := by
  induction l using List.reverseRecOn with
  | nil => simp [adds, rowsAfter]
  | append_singleton l x ih =>
      rw [show adds (ofList (l ++ [x])) = adds (ofList l) ++ [.add x] by simp [adds],
        ← List.append_assoc, run_append_singleton, ih, rowsAfter_append]
      rfl

/-- Key-functional rows are reached by adding them in order. -/
theorem rowsAfter_nil_of_nodup {rows : List α} (nodup : (rows.map key).Nodup) :
    rowsAfter key ρ [] rows = rows := by
  induction rows using List.reverseRecOn with
  | nil => rfl
  | append_singleton rows x ih =>
      rw [List.map_append, List.nodup_append] at nodup
      rw [rowsAfter_append, ih nodup.1]
      show mapAdd key ρ.resolve rows x = rows ++ [x]
      refine mapAdd_of_fresh _ fun y member same => ?_
      exact nodup.2.2 (key y) (List.mem_map_of_mem member) (key x) (List.mem_singleton_self _) same

theorem mapMachine_run_of_nodup {rows : List α} (nodup : (rows.map key).Nodup) :
    (mapMachine key ρ).run (adds (ofList rows)) = rows := by
  have := mapMachine_run_adds (key := key) (ρ := ρ) [] rows
  simp only [adds_ofList, List.map_nil, List.nil_append] at this
  rw [adds_ofList, this]
  exact rowsAfter_nil_of_nodup nodup

/-- Rows with the same bag take an add to rows with the same bag. -/
theorem mapAdd_coe {first second : List α} (nodup₁ : (first.map key).Nodup)
    (nodup₂ : (second.map key).Nodup) (same : (first : Multiset α) = second) (x : α) :
    (mapAdd key ρ.resolve first x : Multiset α) = mapAdd key ρ.resolve second x := by
  have members : ∀ y, y ∈ first ↔ y ∈ second := fun y => by
    rw [← Multiset.mem_coe, same, Multiset.mem_coe]
  by_cases free : ∀ y ∈ first, key y ≠ key x
  · rw [mapAdd_of_fresh _ free, mapAdd_of_fresh _ fun y member => free y ((members y).mpr member),
      coe_append_singleton, coe_append_singleton, same]
  · obtain ⟨y, member, held⟩ : ∃ y ∈ first, key y = key x := by simpa using free
    rw [mapAdd_of_held _ nodup₁ member held, mapAdd_of_held _ nodup₂ ((members y).mp member) held,
      coe_replace member, coe_replace ((members y).mp member), same]

theorem rowsAfter_coe {first second : List α} (nodup₁ : (first.map key).Nodup)
    (nodup₂ : (second.map key).Nodup) (same : (first : Multiset α) = second) (l : List α) :
    (rowsAfter key ρ first l : Multiset α) = rowsAfter key ρ second l := by
  induction l generalizing first second with
  | nil => exact same
  | cons x l ih =>
      exact ih (mapAdd_keys_nodup ρ nodup₁ x) (mapAdd_keys_nodup ρ nodup₂ x)
        (mapAdd_coe nodup₁ nodup₂ same x)

/-- Adds of different keys commute on rows. -/
theorem mapAdd_mapAdd_comm {rows : List α} (nodup : (rows.map key).Nodup) {x y : α}
    (different : key x ≠ key y) :
    (mapAdd key ρ.resolve (mapAdd key ρ.resolve rows x) y : Multiset α) =
      mapAdd key ρ.resolve (mapAdd key ρ.resolve rows y) x := by
  have commute := map_adds_commute_of_key_ne (mapMachine_models_map key ρ) (adds (ofList rows))
    different
  rw [append_two, append_two] at commute
  unfold view at commute
  rw [mapMachine_read_add, mapMachine_read_add, run_append_singleton, run_append_singleton,
    mapMachine_run_of_nodup nodup] at commute
  exact commute

/-- Under an associative resolution, two adds of one key are the add of their
resolution, on rows. -/
theorem mapAdd_mapAdd_resolve (assoc : AssociativeOnKeys key ρ.resolve) {rows : List α}
    (nodup : (rows.map key).Nodup) {x y : α} (keyed : key x = key y) :
    (mapAdd key ρ.resolve (mapAdd key ρ.resolve rows x) y : Multiset α) =
      mapAdd key ρ.resolve rows (ρ.resolve x y) := by
  have resolvedKey : key (ρ.resolve x y) = key x := (ρ.key_resolve x y keyed).trans keyed.symm
  by_cases free : ∀ z ∈ rows, key z ≠ key x
  · have appended : mapAdd key ρ.resolve rows x = rows ++ [x] := mapAdd_of_fresh _ free
    have nodup' : ((rows ++ [x]).map key).Nodup := appended ▸ mapAdd_keys_nodup ρ nodup x
    have member : x ∈ rows ++ [x] := List.mem_append_right _ (List.mem_singleton_self _)
    rw [appended, mapAdd_of_held _ nodup' member keyed,
      mapAdd_of_fresh _ fun z inside same => free z inside (same.trans resolvedKey),
      coe_replace member, coe_append_singleton, coe_append_singleton, Multiset.erase_cons_head]
  · obtain ⟨z, member, held⟩ : ∃ z ∈ rows, key z = key x := by simpa using free
    have first : mapAdd key ρ.resolve rows x = rows.replace z (ρ.resolve z x) :=
      mapAdd_of_held _ nodup member held
    have nodup' : ((rows.replace z (ρ.resolve z x)).map key).Nodup := first ▸ mapAdd_keys_nodup ρ nodup x
    have member' : ρ.resolve z x ∈ rows.replace z (ρ.resolve z x) := by
      rw [← Multiset.mem_coe, coe_replace member]
      exact Multiset.mem_cons_self _ _
    rw [first, mapAdd_of_held _ nodup' member' ((ρ.key_resolve z x held).trans keyed),
      mapAdd_of_held _ nodup member (held.trans resolvedKey.symm), coe_replace member',
      coe_replace member, coe_replace member, Multiset.erase_cons_head,
      assoc z x y held keyed]

/-- An atom moves past rows of other keys. -/
theorem rowsAfter_move {rows : List α} (nodup : (rows.map key).Nodup) {x : α} {l : List α}
    (others : ∀ z ∈ l, key z ≠ key x) :
    (rowsAfter key ρ rows (l ++ [x]) : Multiset α) = rowsAfter key ρ rows (x :: l) := by
  induction l generalizing rows with
  | nil => rfl
  | cons z l ih =>
      have here : key z ≠ key x := others z List.mem_cons_self
      have later := ih (mapAdd_keys_nodup ρ nodup z) fun w inside => others w (List.mem_cons_of_mem _ inside)
      change (rowsAfter key ρ (mapAdd key ρ.resolve rows z) (l ++ [x]) : Multiset α) =
        rowsAfter key ρ (mapAdd key ρ.resolve (mapAdd key ρ.resolve rows x) z) l
      rw [later]
      exact rowsAfter_coe (mapAdd_keys_nodup ρ (mapAdd_keys_nodup ρ nodup z) x)
        (mapAdd_keys_nodup ρ (mapAdd_keys_nodup ρ nodup x) z)
        (mapAdd_mapAdd_comm nodup here) l

omit [DecidableEq α] [DecidableEq K] in
/-- Splitting key-functional rows at the row of a key. -/
theorem split_at_key {rows : List α} (nodup : (rows.map key).Nodup) {y : α} (member : y ∈ rows) :
    ∃ pre post, rows = pre ++ y :: post ∧ y ∉ pre ∧ ∀ z ∈ post, key z ≠ key y := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem member
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at nodup
  refine ⟨pre, post, rfl, fun inside => ?_, fun z inside same => ?_⟩
  · exact nodup.2.2 (key y) (List.mem_map_of_mem inside) (key y) List.mem_cons_self rfl
  · exact nodup.2.1.1 (same ▸ List.mem_map_of_mem inside)

theorem mapAdd_split {rows pre post : List α} {x y : α} (split : rows = pre ++ y :: post)
    (absent : y ∉ pre) (nodup : (rows.map key).Nodup) (keyed : key y = key x) :
    mapAdd key ρ.resolve rows x = pre ++ ρ.resolve y x :: post := by
  have member : y ∈ rows := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  rw [mapAdd_of_held _ nodup member keyed, split, List.replace_append_right absent,
    List.replace_cons_self]

/-- **Under an associative resolution, adding a list acts as adding its rows.** -/
theorem rowsAfter_rows (assoc : AssociativeOnKeys key ρ.resolve) {rows : List α}
    (nodup : (rows.map key).Nodup) (l : List α) :
    (rowsAfter key ρ rows l : Multiset α) = rowsAfter key ρ rows (rowsAfter key ρ [] l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
      have inner := rowsAfter_keys_nodup (key := key) (ρ := ρ) (rows := []) List.nodup_nil l
      have left : (rowsAfter key ρ rows (l ++ [x]) : Multiset α) =
          rowsAfter key ρ rows (rowsAfter key ρ [] l ++ [x]) := by
        rw [rowsAfter_append, rowsAfter_append]
        exact mapAdd_coe (rowsAfter_keys_nodup nodup l) (rowsAfter_keys_nodup nodup _) ih x
      rw [left, rowsAfter_append [] l [x]]
      change _ = (rowsAfter key ρ rows (mapAdd key ρ.resolve (rowsAfter key ρ [] l) x) :
        Multiset α)
      by_cases free : ∀ z ∈ rowsAfter key ρ [] l, key z ≠ key x
      · rw [mapAdd_of_fresh _ free]
      · obtain ⟨y, member, held⟩ : ∃ y ∈ rowsAfter key ρ [] l, key y = key x := by simpa using free
        obtain ⟨pre, post, split, absent, others⟩ := split_at_key inner member
        rw [mapAdd_split split absent inner held, split, List.append_assoc, List.cons_append,
          rowsAfter_append, rowsAfter_append]
        have middle := rowsAfter_keys_nodup (ρ := ρ) nodup pre
        change (rowsAfter key ρ (mapAdd key ρ.resolve (rowsAfter key ρ rows pre) y) (post ++ [x]) :
          Multiset α) = rowsAfter key ρ (mapAdd key ρ.resolve (rowsAfter key ρ rows pre)
            (ρ.resolve y x)) post
        rw [rowsAfter_move (mapAdd_keys_nodup ρ middle y)
          fun z inside same => others z inside (same.trans held.symm)]
        exact rowsAfter_coe (mapAdd_keys_nodup ρ (mapAdd_keys_nodup ρ middle y) x)
          (mapAdd_keys_nodup ρ middle _) (mapAdd_mapAdd_resolve assoc middle held) post

/-- Permuted key-functional lists act alike. -/
theorem rowsAfter_perm {l l' : List α} (perm : l.Perm l') :
    (l.map key).Nodup → ∀ {rows : List α}, (rows.map key).Nodup →
      (rowsAfter key ρ rows l : Multiset α) = rowsAfter key ρ rows l' := by
  induction perm with
  | nil => intro _ _ _; rfl
  | cons x _ ih =>
      intro nodup rows rowsNodup
      exact ih (List.nodup_cons.mp nodup).2 (mapAdd_keys_nodup ρ rowsNodup x)
  | swap x y l =>
      intro nodup rows rowsNodup
      have different : key y ≠ key x := fun same =>
        (List.nodup_cons.mp nodup).1 (by rw [same]; exact List.mem_cons_self)
      change (rowsAfter key ρ (mapAdd key ρ.resolve (mapAdd key ρ.resolve rows y) x) l :
        Multiset α) = rowsAfter key ρ (mapAdd key ρ.resolve (mapAdd key ρ.resolve rows x) y) l
      exact rowsAfter_coe (mapAdd_keys_nodup ρ (mapAdd_keys_nodup ρ rowsNodup y) x)
        (mapAdd_keys_nodup ρ (mapAdd_keys_nodup ρ rowsNodup x) y)
        (mapAdd_mapAdd_comm rowsNodup different) l
  | trans first _ ih₁ ih₂ =>
      intro nodup rows rowsNodup
      exact (ih₁ nodup rowsNodup).trans (ih₂ ((first.map key).nodup_iff.mp nodup) rowsNodup)

omit [DecidableEq α] [DecidableEq K] in
/-- The relations of the key resolution, on words: an atom moves past atoms of
other keys. -/
theorem addConGen_move {x : α} {l : List α} (others : ∀ z ∈ l, key z ≠ key x) :
    addConGen (keyedRelations key ρ.resolve) (ofList (l ++ [x])) (ofList (x :: l)) := by
  induction l with
  | nil => exact (addConGen (keyedRelations key ρ.resolve)).refl _
  | cons z l ih =>
      have later := ih fun w inside => others w (List.mem_cons_of_mem _ inside)
      have swap : addConGen (keyedRelations key ρ.resolve) (of z + of x) (of x + of z) :=
        AddConGen.Rel.of _ _ (Or.inl ⟨z, x, others z List.mem_cons_self, rfl, rfl⟩)
      exact ((addConGen (keyedRelations key ρ.resolve)).add
        ((addConGen (keyedRelations key ρ.resolve)).refl (of z)) later).trans
        ((addConGen (keyedRelations key ρ.resolve)).add swap
          ((addConGen (keyedRelations key ρ.resolve)).refl (ofList l)))

/-- Every word is congruent to its rows under the relations of the key
resolution. -/
theorem addConGen_rows (l : List α) :
    addConGen (keyedRelations key ρ.resolve) (ofList l) (ofList (rowsAfter key ρ [] l)) := by
  induction l using List.reverseRecOn with
  | nil => exact (addConGen (keyedRelations key ρ.resolve)).refl _
  | append_singleton l x ih =>
      have inner := rowsAfter_keys_nodup (key := key) (ρ := ρ) (rows := []) List.nodup_nil l
      have step : addConGen (keyedRelations key ρ.resolve) (ofList (l ++ [x]))
          (ofList (rowsAfter key ρ [] l ++ [x])) :=
        (addConGen (keyedRelations key ρ.resolve)).add ih
          ((addConGen (keyedRelations key ρ.resolve)).refl (of x))
      rw [rowsAfter_append]
      change addConGen _ _ (ofList (mapAdd key ρ.resolve (rowsAfter key ρ [] l) x))
      refine step.trans ?_
      by_cases free : ∀ z ∈ rowsAfter key ρ [] l, key z ≠ key x
      · rw [mapAdd_of_fresh _ free]
        exact (addConGen (keyedRelations key ρ.resolve)).refl _
      · obtain ⟨y, member, held⟩ : ∃ y ∈ rowsAfter key ρ [] l, key y = key x := by simpa using free
        obtain ⟨pre, post, split, absent, others⟩ := split_at_key inner member
        rw [mapAdd_split split absent inner held, split, List.append_assoc, List.cons_append]
        have moved := addConGen_move (key := key) (ρ := ρ) (x := x) (l := post)
          fun z inside same => others z inside (same.trans held.symm)
        have resolved : addConGen (keyedRelations key ρ.resolve) (of y + of x) (of (ρ.resolve y x)) :=
          AddConGen.Rel.of _ _ (Or.inr ⟨y, x, held, rfl, rfl⟩)
        have inPlace : addConGen (keyedRelations key ρ.resolve) (ofList (y :: (post ++ [x])))
            (ofList (ρ.resolve y x :: post)) :=
          ((addConGen (keyedRelations key ρ.resolve)).add
            ((addConGen (keyedRelations key ρ.resolve)).refl (of y)) moved).trans
            ((addConGen (keyedRelations key ρ.resolve)).add resolved
              ((addConGen (keyedRelations key ρ.resolve)).refl (ofList post)))
        exact (addConGen (keyedRelations key ρ.resolve)).add
          ((addConGen (keyedRelations key ρ.resolve)).refl (ofList pre)) inPlace

omit [DecidableEq α] [DecidableEq K] in
/-- Permuted key-functional words are congruent under the relations of the key
resolution. -/
theorem addConGen_perm {l l' : List α} (perm : l.Perm l') (nodup : (l.map key).Nodup) :
    addConGen (keyedRelations key ρ.resolve) (ofList l) (ofList l') := by
  induction perm with
  | nil => exact (addConGen (keyedRelations key ρ.resolve)).refl _
  | cons x _ ih =>
      exact (addConGen (keyedRelations key ρ.resolve)).add
        ((addConGen (keyedRelations key ρ.resolve)).refl (of x)) (ih (List.nodup_cons.mp nodup).2)
  | swap x y l =>
      have different : key y ≠ key x := fun same =>
        (List.nodup_cons.mp nodup).1 (by rw [same]; exact List.mem_cons_self)
      exact (addConGen (keyedRelations key ρ.resolve)).add
        (AddConGen.Rel.of (of y + of x) (of x + of y) (Or.inl ⟨y, x, different, rfl, rfl⟩))
        ((addConGen (keyedRelations key ρ.resolve)).refl (ofList l))
  | trans first _ ih₁ ih₂ => exact (ih₁ nodup).trans (ih₂ ((first.map key).nodup_iff.mp nodup))

/-- The views of a map model after add histories are the rows of the
reference map. -/
theorem map_view_adds {B : Behaviour α} (map : (mapTheory key ρ).Holds B) (w : FreeAddMonoid α) :
    view B (adds w) = rowsAfter key ρ [] (toList w) := by
  rw [map_determines_view map (mapMachine_models_map key ρ)]
  have := mapMachine_run_adds (key := key) (ρ := ρ) [] (toList w)
  simp only [adds_ofList, List.map_nil, List.nil_append] at this
  unfold view
  rw [mapMachine_read, show adds w = adds (ofList (toList w)) from rfl, adds_ofList, this]
  rfl

/-- **The map is the log modulo its key resolution.** Under a resolution
associative on each key, two add histories of a map have the same view exactly
when their words are congruent under the relations of the key resolution:
atoms of different keys commute, and two adjacent atoms of one key equal their
resolution. -/
theorem map_view_eq_iff {B : Behaviour α} (map : (mapTheory key ρ).Holds B)
    (assoc : AssociativeOnKeys key ρ.resolve) (w w' : FreeAddMonoid α) :
    view B (adds w) = view B (adds w') ↔ addConGen (keyedRelations key ρ.resolve) w w' := by
  rw [map_view_adds map, map_view_adds map]
  constructor
  · intro same
    have nodup := rowsAfter_keys_nodup (key := key) (ρ := ρ) (rows := []) List.nodup_nil (toList w)
    exact ((addConGen_rows (toList w)).trans
      (addConGen_perm (Multiset.coe_eq_coe.mp same) nodup)).trans
        (addConGen_rows (toList w')).symm
  · intro related
    change AddConGen.Rel _ w w' at related
    induction related with
    | of _ _ h =>
        rcases h with ⟨x, y, different, rfl, rfl⟩ | ⟨x, y, keyed, rfl, rfl⟩
        · exact mapAdd_mapAdd_comm (rows := []) List.nodup_nil different
        · exact mapAdd_mapAdd_resolve assoc (rows := []) List.nodup_nil keyed
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @add a b c d _ _ ih₁ ih₂ =>
        have nodupA := rowsAfter_keys_nodup (key := key) (ρ := ρ) (rows := []) List.nodup_nil
          (toList a)
        have nodupB := rowsAfter_keys_nodup (key := key) (ρ := ρ) (rows := []) List.nodup_nil
          (toList b)
        have nodupC := rowsAfter_keys_nodup (key := key) (ρ := ρ) (rows := []) List.nodup_nil
          (toList c)
        rw [FreeAddMonoid.toList_add, FreeAddMonoid.toList_add, rowsAfter_append, rowsAfter_append,
          rowsAfter_rows assoc nodupA, rowsAfter_rows assoc nodupB,
          rowsAfter_coe nodupA nodupB ih₁,
          rowsAfter_perm (Multiset.coe_eq_coe.mp ih₂) nodupC
            (rowsAfter_keys_nodup (rows := []) List.nodup_nil _)]

/-- **A map's add histories form a monoid modulo the view exactly when its
resolution is associative on each key**: the view is the kernel of a
congruence of the free monoid exactly then. -/
theorem map_view_congruence_iff {B : Behaviour α} (map : (mapTheory key ρ).Holds B) :
    (∃ c : AddCon (FreeAddMonoid α), ∀ w w', c w w' ↔ view B (adds w) = view B (adds w')) ↔
      AssociativeOnKeys key ρ.resolve := by
  constructor
  · rintro ⟨c, kernel⟩ z x y first second
    obtain ⟨empty, -, fresh, resolve⟩ := (mapTheory_holds key ρ).mp map
    have resolvedKey : key (ρ.resolve x y) = key z :=
      ((ρ.key_resolve x y second).trans second.symm).trans first.symm
    have pair : c (of x + of y) (of (ρ.resolve x y)) := (kernel _ _).mpr (by
      rw [adds_add, adds_of, adds_of, adds_of]
      exact (view_add_add empty fresh second resolve).trans (view_add_nil empty fresh _).symm)
    have extended := (kernel _ _).mp (c.add (c.refl (of z)) pair)
    have two : view B [.add z, .add x] = {ρ.resolve z x} := view_add_add empty fresh first resolve
    have member : ρ.resolve z x ∈ view B [.add z, .add x] := by rw [two]; simp
    rw [show adds (of z + (of x + of y)) = [.add z, .add x] ++ [.add y] from rfl,
      show adds (of z + of (ρ.resolve x y)) = [.add z, .add (ρ.resolve x y)] from rfl,
      resolve _ y _ member ((ρ.key_resolve z x first).trans second), two,
      view_add_add empty fresh resolvedKey.symm resolve, Multiset.erase_singleton] at extended
    exact Multiset.singleton_inj.mp extended
  · intro assoc
    exact ⟨addConGen (keyedRelations key ρ.resolve), fun w w' => (map_view_eq_iff map assoc w w').symm⟩

omit [DecidableEq K] in
/-- **The map is not free**: it identifies two distinct atoms of one key with
their resolution, a single atom, which no free object of the Boom hierarchy
does: their supports, hence their bags and their words, differ. -/
theorem map_not_free {B : Behaviour α} (map : (mapTheory key ρ).Holds B) {x y : α}
    (keyed : key x = key y) (different : x ≠ y) :
    view B (adds (of x + of y)) = view B (adds (of (ρ.resolve x y))) ∧
      ¬ addConGen commutationIdempotence (of x + of y) (of (ρ.resolve x y)) := by
  obtain ⟨empty, -, fresh, resolve⟩ := (mapTheory_holds key ρ).mp map
  refine ⟨?_, fun related => ?_⟩
  · rw [adds_add, adds_of, adds_of, adds_of]
    exact (view_add_add empty fresh keyed resolve).trans (view_add_nil empty fresh _).symm
  · have same := congrArg Finset.card ((addConGen_commutation_idempotence_iff _ _).mp related)
    change ([x, y].toFinset).card = ([ρ.resolve x y].toFinset).card at same
    simp [different] at same

end MapQuotient

/-! ## Examples -/

namespace Controls

open FreeAddMonoid (of)

/-- The log keeps the order of its word; the bag forgets it and keeps
repetition; the set forgets both. -/
theorem boom_examples :
    (logMachine (α := ℕ) .front).behaviour (adds (of 1 + of 2)) = [1, 2] ∧
      (logMachine (α := ℕ) .front).behaviour (adds (of 2 + of 1)) = [2, 1] ∧
      view (logMachine (α := ℕ) .front).behaviour (adds (of 1 + of 2)) =
        view (logMachine (α := ℕ) .front).behaviour (adds (of 2 + of 1)) ∧
      view (logMachine (α := ℕ) .front).behaviour (adds (of 1 + of 1)) ≠
        view (logMachine (α := ℕ) .front).behaviour (adds (of 1)) ∧
      view (orderedSetMachine (α := ℕ)).behaviour (adds (of 1 + of 1)) =
        view (orderedSetMachine (α := ℕ)).behaviour (adds (of 1)) := by
  decide

/-- Commutation relates a word to its swap, and does not relate a doubled atom
to the atom; idempotence does. -/
theorem presentation_examples :
    addConGen commutation (of (1 : ℕ) + of 2) (of 2 + of 1) ∧
      ¬ addConGen commutation (of (1 : ℕ) + of 1) (of 1) ∧
      addConGen commutationIdempotence (of (1 : ℕ) + of 1) (of 1) ∧
      ¬ addConGen commutationIdempotence (of (1 : ℕ)) (of 2) := by
  refine ⟨AddConGen.Rel.of _ _ ⟨1, 2, rfl, rfl⟩, ?_, AddConGen.Rel.of _ _ (Or.inr ⟨1, rfl, rfl⟩), ?_⟩
  · rw [addConGen_commutation_iff]
    decide
  · rw [addConGen_commutation_idempotence_iff]
    decide

/-- A refusing map keyed by the first component: atoms of different keys
commute, two atoms of one key resolve to the first, and in either order they
resolve differently. -/
theorem map_quotient_examples :
    view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour (adds (of (0, 1) + of (1, 2))) =
        view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour
          (adds (of (1, 2) + of (0, 1))) ∧
      view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour
          (adds (of (0, 1) + of (0, 2))) =
        view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour (adds (of (0, 1))) ∧
      view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour
          (adds (of (0, 1) + of (0, 2))) ≠
        view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour
          (adds (of (0, 2) + of (0, 1))) := by
  decide

/-- **Refusal and the set are incomparable quotients**: the set relates two
atoms of one key in either order, refusal does not; refusal relates a pair of
them to its first atom, the set does not. -/
theorem map_set_incomparable :
    addConGen commutationIdempotence (of ((0 : ℕ), (1 : ℕ)) + of (0, 2)) (of (0, 2) + of (0, 1)) ∧
      ¬ addConGen (keyedRelations (Prod.fst : ℕ × ℕ → ℕ) (Resolution.refuse (Prod.fst : ℕ × ℕ → ℕ)).resolve)
        (of (0, 1) + of (0, 2)) (of (0, 2) + of (0, 1)) ∧
      addConGen (keyedRelations (Prod.fst : ℕ × ℕ → ℕ) (Resolution.refuse (Prod.fst : ℕ × ℕ → ℕ)).resolve)
        (of (0, 1) + of (0, 2)) (of (0, 1)) ∧
      ¬ addConGen commutationIdempotence (of ((0 : ℕ), (1 : ℕ)) + of (0, 2)) (of (0, 1)) := by
  refine ⟨AddConGen.Rel.of _ _ (Or.inl ⟨_, _, rfl, rfl⟩), ?_,
    AddConGen.Rel.of _ _ (Or.inr ⟨(0, 1), (0, 2), rfl, rfl, rfl⟩),
    (map_not_free (x := ((0 : ℕ), (1 : ℕ))) (y := (0, 2))
      (mapMachine_models_map (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)) rfl (by decide)).2⟩
  rw [← map_view_eq_iff (mapMachine_models_map _ _) (refuse_associative _)]
  decide

/-- A resolution that is not associative: key the first component and resolve
by truncated subtraction of the second. Its view after a pair equals the view
of the pair's resolution, but not after a common first atom: the views of its
add histories are not a quotient monoid. -/
def subtractive : Resolution (Prod.fst : ℕ × ℕ → ℕ) :=
  ⟨fun held added => (held.1, held.2 - added.2), fun _ _ same => same⟩

theorem subtractive_not_congruence :
    view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) subtractive).behaviour (adds (of (0, 3) + of (0, 1))) =
        view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) subtractive).behaviour (adds (of (0, 2))) ∧
      view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) subtractive).behaviour
          (adds (of (0, 5) + (of (0, 3) + of (0, 1)))) ≠
        view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) subtractive).behaviour
          (adds (of (0, 5) + of (0, 2))) ∧
      ¬ AssociativeOnKeys (Prod.fst : ℕ × ℕ → ℕ) subtractive.resolve := by
  refine ⟨by decide, by decide, fun assoc => ?_⟩
  have := assoc (0, 5) (0, 3) (0, 1) rfl rfl
  revert this
  decide

/-- Adds commute in a map keyed by the atom itself, and not in a refusing map
whose key identifies two atoms. -/
theorem addsCommute_examples :
    addsCommute (mapMachine (id : ℕ → ℕ) (.refuse _)).behaviour ∧
      ¬ addsCommute (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour := by
  refine ⟨(map_refuse_addsCommute_iff (mapMachine_models_map _ _)).mpr Function.injective_id,
    fun commute => ?_⟩
  have := (map_refuse_addsCommute_iff (mapMachine_models_map _ _)).mp commute
    (show ((0 : ℕ), (1 : ℕ)).1 = ((0 : ℕ), (2 : ℕ)).1 from rfl)
  revert this
  decide

/-- `match` on a bag adds over a sum of views; the set of answers joins. -/
theorem match_examples :
    matchView (fun n : ℕ => [n, n + 10]) ({1, 2} + {1}) =
        matchView (fun n : ℕ => [n, n + 10]) {1, 2} + matchView (fun n : ℕ => [n, n + 10]) {1} ∧
      (matchView (fun n : ℕ => [n, n + 10]) {1, 2, 1}).toFinset = {1, 11, 2, 12} := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.SpaceKindFreeness
