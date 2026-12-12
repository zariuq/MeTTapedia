module

public import Mettapedia.Languages.MeTTa.SpaceKindViews
import all Mathlib.Data.List.Sort

/-!
# The engine interface every space kind and view is defined over

An engine provides four operations: an empty store, appending a row, erasing
a row, and listing the rows (`Engine`). Two law bundles say what the listing
is: as a bag, an unordered engine (`Engine.BagLaws`), or exactly in insertion
order, with erasure taking the oldest occurrence and closing up, an ordered
engine (`Engine.LogLaws`). An ordered engine is unordered
(`Engine.LogLaws.bagLaws`). A list is an ordered engine (`listEngine`);
CeTTa's swap-removing storage and a counted store, as a counted trie keeps
it, are unordered engines and not ordered ones (`swapEngine_bagLaws`,
`countEngine_bagLaws`, `Controls.swapEngine_not_logLaws`).

**Kinds over the interface.** A kind is defined over an engine by a plan
(`Plan`): for each command, the engine operations it performs, chosen from the
current rows, and an ordering of the rows as its read. Every plan's view is
the engine's rows as a bag (`view_over`).

* Over every unordered engine: the bag (`bag_instance`), the set
  (`set_instance`), the priority space (`priority_instance`), and the map under
  any resolution, refusing, replacing or other (`unorderedMap_instance`). A
  key index, any lookup that finds the row holding a key or reports none
  (`KeyIndex`), may replace the scan: it never changes an answer
  (`indexedMap_behaviour`, `indexedMap_instance`).
* Over every ordered engine: the log (`log_instance`), the ordered set
  (`orderedSet_instance`), the ordered map under any resolution
  (`orderedMap_instance`), each with exactly the reference behaviour.
* **Every kind whose state is its rows is definable** over an ordered engine
  (`Plan.ofStep`, `ofStep_behaviour`): rebuilding the rows realizes any change
  of them (`foldl_rebuild`). The log that removes the newest occurrence, which
  no single delta realizes, is one (`lifoLog_instance`).
* **`match` is the reference `match`**: over any unordered engine the bag
  plan's answers are those of the bag kind (`bag_instance_match`).
* Views are translations, so every view is defined over any model
  (`SpaceKindViews.through`); an overlay is defined over two stores of the
  engine (`overlayOver_view`), and `import!`'s copy appends the rows to an
  empty store (`Engine.rows_copy`, `Engine.view_copy`).

**What needs the order.** Insertion order is three laws (`insertionOrder`),
and only one needs an ordered engine: a new row read last (`appendsLast`). Over
an engine that lists its rows by their bag (`Engine.ListsByBag`), as a counted
store and a sorted store do (`countEngine_listsByBag`,
`sortedEngine_listsByBag`), every plan reads a function of its view
(`reads_eq_of_view_eq`), so no plan reads a new row last
(`appendsLast_not_over`): none defines the log, the ordered set or the ordered
map (`log_not_over`, `orderedSet_not_over`, `orderedMap_not_over`). A resolved
row keeping its place and a removal keeping the order of the rest need no
order from the engine: the map read in key order satisfies both over every
unordered engine (`keyOrderedMap_laws`).

**Each operation is needed.** Without erasing, no plan defines removal
(`erase_needed`); without appending, none stores anything (`append_needed`);
and a plan that does not read the rows defines no refusing map whose key
identifies two atoms (`rows_needed`), although it defines the set
(`obliviousSet_instance`): a delta's effect on an atom's count depends only on
that count (`count_foldl_onBag`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceKindEngine

open Mettapedia.Languages.MeTTa.SpaceKinds
open Mettapedia.Languages.MeTTa.SpaceKindRefinement
open Mettapedia.Languages.MeTTa.SpaceKindTheories
open Mettapedia.Languages.MeTTa.SpaceKindViews

universe u v w

variable {α : Type u}

/-! ## The interface and its laws -/

/-- **The engine interface**: an empty store, appending a row, erasing a row,
and listing the rows. -/
structure Engine (α : Type u) where
  State : Type v
  empty : State
  append : State → α → State
  erase : State → α → State
  rows : State → List α

namespace Engine

variable [DecidableEq α] (E : Engine.{u, v} α)

/-- **An unordered engine**: its rows, as a bag, start empty, gain an appended
row, and lose one occurrence of an erased one. -/
structure BagLaws : Prop where
  rows_empty : E.rows E.empty = []
  rows_append : ∀ state atom,
    (E.rows (E.append state atom) : Multiset α) = atom ::ₘ (E.rows state : Multiset α)
  rows_erase : ∀ state atom,
    (E.rows (E.erase state atom) : Multiset α) = (E.rows state : Multiset α).erase atom

/-- **An ordered engine**: rows in insertion order; erasing takes the oldest
occurrence and closes up. -/
structure LogLaws : Prop where
  rows_empty : E.rows E.empty = []
  rows_append : ∀ state atom, E.rows (E.append state atom) = E.rows state ++ [atom]
  rows_erase : ∀ state atom, E.rows (E.erase state atom) = (E.rows state).erase atom

variable {E}

theorem LogLaws.bagLaws (laws : E.LogLaws) : E.BagLaws :=
  ⟨laws.rows_empty, fun state atom => by rw [laws.rows_append]; exact coe_append_singleton _ atom,
    fun state atom => by rw [laws.rows_erase]; exact (Multiset.coe_erase _ _).symm⟩

end Engine

/-- A list in insertion order: the ordered engine. -/
def listEngine (α : Type u) [DecidableEq α] : Engine.{u, u} α :=
  ⟨List α, [], fun rows atom => rows ++ [atom], List.erase, id⟩

theorem listEngine_logLaws [DecidableEq α] : (listEngine α).LogLaws :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- CeTTa's unordered storage: rows appended, removal swapping the last row
in (`SpaceKindRefinement.swapRemove`). -/
def swapEngine (α : Type u) [DecidableEq α] : Engine.{u, u} α :=
  ⟨List α, [], fun rows atom => rows ++ [atom], swapRemove, id⟩

theorem swapEngine_bagLaws [DecidableEq α] : (swapEngine α).BagLaws :=
  ⟨rfl, fun rows atom => coe_append_singleton rows atom, fun rows atom => coe_swapRemove rows atom⟩

/-- A counted store, as a counted trie keeps it: each atom's count, listed in
some order. -/
noncomputable abbrev countEngine (α : Type u) [DecidableEq α] : Engine.{u, u} α :=
  Engine.mk (α →₀ ℕ) 0 (fun (counts : α →₀ ℕ) atom => counts + Finsupp.single atom 1)
    (fun (counts : α →₀ ℕ) atom => counts - Finsupp.single atom 1)
    (fun (counts : α →₀ ℕ) => (Finsupp.toMultiset counts).toList)

theorem countEngine_bagLaws [DecidableEq α] : (countEngine α).BagLaws := by
  refine ⟨?_, fun counts atom => ?_, fun counts atom => ?_⟩
  · show (Finsupp.toMultiset (0 : α →₀ ℕ)).toList = []
    rw [Finsupp.toMultiset_zero, Multiset.toList_zero]
  · show ((Finsupp.toMultiset (counts + Finsupp.single atom 1)).toList : Multiset α) =
      atom ::ₘ ((Finsupp.toMultiset counts).toList : Multiset α)
    rw [Multiset.coe_toList, Multiset.coe_toList, Finsupp.toMultiset_add,
      Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add]
  · show ((Finsupp.toMultiset (counts - Finsupp.single atom 1)).toList : Multiset α) =
      ((Finsupp.toMultiset counts).toList : Multiset α).erase atom
    rw [Multiset.coe_toList, Multiset.coe_toList, toMultiset_sub_single]

/-! ## Engine operations and plans -/

/-- An engine operation. -/
inductive Delta (α : Type u) where
  | append (atom : α)
  | erase (atom : α)

namespace Delta

variable [DecidableEq α]

/-- An operation's effect on rows in insertion order. -/
def onList : List α → Delta α → List α
  | rows, .append atom => rows ++ [atom]
  | rows, .erase atom => rows.erase atom

/-- An operation's effect on rows as a bag. -/
def onBag : Multiset α → Delta α → Multiset α
  | view, .append atom => atom ::ₘ view
  | view, .erase atom => view.erase atom

end Delta

namespace Engine

variable [DecidableEq α] (E : Engine.{u, v} α)

/-- Perform one engine operation. -/
def apply (state : E.State) : Delta α → E.State
  | .append atom => E.append state atom
  | .erase atom => E.erase state atom

/-- Perform engine operations in order. -/
def perform (state : E.State) (deltas : List (Delta α)) : E.State :=
  deltas.foldl E.apply state

variable {E}

theorem rows_perform_log (laws : E.LogLaws) (state : E.State) (deltas : List (Delta α)) :
    E.rows (E.perform state deltas) = deltas.foldl Delta.onList (E.rows state) := by
  induction deltas generalizing state with
  | nil => rfl
  | cons delta rest ih =>
      show E.rows (E.perform (E.apply state delta) rest) = _
      rw [ih, List.foldl_cons]
      congr 1
      cases delta with
      | append atom => exact laws.rows_append state atom
      | erase atom => exact laws.rows_erase state atom

theorem rows_perform_bag (laws : E.BagLaws) (state : E.State) (deltas : List (Delta α)) :
    (E.rows (E.perform state deltas) : Multiset α) =
      deltas.foldl Delta.onBag (E.rows state : Multiset α) := by
  induction deltas generalizing state with
  | nil => rfl
  | cons delta rest ih =>
      show (E.rows (E.perform (E.apply state delta) rest) : Multiset α) = _
      rw [ih, List.foldl_cons]
      congr 1
      cases delta with
      | append atom => exact laws.rows_append state atom
      | erase atom => exact laws.rows_erase state atom

/-- `import!`'s copy: append every row to an empty store. -/
def copy (E : Engine.{u, v} α) (state : E.State) : E.State :=
  (E.rows state).foldl E.append E.empty

theorem rows_foldl_append (laws : E.LogLaws) (start : E.State) (rows : List α) :
    E.rows (rows.foldl E.append start) = E.rows start ++ rows := by
  induction rows generalizing start with
  | nil => simp
  | cons atom rest ih => rw [List.foldl_cons, ih, laws.rows_append, List.append_assoc]; rfl

/-- Over an ordered engine, the copy has the same rows. -/
theorem rows_copy (laws : E.LogLaws) (state : E.State) : E.rows (E.copy state) = E.rows state := by
  rw [copy, rows_foldl_append laws, laws.rows_empty, List.nil_append]

/-- Over an unordered engine, the copy has the same rows as a bag. -/
theorem view_copy (laws : E.BagLaws) (state : E.State) :
    (E.rows (E.copy state) : Multiset α) = E.rows state := by
  suffices ∀ (start : E.State) (rows : List α), (E.rows (rows.foldl E.append start) : Multiset α) =
      (E.rows start : Multiset α) + rows by
    rw [copy, this, laws.rows_empty, Multiset.coe_nil, zero_add]
  intro start rows
  induction rows generalizing start with
  | nil => simp
  | cons atom rest ih =>
      rw [List.foldl_cons, ih, laws.rows_append, ← Multiset.cons_coe, Multiset.cons_add,
        Multiset.add_cons]

end Engine

/-- **A kind defined over the interface**: for each command, the engine
operations it performs, chosen from the current rows, and the read, an
ordering of the rows. -/
structure Plan (α : Type u) where
  add : List α → α → List (Delta α)
  remove : List α → α → List (Delta α)
  read : List α → List α
  read_perm : ∀ rows, (read rows : Multiset α) = rows

/-- The machine a plan defines over an engine. -/
abbrev Plan.over (P : Plan α) (E : Engine.{u, v} α) [DecidableEq α] :
    Machine.{u, u, v} (Command α) (List α) where
  State := E.State
  init := E.empty
  step state
    | .add x => E.perform state (P.add (E.rows state) x)
    | .remove x => E.perform state (P.remove (E.rows state) x)
  observe state := P.read (E.rows state)

section Over

variable [DecidableEq α] {E : Engine.{u, v} α}

/-- Every plan's view is the engine's rows, as a bag. -/
theorem view_over (P : Plan α) (history : List (Command α)) :
    view (P.over E).behaviour history = (E.rows ((P.over E).run history) : Multiset α) :=
  P.read_perm _

theorem over_run_add (P : Plan α) (history : List (Command α)) (x : α) :
    (P.over E).run (history ++ [.add x]) =
      E.perform ((P.over E).run history) (P.add (E.rows ((P.over E).run history)) x) :=
  run_append_singleton _ _ _

theorem over_run_remove (P : Plan α) (history : List (Command α)) (x : α) :
    (P.over E).run (history ++ [.remove x]) =
      E.perform ((P.over E).run history) (P.remove (E.rows ((P.over E).run history)) x) :=
  run_append_singleton _ _ _

end Over

/-! ## The plans of the kinds -/

section Plans

variable [DecidableEq α]

/-- The bag: append on `add-atom`, erase on `remove-atom`, read the rows. -/
def bagPlan : Plan α := ⟨fun _ x => [.append x], fun _ x => [.erase x], id, fun _ => rfl⟩

/-- The set: append unless the atom is a row. -/
def setPlan : Plan α :=
  ⟨fun rows x => if x ∈ rows then [] else [.append x], fun _ x => [.erase x], id, fun _ => rfl⟩

/-- The set again, without reading the rows: erase the atom, then append
it. -/
def obliviousSetPlan : Plan α :=
  ⟨fun _ x => [.erase x, .append x], fun _ x => [.erase x], id, fun _ => rfl⟩

/-- The priority space: a bag read in the order `r`. -/
def priorityPlan (r : α → α → Prop) [DecidableRel r] : Plan α :=
  ⟨fun _ x => [.append x], fun _ x => [.erase x], List.insertionSort r,
    fun rows => Multiset.coe_eq_coe.mpr (List.perm_insertionSort r rows)⟩

/-- The rows after the first occurrence of `y`. -/
def after (rows : List α) (y : α) : List α := (rows.dropWhile fun z => z != y).drop 1

variable {K : Type*} [DecidableEq K]

/-- The engine operations of an add to a map: append a free key; for a key
held by `y`, nothing when `y` stays, and otherwise take off `y` and the rows
after it, then put back the resolution and those rows. -/
def mapDeltas (key : α → K) (resolve : α → α → α) (rows : List α) (x : α) : List (Delta α) :=
  match rows.find? (fun y => decide (key y = key x)) with
  | none => [.append x]
  | some y =>
      if resolve y x = y then []
      else (Delta.erase y :: (after rows y).map .erase) ++
        (Delta.append (resolve y x) :: (after rows y).map .append)

/-- The map: rows in the order their keys were first added. -/
def mapPlan (key : α → K) (ρ : Resolution key) : Plan α :=
  ⟨mapDeltas key ρ.resolve, fun _ x => [.erase x], id, fun _ => rfl⟩

end Plans

/-! ## Operations on rows -/

section RowFacts

variable [DecidableEq α]

theorem foldl_onList_appends (rows extra : List α) :
    (extra.map Delta.append).foldl Delta.onList rows = rows ++ extra := by
  induction extra generalizing rows with
  | nil => simp
  | cons atom rest ih =>
      rw [List.map_cons, List.foldl_cons, ih]
      simp [Delta.onList]

/-- Erasing the rows that follow, oldest first, from a duplicate-free list
leaves what precedes them. -/
theorem foldl_onList_erases {pre post : List α} (nodup : (pre ++ post).Nodup) :
    (post.map Delta.erase).foldl Delta.onList (pre ++ post) = pre := by
  induction post with
  | nil => simp
  | cons atom rest ih =>
      have absent : atom ∉ pre := fun member =>
        List.disjoint_of_nodup_append nodup member List.mem_cons_self
      rw [List.map_cons, List.foldl_cons]
      show (rest.map Delta.erase).foldl Delta.onList ((pre ++ atom :: rest).erase atom) = pre
      rw [List.erase_append_right _ absent, List.erase_cons_head]
      exact ih (nodup.sublist (List.Sublist.append_left (List.sublist_cons_self atom rest) pre))

theorem foldl_onList_erases_self (rows : List α) :
    (rows.map Delta.erase).foldl Delta.onList rows = [] := by
  induction rows with
  | nil => rfl
  | cons atom rest ih =>
      rw [List.map_cons, List.foldl_cons]
      show (rest.map Delta.erase).foldl Delta.onList ((atom :: rest).erase atom) = []
      rw [List.erase_cons_head, ih]

/-- Rebuild: erase every row, oldest first, then append the target. -/
def rebuild (rows target : List α) : List (Delta α) :=
  rows.map .erase ++ target.map .append

/-- **Rebuilding realizes any change of the rows.** -/
theorem foldl_rebuild (rows target : List α) :
    (rebuild rows target).foldl Delta.onList rows = target := by
  rw [rebuild, List.foldl_append, foldl_onList_erases_self, foldl_onList_appends, List.nil_append]

theorem after_of_not_mem {pre post : List α} {y : α} (absent : y ∉ pre) :
    after (pre ++ y :: post) y = post := by
  unfold after
  rw [List.dropWhile_append_of_pos (fun z member => by
    simpa using fun same : z = y => absent (same ▸ member))]
  simp

variable {K : Type*} [DecidableEq K]

/-- Over ordered rows without repetition, the map's engine operations make its
add. -/
theorem foldl_mapDeltas {key : α → K} (resolve : α → α → α) {rows : List α} (nodup : rows.Nodup)
    (x : α) :
    (mapDeltas key resolve rows x).foldl Delta.onList rows = mapAdd key resolve rows x := by
  unfold mapDeltas mapAdd
  cases found : rows.find? (fun y => decide (key y = key x)) with
  | none => rfl
  | some y =>
      simp only
      split_ifs with stays
      · rw [stays, replace_self]
        rfl
      · obtain ⟨pre, post, rfl⟩ := List.append_of_mem (find?_key_eq_some found).1
        have absent : y ∉ pre := fun member =>
          List.disjoint_of_nodup_append nodup member List.mem_cons_self
        rw [after_of_not_mem absent, List.foldl_append, List.foldl_cons, List.foldl_cons]
        have erased : Delta.onList (pre ++ y :: post) (.erase y) = pre ++ post := by
          show (pre ++ y :: post).erase y = pre ++ post
          rw [List.erase_append_right _ absent, List.erase_cons_head]
        rw [erased, foldl_onList_erases (nodup.sublist (List.Sublist.append_left
            (List.sublist_cons_self y post) pre)),
          foldl_onList_appends, List.replace_append_right absent, List.replace_cons_self]
        simp [Delta.onList]

end RowFacts

/-! ## Each kind is an instance -/

section Instances

variable [DecidableEq α] {E : Engine.{u, v} α}

/-- **The bag is an instance over every unordered engine.** -/
theorem bag_instance (laws : E.BagLaws) : Models (bagPlan.over E) bagTheory := by
  refine bagTheory_holds.mpr ⟨laws.rows_empty, fun history x => ?_, fun history x => ?_⟩
  · rw [view_over, view_over, over_run_remove, Engine.rows_perform_bag laws]
    rfl
  · rw [view_over, view_over, over_run_add, Engine.rows_perform_bag laws]
    rfl

/-- The priority space is an instance over every unordered engine. -/
theorem priority_instance (laws : E.BagLaws) (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] : Models ((priorityPlan r).over E) (priorityTheory r) := by
  refine (priorityTheory_holds r).mpr ⟨fun history => List.pairwise_insertionSort r _,
    bagTheory_holds.mpr ⟨?_, fun history x => ?_, fun history x => ?_⟩⟩
  · show List.insertionSort r (E.rows E.empty) = []
    rw [laws.rows_empty]
    rfl
  · rw [view_over, view_over, over_run_remove, Engine.rows_perform_bag laws]
    rfl
  · rw [view_over, view_over, over_run_add, Engine.rows_perform_bag laws]
    rfl

/-- **The set is an instance over every unordered engine.** -/
theorem set_instance (laws : E.BagLaws) : Models (setPlan.over E) setTheory := by
  refine setTheory_holds.mpr ⟨laws.rows_empty, fun history x => ?_, fun history x fresh => ?_,
    fun history x member => ?_⟩
  · rw [view_over, view_over, over_run_remove, Engine.rows_perform_bag laws]
    rfl
  · rw [view_over] at fresh
    have absent : x ∉ E.rows ((setPlan.over E).run history) := fun member =>
      fresh x (Multiset.mem_coe.mpr member) rfl
    rw [view_over, view_over, over_run_add, Engine.rows_perform_bag laws]
    show List.foldl Delta.onBag _ (if x ∈ _ then [] else [.append x]) = _
    rw [ite_eq_right absent]
    rfl
  · rw [view_over] at member
    rw [view_over, view_over, over_run_add, Engine.rows_perform_bag laws]
    show List.foldl Delta.onBag _ (if x ∈ _ then [] else [.append x]) = _
    rw [ite_eq_left (Multiset.mem_coe.mp member)]
    rfl

/-- The set, by a plan that does not read the rows. -/
theorem obliviousSet_instance (laws : E.BagLaws) : Models (obliviousSetPlan.over E) setTheory := by
  refine setTheory_holds.mpr ⟨laws.rows_empty, fun history x => ?_, fun history x fresh => ?_,
    fun history x member => ?_⟩
  · rw [view_over, view_over, over_run_remove, Engine.rows_perform_bag laws]
    rfl
  · rw [view_over] at fresh
    have absent : x ∉ (E.rows ((obliviousSetPlan.over E).run history) : Multiset α) :=
      fun member => fresh x member rfl
    rw [view_over, view_over, over_run_add, Engine.rows_perform_bag laws]
    show List.foldl Delta.onBag _ [Delta.erase x, Delta.append x] = _
    simp only [List.foldl_cons, List.foldl_nil, Delta.onBag]
    rw [Multiset.erase_of_notMem absent]
  · rw [view_over] at member
    rw [view_over, view_over, over_run_add, Engine.rows_perform_bag laws]
    show List.foldl Delta.onBag _ [Delta.erase x, Delta.append x] = _
    simp only [List.foldl_cons, List.foldl_nil, Delta.onBag]
    exact Multiset.cons_erase member

/-- **The bag's `match` over any unordered engine is the bag kind's.** -/
theorem bag_instance_match (laws : E.BagLaws) {β : Type*} (answers : α → List β)
    (history : List (Command α)) :
    matchView answers (view (bagPlan.over E).behaviour history) =
      matchView answers (bagRun 0 history) := by
  rw [bag_view_eq_bagRun (bag_instance laws) history]

/-- Over an ordered engine, the bag plan refines the log. -/
def logRefines (laws : E.LogLaws) : Refinement (bagPlan.over E) (logMachine .front) where
  abs := E.rows
  abs_init := laws.rows_empty
  abs_step state command := by
    cases command with
    | add x => exact Engine.rows_perform_log laws state _
    | remove x => exact Engine.rows_perform_log laws state _
  observe_abs _ := rfl

/-- **The log is an instance over every ordered engine.** -/
theorem log_instance (laws : E.LogLaws) : Models (bagPlan.over E) (logTheory .front) :=
  (models_iff_of_refinement (logRefines laws) _).mpr (logMachine_models .front)

/-- Over an ordered engine, the set plan refines the map keyed by the atom,
refusing. -/
def orderedSetRefines (laws : E.LogLaws) :
    Refinement (setPlan.over E) (mapMachine id (Resolution.refuse id)) where
  abs := E.rows
  abs_init := laws.rows_empty
  abs_step state command := by
    cases command with
    | add x =>
        show E.rows (E.perform state (if x ∈ E.rows state then [] else [.append x])) =
          mapAdd id (Resolution.refuse id).resolve (E.rows state) x
        rw [← orderedInsert_eq_mapAdd, Engine.rows_perform_log laws]
        unfold orderedInsert
        split_ifs <;> rfl
    | remove x => exact Engine.rows_perform_log laws state _
  observe_abs _ := rfl

/-- **The ordered set is an instance over every ordered engine.** -/
theorem orderedSet_instance (laws : E.LogLaws) : Models (setPlan.over E) orderedSetTheory := by
  rw [models_iff_of_refinement (orderedSetRefines laws), orderedSetTheory_eq_orderedMapTheory_id]
  exact mapMachine_models id _

variable {K : Type*} [DecidableEq K]

/-- The map plan over an ordered engine, restricted to rows whose keys are
distinct. -/
abbrev mapOver (laws : E.LogLaws) (key : α → K) (ρ : Resolution key) :
    Machine.{u, u, v} (Command α) (List α) :=
  ((mapPlan key ρ).over E).restrict (fun state => ((E.rows state).map key).Nodup)
    (by show ((E.rows E.empty).map key).Nodup; rw [laws.rows_empty]; exact List.nodup_nil)
    (fun state command nodup => by
      cases command with
      | add x =>
          show ((E.rows (E.perform state (mapDeltas key ρ.resolve (E.rows state) x))).map key).Nodup
          rw [Engine.rows_perform_log laws, foldl_mapDeltas _ (nodup.of_map key)]
          exact mapAdd_keys_nodup ρ nodup x
      | remove x =>
          show ((E.rows (E.perform state [.erase x])).map key).Nodup
          rw [Engine.rows_perform_log laws]
          exact nodup.sublist (List.erase_sublist.map key))

/-- Over an ordered engine, the map plan refines the map. -/
def mapRefines (laws : E.LogLaws) (key : α → K) (ρ : Resolution key) :
    Refinement (mapOver laws key ρ) (mapMachine key ρ) where
  abs state := E.rows state.1
  abs_init := laws.rows_empty
  abs_step state command := by
    cases command with
    | add x =>
        show E.rows (E.perform state.1 (mapDeltas key ρ.resolve (E.rows state.1) x)) = _
        rw [Engine.rows_perform_log laws, foldl_mapDeltas _ (state.2.of_map key)]
    | remove x => exact Engine.rows_perform_log laws state.1 _
  observe_abs _ := rfl

/-- **The ordered map is an instance over every ordered engine**, under every
resolution. -/
theorem orderedMap_instance (laws : E.LogLaws) (key : α → K) (ρ : Resolution key) :
    Models ((mapPlan key ρ).over E) (orderedMapTheory key ρ) := by
  have same : ((mapPlan key ρ).over E).behaviour = (mapMachine key ρ).behaviour :=
    (Machine.behaviour_restrict _ _ _ _).symm.trans (mapRefines laws key ρ).behaviour_eq
  unfold Models
  rw [same]
  exact mapMachine_models key ρ

end Instances

/-! ## Every kind whose state is its rows is definable -/

section Definable

variable [DecidableEq α]

/-- A kind whose state is its rows: a step on lists, and a read ordering
them. -/
def listMachine (step : List α → Command α → List α) (read : List α → List α) :
    Machine.{u, u, u} (Command α) (List α) :=
  ⟨List α, [], step, read⟩

/-- The plan that rebuilds the rows into the kind's next rows. -/
def Plan.ofStep (step : List α → Command α → List α) (read : List α → List α)
    (read_perm : ∀ rows, (read rows : Multiset α) = rows) : Plan α :=
  ⟨fun rows x => rebuild rows (step rows (.add x)),
    fun rows x => rebuild rows (step rows (.remove x)), read, read_perm⟩

variable {E : Engine.{u, v} α}

/-- Over an ordered engine, the rebuilding plan refines the kind. -/
def ofStepRefines (laws : E.LogLaws) (step : List α → Command α → List α)
    (read : List α → List α) (read_perm : ∀ rows, (read rows : Multiset α) = rows) :
    Refinement ((Plan.ofStep step read read_perm).over E) (listMachine step read) where
  abs := E.rows
  abs_init := laws.rows_empty
  abs_step state command := by
    cases command with
    | add x =>
        show E.rows (E.perform state (rebuild (E.rows state) (step (E.rows state) (.add x)))) = _
        rw [Engine.rows_perform_log laws, foldl_rebuild]
        rfl
    | remove x =>
        show E.rows (E.perform state (rebuild (E.rows state) (step (E.rows state) (.remove x)))) = _
        rw [Engine.rows_perform_log laws, foldl_rebuild]
        rfl
  observe_abs _ := rfl

/-- **Every kind whose state is its rows is definable over any ordered
engine.** -/
theorem ofStep_behaviour (laws : E.LogLaws) (step : List α → Command α → List α)
    (read : List α → List α) (read_perm : ∀ rows, (read rows : Multiset α) = rows) :
    ((Plan.ofStep step read read_perm).over E).behaviour = (listMachine step read).behaviour :=
  (ofStepRefines laws step read read_perm).behaviour_eq

/-- The log removing the newest occurrence, as a step on rows. -/
def lifoStep : List α → Command α → List α
  | rows, .add x => rows ++ [x]
  | rows, .remove x => eraseAt .back rows x

/-- **The log that removes the newest occurrence is an instance over every
ordered engine.** -/
theorem lifoLog_instance (laws : E.LogLaws) :
    Models ((Plan.ofStep lifoStep id fun _ => rfl).over E) (logTheory .back) := by
  have same : (listMachine (lifoStep (α := α)) id).behaviour = (logMachine .back).behaviour := by
    funext history
    rw [behaviour_eq_observe_run, behaviour_eq_observe_run]
    congr 1
    induction history using List.reverseRecOn with
    | nil => rfl
    | append_singleton history command ih =>
        rw [run_append_singleton, run_append_singleton, ih]
        cases command <;> rfl
  unfold Models
  rw [ofStep_behaviour laws, same]
  exact logMachine_models .back

end Definable

/-! ## An overlay over the interface -/

section OverlayOver

variable [DecidableEq α] (E : Engine.{u, v} α)

/-- **An overlay over a base, defined over the interface**: one store of the
engine for the hidden base occurrences, one for the overlay's own rows. -/
abbrev overlayOver (base : List α) : Machine.{u, u, v} (Command α) (List α) where
  State := E.State × E.State
  init := (E.empty, E.empty)
  step state
    | .add x => (state.1, E.append state.2 x)
    | .remove x =>
        if x ∈ E.rows state.2 then (state.1, E.erase state.2 x)
        else if x ∈ (base : Multiset α) - E.rows state.1 then (E.append state.1 x, state.2)
        else state
  observe state := base.diff (E.rows state.1) ++ E.rows state.2

variable {E}

/-- **Over an unordered engine, the overlay answers as the bag kind started at
its base.** -/
theorem overlayOver_view (laws : E.BagLaws) (base : List α) (history : List (Command α)) :
    view (overlayOver E base).behaviour history = bagRun base history := by
  have viewOf : ∀ history, view (overlayOver E base).behaviour history =
      (base : Multiset α) - E.rows ((overlayOver E base).run history).1 +
        E.rows ((overlayOver E base).run history).2 := fun history => by
    unfold view
    rw [behaviour_eq_observe_run]
    show ((_ ++ _ : List α) : Multiset α) = _
    rw [← Multiset.coe_add, Multiset.coe_sub]
  induction history using List.reverseRecOn with
  | nil =>
      rw [viewOf]
      show (base : Multiset α) - (E.rows E.empty : Multiset α) + (E.rows E.empty : Multiset α) = _
      rw [laws.rows_empty, Multiset.coe_nil, tsub_zero, add_zero]
      rfl
  | append_singleton history command ih =>
      rw [bagRun_append_singleton, ← ih, viewOf, viewOf, run_append_singleton]
      generalize (overlayOver E base).run history = state
      cases command with
      | add x =>
          show (base : Multiset α) - E.rows state.1 + E.rows (E.append state.2 x) = _
          rw [laws.rows_append, Multiset.add_cons]
      | remove x =>
          show _ = ((base : Multiset α) - E.rows state.1 + E.rows state.2).erase x
          rw [← overlay_remove_view]
          show (base : Multiset α) - E.rows (if x ∈ E.rows state.2 then (state.1, E.erase state.2 x)
              else if x ∈ (base : Multiset α) - E.rows state.1 then (E.append state.1 x, state.2)
              else state).1 + E.rows (if x ∈ E.rows state.2 then (state.1, E.erase state.2 x)
              else if x ∈ (base : Multiset α) - E.rows state.1 then (E.append state.1 x, state.2)
              else state).2 = _
          by_cases own : x ∈ E.rows state.2
          · rw [ite_eq_left own, ite_eq_left (Multiset.mem_coe.mpr own), laws.rows_erase]
          · rw [ite_eq_right own, ite_eq_right (fun h => own (Multiset.mem_coe.mp h))]
            by_cases inBase : x ∈ (base : Multiset α) - E.rows state.1
            · rw [ite_eq_left inBase, ite_eq_left inBase, laws.rows_append]
            · rw [ite_eq_right inBase, ite_eq_right inBase]

end OverlayOver

/-! ## Each operation is needed -/

section Necessity

variable [DecidableEq α] {E : Engine.{u, v} α}

/-- Without erasing, no plan defines removal: the rows never shrink. -/
theorem erase_needed [Inhabited α] (laws : E.BagLaws) (P : Plan α)
    (appendsOnly : ∀ rows x, ∀ delta ∈ P.remove rows x, ∃ atom, delta = .append atom) :
    ¬ Models (P.over E) bagTheory := by
  intro bag
  obtain ⟨empty, remove, add⟩ := bagTheory_holds.mp bag
  have grows : ∀ (start : Multiset α) (deltas : List (Delta α)),
      (∀ delta ∈ deltas, ∃ atom, delta = .append atom) →
      Multiset.card start ≤ Multiset.card (deltas.foldl Delta.onBag start) := by
    intro start deltas only
    induction deltas generalizing start with
    | nil => exact le_refl _
    | cons delta rest ih =>
        obtain ⟨atom, rfl⟩ := only delta List.mem_cons_self
        rw [List.foldl_cons]
        refine le_trans ?_ (ih _ fun d member => only d (List.mem_cons_of_mem _ member))
        simp [Delta.onBag]
  have one : view (P.over E).behaviour [.add default] = {default} := by
    have := add [] default
    rwa [view_nil empty] at this
  have zero : view (P.over E).behaviour [.add default, .remove default] = 0 := by
    have := remove [.add default] default
    rwa [one, Multiset.erase_singleton] at this
  have expand : view (P.over E).behaviour [.add default, .remove default] =
      (P.remove (E.rows ((P.over E).run [.add default])) default).foldl Delta.onBag
        (view (P.over E).behaviour [.add default]) := by
    rw [view_over, view_over, show [Command.add (default : α), .remove default] =
      [.add default] ++ [.remove default] from rfl, over_run_remove, Engine.rows_perform_bag laws]
  have := grows (view (P.over E).behaviour [.add default])
    (P.remove (E.rows ((P.over E).run [.add default])) default) (appendsOnly _ default)
  rw [← expand, zero, one] at this
  simp at this

/-- Without appending, no plan stores anything: the rows stay empty. -/
theorem append_needed [Inhabited α] (laws : E.BagLaws) (P : Plan α)
    (erasesOnly : ∀ rows x, ∀ delta ∈ P.add rows x, ∃ atom, delta = .erase atom) :
    ¬ Models (P.over E) bagTheory := by
  intro bag
  obtain ⟨empty, -, add⟩ := bagTheory_holds.mp bag
  have stays : ∀ deltas : List (Delta α), (∀ delta ∈ deltas, ∃ atom, delta = .erase atom) →
      deltas.foldl Delta.onBag 0 = 0 := by
    intro deltas only
    induction deltas with
    | nil => rfl
    | cons delta rest ih =>
        obtain ⟨atom, rfl⟩ := only delta List.mem_cons_self
        rw [List.foldl_cons]
        exact ih fun d member => only d (List.mem_cons_of_mem _ member)
  have one := add [] default
  rw [view_nil empty, view_over, over_run_add, Engine.rows_perform_bag laws] at one
  change List.foldl Delta.onBag (E.rows E.empty : Multiset α) _ = _ at one
  rw [laws.rows_empty, Multiset.coe_nil, stays _ (erasesOnly _ default)] at one
  exact Multiset.cons_ne_zero one.symm

/-- **A delta's effect on an atom's count depends only on that count.** -/
theorem count_foldl_onBag (atom : α) (deltas : List (Delta α)) {first second : Multiset α}
    (same : first.count atom = second.count atom) :
    (deltas.foldl Delta.onBag first).count atom = (deltas.foldl Delta.onBag second).count atom := by
  induction deltas generalizing first second with
  | nil => exact same
  | cons delta rest ih =>
      rw [List.foldl_cons, List.foldl_cons]
      apply ih
      cases delta with
      | append other =>
          show (other ::ₘ first).count atom = (other ::ₘ second).count atom
          rw [Multiset.count_cons, Multiset.count_cons, same]
      | erase other =>
          show (first.erase other).count atom = (second.erase other).count atom
          by_cases equal : atom = other
          · subst equal
            rw [Multiset.count_erase_self, Multiset.count_erase_self, same]
          · rw [Multiset.count_erase_of_ne equal, Multiset.count_erase_of_ne equal, same]

/-- **Reading the rows is needed**: a plan whose adds do not depend on the
rows defines no refusing map whose key identifies two atoms. -/
theorem rows_needed {K : Type*} (laws : E.BagLaws) (P : Plan α)
    (oblivious : ∀ rows rows' x, P.add rows x = P.add rows' x) (key : α → K) {a b : α}
    (keyed : key a = key b) (different : a ≠ b) :
    ¬ Models (P.over E) (mapTheory key (.refuse key)) := by
  intro map
  obtain ⟨empty, -, fresh, resolve⟩ := (mapTheory_holds key _).mp map
  have alone : view (P.over E).behaviour [.add b] = {b} := view_add_nil empty fresh b
  have refused : view (P.over E).behaviour [.add a, .add b] = {a} := by
    rw [view_add_add empty fresh keyed resolve]
    rfl
  rw [view_over, show [Command.add b] = [] ++ [.add b] from rfl, over_run_add,
    Engine.rows_perform_bag laws] at alone
  rw [view_over, show [Command.add a, .add b] = [.add a] ++ [.add b] from rfl, over_run_add,
    Engine.rows_perform_bag laws, oblivious _ (E.rows ((P.over E).run [])) b] at refused
  have before : ((E.rows ((P.over E).run [.add a]) : List α) : Multiset α).count b =
      ((E.rows ((P.over E).run []) : List α) : Multiset α).count b := by
    rw [← view_over, ← view_over, view_add_nil empty fresh a, view_nil empty,
      Multiset.count_singleton, ite_eq_right (Ne.symm different), Multiset.count_zero]
  have := count_foldl_onBag b (P.add (E.rows ((P.over E).run [])) b) before
  rw [refused, alone, Multiset.count_singleton_self, Multiset.count_singleton,
    ite_eq_right (Ne.symm different)] at this
  exact absurd this (by decide)

end Necessity

/-! ## The map over every unordered engine -/

section UnorderedMap

variable [DecidableEq α] {K : Type*} [DecidableEq K] {E : Engine.{u, v} α}

/-- The engine operations resolving an add against the row found for its key:
append on a free key; nothing when the resolution keeps the found row;
otherwise erase the found row and append its resolution. -/
def resolveDeltas (resolve : α → α → α) (found : Option α) (x : α) : List (Delta α) :=
  match found with
  | none => [.append x]
  | some y => if resolve y x = y then [] else [.erase y, .append (resolve y x)]

theorem foldl_resolveDeltas_some (resolve : α → α → α) {view : Multiset α} {y : α}
    (member : y ∈ view) (x : α) :
    (resolveDeltas resolve (some y) x).foldl Delta.onBag view = resolve y x ::ₘ view.erase y := by
  by_cases keeps : resolve y x = y
  · simp [resolveDeltas, keeps, Multiset.cons_erase member]
  · simp [resolveDeltas, keeps, Delta.onBag]

/-- **The map over an unordered engine**: the row of a key is found by
scanning the rows, and a resolved row is appended, since the engine keeps no
places. -/
def unorderedMapPlan (key : α → K) (ρ : Resolution key) : Plan α :=
  ⟨fun rows x => resolveDeltas ρ.resolve (rows.find? fun y => decide (key y = key x)) x,
    fun _ x => [.erase x], id, fun _ => rfl⟩

theorem unorderedMap_view_add (laws : E.BagLaws) (key : α → K) (ρ : Resolution key)
    (state : E.State) (x : α) :
    (E.rows (((unorderedMapPlan key ρ).over E).step state (.add x)) : Multiset α) =
      (resolveDeltas ρ.resolve ((E.rows state).find? fun y => decide (key y = key x)) x).foldl
        Delta.onBag (E.rows state) :=
  Engine.rows_perform_bag laws _ _

theorem unorderedMap_view_add_of_fresh (laws : E.BagLaws) (key : α → K) (ρ : Resolution key)
    {state : E.State} {x : α} (fresh : ∀ y ∈ E.rows state, key y ≠ key x) :
    (E.rows (((unorderedMapPlan key ρ).over E).step state (.add x)) : Multiset α) =
      x ::ₘ E.rows state := by
  rw [unorderedMap_view_add laws, find?_key_eq_none.mpr fresh]
  rfl

theorem unorderedMap_view_add_of_held (laws : E.BagLaws) (key : α → K) (ρ : Resolution key)
    {state : E.State} (nodup : ((E.rows state).map key).Nodup) {x y : α}
    (member : y ∈ E.rows state) (keyed : key y = key x) :
    (E.rows (((unorderedMapPlan key ρ).over E).step state (.add x)) : Multiset α) =
      ρ.resolve y x ::ₘ (E.rows state : Multiset α).erase y := by
  rw [unorderedMap_view_add laws]
  cases found : (E.rows state).find? (fun y => decide (key y = key x)) with
  | none => exact absurd keyed (find?_key_eq_none.mp found y member)
  | some y' =>
      obtain ⟨member', keyed'⟩ := find?_key_eq_some found
      have same : y' = y := List.inj_on_of_nodup_map nodup member' member (keyed'.trans keyed.symm)
      subst same
      exact foldl_resolveDeltas_some _ (Multiset.mem_coe.mpr member') x

omit [DecidableEq α] [DecidableEq K] in
theorem map_key_nodup_cons {key : α → K} {view : Multiset α} {x : α}
    (nodup : (view.map key).Nodup) (fresh : ∀ y ∈ view, key y ≠ key x) :
    ((x ::ₘ view).map key).Nodup := by
  rw [Multiset.map_cons, Multiset.nodup_cons]
  refine ⟨fun member => ?_, nodup⟩
  obtain ⟨y, inside, same⟩ := Multiset.mem_map.mp member
  exact fresh y inside same

omit [DecidableEq K] in
theorem map_key_nodup_cons_erase {key : α → K} {view : Multiset α} {y z : α}
    (nodup : (view.map key).Nodup) (member : y ∈ view) (keyed : key z = key y) :
    ((z ::ₘ view.erase y).map key).Nodup := by
  have whole : view.map key = key y ::ₘ (view.erase y).map key := by
    rw [← Multiset.map_cons, Multiset.cons_erase member]
  rw [whole, Multiset.nodup_cons] at nodup
  rw [Multiset.map_cons, Multiset.nodup_cons, keyed]
  exact nodup

/-- Over an unordered engine, the map's rows hold each key once. -/
theorem unorderedMap_keys_nodup (laws : E.BagLaws) (key : α → K) (ρ : Resolution key)
    (history : List (Command α)) :
    ((E.rows (((unorderedMapPlan key ρ).over E).run history)).map key).Nodup := by
  induction history using List.reverseRecOn with
  | nil =>
      show ((E.rows E.empty).map key).Nodup
      rw [laws.rows_empty]
      exact List.nodup_nil
  | append_singleton history command ih =>
      rw [run_append_singleton]
      generalize ((unorderedMapPlan key ρ).over E).run history = state at ih
      have bagNodup : ((E.rows state : Multiset α).map key).Nodup := by
        rw [Multiset.map_coe, Multiset.coe_nodup]
        exact ih
      suffices
          ((E.rows (((unorderedMapPlan key ρ).over E).step state command) : Multiset α).map key).Nodup by
        rwa [Multiset.map_coe, Multiset.coe_nodup] at this
      cases command with
      | add x =>
          by_cases fresh : ∀ y ∈ E.rows state, key y ≠ key x
          · rw [unorderedMap_view_add_of_fresh laws key ρ fresh]
            exact map_key_nodup_cons bagNodup fun y inside => fresh y (Multiset.mem_coe.mp inside)
          · obtain ⟨y, member, keyed⟩ : ∃ y ∈ E.rows state, key y = key x := by simpa using fresh
            rw [unorderedMap_view_add_of_held laws key ρ ih member keyed]
            exact map_key_nodup_cons_erase bagNodup (Multiset.mem_coe.mpr member)
              ((ρ.key_resolve y x keyed).trans keyed.symm)
      | remove x =>
          show ((((E.rows (E.perform state [.erase x]) : List α) : Multiset α)).map key).Nodup
          rw [Engine.rows_perform_bag laws]
          exact Multiset.nodup_of_le (Multiset.map_le_map (Multiset.erase_le x _)) bagNodup

/-- **The map is an instance over every unordered engine**, under every
resolution: refusal, replacement, or any other. -/
theorem unorderedMap_instance (laws : E.BagLaws) (key : α → K) (ρ : Resolution key) :
    Models ((unorderedMapPlan key ρ).over E) (mapTheory key ρ) := by
  refine (mapTheory_holds key ρ).mpr ⟨laws.rows_empty, fun history x => ?_,
    fun history x fresh => ?_, fun history x y member keyed => ?_⟩
  · rw [view_over, view_over, over_run_remove, Engine.rows_perform_bag laws]
    rfl
  · rw [view_over] at fresh
    rw [view_over, view_over, run_append_singleton,
      unorderedMap_view_add_of_fresh laws key ρ fun y inside => fresh y (Multiset.mem_coe.mpr inside)]
  · rw [view_over] at member
    rw [view_over, view_over, run_append_singleton,
      unorderedMap_view_add_of_held laws key ρ (unorderedMap_keys_nodup laws key ρ history)
        (Multiset.mem_coe.mp member) keyed]

/-- **A key index** of an engine: for a key, the row holding it, or none when
no row holds it. -/
structure KeyIndex (E : Engine.{u, v} α) (key : α → K) where
  lookup : E.State → K → Option α
  lookup_some : ∀ state k y, lookup state k = some y → y ∈ E.rows state ∧ key y = k
  lookup_none : ∀ state k, lookup state k = none → ∀ y ∈ E.rows state, key y ≠ k

omit [DecidableEq α] in
/-- Scanning the rows is a key index. -/
def scanIndex (E : Engine.{u, v} α) (key : α → K) : KeyIndex E key where
  lookup state k := (E.rows state).find? fun y => decide (key y = k)
  lookup_some _ _ _ found := ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
  lookup_none _ _ found := by simpa [List.find?_eq_none] using found

/-- The map over an engine finding the row of a key by a lookup. -/
abbrev lookupMapOver (E : Engine.{u, v} α) (key : α → K) (lookup : E.State → K → Option α)
    (ρ : Resolution key) : Machine.{u, u, v} (Command α) (List α) where
  State := E.State
  init := E.empty
  step state
    | .add x => E.perform state (resolveDeltas ρ.resolve (lookup state (key x)) x)
    | .remove x => E.perform state [.erase x]
  observe := E.rows

omit [DecidableEq α] in
/-- Over rows holding each key once, every key index finds what scanning
finds. -/
theorem lookup_eq_find? {key : α → K} (index : KeyIndex E key) {state : E.State}
    (nodup : ((E.rows state).map key).Nodup) (x : α) :
    index.lookup state (key x) = (E.rows state).find? fun y => decide (key y = key x) := by
  cases found : index.lookup state (key x) with
  | none => exact (find?_key_eq_none.mpr (index.lookup_none state (key x) found)).symm
  | some y =>
      obtain ⟨member, keyed⟩ := index.lookup_some state (key x) y found
      cases scanned : (E.rows state).find? (fun y => decide (key y = key x)) with
      | none => exact absurd keyed (find?_key_eq_none.mp scanned y member)
      | some y' =>
          obtain ⟨member', keyed'⟩ := find?_key_eq_some scanned
          exact congrArg some (List.inj_on_of_nodup_map nodup member member' (keyed.trans keyed'.symm))

/-- **A key index never changes an answer**: over an unordered engine, the map
finding rows through any key index behaves exactly as the map scanning its
rows. -/
theorem indexedMap_behaviour (laws : E.BagLaws) {key : α → K} (index : KeyIndex E key)
    (ρ : Resolution key) :
    (lookupMapOver E key index.lookup ρ).behaviour = ((unorderedMapPlan key ρ).over E).behaviour := by
  have runs : ∀ history, (lookupMapOver E key index.lookup ρ).run history =
      ((unorderedMapPlan key ρ).over E).run history := by
    intro history
    induction history using List.reverseRecOn with
    | nil => rfl
    | append_singleton history command ih =>
        rw [run_append_singleton, run_append_singleton, ih]
        cases command with
        | add x =>
            exact congrArg (fun found => E.perform _ (resolveDeltas ρ.resolve found x))
              (lookup_eq_find? index (unorderedMap_keys_nodup laws key ρ history) x)
        | remove x => rfl
  funext history
  rw [behaviour_eq_observe_run, behaviour_eq_observe_run, runs]
  rfl

/-- The map through any key index is an instance over every unordered engine. -/
theorem indexedMap_instance (laws : E.BagLaws) {key : α → K} (index : KeyIndex E key)
    (ρ : Resolution key) : Models (lookupMapOver E key index.lookup ρ) (mapTheory key ρ) := by
  unfold Models
  rw [indexedMap_behaviour laws index ρ]
  exact unorderedMap_instance laws key ρ

end UnorderedMap

/-! ## Insertion order needs an ordered engine -/

/-- An engine **lists its rows by their bag** when two states holding the same
bag of rows list them alike, as a counted store and a sorted store do. -/
def Engine.ListsByBag (E : Engine.{u, v} α) : Prop :=
  ∀ first second, (E.rows first : Multiset α) = E.rows second → E.rows first = E.rows second

section Sorted

variable [LinearOrder α]

/-- A sorted store: its rows in increasing order. -/
def sortedEngine (α : Type u) [LinearOrder α] : Engine.{u, u} α where
  State := {rows : List α // rows.Pairwise (· ≤ ·)}
  empty := ⟨[], List.Pairwise.nil⟩
  append rows x := ⟨rows.1.orderedInsert (· ≤ ·) x, rows.2.orderedInsert x rows.1⟩
  erase rows x := ⟨rows.1.erase x, rows.2.sublist List.erase_sublist⟩
  rows := Subtype.val

theorem sortedEngine_bagLaws : (sortedEngine α).BagLaws :=
  ⟨rfl, fun rows x => by
      show ((rows.1.orderedInsert (· ≤ ·) x : List α) : Multiset α) = x ::ₘ (rows.1 : Multiset α)
      rw [Multiset.cons_coe]
      exact Multiset.coe_eq_coe.mpr (List.perm_orderedInsert _ x rows.1),
    fun rows x => (Multiset.coe_erase rows.1 x).symm⟩

theorem sortedEngine_listsByBag : (sortedEngine α).ListsByBag :=
  fun first second same =>
    List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) first.2 second.2
      (Multiset.coe_eq_coe.mp same)

end Sorted

section Order

variable [DecidableEq α] {E : Engine.{u, v} α}

theorem countEngine_listsByBag : (countEngine α).ListsByBag := by
  intro first second same
  have counts : Finsupp.toMultiset first = Finsupp.toMultiset second := by
    simpa only [countEngine, Multiset.coe_toList] using same
  have equal : first = second := by
    rw [← Finsupp.toMultiset_toFinsupp first, counts, Finsupp.toMultiset_toFinsupp]
  rw [equal]

/-- **Over an engine that lists its rows by their bag, every plan reads a
function of its view.** -/
theorem reads_eq_of_view_eq (lists : E.ListsByBag) (P : Plan α) {first second : List (Command α)}
    (same : view (P.over E).behaviour first = view (P.over E).behaviour second) :
    (P.over E).behaviour first = (P.over E).behaviour second := by
  rw [view_over, view_over] at same
  rw [behaviour_eq_observe_run, behaviour_eq_observe_run]
  exact congrArg P.read (lists _ _ same)

/-- **A new row read last needs an ordered engine.** Over an engine that lists
its rows by their bag, a plan storing the adds of two atoms of different keys
does not read its rows in the order they were added. -/
theorem appendsLast_not_over {K : Type*} (lists : E.ListsByBag) (P : Plan α) (key : α → K)
    {a b : α} (different : key a ≠ key b) (empty : startsEmpty (P.over E).behaviour)
    (fresh : addsFresh key (P.over E).behaviour) : ¬ appendsLast (P.over E).behaviour := by
  intro last
  have one : ∀ c, view (P.over E).behaviour [.add c] = {c} := fun c => view_add_nil empty fresh c
  have grows : ∀ c d, key c ≠ key d →
      view (P.over E).behaviour ([.add c] ++ [.add d]) = d ::ₘ view (P.over E).behaviour [.add c] :=
    fun c d keys => fresh [.add c] d (by rw [one]; simpa using keys)
  have readOne : ∀ c, (P.over E).behaviour [.add c] = [c] := fun c => by
    have first := last [] c (fresh [] c (by rw [view_nil empty]; simp))
    rw [List.nil_append] at first
    rw [first, empty, List.nil_append]
  have readTwo : ∀ c d, key c ≠ key d → (P.over E).behaviour [.add c, .add d] = [c, d] :=
    fun c d keys => by
      have second := last [.add c] d (grows c d keys)
      rw [show [Command.add c] ++ [.add d] = [.add c, .add d] from rfl, readOne] at second
      exact second
  have views :
      view (P.over E).behaviour [.add a, .add b] = view (P.over E).behaviour [.add b, .add a] := by
    rw [show [Command.add a, .add b] = [.add a] ++ [.add b] from rfl,
      show [Command.add b, .add a] = [.add b] ++ [.add a] from rfl, grows a b different,
      grows b a (Ne.symm different), one, one]
    exact Multiset.cons_swap b a 0
  have same := reads_eq_of_view_eq lists P views
  rw [readTwo a b different, readTwo b a (Ne.symm different)] at same
  exact different (congrArg key (List.cons.inj same).1)

/-- Over an engine that lists its rows by their bag, no plan defines an ordered
map with two keys. -/
theorem orderedMap_not_over {K : Type*} (lists : E.ListsByBag) (P : Plan α) (key : α → K)
    (ρ : Resolution key) {a b : α} (different : key a ≠ key b) :
    ¬ Models (P.over E) (orderedMapTheory key ρ) := by
  intro models
  obtain ⟨order, map⟩ := (orderedMapTheory_holds key ρ).mp models
  obtain ⟨empty, -, fresh, -⟩ := (mapTheory_holds key ρ).mp map
  exact appendsLast_not_over lists P key different empty fresh order.1

/-- Over an engine that lists its rows by their bag, no plan defines a log of
two atoms. -/
theorem log_not_over (lists : E.ListsByBag) (P : Plan α) (removal : End) {a b : α}
    (different : a ≠ b) : ¬ Models (P.over E) (logTheory removal) := by
  intro models
  obtain ⟨order, bag⟩ := (logTheory_holds removal).mp models
  obtain ⟨empty, -, cumulative⟩ := bagTheory_holds.mp bag
  exact appendsLast_not_over lists P id different empty (fun history x _ => cumulative history x)
    order.1

/-- Over an engine that lists its rows by their bag, no plan defines an ordered
set of two atoms. -/
theorem orderedSet_not_over (lists : E.ListsByBag) (P : Plan α) {a b : α} (different : a ≠ b) :
    ¬ Models (P.over E) orderedSetTheory := by
  rw [orderedSetTheory_eq_orderedMapTheory_id]
  exact orderedMap_not_over lists P id _ different

variable {K : Type*} [LinearOrder K]

/-- The map read in key order. -/
def keyOrderedMapPlan (key : α → K) (ρ : Resolution key) : Plan α :=
  ⟨(unorderedMapPlan key ρ).add, (unorderedMapPlan key ρ).remove,
    List.insertionSort (fun a b => key a ≤ key b),
    fun rows => Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ rows)⟩

theorem keyOrderedMap_run (key : α → K) (ρ : Resolution key) (history : List (Command α)) :
    ((keyOrderedMapPlan key ρ).over E).run history = ((unorderedMapPlan key ρ).over E).run history :=
  rfl

omit [DecidableEq α] in
theorem pairwise_sort_key (key : α → K) (rows : List α) :
    (List.insertionSort (fun a b => key a ≤ key b) rows).Pairwise (fun a b => key a ≤ key b) := by
  have : Std.Total (fun a b : α => key a ≤ key b) := ⟨fun a b => le_total (key a) (key b)⟩
  have : IsTrans α (fun a b => key a ≤ key b) := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort _ rows

omit [DecidableEq α] in
/-- Two lists ordered by a key that holds each key once, and holding the same
rows, are equal. -/
theorem eq_of_sorted_key {key : α → K} {first second : List α} (perm : first.Perm second)
    (nodup : (second.map key).Nodup) (sorted₁ : first.Pairwise fun a b => key a ≤ key b)
    (sorted₂ : second.Pairwise fun a b => key a ≤ key b) : first = second :=
  List.Perm.eq_of_pairwise (fun _ _ inA inB below above => List.inj_on_of_nodup_map nodup
    (perm.subset inA) inB (le_antisymm below above)) sorted₁ sorted₂ perm

/-- **Replacement in place needs no order from the engine**: read in key order,
the map keeps a resolved row at its place over every unordered engine. -/
theorem keyOrderedMap_replacesInPlace (laws : E.BagLaws) (key : α → K) (ρ : Resolution key) :
    replacesInPlace ((keyOrderedMapPlan key ρ).over E).behaviour := by
  intro history x y member z same
  have nodup := unorderedMap_keys_nodup laws key ρ history
  have nodup' := unorderedMap_keys_nodup laws key ρ (history ++ [.add x])
  rw [view_over] at member
  rw [view_over, view_over] at same
  rw [behaviour_eq_observe_run, behaviour_eq_observe_run]
  change List.insertionSort _ (E.rows (((unorderedMapPlan key ρ).over E).run (history ++ [.add x]))) =
    (List.insertionSort _ (E.rows (((unorderedMapPlan key ρ).over E).run history))).replace y z
  change (E.rows (((unorderedMapPlan key ρ).over E).run (history ++ [.add x])) : Multiset α) =
    z ::ₘ (E.rows (((unorderedMapPlan key ρ).over E).run history) : Multiset α).erase y at same
  change y ∈ (E.rows (((unorderedMapPlan key ρ).over E).run history) : Multiset α) at member
  rw [run_append_singleton] at nodup' same ⊢
  generalize ((unorderedMapPlan key ρ).over E).run history = s at nodup nodup' member same ⊢
  have keyed : key z = key y := by
    by_cases fresh : ∀ w ∈ E.rows s, key w ≠ key x
    · rw [unorderedMap_view_add_of_fresh laws key ρ fresh] at same
      exact absurd same (cons_ne_cons_erase member x z)
    · obtain ⟨w, inside, held⟩ : ∃ w ∈ E.rows s, key w = key x := by simpa using fresh
      rw [unorderedMap_view_add_of_held laws key ρ nodup inside held] at same
      rcases cons_erase_cases (Multiset.mem_coe.mpr inside) member same with
        ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · exact (ρ.key_resolve w x held).trans held.symm
      · rfl
  have memberSorted : y ∈ List.insertionSort (fun a b => key a ≤ key b) (E.rows s) :=
    (List.perm_insertionSort _ _).symm.subset (Multiset.mem_coe.mp member)
  refine (eq_of_sorted_key ?_ ?_ ?_ (pairwise_sort_key key _)).symm
  · refine Multiset.coe_eq_coe.mp ?_
    rw [coe_replace memberSorted,
      Multiset.coe_eq_coe.mpr (List.perm_insertionSort (fun a b => key a ≤ key b) (E.rows s)),
      ← same, Multiset.coe_eq_coe.mpr (List.perm_insertionSort (fun a b => key a ≤ key b) _)]
  · exact (List.perm_insertionSort _ _).symm.map key |>.nodup_iff.mp nodup'
  · rw [← List.pairwise_map (R := (· ≤ ·)), map_replace_of_key key keyed, List.pairwise_map]
    exact pairwise_sort_key key _

/-- **Removal at the front needs no order from the engine**: read in key order,
the map's removal keeps the order of the rest over every unordered engine. -/
theorem keyOrderedMap_removesAt (laws : E.BagLaws) (key : α → K) (ρ : Resolution key) :
    removesAt .front ((keyOrderedMapPlan key ρ).over E).behaviour := by
  intro history x
  have nodup' := unorderedMap_keys_nodup laws key ρ (history ++ [.remove x])
  rw [behaviour_eq_observe_run, behaviour_eq_observe_run]
  change List.insertionSort _ (E.rows (((unorderedMapPlan key ρ).over E).run (history ++ [.remove x]))) =
    (List.insertionSort _ (E.rows (((unorderedMapPlan key ρ).over E).run history))).erase x
  rw [run_append_singleton] at nodup' ⊢
  generalize ((unorderedMapPlan key ρ).over E).run history = s at nodup' ⊢
  have bag : (E.rows (E.perform s [.erase x]) : Multiset α) = (E.rows s : Multiset α).erase x :=
    Engine.rows_perform_bag laws s _
  refine (eq_of_sorted_key ?_ ?_ ((pairwise_sort_key key _).sublist List.erase_sublist)
    (pairwise_sort_key key _)).symm
  · refine Multiset.coe_eq_coe.mp ?_
    rw [← Multiset.coe_erase,
      Multiset.coe_eq_coe.mpr (List.perm_insertionSort (fun a b => key a ≤ key b) (E.rows s)),
      Multiset.coe_eq_coe.mpr (List.perm_insertionSort (fun a b => key a ≤ key b) _)]
    exact bag.symm
  · exact (List.perm_insertionSort _ _).symm.map key |>.nodup_iff.mp nodup'

/-- **What needs the order.** Over every unordered engine, the map read in key
order is a map whose resolved rows keep their places and whose removals keep
the order of the rest; over one listing its rows by their bag, no plan reads a
new row last. -/
theorem keyOrderedMap_laws (laws : E.BagLaws) (key : α → K) (ρ : Resolution key) :
    Models ((keyOrderedMapPlan key ρ).over E) (mapTheory key ρ) ∧
      replacesInPlace ((keyOrderedMapPlan key ρ).over E).behaviour ∧
      removesAt .front ((keyOrderedMapPlan key ρ).over E).behaviour := by
  refine ⟨?_, keyOrderedMap_replacesInPlace laws key ρ, keyOrderedMap_removesAt laws key ρ⟩
  have views : view ((unorderedMapPlan key ρ).over E).behaviour =
      view ((keyOrderedMapPlan key ρ).over E).behaviour := by
    funext history
    rw [view_over, view_over]
    rfl
  exact holds_of_view_eq (mapTheory_viewLaws key ρ) views (unorderedMap_instance laws key ρ)

end Order

/-! ## Examples -/

namespace Controls

/-- CeTTa's swap-removing storage is not an ordered engine. -/
theorem swapEngine_not_logLaws : ¬ (swapEngine ℕ).LogLaws := by
  intro laws
  have := laws.rows_erase [1, 2, 3] 1
  revert this
  decide

/-- The map over a list engine refuses or replaces a held key. -/
theorem mapPlan_examples :
    ((mapPlan (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).over (listEngine _)).behaviour
        [.add (0, 1), .add (1, 5), .add (0, 2)] = [(0, 1), (1, 5)] ∧
      ((mapPlan (Prod.fst : ℕ × ℕ → ℕ) (.replace _)).over (listEngine _)).behaviour
        [.add (0, 1), .add (1, 5), .add (0, 2)] = [(0, 2), (1, 5)] := by
  decide

/-- The ordered set over a list engine, and over CeTTa's swap-removing
storage: the same view, different reads. -/
theorem setPlan_examples :
    (setPlan.over (listEngine ℕ)).behaviour [.add 1, .add 2, .add 3, .remove 1, .add 2] = [2, 3] ∧
      (setPlan.over (swapEngine ℕ)).behaviour [.add 1, .add 2, .add 3, .remove 1, .add 2] =
        [3, 2] := by
  decide

/-- The log removing the newest occurrence, rebuilt over a list engine. -/
theorem lifoLog_example :
    ((Plan.ofStep lifoStep id fun _ => rfl).over (listEngine ℕ)).behaviour
      [.add 1, .add 2, .add 1, .remove 1] = [1, 2] := by
  decide

/-- An overlay over two list stores. -/
theorem overlayOver_example :
    (overlayOver (listEngine ℕ) [1, 2, 1]).behaviour [.add 1, .remove 1, .remove 1, .add 3] =
      [2, 1, 3] := by
  decide

/-- The map over CeTTa's swap-removing storage and over a sorted store, keyed
by tens: refusal keeps the first row of a key, replacement the last. -/
theorem unorderedMap_examples :
    ((unorderedMapPlan (fun n : ℕ => n / 10) (.refuse _)).over (swapEngine ℕ)).behaviour
        [.add 3, .add 12, .add 5] = [3, 12] ∧
      ((unorderedMapPlan (fun n : ℕ => n / 10) (.replace _)).over (swapEngine ℕ)).behaviour
        [.add 3, .add 12, .add 5] = [12, 5] ∧
      ((unorderedMapPlan (fun n : ℕ => n / 10) (.replace _)).over (sortedEngine ℕ)).behaviour
        [.add 13, .add 3, .add 5] = [5, 13] := by
  decide

/-- A key index searching from the newest row. -/
def newestFirst (E : Engine.{0, 0} ℕ) (key : ℕ → ℕ) : KeyIndex E key where
  lookup state k := (E.rows state).reverse.find? fun y => decide (key y = k)
  lookup_some _ _ _ found :=
    ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some found), by simpa using List.find?_some found⟩
  lookup_none _ _ found := by simpa [List.find?_eq_none] using found

/-- **Two key indexes give one answer**; a lookup that misses a held key stores
two rows of one key, breaking the map. -/
theorem keyIndex_examples :
    (lookupMapOver (swapEngine ℕ) (fun n => n / 10) (scanIndex (swapEngine ℕ) fun n => n / 10).lookup
        (.replace _)).behaviour [.add 3, .add 12, .add 5, .remove 12, .add 7] = [7] ∧
      (lookupMapOver (swapEngine ℕ) (fun n => n / 10)
        (newestFirst (swapEngine ℕ) fun n => n / 10).lookup (.replace _)).behaviour
        [.add 3, .add 12, .add 5, .remove 12, .add 7] = [7] ∧
      (lookupMapOver (swapEngine ℕ) (fun n => n / 10) (fun _ _ => none) (.refuse _)).behaviour
        [.add 3, .add 5] = [3, 5] := by
  decide

/-- **Insertion order is lost over a sorted store**: the bag plan reads two
insertion orders alike, which the log reads apart. -/
theorem sortedEngine_forgets_order :
    (bagPlan.over (sortedEngine ℕ)).behaviour [.add 2, .add 1] =
        (bagPlan.over (sortedEngine ℕ)).behaviour [.add 1, .add 2] ∧
      (logMachine (α := ℕ) .front).behaviour [.add 2, .add 1] ≠
        (logMachine (α := ℕ) .front).behaviour [.add 1, .add 2] := by
  decide

/-- The map read in key order keeps a replaced row at its key's place. -/
theorem keyOrderedMap_examples :
    ((keyOrderedMapPlan (fun n : ℕ => n / 10) (.replace _)).over (swapEngine ℕ)).behaviour
        [.add 12, .add 3] = [3, 12] ∧
      ((keyOrderedMapPlan (fun n : ℕ => n / 10) (.replace _)).over (swapEngine ℕ)).behaviour
        [.add 12, .add 3, .add 5] = [5, 12] := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.SpaceKindEngine
