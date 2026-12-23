module

public import Mettapedia.Languages.MeTTa.SpaceKindRefinement
public import Mettapedia.Data.KeyedContainers
import all Mathlib.Data.List.Sort

/-!
# Space kinds as theories over one signature

A space is observed through one signature: the commands `add-atom` and
`remove-atom` (`SpaceKindRefinement.Command`), and a read listing the stored
atoms. What a space shows is its **behaviour**, the read after every history
of commands (`Behaviour`); its **space view** is that read as a bag (`view`),
and `match` is a function of the view (`matchView`). A **law** is a property
of behaviours, a **space kind** is a theory, a set of laws, and an engine is
a model. This is behavioural (hidden-sorted) algebraic specification in the
sense of Goguen and Malcolm: the space is the hidden sort, the read the
visible observation. Theories are ordered by inclusion; the models of a
theory and the theory of a class of models form the syntax–semantics Galois
connection (`galoisConnection`).

**The generating laws**, each stated once: starting empty (`startsEmpty`);
removal taking one occurrence (`removesOne`); an add with a free key storing
one more occurrence (`addsFresh`); every add storing one more occurrence
(`cumulative`); idempotence (`idempotent`); the resolution of an add whose key
is held (`resolves`); the functional dependency on a key
(`functionalDependency`); insertion order (`insertionOrder`), the conjunction of
three laws: a new row is read last (`appendsLast`), a resolved row keeps its
place (`replacesInPlace`), a removal takes one occurrence at an end and keeps
the order of the rest (`removesAt`); an order on observations (`sortedBy`).
Persistence is a law on the hidden sort (`Persistent`).

**The kinds.** The bag kind, CeTTa's ordinary space: `startsEmpty`,
`removesOne` and `cumulative` (`bagTheory`). A set holds each
atom once (`setTheory`). A map is functional on a key and resolves a held key
by a declared `Resolution`: refuse or replace (`mapTheory`). A log adds the
insertion order to a bag (`logTheory`), a priority space an order on its reads
(`priorityTheory`); the ordered set and the ordered map add insertion order to
a set and a map. The set kind is the map kind keyed by the atom itself
(`setTheory_eq_mapTheory_id`).

**Reference models.** Each kind has a computable model: the history kind
(`logMachine`), the ordered set (`orderedSetMachine`, built on
`SpaceKinds.orderedSetKind`), the map (`mapMachine`), the priority space
(`priorityMachine`), and CeTTa's swap-removing bag (`swapBagMachine`). Each
satisfies its theory (`logMachine_models`, `mapMachine_models`,
`orderedSetMachine_models`, `priorityMachine_models`,
`swapBagMachine_models_bag`). The map machine keyed by the first component is
`KeyedContainers.OMap.insert` under refusal and `OMap.upsert` under
replacement (`mapAdd_fst_refuse`, `mapAdd_fst_replace`).

**Laws of the view.** The content laws depend only on the view (`ViewLaw`),
so the bag, set and map theories hold of every behaviour with a model's view
(`holds_of_view_eq`, `bagTheory_viewLaws`, `setTheory_viewLaws`,
`mapTheory_viewLaws`); insertion order is not a law of the view
(`Controls.insertionOrder_not_viewLaw`).

**Completeness.** Each theory determines what it is about. Two models of the
bag, set or map theory have the same view after every history
(`bag_determines_view`, `set_determines_view`, `map_determines_view`), so the
same `match` answers; two models of the log or ordered map theory have the
same reads (`log_determines`, `orderedMap_determines`). The bag theory does not
fix the order of reads (`Controls.bag_order_free`), and the set and map views
are not functions of the bag view (`Controls.views_not_through_bag`). A priority theory
determines its reads exactly when its order is antisymmetric
(`priority_determines_iff`).

**How kinds combine** (theory union, `Theory.holds_union`). A bag is never a
set or a map (`bag_set_inconsistent`, `bag_map_inconsistent`): cumulative adds
contradict idempotence and the functional dependency. Insertion order and an
order on reads are consistent exactly when the order relates every pair
(`log_priority_consistent_iff`); an order on reads and idempotence are
consistent (`set_sorted_consistent`). Two resolutions of one key are consistent
exactly when they agree on every colliding pair (`map_map_consistent_iff`); in
particular refusal and replacement exactly when the key is injective. Every
map satisfies the functional dependency (`functionalDependency_of_map`), and a
resolution that moves a row to another key breaks it
(`unkeyed_resolution_breaks_dependency`).

**Theory morphisms.** Inclusion of theories gives the forgetful morphisms:
log to bag, priority to bag, ordered set to set, ordered map to map
(`logTheory_entails_bag`, …), and a model of any theory entailing the bag
theory answers every `match` as a bag (`match_eq_of_entails_bag`). A map is a
set, and a set a map, exactly when the key is injective and the resolution
keeps an equal row
(`map_entails_set_iff`, `set_entails_map_iff`). Where theories differ,
`match` still agrees on the histories where their laws coincide: a model of
the set or map theory and a model of the bag theory have the same view on
every prefix of a history exactly when no add in it meets a held key
(`views_agree_iff_freshAlong`, `map_bag_agree_iff`, `set_bag_agree_iff`).

**Persistence.** No function of the view recovers the previous view in any
kind that starts empty and removes one occurrence (`no_previous_of_view`), so
a persistent model keeps states that its view identifies
(`Persistent.run_ne`). Every model has a persistent version that keeps every
earlier state, satisfies exactly the same theories, and recovers its
predecessor (`persistent_persistent`, `models_persistent_iff`,
`versions_persistent`): persistence is consistent with every kind. Persistence
and the persistent version are stated for a machine over any commands, so they
also cover the updates of a kind's own interface. The read at generation `g` of
a history is its read after its first `g` commands (`readAt`); the persistent
version's versions are the reads at every earlier generation (`versions_run`),
and a later command leaves them as they were (`readAt_append`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceKindTheories

open Mettapedia.Languages.MeTTa.SpaceKinds
open Mettapedia.Languages.MeTTa.SpaceKindRefinement

universe u v w

variable {α : Type u}

/-! ## Behaviours, laws and theories -/

/-- What a space shows: the atoms a read lists after each history of commands. -/
abbrev Behaviour (α : Type u) : Type u := List (Command α) → List α

/-- The space view after a history: the atoms read, as a bag. -/
def view (B : Behaviour α) (history : List (Command α)) : Multiset α := (B history : Multiset α)

/-- A law of the space signature: a property of behaviours. -/
abbrev Law (α : Type u) : Type u := Behaviour α → Prop

/-- A theory of spaces: a set of laws. -/
abbrev Theory (α : Type u) : Type u := Set (Law α)

namespace Theory

/-- A behaviour satisfies every law of the theory. -/
def Holds (T : Theory α) (B : Behaviour α) : Prop := ∀ law ∈ T, law B

/-- The models of a theory. -/
def Mod (T : Theory α) : Set (Behaviour α) := {B | T.Holds B}

/-- A theory is consistent when it has a model. -/
def Consistent (T : Theory α) : Prop := ∃ B, T.Holds B

/-- Semantic entailment: every model of `T₁` is a model of `T₂`. -/
def Entails (T₁ T₂ : Theory α) : Prop := T₁.Mod ⊆ T₂.Mod

theorem holds_union {T₁ T₂ : Theory α} {B : Behaviour α} :
    (T₁ ∪ T₂).Holds B ↔ T₁.Holds B ∧ T₂.Holds B :=
  ⟨fun h => ⟨fun law mem => h law (Or.inl mem), fun law mem => h law (Or.inr mem)⟩,
    fun h law mem => mem.elim (h.1 law) (h.2 law)⟩

theorem holds_insert {law : Law α} {T : Theory α} {B : Behaviour α} :
    (insert law T).Holds B ↔ law B ∧ T.Holds B :=
  ⟨fun h => ⟨h law (Set.mem_insert law T),
      fun other mem => h other (Set.mem_insert_of_mem law mem)⟩,
    fun h other mem => (Set.mem_insert_iff.mp mem).elim (fun same => same ▸ h.1) (h.2 other)⟩

theorem holds_singleton {law : Law α} {B : Behaviour α} : ({law} : Theory α).Holds B ↔ law B :=
  ⟨fun h => h law rfl, fun h _ mem => (Set.mem_singleton_iff.mp mem) ▸ h⟩

/-- A larger theory entails a smaller one: the forgetful direction. -/
theorem entails_of_subset {T₁ T₂ : Theory α} (sub : T₂ ⊆ T₁) : T₁.Entails T₂ :=
  fun _ holds law mem => holds law (sub mem)

theorem Entails.refl (T : Theory α) : T.Entails T := fun _ holds => holds

theorem Entails.trans {T₁ T₂ T₃ : Theory α} (first : T₁.Entails T₂) (second : T₂.Entails T₃) :
    T₁.Entails T₃ :=
  fun _ holds => second (first holds)

end Theory

/-- The theory of a class of behaviours: the laws they all satisfy. -/
def theoryOf (models : Set (Behaviour α)) : Theory α := {law | ∀ B ∈ models, law B}

/-- **The syntax–semantics Galois connection**: a class of behaviours lies in
the models of a theory exactly when the theory lies in the theory of the
class. -/
theorem galoisConnection :
    GaloisConnection (fun T : Theory α => OrderDual.toDual T.Mod)
      (fun models : (Set (Behaviour α))ᵒᵈ => theoryOf (OrderDual.ofDual models)) := by
  intro T models
  change OrderDual.ofDual models ⊆ T.Mod ↔ T ⊆ theoryOf (OrderDual.ofDual models)
  exact ⟨fun h law mem B member => h member law mem, fun h B member law mem => h mem B member⟩

/-! ## Models: machines over the signature -/

/-- A machine over the signature models a theory when its behaviour does. -/
def Models (M : Machine.{u, u, w} (Command α) (List α)) (T : Theory α) : Prop :=
  T.Holds M.behaviour

theorem run_append_singleton {Cmd : Type u} {Obs : Type v} (M : Machine.{u, v, w} Cmd Obs)
    (history : List Cmd) (command : Cmd) :
    M.run (history ++ [command]) = M.step (M.run history) command := by
  simp [Machine.run, List.foldl_append]

theorem behaviour_eq_observe_run (M : Machine.{u, u, w} (Command α) (List α))
    (history : List (Command α)) : M.behaviour history = M.observe (M.run history) := rfl

/-- Refinement preserves the theories a machine models. -/
theorem models_iff_of_refinement {M₁ : Machine.{u, u, v} (Command α) (List α)}
    {M₂ : Machine.{u, u, w} (Command α) (List α)} (refinement : Refinement M₁ M₂) (T : Theory α) :
    Models M₁ T ↔ Models M₂ T := by
  unfold Models
  rw [refinement.behaviour_eq]

/-- A kind read in an order: the machine over the signature whose states are
the kind's states. -/
abbrev readMachine (κ : Kind.{u, v} α) (read : κ.State → List α) :
    Machine.{u, u, v} (Command α) (List α) where
  State := κ.State
  init := κ.empty
  step state
    | .add atom => κ.add state atom
    | .remove atom => κ.remove state atom
  observe := read

theorem run_readMachine (κ : Kind.{u, v} α) (read : κ.State → List α) (history : List (Command α)) :
    (readMachine κ read).run history = (kindMachine κ).run history := by
  induction history using List.reverseRecOn with
  | nil => rfl
  | append_singleton history command ih =>
      rw [run_append_singleton, run_append_singleton, ih]
      cases command <;> rfl

/-- Read as a bag, a kind read in any order agreeing with its view shows the
kind's machine of `SpaceKindRefinement`. -/
theorem view_readMachine (κ : Kind.{u, v} α) (read : κ.State → List α)
    (agrees : ∀ state, (read state : Multiset α) = κ.contents state) (history : List (Command α)) :
    view (readMachine κ read).behaviour history = (kindMachine κ).behaviour history := by
  rw [view, behaviour_eq_observe_run, run_readMachine]
  exact agrees _

/-! ## The generating laws -/

section Laws

variable {K : Type*}

/-- An empty space reads nothing. -/
def startsEmpty : Law α := fun B => B [] = []

/-- Every add stores one more occurrence of its atom: the bag discipline. -/
def cumulative : Law α := fun B =>
  ∀ history x, view B (history ++ [.add x]) = x ::ₘ view B history

/-- **Idempotence**: adding a stored atom changes nothing. -/
def idempotent : Law α := fun B =>
  ∀ history x, x ∈ view B history → view B (history ++ [.add x]) = view B history

/-- An add whose key no stored atom holds stores one more occurrence. -/
def addsFresh (key : α → K) : Law α := fun B =>
  ∀ history x, (∀ y ∈ view B history, key y ≠ key x) →
    view B (history ++ [.add x]) = x ::ₘ view B history

/-- **The functional dependency on a key**: no key is held twice. -/
def functionalDependency (key : α → K) : Law α := fun B =>
  ∀ history, ((view B history).map key).Nodup

/-- **An order on observations**: every read is ordered by `r`. -/
def sortedBy (r : α → α → Prop) : Law α := fun B => ∀ history, (B history).Pairwise r

/-- How a map resolves an add whose key is held: the row that takes the held
row's place, under the same key. -/
structure Resolution (key : α → K) where
  /-- The row kept, from the held row and the added row. -/
  resolve : α → α → α
  key_resolve : ∀ held added, key held = key added → key (resolve held added) = key added

namespace Resolution

/-- Refusal: the held row stays. -/
def refuse (key : α → K) : Resolution key := ⟨fun held _ => held, fun _ _ same => same⟩

/-- Replacement: the added row takes the held row's place. -/
def replace (key : α → K) : Resolution key := ⟨fun _ added => added, fun _ _ _ => rfl⟩

end Resolution

variable [DecidableEq α]

/-- Removal takes one occurrence off the view. -/
def removesOne : Law α := fun B =>
  ∀ history x, view B (history ++ [.remove x]) = (view B history).erase x

/-- An add whose key is held by a stored atom `y` stores `resolve y x` in
`y`'s place. -/
def resolves (key : α → K) (resolve : α → α → α) : Law α := fun B =>
  ∀ history x y, y ∈ view B history → key y = key x →
    view B (history ++ [.add x]) = resolve y x ::ₘ (view B history).erase y

/-- **A new row is read last**: an add that stores one more occurrence puts it
last. -/
def appendsLast : Law α := fun B => ∀ history x,
  view B (history ++ [.add x]) = x ::ₘ view B history → B (history ++ [.add x]) = B history ++ [x]

/-- **A resolved row keeps its place**: an add that puts `z` in place of a
stored `y` puts it at `y`'s position (for `z = y`, the read is unchanged). -/
def replacesInPlace : Law α := fun B => ∀ history x, ∀ y ∈ view B history, ∀ z,
  view B (history ++ [.add x]) = z ::ₘ (view B history).erase y →
    B (history ++ [.add x]) = (B history).replace y z

/-- **Removal at an end**: a removal takes the occurrence at `removal`'s end
and keeps the order of the rest. -/
def removesAt (removal : End) : Law α := fun B => ∀ history x,
  B (history ++ [.remove x]) = eraseAt removal (B history) x

/-- **Insertion order**: rows keep their places. -/
def insertionOrder (removal : End) : Law α := fun B =>
  appendsLast B ∧ replacesInPlace B ∧ removesAt removal B

end Laws

/-! ## The kinds -/

section Kinds

variable [DecidableEq α] {K : Type*}

/-- **The bag kind**, CeTTa's ordinary space. -/
def bagTheory : Theory α := {startsEmpty, removesOne, cumulative}

/-- **The set kind**: each atom held once. -/
def setTheory : Theory α := {startsEmpty, removesOne, addsFresh id, idempotent}

/-- **The map kind**: functional on a key, a held key resolved by `ρ`. -/
def mapTheory (key : α → K) (ρ : Resolution key) : Theory α :=
  {startsEmpty, removesOne, addsFresh key, resolves key ρ.resolve}

/-- **The log kind**: a bag read in insertion order, removing at one end. -/
def logTheory (removal : End) : Theory α := insert (insertionOrder removal) bagTheory

/-- The ordered set: a set read in insertion order. -/
def orderedSetTheory : Theory α := insert (insertionOrder .front) setTheory

/-- The ordered map: a map read in the order its keys were first added. -/
def orderedMapTheory (key : α → K) (ρ : Resolution key) : Theory α :=
  insert (insertionOrder .front) (mapTheory key ρ)

/-- **The priority kind**: a bag read in the order `r`. -/
def priorityTheory (r : α → α → Prop) : Theory α := insert (sortedBy r) bagTheory

variable {B : Behaviour α}

theorem bagTheory_holds : bagTheory.Holds B ↔ startsEmpty B ∧ removesOne B ∧ cumulative B := by
  simp only [bagTheory, Theory.holds_insert, Theory.holds_singleton]

theorem setTheory_holds :
    setTheory.Holds B ↔ startsEmpty B ∧ removesOne B ∧ addsFresh id B ∧ idempotent B := by
  simp only [setTheory, Theory.holds_insert, Theory.holds_singleton]

theorem mapTheory_holds (key : α → K) (ρ : Resolution key) :
    (mapTheory key ρ).Holds B ↔
      startsEmpty B ∧ removesOne B ∧ addsFresh key B ∧ resolves key ρ.resolve B := by
  simp only [mapTheory, Theory.holds_insert, Theory.holds_singleton]

theorem logTheory_holds (removal : End) :
    (logTheory removal).Holds B ↔ insertionOrder removal B ∧ bagTheory.Holds B :=
  Theory.holds_insert

theorem orderedMapTheory_holds (key : α → K) (ρ : Resolution key) :
    (orderedMapTheory key ρ).Holds B ↔ insertionOrder .front B ∧ (mapTheory key ρ).Holds B :=
  Theory.holds_insert

theorem priorityTheory_holds (r : α → α → Prop) :
    (priorityTheory r).Holds B ↔ sortedBy r B ∧ bagTheory.Holds B :=
  Theory.holds_insert

/-- Keyed by the atom itself, refusal is idempotence. -/
theorem idempotent_eq_resolves_refuse :
    (idempotent : Law α) = resolves id (Resolution.refuse (id : α → α)).resolve := by
  funext B
  apply propext
  constructor
  · intro idem history x y member same
    have equal : y = x := same
    subst equal
    rw [idem history y member]
    exact (Multiset.cons_erase member).symm
  · intro resolve history x member
    rw [resolve history x x member rfl]
    exact Multiset.cons_erase member

/-- **The set kind is the map kind keyed by the atom itself.** -/
theorem setTheory_eq_mapTheory_id :
    (setTheory : Theory α) = mapTheory id (Resolution.refuse id) := by
  rw [setTheory, mapTheory, idempotent_eq_resolves_refuse]

theorem orderedSetTheory_eq_orderedMapTheory_id :
    (orderedSetTheory : Theory α) = orderedMapTheory id (Resolution.refuse id) := by
  rw [orderedSetTheory, orderedMapTheory, setTheory_eq_mapTheory_id]

end Kinds

/-! ## Lists, bags and replacement in place -/

section ListFacts

theorem coe_append_singleton (rows : List α) (x : α) :
    ((rows ++ [x] : List α) : Multiset α) = x ::ₘ (rows : Multiset α) :=
  Multiset.coe_eq_coe.mpr (List.perm_append_singleton x rows)

theorem cons_ne_self (view : Multiset α) (x : α) : x ::ₘ view ≠ view := by
  intro same
  have := congrArg Multiset.card same
  rw [Multiset.card_cons] at this
  omega

variable [DecidableEq α]

theorem replace_cons_of_ne {head y : α} (different : head ≠ y) (tail : List α) (z : α) :
    (head :: tail).replace y z = head :: tail.replace y z := by
  rw [List.replace_cons, show (y == head) = false from beq_false_of_ne (Ne.symm different)]

theorem replace_self (rows : List α) (y : α) : rows.replace y y = rows := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
      by_cases same : head = y
      · subst same
        exact List.replace_cons_self
      · rw [replace_cons_of_ne same, ih]

/-- Replacing a stored row in place takes it off the bag and adds the new one. -/
theorem coe_replace {rows : List α} {y : α} (member : y ∈ rows) (z : α) :
    ((rows.replace y z : List α) : Multiset α) = z ::ₘ (rows : Multiset α).erase y := by
  induction rows with
  | nil => simp at member
  | cons head tail ih =>
      by_cases same : head = y
      · subst same
        rw [List.replace_cons_self, ← Multiset.cons_coe, ← Multiset.cons_coe,
          Multiset.erase_cons_head]
      · have member' : y ∈ tail := (List.mem_cons.mp member).resolve_left (Ne.symm same)
        rw [replace_cons_of_ne same, ← Multiset.cons_coe, ih member', ← Multiset.cons_coe,
          Multiset.erase_cons_tail _ same, Multiset.cons_swap]

/-- Replacing a row by one with the same key keeps the list of keys. -/
theorem map_replace_of_key {K : Type*} (key : α → K) {y z : α} (same : key z = key y) :
    ∀ rows : List α, (rows.replace y z).map key = rows.map key
  | [] => rfl
  | head :: tail => by
      by_cases equal : head = y
      · subst equal
        simp [List.replace_cons_self, same]
      · rw [replace_cons_of_ne equal, List.map_cons, List.map_cons,
          map_replace_of_key key same tail]

/-- Two ways of putting a row in place of a stored one give the same bag only
when they are the same replacement, or both keep the bag. -/
theorem cons_erase_cases {view : Multiset α} {y₁ y₂ z₁ z₂ : α} (member₁ : y₁ ∈ view)
    (member₂ : y₂ ∈ view) (same : z₁ ::ₘ view.erase y₁ = z₂ ::ₘ view.erase y₂) :
    (y₁ = y₂ ∧ z₁ = z₂) ∨ (z₁ = y₁ ∧ z₂ = y₂) := by
  have pair : y₂ ::ₘ z₁ ::ₘ view = y₁ ::ₘ z₂ ::ₘ view := by
    have h : y₂ ::ₘ y₁ ::ₘ z₁ ::ₘ view.erase y₁ = y₂ ::ₘ y₁ ::ₘ z₂ ::ₘ view.erase y₂ := by
      rw [same]
    rwa [Multiset.cons_swap y₁ z₁, Multiset.cons_erase member₁, Multiset.cons_swap y₂ y₁,
      Multiset.cons_swap y₂ z₂, Multiset.cons_erase member₂] at h
  have two : y₂ ::ₘ ({z₁} : Multiset α) = y₁ ::ₘ {z₂} := by
    apply add_right_cancel (b := view)
    simpa [Multiset.cons_add, Multiset.singleton_add] using pair
  rcases Multiset.cons_eq_cons.mp two with ⟨first, rest⟩ | ⟨_, cs, h₁, h₂⟩
  · exact Or.inl ⟨first.symm, Multiset.singleton_inj.mp rest⟩
  · have e₁ : y₁ = z₁ := Multiset.mem_singleton.mp (h₁ ▸ Multiset.mem_cons_self y₁ cs)
    have e₂ : y₂ = z₂ := Multiset.mem_singleton.mp (h₂ ▸ Multiset.mem_cons_self y₂ cs)
    exact Or.inr ⟨e₁.symm, e₂.symm⟩

theorem card_cons_erase {view : Multiset α} {y : α} (member : y ∈ view) (z : α) :
    Multiset.card (z ::ₘ view.erase y) = Multiset.card view := by
  rw [Multiset.card_cons, Multiset.card_erase_of_mem member]
  exact Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.mpr ⟨y, member⟩)

theorem cons_ne_cons_erase {view : Multiset α} {y : α} (member : y ∈ view) (x z : α) :
    x ::ₘ view ≠ z ::ₘ view.erase y := by
  intro same
  have := congrArg Multiset.card same
  rw [card_cons_erase member, Multiset.card_cons] at this
  omega

end ListFacts

/-! ## Reference models -/

section Machines

variable [DecidableEq α]

/-- **The log**: the history kind, read in insertion order. -/
abbrev logMachine (removal : End) : Machine.{u, u, u} (Command α) (List α) :=
  readMachine (historyKind removal) id

/-- CeTTa's unordered storage read as it lies: appended on insertion,
swap-removed on removal (`SpaceKindRefinement.swapRemove`). -/
abbrev swapBagMachine : Machine.{u, u, u} (Command α) (List α) where
  State := List α
  init := []
  step stored
    | .add atom => stored ++ [atom]
    | .remove atom => swapRemove stored atom
  observe := id

/-- **The priority space**: atoms stored in insertion order and read in the
order `r`, ties in insertion order. -/
abbrev priorityMachine (r : α → α → Prop) [DecidableRel r] :
    Machine.{u, u, u} (Command α) (List α) :=
  readMachine (historyKind .front) (List.insertionSort r)

/-- **The ordered set**: `SpaceKinds.orderedSetKind`, read in first-insertion
order. -/
abbrev orderedSetMachine : Machine.{u, u, u} (Command α) (List α) :=
  readMachine (orderedSetKind (α := α)) Subtype.val

variable {K : Type*} [DecidableEq K]

/-- An add to a map: a free key appends the row; a key held by `y` puts
`resolve y x` in `y`'s place. -/
def mapAdd (key : α → K) (resolve : α → α → α) (rows : List α) (x : α) : List α :=
  match rows.find? (fun y => decide (key y = key x)) with
  | none => rows ++ [x]
  | some y => rows.replace y (resolve y x)

/-- **The map kind** as a `SpaceKinds.Kind`: rows in the order their keys were
first added. -/
abbrev mapKind (key : α → K) (ρ : Resolution key) : Kind.{u, u} α where
  State := List α
  empty := []
  contents rows := rows
  add rows x := mapAdd key ρ.resolve rows x
  remove rows x := rows.erase x

/-- The map kind read in the order of its rows. -/
abbrev mapMachine (key : α → K) (ρ : Resolution key) : Machine.{u, u, u} (Command α) (List α) :=
  readMachine (mapKind key ρ) id

omit [DecidableEq α] in
theorem find?_key_eq_none {key : α → K} {rows : List α} {x : α} :
    rows.find? (fun y => decide (key y = key x)) = none ↔ ∀ y ∈ rows, key y ≠ key x := by
  simp [List.find?_eq_none]

omit [DecidableEq α] in
theorem find?_key_eq_some {key : α → K} {rows : List α} {x y : α}
    (found : rows.find? (fun y => decide (key y = key x)) = some y) : y ∈ rows ∧ key y = key x :=
  ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

theorem mapAdd_of_fresh {key : α → K} (resolve : α → α → α) {rows : List α} {x : α}
    (fresh : ∀ y ∈ rows, key y ≠ key x) : mapAdd key resolve rows x = rows ++ [x] := by
  unfold mapAdd
  rw [find?_key_eq_none.mpr fresh]

theorem mapAdd_of_held {key : α → K} (resolve : α → α → α) {rows : List α} {x y : α}
    (nodup : (rows.map key).Nodup) (member : y ∈ rows) (same : key y = key x) :
    mapAdd key resolve rows x = rows.replace y (resolve y x) := by
  unfold mapAdd
  cases found : rows.find? (fun y => decide (key y = key x)) with
  | none => exact absurd same (find?_key_eq_none.mp found y member)
  | some y' =>
      obtain ⟨member', same'⟩ := find?_key_eq_some found
      have : y' = y := List.inj_on_of_nodup_map nodup member' member (same'.trans same.symm)
      subst this
      rfl

theorem mapAdd_keys_nodup {key : α → K} (ρ : Resolution key) {rows : List α}
    (nodup : (rows.map key).Nodup) (x : α) : ((mapAdd key ρ.resolve rows x).map key).Nodup := by
  unfold mapAdd
  cases found : rows.find? (fun y => decide (key y = key x)) with
  | none =>
      have fresh := find?_key_eq_none.mp found
      rw [List.map_append]
      refine nodup.append (List.nodup_singleton _) (List.disjoint_singleton.mpr ?_)
      intro member
      obtain ⟨y, member, same⟩ := List.mem_map.mp member
      exact fresh y member same
  | some y =>
      obtain ⟨_, same⟩ := find?_key_eq_some found
      simp only
      rw [map_replace_of_key key ((ρ.key_resolve y x same).trans same.symm)]
      exact nodup

theorem mapMachine_keys_nodup (key : α → K) (ρ : Resolution key) (history : List (Command α)) :
    (((mapMachine key ρ).run history).map key).Nodup := by
  induction history using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton history command ih =>
      rw [run_append_singleton]
      cases command with
      | add x => exact mapAdd_keys_nodup ρ ih x
      | remove x => exact ih.sublist (List.erase_sublist.map key)

end Machines

/-! ## Each reference model satisfies its theory -/

section Soundness

variable [DecidableEq α]

/-- A kind with the bag discipline, read in any order agreeing with its view,
models the bag theory. -/
theorem readMachine_models_bag (κ : Kind.{u, v} α) (read : κ.State → List α)
    (agrees : ∀ state, (read state : Multiset α) = κ.contents state)
    (empty : κ.contents κ.empty = 0) (bag : BagDiscipline κ)
    (remove : ∀ state x, κ.contents (κ.remove state x) = (κ.contents state).erase x) :
    Models (readMachine κ read) bagTheory := by
  have viewOf : ∀ history, view (readMachine κ read).behaviour history =
      κ.contents ((readMachine κ read).run history) := fun history => agrees _
  refine bagTheory_holds.mpr ⟨?_, ?_, ?_⟩
  · show read κ.empty = []
    exact (Multiset.coe_eq_zero _).mp ((agrees _).trans empty)
  · intro history x
    rw [viewOf, viewOf, run_append_singleton]
    exact remove _ x
  · intro history x
    rw [viewOf, viewOf, run_append_singleton]
    exact bag _ x

theorem logMachine_models_bag (removal : End) : Models (logMachine (α := α) removal) bagTheory :=
  readMachine_models_bag _ _ (fun _ => rfl) rfl (history_bag removal) (history_remove removal)

/-- **The log models the log theory.** -/
theorem logMachine_models (removal : End) :
    Models (logMachine (α := α) removal) (logTheory removal) := by
  have readAdd : ∀ history x, (logMachine (α := α) removal).behaviour (history ++ [.add x]) =
      (logMachine (α := α) removal).behaviour history ++ [x] := fun history x => by
    rw [behaviour_eq_observe_run, run_append_singleton]
    rfl
  refine (logTheory_holds removal).mpr
    ⟨⟨fun history x _ => readAdd history x, ?_, ?_⟩, logMachine_models_bag removal⟩
  · intro history x y member z same
    rw [view, readAdd, coe_append_singleton] at same
    exact absurd same (cons_ne_cons_erase member x z)
  · intro history x
    rw [behaviour_eq_observe_run, run_append_singleton]
    rfl

/-- CeTTa's swap-removing storage models the bag theory. -/
theorem swapBagMachine_models_bag : Models (swapBagMachine (α := α)) bagTheory := by
  refine bagTheory_holds.mpr ⟨rfl, ?_, ?_⟩
  · intro history x
    rw [view, view, behaviour_eq_observe_run, behaviour_eq_observe_run, run_append_singleton]
    exact coe_swapRemove _ x
  · intro history x
    rw [view, view, behaviour_eq_observe_run, behaviour_eq_observe_run, run_append_singleton]
    exact coe_append_singleton _ x

/-- **The priority space models the priority theory.** -/
theorem priorityMachine_models (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] :
    Models (priorityMachine r) (priorityTheory r) := by
  refine (priorityTheory_holds r).mpr ⟨fun history => List.pairwise_insertionSort r _, ?_⟩
  exact readMachine_models_bag _ _
    (fun stored => Multiset.coe_eq_coe.mpr (List.perm_insertionSort r stored)) rfl
    (history_bag .front) (history_remove .front)

variable {K : Type*} [DecidableEq K]

theorem mapAdd_grows {key : α → K} (ρ : Resolution key) {rows : List α}
    (nodup : (rows.map key).Nodup) {x : α}
    (grows : ((mapAdd key ρ.resolve rows x : List α) : Multiset α) = x ::ₘ (rows : Multiset α)) :
    mapAdd key ρ.resolve rows x = rows ++ [x] := by
  by_cases fresh : ∀ y ∈ rows, key y ≠ key x
  · exact mapAdd_of_fresh _ fresh
  · obtain ⟨y, member, same⟩ : ∃ y ∈ rows, key y = key x := by simpa using fresh
    rw [mapAdd_of_held _ nodup member same, coe_replace member] at grows
    exact absurd grows.symm (cons_ne_cons_erase (Multiset.mem_coe.mpr member) x _)

theorem mapAdd_in_place {key : α → K} (ρ : Resolution key) {rows : List α}
    (nodup : (rows.map key).Nodup) {x y z : α} (member : y ∈ (rows : Multiset α))
    (same : ((mapAdd key ρ.resolve rows x : List α) : Multiset α) =
      z ::ₘ (rows : Multiset α).erase y) :
    mapAdd key ρ.resolve rows x = rows.replace y z := by
  by_cases fresh : ∀ y ∈ rows, key y ≠ key x
  · rw [mapAdd_of_fresh _ fresh, coe_append_singleton] at same
    exact absurd same (cons_ne_cons_erase member x z)
  · obtain ⟨y₀, member₀, same₀⟩ : ∃ y ∈ rows, key y = key x := by simpa using fresh
    rw [mapAdd_of_held _ nodup member₀ same₀] at same ⊢
    rw [coe_replace member₀] at same
    rcases cons_erase_cases (Multiset.mem_coe.mpr member₀) member same with
      ⟨rfl, rfl⟩ | ⟨kept, rfl⟩
    · rfl
    · rw [kept, replace_self, replace_self]

theorem mapMachine_read (key : α → K) (ρ : Resolution key) (history : List (Command α)) :
    (mapMachine key ρ).behaviour history = ((mapMachine key ρ).run history : List α) := rfl

theorem mapMachine_read_add (key : α → K) (ρ : Resolution key) (history : List (Command α))
    (x : α) : (mapMachine key ρ).behaviour (history ++ [.add x]) =
      mapAdd key ρ.resolve ((mapMachine key ρ).run history) x := by
  rw [behaviour_eq_observe_run, run_append_singleton]
  rfl

theorem mapMachine_read_remove (key : α → K) (ρ : Resolution key) (history : List (Command α))
    (x : α) : (mapMachine key ρ).behaviour (history ++ [.remove x]) =
      ((mapMachine key ρ).run history : List α).erase x := by
  rw [behaviour_eq_observe_run, run_append_singleton]
  rfl

/-- **The map machine models the ordered map theory.** -/
theorem mapMachine_models (key : α → K) (ρ : Resolution key) :
    Models (mapMachine key ρ) (orderedMapTheory key ρ) := by
  refine (orderedMapTheory_holds key ρ).mpr ⟨⟨?_, ?_, ?_⟩, (mapTheory_holds key ρ).mpr ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro history x grows
    unfold view at grows
    rw [mapMachine_read_add, mapMachine_read] at grows ⊢
    exact mapAdd_grows ρ (mapMachine_keys_nodup key ρ history) grows
  · intro history x y member z same
    unfold view at member same
    rw [mapMachine_read] at member
    rw [mapMachine_read_add, mapMachine_read] at same ⊢
    exact mapAdd_in_place ρ (mapMachine_keys_nodup key ρ history) member same
  · intro history x
    rw [mapMachine_read_remove, mapMachine_read]
    rfl
  · intro history x
    unfold view
    rw [mapMachine_read_remove, mapMachine_read]
    exact (Multiset.coe_erase _ x).symm
  · intro history x fresh
    unfold view at fresh ⊢
    rw [mapMachine_read] at fresh
    rw [mapMachine_read_add, mapMachine_read, mapAdd_of_fresh _ fun y member => fresh y member]
    exact coe_append_singleton _ x
  · intro history x y member same
    unfold view at member ⊢
    rw [mapMachine_read] at member
    rw [mapMachine_read_add, mapMachine_read,
      mapAdd_of_held _ (mapMachine_keys_nodup key ρ history) (Multiset.mem_coe.mp member) same]
    exact coe_replace (Multiset.mem_coe.mp member) _

theorem mapMachine_models_map (key : α → K) (ρ : Resolution key) :
    Models (mapMachine key ρ) (mapTheory key ρ) :=
  ((orderedMapTheory_holds key ρ).mp (mapMachine_models key ρ)).2

/-- The ordered set's insertion is the map's add keyed by the atom, refusing. -/
theorem orderedInsert_eq_mapAdd (rows : List α) (x : α) :
    orderedInsert rows x = mapAdd id (Resolution.refuse (id : α → α)).resolve rows x := by
  unfold orderedInsert mapAdd
  cases found : rows.find? (fun y => decide (id y = id x)) with
  | none =>
      have absent : x ∉ rows := fun member => find?_key_eq_none.mp found x member rfl
      simp [absent]
  | some y =>
      obtain ⟨member, same⟩ := find?_key_eq_some found
      have : y = x := same
      subst this
      simp [member, Resolution.refuse, replace_self]

/-- The ordered set refines the map keyed by the atom, refusing. -/
def orderedSetRefinesMap :
    Refinement (orderedSetMachine (α := α)) (mapMachine id (Resolution.refuse id)) where
  abs stored := stored.1
  abs_init := rfl
  abs_step stored command := by
    cases command with
    | add x => exact orderedInsert_eq_mapAdd stored.1 x
    | remove x => rfl
  observe_abs _ := rfl

/-- **The ordered set models the ordered set theory.** -/
theorem orderedSetMachine_models : Models (orderedSetMachine (α := α)) orderedSetTheory := by
  rw [models_iff_of_refinement orderedSetRefinesMap, orderedSetTheory_eq_orderedMapTheory_id]
  exact mapMachine_models id _

theorem orderedSetMachine_models_set : Models (orderedSetMachine (α := α)) setTheory :=
  (Theory.holds_insert.mp orderedSetMachine_models).2

end Soundness

/-! ## The map kind keyed by a first component is a `KeyedContainers.OMap` -/

section KeyedContainersBridge

open Mettapedia.Data.KeyedContainers

variable {K V : Type*} [DecidableEq K] [DecidableEq V]

theorem mapAdd_cons_of_ne {key : K × V → K} (resolve : K × V → K × V → K × V) {head x : K × V}
    (different : key head ≠ key x) (rest : List (K × V)) :
    mapAdd key resolve (head :: rest) x = head :: mapAdd key resolve rest x := by
  unfold mapAdd
  rw [List.find?_cons_of_neg (by simpa using different)]
  cases found : rest.find? (fun y => decide (key y = key x)) with
  | none => rfl
  | some y =>
      have : head ≠ y := fun same => different (same ▸ (find?_key_eq_some found).2)
      exact replace_cons_of_ne this rest _

omit [DecidableEq V] in
theorem find?_fst_eq_none_iff (m : OMap K V) (k : K) (v : V) :
    m.find? (fun y => decide (y.1 = (k, v).1)) = none ↔ m.get k = none := by
  rw [find?_key_eq_none, OMap.get_eq_none_iff_not_mem_keys]
  simp only [OMap.keys, List.mem_map, not_exists, not_and]

/-- **Refusal keyed by the first component is `OMap.insert`.** -/
theorem mapAdd_fst_refuse (m : OMap K V) (k : K) (v : V) :
    mapAdd Prod.fst (Resolution.refuse Prod.fst).resolve m (k, v) = (OMap.insert m k v).2 := by
  unfold mapAdd OMap.insert
  cases found : m.find? (fun y => decide (y.1 = (k, v).1)) with
  | none => rw [(find?_fst_eq_none_iff m k v).mp found]
  | some y =>
      cases held : m.get k with
      | none => rw [(find?_fst_eq_none_iff m k v).mpr held] at found; cases found
      | some _ => exact replace_self m y

/-- **Replacement keyed by the first component is `OMap.upsert`.** -/
theorem mapAdd_fst_replace : ∀ (m : OMap K V) (k : K) (v : V),
    mapAdd Prod.fst (Resolution.replace Prod.fst).resolve m (k, v) = (OMap.upsert m k v).2
  | [], _, _ => rfl
  | (k', v') :: rest, k, v => by
      by_cases same : k' = k
      · subst same
        unfold mapAdd
        rw [List.find?_cons_of_pos (by simp)]
        simp [OMap.upsert, Resolution.replace]
      · rw [mapAdd_cons_of_ne _ same, mapAdd_fst_replace rest k v]
        simp only [OMap.upsert, same, ↓reduceIte]

end KeyedContainersBridge

/-! ## Completeness: a theory determines what it is about -/

section Completeness

variable [DecidableEq α] {K : Type*}

omit [DecidableEq α] in
theorem view_eq_of_step {B₁ B₂ : Behaviour α} (start : view B₁ [] = view B₂ [])
    (step : ∀ history command, view B₁ history = view B₂ history →
      view B₁ (history ++ [command]) = view B₂ (history ++ [command]))
    (history : List (Command α)) : view B₁ history = view B₂ history := by
  induction history using List.reverseRecOn with
  | nil => exact start
  | append_singleton history command ih => exact step history command ih

omit [DecidableEq α] in
theorem eq_of_step {B₁ B₂ : Behaviour α} (start : B₁ [] = B₂ [])
    (step : ∀ history command, B₁ history = B₂ history →
      B₁ (history ++ [command]) = B₂ (history ++ [command])) : B₁ = B₂ := by
  funext history
  induction history using List.reverseRecOn with
  | nil => exact start
  | append_singleton history command ih => exact step history command ih

omit [DecidableEq α] in
theorem view_nil {B : Behaviour α} (empty : startsEmpty B) : view B [] = 0 := by
  unfold view
  rw [empty]
  rfl

/-- **The bag theory determines the view**, hence every `match`. -/
theorem bag_determines_view {B₁ B₂ : Behaviour α} (first : bagTheory.Holds B₁)
    (second : bagTheory.Holds B₂) : view B₁ = view B₂ := by
  obtain ⟨empty₁, remove₁, add₁⟩ := bagTheory_holds.mp first
  obtain ⟨empty₂, remove₂, add₂⟩ := bagTheory_holds.mp second
  funext history
  refine view_eq_of_step (by rw [view_nil empty₁, view_nil empty₂]) ?_ history
  intro history command same
  cases command with
  | add x => rw [add₁, add₂, same]
  | remove x => rw [remove₁, remove₂, same]

/-- **The map theory determines the view.** -/
theorem map_determines_view {key : α → K} {ρ : Resolution key} {B₁ B₂ : Behaviour α}
    (first : (mapTheory key ρ).Holds B₁) (second : (mapTheory key ρ).Holds B₂) :
    view B₁ = view B₂ := by
  obtain ⟨empty₁, remove₁, fresh₁, resolve₁⟩ := (mapTheory_holds key ρ).mp first
  obtain ⟨empty₂, remove₂, fresh₂, resolve₂⟩ := (mapTheory_holds key ρ).mp second
  funext history
  refine view_eq_of_step (by rw [view_nil empty₁, view_nil empty₂]) ?_ history
  intro history command same
  cases command with
  | add x =>
      by_cases fresh : ∀ y ∈ view B₁ history, key y ≠ key x
      · rw [fresh₁ history x fresh, fresh₂ history x (same ▸ fresh), same]
      · obtain ⟨y, member, keyed⟩ : ∃ y ∈ view B₁ history, key y = key x := by simpa using fresh
        rw [resolve₁ history x y member keyed, resolve₂ history x y (same ▸ member) keyed, same]
  | remove x => rw [remove₁, remove₂, same]

/-- **The set theory determines the view.** -/
theorem set_determines_view {B₁ B₂ : Behaviour α} (first : setTheory.Holds B₁)
    (second : setTheory.Holds B₂) : view B₁ = view B₂ := by
  rw [setTheory_eq_mapTheory_id] at first second
  exact map_determines_view first second

/-- **The log theory determines the reads.** -/
theorem log_determines {removal : End} {B₁ B₂ : Behaviour α}
    (first : (logTheory removal).Holds B₁) (second : (logTheory removal).Holds B₂) : B₁ = B₂ := by
  obtain ⟨order₁, bag₁⟩ := (logTheory_holds removal).mp first
  obtain ⟨order₂, bag₂⟩ := (logTheory_holds removal).mp second
  obtain ⟨empty₁, -, add₁⟩ := bagTheory_holds.mp bag₁
  obtain ⟨empty₂, -, add₂⟩ := bagTheory_holds.mp bag₂
  refine eq_of_step (empty₁.trans empty₂.symm) ?_
  intro history command same
  cases command with
  | add x =>
      rw [order₁.1 history x (add₁ history x), order₂.1 history x (add₂ history x), same]
  | remove x => rw [order₁.2.2 history x, order₂.2.2 history x, same]

/-- **The ordered map theory determines the reads.** -/
theorem orderedMap_determines {key : α → K} {ρ : Resolution key} {B₁ B₂ : Behaviour α}
    (first : (orderedMapTheory key ρ).Holds B₁) (second : (orderedMapTheory key ρ).Holds B₂) :
    B₁ = B₂ := by
  obtain ⟨order₁, map₁⟩ := (orderedMapTheory_holds key ρ).mp first
  obtain ⟨order₂, map₂⟩ := (orderedMapTheory_holds key ρ).mp second
  obtain ⟨empty₁, -, fresh₁, resolve₁⟩ := (mapTheory_holds key ρ).mp map₁
  obtain ⟨empty₂, -, fresh₂, resolve₂⟩ := (mapTheory_holds key ρ).mp map₂
  refine eq_of_step (empty₁.trans empty₂.symm) ?_
  intro history command same
  have views : view B₁ history = view B₂ history := by rw [view, view, same]
  cases command with
  | add x =>
      by_cases fresh : ∀ y ∈ view B₁ history, key y ≠ key x
      · rw [order₁.1 history x (fresh₁ history x fresh),
          order₂.1 history x (fresh₂ history x (views ▸ fresh)), same]
      · obtain ⟨y, member, keyed⟩ : ∃ y ∈ view B₁ history, key y = key x := by simpa using fresh
        rw [order₁.2.1 history x y member _ (resolve₁ history x y member keyed),
          order₂.2.1 history x y (views ▸ member) _ (resolve₂ history x y (views ▸ member) keyed),
          same]
  | remove x => rw [order₁.2.2 history x, order₂.2.2 history x, same]

/-- A second priority space: ties read in reverse insertion order. -/
abbrev priorityReversedMachine (r : α → α → Prop) [DecidableRel r] :
    Machine.{u, u, u} (Command α) (List α) :=
  readMachine (historyKind .front) fun stored => List.insertionSort r stored.reverse

theorem priorityReversedMachine_models (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] : Models (priorityReversedMachine r) (priorityTheory r) := by
  refine (priorityTheory_holds r).mpr ⟨fun history => List.pairwise_insertionSort r _, ?_⟩
  exact readMachine_models_bag _ _
    (fun stored => Multiset.coe_eq_coe.mpr ((List.perm_insertionSort r _).trans
      (List.reverse_perm stored))) rfl (history_bag .front) (history_remove .front)

/-- **A priority theory determines its reads exactly when its order is
antisymmetric**: ties are otherwise read in an order the theory leaves open. -/
theorem priority_determines_iff (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] :
    (∀ B₁ B₂ : Behaviour α, (priorityTheory r).Holds B₁ → (priorityTheory r).Holds B₂ → B₁ = B₂) ↔
      ∀ a b, r a b → r b a → a = b := by
  constructor
  · intro determined a b forward backward
    have same := congrFun (determined _ _ (priorityMachine_models r)
      (priorityReversedMachine_models r)) [.add a, .add b]
    have first : (priorityMachine r).behaviour [.add a, .add b] = [a, b] := by
      show List.insertionSort r [a, b] = [a, b]
      simp [List.insertionSort, forward]
    have second : (priorityReversedMachine r).behaviour [.add a, .add b] = [b, a] := by
      show List.insertionSort r [a, b].reverse = [b, a]
      simp [List.insertionSort, backward]
    rw [first, second] at same
    exact (List.cons.inj same).1
  · intro antisymmetric B₁ B₂ first second
    obtain ⟨sorted₁, bag₁⟩ := (priorityTheory_holds r).mp first
    obtain ⟨sorted₂, bag₂⟩ := (priorityTheory_holds r).mp second
    funext history
    exact List.Perm.eq_of_pairwise (fun a b _ _ => antisymmetric a b) (sorted₁ history)
      (sorted₂ history) (Multiset.coe_eq_coe.mp (congrFun (bag_determines_view bag₁ bag₂) history))

end Completeness

/-! ## `match` reads the view -/

section Match

variable {β : Type*}

/-- **`match` on a space view**: each stored occurrence contributes its
answers. -/
def matchView (answers : α → List β) (view : Multiset α) : Multiset β :=
  view.bind fun atom => (answers atom : Multiset β)

/-- Answers agree for every pattern exactly when the views agree: the
pattern `$x` answers the view itself. -/
theorem matchView_eq_iff {first second : Multiset α} :
    (∀ answers : α → List α, matchView answers first = matchView answers second) ↔
      first = second := by
  constructor
  · intro same
    have identity := same fun atom => [atom]
    simp only [matchView, Multiset.coe_singleton] at identity
    rwa [Multiset.bind_singleton first (fun atom => atom),
      Multiset.bind_singleton second (fun atom => atom), Multiset.map_id', Multiset.map_id']
      at identity
  · rintro rfl _
    rfl

/-- The computable `match` is the weighted query of
`SpaceQueryPolicy`: each atom contributes the answer its matcher gives. -/
theorem toFinsupp_matchView [DecidableEq α] [DecidableEq β] {Pat : Type*}
    (matcher : Pat → α → Option β) (pattern : Pat) (view : Multiset α) :
    Multiset.toFinsupp (matchView (fun atom => (matcher pattern atom).toList) view) =
      SpaceQueryPolicy.query matcher (Multiset.toFinsupp view) pattern := by
  induction view using Multiset.induction_on with
  | empty => simp [matchView, SpaceQueryPolicy.query_zero]
  | cons atom view ih =>
      rw [matchView, Multiset.cons_bind, Multiset.toFinsupp_add, ← matchView, ih,
        ← Multiset.singleton_add, Multiset.toFinsupp_add, SpaceQueryPolicy.query_add,
        Multiset.toFinsupp_singleton, SpaceQueryPolicy.query_single, one_smul]
      congr 1
      unfold SpaceQueryPolicy.contribution
      cases matcher pattern atom with
      | none => simp
      | some answer => simp [WeightedAnswerAlgebra.Ans.pure]

end Match

/-! ## How kinds combine -/

section Combinations

variable [DecidableEq α] {K : Type*}

omit [DecidableEq α] in
/-- Cumulative adds contradict idempotence. -/
theorem cumulative_idempotent_inconsistent [Inhabited α] {B : Behaviour α} (bag : cumulative B)
    (idem : idempotent B) : False := by
  have member : (default : α) ∈ view B [.add default] := by
    rw [show [Command.add (default : α)] = [] ++ [.add default] from rfl, bag]
    exact Multiset.mem_cons_self _ _
  have := idem [.add default] default member
  rw [bag] at this
  exact cons_ne_self _ _ this

/-- Cumulative adds contradict every resolution of a held key. -/
theorem cumulative_resolves_inconsistent [Inhabited α] {key : α → K} {resolve : α → α → α}
    {B : Behaviour α} (bag : cumulative B) (resolution : resolves key resolve B) : False := by
  have member : (default : α) ∈ view B [.add default] := by
    rw [show [Command.add (default : α)] = [] ++ [.add default] from rfl, bag]
    exact Multiset.mem_cons_self _ _
  have := resolution [.add default] default default member rfl
  rw [bag] at this
  exact cons_ne_cons_erase member _ _ this

omit [DecidableEq α] in
/-- Cumulative adds contradict the functional dependency on any key. -/
theorem cumulative_functionalDependency_inconsistent [Inhabited α] {key : α → K}
    {B : Behaviour α} (bag : cumulative B) (dependency : functionalDependency key B) : False := by
  have := dependency ([.add default] ++ [.add default])
  rw [bag, show [Command.add (default : α)] = [] ++ [.add default] from rfl, bag] at this
  simp at this

/-- **A bag is never a set.** -/
theorem bag_set_inconsistent [Inhabited α] : ¬ (bagTheory ∪ setTheory : Theory α).Consistent := by
  rintro ⟨B, holds⟩
  obtain ⟨bag, set⟩ := Theory.holds_union.mp holds
  exact cumulative_idempotent_inconsistent (bagTheory_holds.mp bag).2.2
    ((setTheory_holds.mp set).2.2.2)

/-- **A bag is never a map.** -/
theorem bag_map_inconsistent [Inhabited α] (key : α → K) (ρ : Resolution key) :
    ¬ (bagTheory ∪ mapTheory key ρ : Theory α).Consistent := by
  rintro ⟨B, holds⟩
  obtain ⟨bag, map⟩ := Theory.holds_union.mp holds
  exact cumulative_resolves_inconsistent (bagTheory_holds.mp bag).2.2
    ((mapTheory_holds key ρ).mp map).2.2.2

/-- **Insertion order and an order on reads are consistent exactly when the
order relates every pair.** -/
theorem log_priority_consistent_iff (removal : End) (r : α → α → Prop) :
    (logTheory removal ∪ priorityTheory r : Theory α).Consistent ↔ ∀ a b, r a b := by
  constructor
  · rintro ⟨B, holds⟩ a b
    obtain ⟨log, priority⟩ := Theory.holds_union.mp holds
    obtain ⟨order, bag⟩ := (logTheory_holds removal).mp log
    obtain ⟨empty, -, add⟩ := bagTheory_holds.mp bag
    have one : B [.add a] = [a] := by
      rw [show [Command.add a] = [] ++ [.add a] from rfl, order.1 [] a (add [] a), empty]
      rfl
    have two : B [.add a, .add b] = [a, b] := by
      rw [show [Command.add a, .add b] = [.add a] ++ [.add b] from rfl,
        order.1 [.add a] b (add [.add a] b), one]
      rfl
    have sorted := ((priorityTheory_holds r).mp priority).1 [.add a, .add b]
    rw [two] at sorted
    exact List.rel_of_pairwise_cons sorted (List.mem_singleton_self b)
  · intro total
    refine ⟨(logMachine removal).behaviour, Theory.holds_union.mpr ⟨logMachine_models removal, ?_⟩⟩
    exact (priorityTheory_holds r).mpr ⟨fun _ => List.pairwise_of_forall total,
      logMachine_models_bag removal⟩

omit [DecidableEq α] in
theorem view_add_nil {key : α → K} {B : Behaviour α} (empty : startsEmpty B)
    (fresh : addsFresh key B) (x : α) : view B [.add x] = {x} := by
  rw [show [Command.add x] = [] ++ [.add x] from rfl, fresh [] x (by simp [view_nil empty]),
    view_nil empty]
  rfl

/-- **Two resolutions of one key are consistent exactly when they agree on
every colliding pair.** -/
theorem map_map_consistent_iff [DecidableEq K] (key : α → K) (ρ₁ ρ₂ : Resolution key) :
    (mapTheory key ρ₁ ∪ mapTheory key ρ₂ : Theory α).Consistent ↔
      ∀ held added, key held = key added → ρ₁.resolve held added = ρ₂.resolve held added := by
  constructor
  · rintro ⟨B, holds⟩ y x keyed
    obtain ⟨first, second⟩ := Theory.holds_union.mp holds
    obtain ⟨empty, -, fresh, resolve₁⟩ := (mapTheory_holds key ρ₁).mp first
    obtain ⟨-, -, -, resolve₂⟩ := (mapTheory_holds key ρ₂).mp second
    have member : y ∈ view B [.add y] := by rw [view_add_nil empty fresh]; simp
    have same := (resolve₁ [.add y] x y member keyed).symm.trans
      (resolve₂ [.add y] x y member keyed)
    rw [view_add_nil empty fresh, Multiset.erase_singleton] at same
    exact Multiset.singleton_inj.mp same
  · intro agree
    refine ⟨(mapMachine key ρ₁).behaviour, Theory.holds_union.mpr
      ⟨mapMachine_models_map key ρ₁, ?_⟩⟩
    obtain ⟨empty, remove, fresh, resolve⟩ :=
      (mapTheory_holds key ρ₁).mp (mapMachine_models_map key ρ₁)
    refine (mapTheory_holds key ρ₂).mpr ⟨empty, remove, fresh, ?_⟩
    intro history x y member keyed
    rw [← agree y x keyed]
    exact resolve history x y member keyed

/-- Refusal and replacement are consistent exactly when the key is injective. -/
theorem refuse_replace_consistent_iff [DecidableEq K] (key : α → K) :
    (mapTheory key (.refuse key) ∪ mapTheory key (.replace key) : Theory α).Consistent ↔
      Function.Injective key := by
  rw [map_map_consistent_iff]
  exact ⟨fun agree y x keyed => agree y x keyed, fun injective y x keyed => injective keyed⟩

/-- **Every map satisfies the functional dependency.** -/
theorem functionalDependency_of_map {key : α → K} {ρ : Resolution key} {B : Behaviour α}
    (map : (mapTheory key ρ).Holds B) : functionalDependency key B := by
  obtain ⟨empty, remove, fresh, resolve⟩ := (mapTheory_holds key ρ).mp map
  intro history
  induction history using List.reverseRecOn with
  | nil => rw [view_nil empty]; exact Multiset.nodup_zero
  | append_singleton history command ih =>
      cases command with
      | remove x =>
          rw [remove]
          exact Multiset.nodup_of_le (Multiset.map_le_map (Multiset.erase_le x _)) ih
      | add x =>
          by_cases isFresh : ∀ y ∈ view B history, key y ≠ key x
          · rw [fresh history x isFresh, Multiset.map_cons, Multiset.nodup_cons]
            refine ⟨fun member => ?_, ih⟩
            obtain ⟨y, member, same⟩ := Multiset.mem_map.mp member
            exact isFresh y member same
          · obtain ⟨y, member, keyed⟩ : ∃ y ∈ view B history, key y = key x := by
              simpa using isFresh
            have whole :
                (view B history).map key = key y ::ₘ ((view B history).erase y).map key := by
              rw [← Multiset.map_cons, Multiset.cons_erase member]
            rw [whole, Multiset.nodup_cons] at ih
            rw [resolve history x y member keyed, Multiset.map_cons, Multiset.nodup_cons,
              ρ.key_resolve y x keyed, ← keyed]
            exact ih

/-- A resolution that moves the row to another key breaks the functional
dependency, from the laws alone: the resolved row joins a row of its new key. -/
theorem unkeyed_resolution_breaks_dependency {key : α → K} {resolve : α → α → α} {held added : α}
    (keyed : key held = key added) (moved : key (resolve held added) ≠ key added)
    {B : Behaviour α} (empty : startsEmpty B) (fresh : addsFresh key B)
    (resolution : resolves key resolve B) : ¬ functionalDependency key B := by
  intro dependency
  set z := resolve held added
  have one := view_add_nil empty fresh z
  have two : view B [.add z, .add held] = held ::ₘ {z} := by
    rw [show [Command.add z, .add held] = [.add z] ++ [.add held] from rfl,
      fresh [.add z] held (by rw [one]; simpa [keyed] using moved), one]
  have three : view B [.add z, .add held, .add added] = z ::ₘ {z} := by
    rw [show [Command.add z, .add held, .add added] = [.add z, .add held] ++ [.add added] from rfl,
      resolution _ added held (by rw [two]; exact Multiset.mem_cons_self _ _) keyed, two,
      Multiset.erase_cons_head]
  have := dependency [.add z, .add held, .add added]
  rw [three] at this
  simp at this

end Combinations

/-! ## Theory morphisms: inclusions and where laws coincide -/

section Morphisms

variable [DecidableEq α] {K : Type*}

theorem logTheory_entails_bag (removal : End) :
    (logTheory removal).Entails (bagTheory : Theory α) :=
  Theory.entails_of_subset (Set.subset_insert _ _)

theorem priorityTheory_entails_bag (r : α → α → Prop) :
    (priorityTheory r).Entails (bagTheory : Theory α) :=
  Theory.entails_of_subset (Set.subset_insert _ _)

theorem orderedSetTheory_entails_set : (orderedSetTheory : Theory α).Entails setTheory :=
  Theory.entails_of_subset (Set.subset_insert _ _)

theorem orderedMapTheory_entails_map (key : α → K) (ρ : Resolution key) :
    (orderedMapTheory key ρ : Theory α).Entails (mapTheory key ρ) :=
  Theory.entails_of_subset (Set.subset_insert _ _)

theorem view_add_add {key : α → K} {B : Behaviour α} (empty : startsEmpty B)
    (fresh : addsFresh key B) {x y : α} (keyed : key x = key y)
    {resolve : α → α → α} (resolution : resolves key resolve B) :
    view B [.add x, .add y] = {resolve x y} := by
  have member : x ∈ view B [.add x] := by rw [view_add_nil empty fresh]; simp
  rw [show [Command.add x, .add y] = [.add x] ++ [.add y] from rfl,
    resolution [.add x] y x member keyed, view_add_nil empty fresh, Multiset.erase_singleton]
  rfl

/-- **A map is a set exactly when its key is injective and its resolution
keeps an equal row.** -/
theorem map_entails_set_iff [DecidableEq K] (key : α → K) (ρ : Resolution key) :
    (mapTheory key ρ : Theory α).Entails setTheory ↔
      Function.Injective key ∧ ∀ x, ρ.resolve x x = x := by
  constructor
  · intro entails
    have map := mapMachine_models_map key ρ
    obtain ⟨empty, -, fresh, resolve⟩ := (mapTheory_holds key ρ).mp map
    obtain ⟨-, -, freshId, idem⟩ := setTheory_holds.mp (entails map)
    refine ⟨fun a b keyed => ?_, fun x => ?_⟩
    · by_contra different
      have two := freshId [.add a] b (by
        rw [view_add_nil empty fresh]
        simpa using different)
      rw [view_add_nil empty fresh,
        show [Command.add a] ++ [.add b] = [.add a, .add b] from rfl,
        view_add_add empty fresh keyed resolve] at two
      have := congrArg Multiset.card two
      simp at this
    · have member : x ∈ view (mapMachine key ρ).behaviour [.add x] := by
        rw [view_add_nil empty fresh]; simp
      have := idem [.add x] x member
      rw [show [Command.add x] ++ [.add x] = [.add x, .add x] from rfl,
        view_add_add empty fresh rfl resolve, view_add_nil empty fresh] at this
      exact Multiset.singleton_inj.mp this
  · rintro ⟨injective, keeps⟩ B holds
    obtain ⟨empty, remove, fresh, resolve⟩ := (mapTheory_holds key ρ).mp holds
    refine setTheory_holds.mpr ⟨empty, remove, ?_, ?_⟩
    · intro history x absent
      exact fresh history x fun y member keyed => absent y member (injective keyed)
    · intro history x member
      rw [resolve history x x member rfl, keeps, Multiset.cons_erase member]

/-- **A set is a map exactly when the key is injective and the resolution
keeps an equal row.** -/
theorem set_entails_map_iff (key : α → K) (ρ : Resolution key) :
    (setTheory : Theory α).Entails (mapTheory key ρ) ↔
      Function.Injective key ∧ ∀ x, ρ.resolve x x = x := by
  constructor
  · intro entails
    have set := orderedSetMachine_models_set (α := α)
    obtain ⟨empty, -, freshId, idem⟩ := setTheory_holds.mp set
    obtain ⟨-, -, freshKey, resolve⟩ := (mapTheory_holds key ρ).mp (entails set)
    refine ⟨fun a b keyed => ?_, fun x => ?_⟩
    · by_contra different
      have two := freshId [.add a] b (by
        rw [view_add_nil empty freshId]
        simpa using different)
      rw [view_add_nil empty freshId,
        show [Command.add a] ++ [.add b] = [.add a, .add b] from rfl,
        view_add_add empty freshKey keyed resolve] at two
      have := congrArg Multiset.card two
      simp at this
    · have member : x ∈ view (orderedSetMachine (α := α)).behaviour [.add x] := by
        rw [view_add_nil empty freshId]; simp
      have := idem [.add x] x member
      rw [show [Command.add x] ++ [.add x] = [.add x, .add x] from rfl,
        view_add_add empty freshKey rfl resolve, view_add_nil empty freshId] at this
      exact Multiset.singleton_inj.mp this
  · rintro ⟨injective, keeps⟩ B holds
    obtain ⟨empty, remove, freshId, idem⟩ := setTheory_holds.mp holds
    refine (mapTheory_holds key ρ).mpr ⟨empty, remove, ?_, ?_⟩
    · intro history x fresh
      exact freshId history x fun y member same => fresh y member (congrArg key same)
    · intro history x y member keyed
      have same : y = x := injective keyed
      subst same
      rw [idem history y member, keeps, Multiset.cons_erase member]

/-- No add of the history meets a held key, the view evolving as a bag's from
`start`. -/
def FreshAlong (key : α → K) : Multiset α → List (Command α) → Prop
  | _, [] => True
  | start, .add x :: rest => (∀ y ∈ start, key y ≠ key x) ∧ FreshAlong key (x ::ₘ start) rest
  | start, .remove x :: rest => FreshAlong key (start.erase x) rest

instance freshAlongDecidable [DecidableEq K] (key : α → K) :
    ∀ start history, Decidable (FreshAlong key start history)
  | _, [] => isTrue trivial
  | start, .add x :: rest =>
      haveI := freshAlongDecidable key (x ::ₘ start) rest
      inferInstanceAs (Decidable (_ ∧ _))
  | start, .remove x :: rest => freshAlongDecidable key (start.erase x) rest

omit [DecidableEq α] in
theorem forall_prefix_cons {γ : Type*} {P : List γ → Prop} (head : γ) (rest : List γ) :
    (∀ pre, pre <+: head :: rest → P pre) ↔ P [] ∧ ∀ pre, pre <+: rest → P (head :: pre) := by
  constructor
  · intro all
    exact ⟨all [] List.nil_prefix, fun pre isPrefix => all _ (List.prefix_cons_iff.mpr
      (Or.inr ⟨pre, rfl, isPrefix⟩))⟩
  · rintro ⟨atEmpty, atRest⟩ pre isPrefix
    rcases List.prefix_cons_iff.mp isPrefix with rfl | ⟨t, rfl, restPrefix⟩
    · exact atEmpty
    · exact atRest t restPrefix

/-- **Where the laws coincide.** Let `B₁` remove one occurrence, store an add
whose key is free, and never grow on an add whose key is held; let `B₂` be a
bag. From a common view, they have the same view on every prefix of a history
exactly when no add of it meets a held key. -/
theorem views_agree_iff_freshAlong {key : α → K} {B₁ B₂ : Behaviour α}
    (remove₁ : removesOne B₁) (fresh₁ : addsFresh key B₁)
    (held₁ : ∀ history x, (∃ y ∈ view B₁ history, key y = key x) →
      Multiset.card (view B₁ (history ++ [.add x])) ≤ Multiset.card (view B₁ history))
    (remove₂ : removesOne B₂) (bag₂ : cumulative B₂) :
    ∀ (history start : List (Command α)), view B₁ start = view B₂ start →
      ((∀ pre, pre <+: history → view B₁ (start ++ pre) = view B₂ (start ++ pre)) ↔
        FreshAlong key (view B₂ start) history) := by
  intro history
  induction history with
  | nil =>
      intro start same
      refine ⟨fun _ => trivial, fun _ pre isPrefix => ?_⟩
      rw [List.prefix_nil.mp isPrefix, List.append_nil]
      exact same
  | cons command rest ih =>
      intro start same
      have shift : (∀ pre, pre <+: rest →
            view B₁ (start ++ command :: pre) = view B₂ (start ++ command :: pre)) ↔
          ∀ pre, pre <+: rest →
            view B₁ ((start ++ [command]) ++ pre) = view B₂ ((start ++ [command]) ++ pre) := by
        simp only [List.append_assoc, List.singleton_append]
      rw [forall_prefix_cons, List.append_nil, shift]
      cases command with
      | add x =>
          by_cases fresh : ∀ y ∈ view B₂ start, key y ≠ key x
          · have next : view B₁ (start ++ [.add x]) = view B₂ (start ++ [.add x]) := by
              rw [fresh₁ start x (same ▸ fresh), bag₂, same]
            rw [ih _ next, bag₂]
            simp only [FreshAlong, same, true_and]
            exact ⟨fun later => ⟨fresh, later⟩, fun both => both.2⟩
          · obtain ⟨y, member, keyed⟩ : ∃ y ∈ view B₂ start, key y = key x := by
              simpa using fresh
            have differ : view B₁ (start ++ [.add x]) ≠ view B₂ (start ++ [.add x]) := by
              intro equal
              have grow := held₁ start x ⟨y, same ▸ member, keyed⟩
              rw [equal, bag₂, Multiset.card_cons, ← same] at grow
              omega
            simp only [FreshAlong, fresh, false_and, iff_false, not_and]
            intro _ all
            exact differ (by simpa using all [] List.nil_prefix)
      | remove x =>
          have next : view B₁ (start ++ [.remove x]) = view B₂ (start ++ [.remove x]) := by
            rw [remove₁, remove₂, same]
          rw [ih _ next, remove₂]
          simp only [FreshAlong, same, true_and]

/-- **A map answers like a bag exactly on the histories where no key is held
twice.** For a model of the map theory and a model of the bag theory, the
views, hence every `match`, agree on every prefix of a history exactly when no
add of it meets a held key. -/
theorem map_bag_agree_iff {key : α → K} {ρ : Resolution key} {B₁ B₂ : Behaviour α}
    (map : (mapTheory key ρ).Holds B₁) (bag : bagTheory.Holds B₂) (history : List (Command α)) :
    (∀ pre, pre <+: history → view B₁ pre = view B₂ pre) ↔ FreshAlong key 0 history := by
  obtain ⟨empty₁, remove₁, fresh₁, resolve₁⟩ := (mapTheory_holds key ρ).mp map
  obtain ⟨empty₂, remove₂, bag₂⟩ := bagTheory_holds.mp bag
  have held : ∀ history x, (∃ y ∈ view B₁ history, key y = key x) →
      Multiset.card (view B₁ (history ++ [.add x])) ≤ Multiset.card (view B₁ history) := by
    rintro history x ⟨y, member, keyed⟩
    rw [resolve₁ history x y member keyed, card_cons_erase member]
  have := views_agree_iff_freshAlong remove₁ fresh₁ held remove₂ bag₂ history []
    (by rw [view_nil empty₁, view_nil empty₂])
  simpa [view_nil empty₂] using this

/-- A set answers like a bag exactly on the histories that never add a stored
atom. -/
theorem set_bag_agree_iff {B₁ B₂ : Behaviour α} (set : setTheory.Holds B₁)
    (bag : bagTheory.Holds B₂) (history : List (Command α)) :
    (∀ pre, pre <+: history → view B₁ pre = view B₂ pre) ↔ FreshAlong id 0 history := by
  rw [setTheory_eq_mapTheory_id] at set
  exact map_bag_agree_iff set bag history

/-- The same condition, stated for every `match`: the answers of every
pattern agree on every prefix exactly when no add meets a held key. -/
theorem map_bag_match_agree_iff {key : α → K} {ρ : Resolution key}
    {B₁ B₂ : Behaviour α} (map : (mapTheory key ρ).Holds B₁) (bag : bagTheory.Holds B₂)
    (history : List (Command α)) :
    (∀ pre, pre <+: history → ∀ answers : α → List α,
        matchView answers (view B₁ pre) = matchView answers (view B₂ pre)) ↔
      FreshAlong key 0 history := by
  rw [← map_bag_agree_iff map bag history]
  exact ⟨fun all pre isPrefix => matchView_eq_iff.mp (all pre isPrefix),
    fun all pre isPrefix _ => by rw [all pre isPrefix]⟩

end Morphisms

/-! ## Laws of the view -/

section ViewLaws

variable {K : Type*}

/-- **A law of the view**: whether it holds depends only on the view, which
is all `match` reads. -/
def ViewLaw (law : Law α) : Prop :=
  ∀ B₁ B₂ : Behaviour α, view B₁ = view B₂ → law B₁ → law B₂

theorem startsEmpty_viewLaw : ViewLaw (startsEmpty : Law α) := by
  intro B₁ B₂ same empty
  have : view B₂ [] = 0 := by rw [← same, view_nil empty]
  exact (Multiset.coe_eq_zero _).mp this

theorem cumulative_viewLaw : ViewLaw (cumulative : Law α) := by
  intro B₁ B₂ same law
  unfold cumulative at law ⊢
  rwa [← same]

theorem idempotent_viewLaw : ViewLaw (idempotent : Law α) := by
  intro B₁ B₂ same law
  unfold idempotent at law ⊢
  rwa [← same]

theorem addsFresh_viewLaw (key : α → K) : ViewLaw (addsFresh key : Law α) := by
  intro B₁ B₂ same law
  unfold addsFresh at law ⊢
  rwa [← same]

theorem functionalDependency_viewLaw (key : α → K) :
    ViewLaw (functionalDependency key : Law α) := by
  intro B₁ B₂ same law
  unfold functionalDependency at law ⊢
  rwa [← same]

variable [DecidableEq α]

theorem removesOne_viewLaw : ViewLaw (removesOne : Law α) := by
  intro B₁ B₂ same law
  unfold removesOne at law ⊢
  rwa [← same]

theorem resolves_viewLaw (key : α → K) (resolve : α → α → α) :
    ViewLaw (resolves key resolve : Law α) := by
  intro B₁ B₂ same law
  unfold resolves at law ⊢
  rwa [← same]

omit [DecidableEq α] in
/-- A theory of laws of the view holds of every behaviour with the same view
as a model. -/
theorem holds_of_view_eq {T : Theory α} (viewLaws : ∀ law ∈ T, ViewLaw law) {B₁ B₂ : Behaviour α}
    (same : view B₁ = view B₂) (holds : T.Holds B₁) : T.Holds B₂ :=
  fun law member => viewLaws law member B₁ B₂ same (holds law member)

theorem bagTheory_viewLaws : ∀ law ∈ (bagTheory : Theory α), ViewLaw law := by
  intro law member
  rcases member with rfl | rfl | rfl
  exacts [startsEmpty_viewLaw, removesOne_viewLaw, cumulative_viewLaw]

theorem setTheory_viewLaws : ∀ law ∈ (setTheory : Theory α), ViewLaw law := by
  intro law member
  rcases member with rfl | rfl | rfl | rfl
  exacts [startsEmpty_viewLaw, removesOne_viewLaw, addsFresh_viewLaw id, idempotent_viewLaw]

theorem mapTheory_viewLaws (key : α → K) (ρ : Resolution key) :
    ∀ law ∈ (mapTheory key ρ : Theory α), ViewLaw law := by
  intro law member
  rcases member with rfl | rfl | rfl | rfl
  exacts [startsEmpty_viewLaw, removesOne_viewLaw, addsFresh_viewLaw key,
    resolves_viewLaw key ρ.resolve]

/-- **A forgetful morphism into the bag preserves `match` everywhere**: a
model of any theory entailing the bag theory answers every pattern as every
model of the bag theory does. -/
theorem match_eq_of_entails_bag {β : Type*} {T : Theory α} (entails : T.Entails bagTheory)
    {B₁ B₂ : Behaviour α} (first : T.Holds B₁) (second : bagTheory.Holds B₂)
    (answers : α → List β) (history : List (Command α)) :
    matchView answers (view B₁ history) = matchView answers (view B₂ history) := by
  rw [bag_determines_view (entails first) second]

/-- **An order on reads combines with idempotence**: a set read in a total
order. -/
theorem set_sorted_consistent (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] :
    (insert (sortedBy r) setTheory : Theory α).Consistent := by
  let M := readMachine (orderedSetKind (α := α)) fun stored => List.insertionSort r stored.1
  have sameView : view orderedSetMachine.behaviour = view M.behaviour := by
    funext history
    show (((orderedSetMachine (α := α)).observe ((orderedSetMachine (α := α)).run history) :
      List α) : Multiset α) = ((M.observe (M.run history) : List α) : Multiset α)
    rw [show M.run history = (orderedSetMachine (α := α)).run history from
      (run_readMachine _ _ history).trans (run_readMachine _ _ history).symm]
    exact (Multiset.coe_eq_coe.mpr (List.perm_insertionSort r _)).symm
  refine ⟨M.behaviour, Theory.holds_insert.mpr ⟨fun history => List.pairwise_insertionSort r _, ?_⟩⟩
  exact holds_of_view_eq setTheory_viewLaws sameView orderedSetMachine_models_set

end ViewLaws

/-! ## Persistence -/

section Persistence

universe uc uo

variable {Cmd : Type uc} {Obs : Type uo}

/-- **Persistence**: every state's predecessor can be recovered from it. -/
def Persistent (M : Machine.{uc, uo, w} Cmd Obs) : Prop :=
  ∃ previous : M.State → M.State, ∀ state command, previous (M.step state command) = state

variable [DecidableEq α] {K : Type*}

/-- **No function of the view recovers the previous view** in a kind that
starts empty, removes one occurrence and stores an add with a free key. -/
theorem no_previous_of_view [Inhabited α] {key : α → K} {B : Behaviour α}
    (empty : startsEmpty B) (remove : removesOne B) (fresh : addsFresh key B) :
    ¬ ∃ previous : Multiset α → Multiset α, ∀ history command,
      previous (view B (history ++ [command])) = view B history := by
  rintro ⟨previous, recovers⟩
  have gone : view B [.remove default] = 0 := by
    rw [show [Command.remove (default : α)] = [] ++ [.remove default] from rfl, remove,
      view_nil empty]
    rfl
  have back : view B [.add default, .remove default] = 0 := by
    rw [show [Command.add (default : α), .remove default] = [.add default] ++ [.remove default]
      from rfl, remove, view_add_nil empty fresh, Multiset.erase_singleton]
  have first := recovers [] (.remove default)
  have second := recovers [.add default] (.remove default)
  rw [List.nil_append, gone, view_nil empty] at first
  rw [show [Command.add (default : α)] ++ [.remove default] = [.add default, .remove default]
    from rfl, back, view_add_nil empty fresh, first] at second
  exact Multiset.singleton_ne_zero _ second.symm

/-- **A persistent model keeps apart states that its view identifies.** -/
theorem Persistent.run_ne [Inhabited α] {M : Machine.{u, u, w} (Command α) (List α)}
    (persistent : Persistent M) {key : α → K} (empty : startsEmpty M.behaviour)
    (remove : removesOne M.behaviour) (fresh : addsFresh key M.behaviour) :
    M.run [.add default, .remove default] ≠ M.run [.remove default] ∧
      view M.behaviour [.add default, .remove default] = view M.behaviour [.remove default] := by
  refine ⟨fun same => ?_, ?_⟩
  · obtain ⟨previous, recovers⟩ := persistent
    have back : previous (M.step (M.step M.init (.add default)) (.remove default)) =
        previous (M.step M.init (.remove default)) := congrArg previous same
    rw [recovers, recovers] at back
    have views : view M.behaviour [.add default] = view M.behaviour [] := by
      show ((M.observe (M.step M.init (.add default)) : List α) : Multiset α) = M.observe M.init
      rw [back]
    rw [view_add_nil empty fresh, view_nil empty] at views
    exact Multiset.singleton_ne_zero _ views
  · have first : view M.behaviour [.add default, .remove default] =
        (view M.behaviour [.add default]).erase default := remove [.add default] default
    have second : view M.behaviour [.remove default] = (view M.behaviour []).erase default :=
      remove [] default
    rw [first, second, view_add_nil empty fresh, view_nil empty, Multiset.erase_singleton]
    rfl

/-- **The persistent version** of a machine: it keeps every earlier state,
newest first. -/
def persistent (M : Machine.{uc, uo, w} Cmd Obs) : Machine.{uc, uo, w} Cmd Obs where
  State := M.State × List M.State
  init := (M.init, [])
  step state command := (M.step state.1 command, state.1 :: state.2)
  observe state := M.observe state.1

/-- Step back to the previous version. -/
def previousVersion (M : Machine.{uc, uo, w} Cmd Obs) :
    (persistent M).State → (persistent M).State
  | (current, []) => (current, [])
  | (_, before :: earlier) => (before, earlier)

theorem persistent_persistent (M : Machine.{uc, uo, w} Cmd Obs) : Persistent (persistent M) :=
  ⟨previousVersion M, fun _ _ => rfl⟩

/-- The persistent version refines the machine: forgetting the earlier
states. -/
def persistentRefines (M : Machine.{uc, uo, w} Cmd Obs) : Refinement (persistent M) M where
  abs := Prod.fst
  abs_init := rfl
  abs_step _ _ := rfl
  observe_abs _ := rfl

omit [DecidableEq α] in
/-- **Persistence is consistent with every kind**: the persistent version
models exactly the theories the machine models. -/
theorem models_persistent_iff (M : Machine.{u, u, w} (Command α) (List α)) (T : Theory α) :
    Models (persistent M) T ↔ Models M T :=
  models_iff_of_refinement (persistentRefines M) T

/-- The reads of the earlier versions, newest first. -/
def versions (M : Machine.{uc, uo, w} Cmd Obs) (state : (persistent M).State) : List Obs :=
  state.2.map M.observe

/-- Each step records the read before it. -/
theorem versions_persistent (M : Machine.{uc, uo, w} Cmd Obs) (history : List Cmd)
    (command : Cmd) :
    versions M ((persistent M).run (history ++ [command])) =
      M.behaviour history :: versions M ((persistent M).run history) := by
  rw [run_append_singleton]
  exact congrArg (· :: versions M ((persistent M).run history))
    (congrArg M.observe ((persistentRefines M).abs_run history))

/-- **The read at generation `g`** of a history: each command makes a generation, and the read
at `g` is the read after the first `g` commands. -/
def readAt (M : Machine.{uc, uo, w} Cmd Obs) (history : List Cmd) (g : ℕ) : Obs :=
  M.behaviour (history.take g)

/-- The read at the current generation, the history's length, is the read of the current
state. -/
theorem readAt_length (M : Machine.{uc, uo, w} Cmd Obs) (history : List Cmd) :
    readAt M history history.length = M.behaviour history := by
  rw [readAt, List.take_length]

/-- **A later command leaves an earlier generation's read as it was.** -/
theorem readAt_append (M : Machine.{uc, uo, w} Cmd Obs) {history : List Cmd} {g : ℕ}
    (le : g ≤ history.length) (later : List Cmd) :
    readAt M (history ++ later) g = readAt M history g := by
  rw [readAt, readAt, List.take_append_of_le_length le]

/-- **The persistent version keeps the read at every earlier generation**: after a history, its
versions are the reads after each proper prefix, newest first. -/
theorem versions_run (M : Machine.{uc, uo, w} Cmd Obs) (history : List Cmd) :
    versions M ((persistent M).run history) =
      ((List.range history.length).map fun g => M.behaviour (history.take g)).reverse := by
  induction history using List.reverseRecOn with
  | nil => rfl
  | append_singleton history command ih =>
      have earlier : ((List.range history.length).map fun g =>
          M.behaviour ((history ++ [command]).take g)) =
          (List.range history.length).map fun g => M.behaviour (history.take g) :=
        List.map_congr_left fun g member => by
          rw [List.take_append_of_le_length (List.mem_range.mp member).le]
      rw [versions_persistent, ih, List.length_append, List.length_singleton, List.range_succ,
        List.map_append, earlier, List.reverse_append, List.map_singleton, List.take_left]
      rfl

end Persistence

/-! ## Examples -/

namespace Controls

/-- The bag theory does not fix the order of reads: the log and CeTTa's
swap-removing storage are both bags, and read the same history differently. -/
theorem bag_order_free :
    Models (logMachine (α := ℕ) .front) bagTheory ∧ Models (swapBagMachine (α := ℕ)) bagTheory ∧
      (logMachine (α := ℕ) .front).behaviour [.add 1, .add 2, .add 3, .remove 1] = [2, 3] ∧
      (swapBagMachine (α := ℕ)).behaviour [.add 1, .add 2, .add 3, .remove 1] = [3, 2] :=
  ⟨logMachine_models_bag .front, swapBagMachine_models_bag, by decide, by decide⟩

/-- A bag is not a log. -/
theorem bag_not_entails_log : ¬ (bagTheory : Theory ℕ).Entails (logTheory .front) := by
  intro entails
  have same := congrFun (log_determines (entails swapBagMachine_models_bag)
    (logMachine_models .front)) [.add 1, .add 2, .add 3, .remove 1]
  revert same
  decide

/-- A log removing the oldest occurrence and one removing the newest have the
same view and different reads. -/
theorem removal_end_reads :
    view (logMachine (α := ℕ) .front).behaviour [.add 1, .add 2, .add 1, .remove 1] =
        view (logMachine (α := ℕ) .back).behaviour [.add 1, .add 2, .add 1, .remove 1] ∧
      (logMachine (α := ℕ) .front).behaviour [.add 1, .add 2, .add 1, .remove 1] = [2, 1] ∧
      (logMachine (α := ℕ) .back).behaviour [.add 1, .add 2, .add 1, .remove 1] = [1, 2] := by
  decide

/-- The ordered set keeps first-insertion order; a removed atom added again
stands last. -/
theorem orderedSet_example :
    (orderedSetMachine (α := ℕ)).behaviour [.add 1, .add 2, .add 1, .remove 1, .add 1] =
      [2, 1] := by
  decide

/-- A map refusing a held key keeps the first row. -/
theorem map_refuse_example :
    (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour
      [.add (0, 1), .add (1, 5), .add (0, 2)] = [(0, 1), (1, 5)] := by
  decide

/-- A map replacing a held key puts the new row in the old row's place. -/
theorem map_replace_example :
    (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.replace _)).behaviour
      [.add (0, 1), .add (1, 5), .add (0, 2)] = [(0, 2), (1, 5)] := by
  decide

/-- A priority space reads in its order, whatever the insertion order. -/
theorem priority_example :
    (priorityMachine (· ≤ · : ℕ → ℕ → Prop)).behaviour [.add 3, .add 1, .add 2] = [1, 2, 3] := by
  decide

/-- A history whose adds never meet a held key, and one whose second add
does. -/
theorem freshAlong_examples :
    FreshAlong (Prod.fst : ℕ × ℕ → ℕ) 0 [.add (0, 1), .add (1, 2), .remove (0, 1), .add (0, 3)] ∧
      ¬ FreshAlong (Prod.fst : ℕ × ℕ → ℕ) 0 [.add (0, 1), .add (0, 2)] := by
  decide

/-- On a history without a held key, the map and the bag agree on every
prefix. -/
theorem map_bag_agree_example :
    ∀ pre, pre <+: [Command.add ((0 : ℕ), (1 : ℕ)), .add (1, 2), .remove (0, 1), .add (0, 3)] →
      view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour pre =
        view (logMachine .front).behaviour pre :=
  (map_bag_agree_iff (mapMachine_models_map _ _) (logMachine_models_bag .front) _).mpr
    freshAlong_examples.1

/-- **The minimal counterexamples**: a key held twice, by two rows or by one
row added twice. Refusal keeps one row, replacement the other, the bag both. -/
theorem map_bag_part :
    view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour [.add (0, 1), .add (0, 2)] =
        {(0, 1)} ∧
      view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.replace _)).behaviour [.add (0, 1), .add (0, 2)] =
        {(0, 2)} ∧
      view (logMachine .front).behaviour [.add ((0 : ℕ), (1 : ℕ)), .add (0, 2)] =
        {(0, 1), (0, 2)} ∧
      view (orderedSetMachine (α := ℕ)).behaviour [.add 1, .add 1] = {1} ∧
      view (logMachine (α := ℕ) .front).behaviour [.add 1, .add 1] = {1, 1} := by
  decide

/-- **Insertion order is not a law of the view**: the log and CeTTa's
swap-removing storage have the same views, and only the log keeps insertion
order. -/
theorem insertionOrder_not_viewLaw : ¬ ViewLaw (insertionOrder (α := ℕ) .front) := by
  intro viewLaw
  have same := bag_determines_view (logMachine_models_bag (α := ℕ) .front) swapBagMachine_models_bag
  have order := viewLaw _ _ same ((logTheory_holds .front).mp (logMachine_models .front)).1
  have reads := congrFun (log_determines ((logTheory_holds .front).mpr ⟨order,
    swapBagMachine_models_bag⟩) (logMachine_models .front)) [.add 1, .add 2, .add 3, .remove 1]
  revert reads
  decide

/-- **The set and map views are not functions of the bag view.** Two
histories with one bag view: after a removal the set has lost an atom the bag
still holds once; and a refusing map keeps whichever row came first. -/
theorem views_not_through_bag :
    view (logMachine (α := ℕ) .front).behaviour [.add 1, .add 1, .remove 1] =
        view (logMachine (α := ℕ) .front).behaviour [.add 1] ∧
      view (orderedSetMachine (α := ℕ)).behaviour [.add 1, .add 1, .remove 1] ≠
        view (orderedSetMachine (α := ℕ)).behaviour [.add 1] ∧
      view (logMachine .front).behaviour [.add ((0 : ℕ), (1 : ℕ)), .add (0, 2)] =
        view (logMachine .front).behaviour [.add ((0 : ℕ), (2 : ℕ)), .add (0, 1)] ∧
      view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour
          [.add (0, 1), .add (0, 2)] ≠
        view (mapMachine (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)).behaviour
          [.add (0, 2), .add (0, 1)] := by
  decide

/-- The persistent log keeps every earlier version's read, newest first. Two
histories the log reads alike stay apart in its persistent version. -/
theorem persistent_example :
    versions (logMachine (α := ℕ) .front)
        ((persistent (logMachine (α := ℕ) .front)).run [.add 1, .add 2, .remove 1]) =
      [[1, 2], [1], []] ∧
      (logMachine (α := ℕ) .front).behaviour [.add 1, .remove 1] =
        (logMachine (α := ℕ) .front).behaviour [.remove 1] ∧
      versions (logMachine (α := ℕ) .front)
          ((persistent (logMachine (α := ℕ) .front)).run [.add 1, .remove 1]) = [[1], []] ∧
      versions (logMachine (α := ℕ) .front)
          ((persistent (logMachine (α := ℕ) .front)).run [.remove 1]) = [[]] := by
  decide

/-- A priority space and a log read the same history differently: insertion
order is not an order on reads. -/
theorem priority_log_reads :
    (priorityMachine (· ≤ · : ℕ → ℕ → Prop)).behaviour [.add 2, .add 1] = [1, 2] ∧
      (logMachine (α := ℕ) .front).behaviour [.add 2, .add 1] = [2, 1] := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.SpaceKindTheories
