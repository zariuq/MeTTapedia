module

public import Mettapedia.Languages.MeTTa.SpaceKindEngine
public import Mettapedia.GSLT.Core.IndexedOperational

/-!
# Space kinds as GSLTs

A space kind is a GSLT (`kindGSLT`). A term is a configuration: a state of the
kind with the commands still to run. A step runs the first command (`Runs`),
and the equations are equality. A configuration reaches exactly the states
after the prefixes of its program (`multiStep_iff`), from the empty space the
states after its first `g` commands (`multiStep_empty_iff`); `match` at a
configuration reads its state's view (`matchAt`).

The canonical kinds are the free objects of `SpaceKindFreeness`: lists for the
log (`historyKind`), multisets for the bag (`atomKind`), finite sets for the set
(`setKind`). The map's states are bags of rows holding each key once
(`unorderedMapKind`), the ordered map's lists of such rows (`orderedMapKind`).
Every model of the bag or map theory, over any engine, runs as its kind's GSLT:
the GSLT reaches the model's view after every prefix of a program
(`bag_model_run`, `map_model_run`).

**Forgetful morphisms are covered GSLT translations preserving `match`.** A
refinement of kinds is an operational translation of their GSLTs
(`kindTranslation`) that covers every step leaving an image
(`kindTranslation_cover`, `kindCovered`), hence a morphism of the behavioural
category (`kindMorphism`), and keeps `match` at every configuration
(`matchAt_kindTranslation`); refinements compose as translations
(`kindTranslation_trans`). Packet 1's theory inclusions are such refinements:
log to bag (`logToBag`), ordered set to set (`orderedSetToSet`), ordered map
to map (`orderedMapToMap`); a priority space's kind is the log's. A plan over an
engine is a kind (`planKind`), and the bag plan over every unordered engine
refines the bag (`bagPlanToBag`). The objects and morphisms of the covered
operational category are listed in `Objects`.

**Where laws coincide: the exact `FreshAlong` condition.** A kind with a keyed
discipline (`KeyedDiscipline`) maps to the bag by its view (`toBag`): the set,
keyed by its atoms (`setKind_keyed`), and the map under every resolution
(`mapKind_keyed`, `unorderedMapKind_keyed`, `orderedMapKind_keyed`). That map
takes a step to a step exactly when the step removes an atom or adds one of a
free key (`toBag_step_iff`); it takes every step along a configuration's run to
a step exactly when the program is fresh along the run
(`toBag_preserves_iff`); and the two runs answer every `match` alike, point by
point, exactly then (`match_along_iff`). On the fresh configurations, a part of
the GSLT closed under its steps (`freshGSLT`, `fresh_step`), the map is a
covered translation into the bag (`freshToBag`) that keeps `match`
(`matchAt_freshToBag`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceKindGSLT

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational (OperationalTranslation CoveredTranslation CoveredTheory)
open Mettapedia.GSLT.Ultrainfinite (StepCover)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.MeTTa.SpaceKinds
open Mettapedia.Languages.MeTTa.SpaceKindRefinement
open Mettapedia.Languages.MeTTa.SpaceKindTheories
open Mettapedia.Languages.MeTTa.SpaceKindViews (bagRun bag_view_eq_bagRun)
open Mettapedia.Languages.MeTTa.SpaceKindEngine

universe u v w x

variable {α : Type u}

/-! ## A space kind as a GSLT -/

section Space

/-- A configuration runs its first command. -/
def Runs (κ : Kind.{u, v} α) (now next : κ.State × List (Command α)) : Prop :=
  ∃ command rest, now.2 = command :: rest ∧ next = ((kindMachine κ).step now.1 command, rest)

/-- **A space kind as a GSLT**: a term is a configuration, a state of the kind
with the commands still to run; a step runs the first command; the equations
are equality. -/
abbrev kindGSLT (κ : Kind.{u, v} α) : GSLT.{max v u} :=
  equalityGSLT (κ.State × List (Command α)) (Runs κ)

variable {κ : Kind.{u, v} α}

theorem equiv_iff {first second : κ.State × List (Command α)} :
    (kindGSLT κ).Equiv first second ↔ first = second := Iff.rfl

theorem step_cons (state : κ.State) (command : Command α) (rest : List (Command α)) :
    (kindGSLT κ).Step (state, command :: rest) ((kindMachine κ).step state command, rest) :=
  ⟨command, rest, rfl, rfl⟩

/-- A configuration's step is the run of its first command. -/
theorem step_cons_iff {state : κ.State} {command : Command α} {rest : List (Command α)}
    {next : κ.State × List (Command α)} :
    (kindGSLT κ).Step (state, command :: rest) next ↔
      next = ((kindMachine κ).step state command, rest) := by
  constructor
  · rintro ⟨command', rest', same, rfl⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    rfl
  · rintro rfl
    exact step_cons state command rest

/-- A configuration with nothing left to run takes no step. -/
theorem not_step_nil (state : κ.State) (next : κ.State × List (Command α)) :
    ¬ (kindGSLT κ).Step (state, []) next := by
  rintro ⟨_, _, same, _⟩
  cases same

/-- A configuration runs to the state after any prefix of its program. -/
theorem multiStep_prefix (state : κ.State) (pre post : List (Command α)) :
    (kindGSLT κ).MultiStep (state, pre ++ post) (pre.foldl (kindMachine κ).step state, post) := by
  induction pre generalizing state with
  | nil => exact .refl _
  | cons command pre ih => exact .step (step_cons state command (pre ++ post)) (ih _)

/-- **The configurations a run reaches** are the states after the prefixes of
its program. -/
theorem multiStep_iff (state : κ.State) (program : List (Command α))
    (target : κ.State × List (Command α)) :
    (kindGSLT κ).MultiStep (state, program) target ↔
      ∃ pre post, program = pre ++ post ∧ target = (pre.foldl (kindMachine κ).step state, post) := by
  constructor
  · intro path
    suffices ∀ start finish, (kindGSLT κ).MultiStep start finish →
        ∃ pre post, start.2 = pre ++ post ∧
          finish = (pre.foldl (kindMachine κ).step start.1, post) from this _ _ path
    intro start finish path
    induction path with
    | refl term => exact ⟨[], term.2, rfl, rfl⟩
    | step first _ ih =>
        obtain ⟨command, rest, split, rfl⟩ := first
        obtain ⟨pre, post, later, rfl⟩ := ih
        exact ⟨command :: pre, post, split.trans (congrArg (List.cons command) later), rfl⟩
  · rintro ⟨pre, post, rfl, rfl⟩
    exact multiStep_prefix state pre post

/-- **From the empty space** a program reaches the state after its first `g` commands, for each
`g` up to its length, with the rest of the program, and nothing else. -/
theorem multiStep_empty_iff (program : List (Command α)) (target : κ.State × List (Command α)) :
    (kindGSLT κ).MultiStep (κ.empty, program) target ↔
      ∃ g ≤ program.length, target = ((kindMachine κ).run (program.take g), program.drop g) := by
  rw [multiStep_iff]
  constructor
  · rintro ⟨pre, post, rfl, rfl⟩
    refine ⟨pre.length, by simp, ?_⟩
    rw [List.take_left, List.drop_left]
    rfl
  · rintro ⟨g, -, rfl⟩
    exact ⟨program.take g, program.drop g, (List.take_append_drop g program).symm, rfl⟩

theorem multiStep_cons {state : κ.State} {command : Command α} {rest : List (Command α)}
    {target : κ.State × List (Command α)}
    (path : (kindGSLT κ).MultiStep (state, command :: rest) target) :
    target = (state, command :: rest) ∨
      (kindGSLT κ).MultiStep ((kindMachine κ).step state command, rest) target := by
  obtain ⟨pre, post, split, rfl⟩ := (multiStep_iff state (command :: rest) target).mp path
  cases pre with
  | nil =>
      refine Or.inl ?_
      rw [split]
      rfl
  | cons first pre =>
      obtain ⟨rfl, later⟩ := List.cons.inj split
      refine Or.inr ?_
      rw [later]
      exact multiStep_prefix _ pre post

/-- **`match` at a configuration**: `match` on the view of its state. -/
def matchAt {β : Type*} (κ : Kind.{u, v} α) (answers : α → List β)
    (c : κ.State × List (Command α)) : Multiset β :=
  matchView answers (κ.contents c.1)

end Space

/-! ## Refinements of kinds are GSLT translations -/

section Translations

variable {κ₁ : Kind.{u, v} α} {κ₂ : Kind.{u, w} α} {κ₃ : Kind.{u, x} α}

/-- **A refinement of kinds is an operational translation of their GSLTs**: a
configuration maps statewise, its program kept. -/
def kindTranslation (r : Refinement (kindMachine κ₁) (kindMachine κ₂)) :
    OperationalTranslation (kindGSLT κ₁) (kindGSLT κ₂) where
  mapTerm c := (r.abs c.1, c.2)
  mapEquiv := fun {left right} same => by
    change left = right at same
    subst same
    exact equiv_iff.mpr rfl
  mapStep := by
    rintro ⟨state, program⟩ _ ⟨command, rest, split, rfl⟩
    exact ⟨command, rest, split, by rw [r.abs_step]⟩

@[simp] theorem kindTranslation_mapTerm (r : Refinement (kindMachine κ₁) (kindMachine κ₂))
    (c : κ₁.State × List (Command α)) : (kindTranslation r).mapTerm c = (r.abs c.1, c.2) := rfl

/-- **Every step from an image is the image of a step**: the translation of a
refinement covers its target's steps. -/
theorem kindTranslation_cover (r : Refinement (kindMachine κ₁) (kindMachine κ₂)) :
    StepCover (kindGSLT κ₁) (kindGSLT κ₂) (kindTranslation r).mapTerm where
  mapStep := (kindTranslation r).mapStep
  liftStep := by
    rintro ⟨state, program⟩ _ ⟨command, rest, split, rfl⟩
    refine ⟨((kindMachine κ₁).step state command, rest), ⟨command, rest, split, rfl⟩, ?_⟩
    show (r.abs ((kindMachine κ₁).step state command), rest) =
      ((kindMachine κ₂).step (r.abs state) command, rest)
    rw [r.abs_step]

/-- **`match` is kept at every configuration.** -/
theorem matchAt_kindTranslation {β : Type*} (r : Refinement (kindMachine κ₁) (kindMachine κ₂))
    (answers : α → List β) (c : κ₁.State × List (Command α)) :
    matchAt κ₂ answers ((kindTranslation r).mapTerm c) = matchAt κ₁ answers c :=
  congrArg (matchView answers) (r.observe_abs c.1).symm

/-- Refinements compose as translations. -/
theorem kindTranslation_trans (first : Refinement (kindMachine κ₁) (kindMachine κ₂))
    (second : Refinement (kindMachine κ₂) (kindMachine κ₃)) :
    kindTranslation (first.trans second) = (kindTranslation first).comp (kindTranslation second) :=
  Mettapedia.GSLT.IndexedOperational.OperationalTranslation.ext rfl

/-- The translation of a refinement with its cover: a morphism of the covered
operational category. -/
def kindCovered {κ₁ κ₂ : Kind.{u, v} α} (r : Refinement (kindMachine κ₁) (kindMachine κ₂)) :
    CoveredTranslation (kindGSLT κ₁) (kindGSLT κ₂) where
  mapTerm := (kindTranslation r).mapTerm
  mapEquiv := (kindTranslation r).mapEquiv
  cover := kindTranslation_cover r

/-- **A refinement of kinds is a GSLT morphism**: it preserves bisimilarity. -/
def kindMorphism {κ₁ κ₂ : Kind.{u, v} α} (r : Refinement (kindMachine κ₁) (kindMachine κ₂)) :
    GSLT.Morphism (kindGSLT κ₁) (kindGSLT κ₂) :=
  (kindCovered r).toBehavioralMorphism

end Translations

/-! ## The forgetful refinements -/

section Forgetful

variable [DecidableEq α]

/-- **Log to bag**: a history's view is its bag. -/
def logToBag (removal : End) :
    Refinement (kindMachine (historyKind (α := α) removal)) (kindMachine atomKind) where
  abs stored := Multiset.ofList stored
  abs_init := rfl
  abs_step stored command := by
    cases command with
    | add x => exact history_bag removal stored x
    | remove x => exact history_remove removal stored x
  observe_abs _ := rfl

/-- **Ordered set to set**: an ordered set's view is its set. -/
def orderedSetToSet : Refinement (kindMachine (orderedSetKind (α := α))) (kindMachine setKind) where
  abs stored := ⟨stored.1, Multiset.coe_nodup.mpr stored.2⟩
  abs_init := rfl
  abs_step stored command := by
    cases command with
    | add x =>
        apply Finset.val_inj.mp
        show ((orderedInsert stored.1 x : List α) : Multiset α) =
          Multiset.ndinsert x (stored.1 : Multiset α)
        exact orderedSet_set stored x
    | remove x =>
        apply Finset.val_inj.mp
        show ((stored.1.erase x : List α) : Multiset α) = (stored.1 : Multiset α).erase x
        exact (Multiset.coe_erase stored.1 x).symm
  observe_abs _ := rfl

variable {K : Type*} [DecidableEq K]

/-- The map's add on a bag of rows: the row holding the key is resolved; an
atom of a free key is stored. -/
def resolveIn (key : α → K) (resolve : α → α → α) (rows : Multiset α) (x : α) : Multiset α :=
  if rows.filter (fun y => key y = key x) = 0 then x ::ₘ rows
  else (rows.filter (fun y => key y = key x)).map (fun y => resolve y x) +
    rows.filter (fun y => key y ≠ key x)

theorem resolveIn_of_fresh {key : α → K} (resolve : α → α → α) {rows : Multiset α} {x : α}
    (fresh : ∀ y ∈ rows, key y ≠ key x) : resolveIn key resolve rows x = x ::ₘ rows := by
  unfold resolveIn
  rw [ite_eq_left (Multiset.filter_eq_nil.mpr fresh)]

theorem filter_key_of_held {key : α → K} {rows : Multiset α} (nodup : (rows.map key).Nodup)
    {x y : α} (member : y ∈ rows) (keyed : key y = key x) :
    rows.filter (fun z => key z = key x) = {y} ∧ rows.filter (fun z => key z ≠ key x) = rows.erase y := by
  have whole : y ::ₘ rows.erase y = rows := Multiset.cons_erase member
  have apart : ∀ z ∈ rows.erase y, key z ≠ key x := by
    intro z inside same
    rw [← whole, Multiset.map_cons, Multiset.nodup_cons] at nodup
    exact nodup.1 (Multiset.mem_map.mpr ⟨z, inside, same.trans keyed.symm⟩)
  constructor
  · rw [← whole, Multiset.filter_cons_of_pos (p := fun z => key z = key x) (a := y) _ keyed,
      Multiset.filter_eq_nil.mpr apart]
    rfl
  · rw [← whole, Multiset.filter_cons_of_neg (p := fun z => key z ≠ key x) (a := y) _
      (fun different => different keyed), Multiset.filter_eq_self.mpr apart,
      Multiset.erase_cons_head]

theorem resolveIn_of_held {key : α → K} (resolve : α → α → α) {rows : Multiset α}
    (nodup : (rows.map key).Nodup) {x y : α} (member : y ∈ rows) (keyed : key y = key x) :
    resolveIn key resolve rows x = resolve y x ::ₘ rows.erase y := by
  obtain ⟨held, rest⟩ := filter_key_of_held nodup member keyed
  unfold resolveIn
  rw [held, ite_eq_right (Multiset.singleton_ne_zero y), rest, Multiset.map_singleton,
    Multiset.singleton_add]

theorem resolveIn_nodup {key : α → K} (ρ : Resolution key) {rows : Multiset α}
    (nodup : (rows.map key).Nodup) (x : α) : ((resolveIn key ρ.resolve rows x).map key).Nodup := by
  by_cases fresh : ∀ y ∈ rows, key y ≠ key x
  · rw [resolveIn_of_fresh _ fresh]
    exact map_key_nodup_cons nodup fresh
  · obtain ⟨y, member, keyed⟩ : ∃ y ∈ rows, key y = key x := by simpa using fresh
    rw [resolveIn_of_held _ nodup member keyed]
    exact map_key_nodup_cons_erase nodup member ((ρ.key_resolve y x keyed).trans keyed.symm)

/-- **The map kind**: a bag of rows holding each key once. -/
def unorderedMapKind (key : α → K) (ρ : Resolution key) : Kind.{u, u} α where
  State := {rows : Multiset α // (rows.map key).Nodup}
  empty := ⟨0, Multiset.nodup_zero⟩
  contents rows := rows.1
  add rows x := ⟨resolveIn key ρ.resolve rows.1 x, resolveIn_nodup ρ rows.2 x⟩
  remove rows x :=
    ⟨rows.1.erase x, Multiset.nodup_of_le (Multiset.map_le_map (Multiset.erase_le x _)) rows.2⟩

/-- **The ordered map kind**: a list of rows holding each key once, in the
order their keys were first added. -/
def orderedMapKind (key : α → K) (ρ : Resolution key) : Kind.{u, u} α where
  State := {rows : List α // (rows.map key).Nodup}
  empty := ⟨[], List.nodup_nil⟩
  contents rows := rows.1
  add rows x := ⟨mapAdd key ρ.resolve rows.1 x, mapAdd_keys_nodup ρ rows.2 x⟩
  remove rows x := ⟨rows.1.erase x, rows.2.sublist (List.erase_sublist.map key)⟩

omit [DecidableEq α] [DecidableEq K] in
theorem coe_keys_nodup {key : α → K} {rows : List α} (nodup : (rows.map key).Nodup) :
    ((rows : Multiset α).map key).Nodup := by
  rw [Multiset.map_coe, Multiset.coe_nodup]
  exact nodup

/-- **Ordered map to map**: an ordered map's view is its map. -/
def orderedMapToMap (key : α → K) (ρ : Resolution key) :
    Refinement (kindMachine (orderedMapKind key ρ)) (kindMachine (unorderedMapKind key ρ)) where
  abs rows := ⟨rows.1, coe_keys_nodup rows.2⟩
  abs_init := rfl
  abs_step rows command := by
    apply Subtype.ext
    cases command with
    | add x =>
        show ((mapAdd key ρ.resolve rows.1 x : List α) : Multiset α) =
          resolveIn key ρ.resolve rows.1 x
        by_cases fresh : ∀ y ∈ rows.1, key y ≠ key x
        · rw [mapAdd_of_fresh _ fresh, coe_append_singleton,
            resolveIn_of_fresh _ fun y inside => fresh y (Multiset.mem_coe.mp inside)]
        · obtain ⟨y, member, keyed⟩ : ∃ y ∈ rows.1, key y = key x := by simpa using fresh
          rw [mapAdd_of_held _ rows.2 member keyed, coe_replace member,
            resolveIn_of_held _ (coe_keys_nodup rows.2) (Multiset.mem_coe.mpr member) keyed]
    | remove x => exact (Multiset.coe_erase rows.1 x).symm
  observe_abs _ := rfl

end Forgetful

/-! ## Plans over engines are kinds -/

section Plans

variable [DecidableEq α]

/-- **A plan over an engine is a kind**: the engine's states, its rows as the
view, the plan's operations as add and remove. -/
def planKind (P : Plan α) (E : Engine.{u, v} α) : Kind.{u, v} α where
  State := E.State
  empty := E.empty
  contents state := E.rows state
  add state x := E.perform state (P.add (E.rows state) x)
  remove state x := E.perform state (P.remove (E.rows state) x)

/-- The kind of a plan runs as the plan over its engine. -/
theorem planKind_run (P : Plan α) (E : Engine.{u, v} α) (history : List (Command α)) :
    history.foldl (kindMachine (planKind P E)).step E.empty = (P.over E).run history := rfl

/-- **The bag plan over every unordered engine refines the bag.** -/
def bagPlanToBag {E : Engine.{u, v} α} (laws : E.BagLaws) :
    Refinement (kindMachine (planKind bagPlan E)) (kindMachine atomKind) where
  abs state := ((E.rows state : List α) : Multiset α)
  abs_init := by
    show ((E.rows E.empty : List α) : Multiset α) = 0
    rw [laws.rows_empty]
    rfl
  abs_step state command := by
    cases command with
    | add x => exact Engine.rows_perform_bag laws state _
    | remove x => exact Engine.rows_perform_bag laws state _
  observe_abs _ := rfl

end Plans

/-! ## The kinds in the covered operational category -/

namespace Objects

variable (α) [DecidableEq α]

/-- The bag. -/
abbrev bag : CoveredTheory.{u} := ⟨kindGSLT (atomKind (α := α))⟩

/-- The set. -/
abbrev set : CoveredTheory.{u} := ⟨kindGSLT (setKind (α := α))⟩

/-- The log removing at an end. -/
abbrev log (removal : End) : CoveredTheory.{u} := ⟨kindGSLT (historyKind (α := α) removal)⟩

/-- The ordered set. -/
abbrev orderedSet : CoveredTheory.{u} := ⟨kindGSLT (orderedSetKind (α := α))⟩

variable {K : Type*} [DecidableEq K]

/-- The map. -/
abbrev map (key : α → K) (ρ : Resolution key) : CoveredTheory.{u} :=
  ⟨kindGSLT (unorderedMapKind key ρ)⟩

/-- The ordered map. -/
abbrev orderedMap (key : α → K) (ρ : Resolution key) : CoveredTheory.{u} :=
  ⟨kindGSLT (orderedMapKind key ρ)⟩

variable {α}

/-- The forgetful morphism from the log to the bag. -/
def logToBag (removal : End) : log α removal ⟶ bag α := kindCovered (SpaceKindGSLT.logToBag removal)

/-- The forgetful morphism from the ordered set to the set. -/
def orderedSetToSet : orderedSet α ⟶ set α := kindCovered SpaceKindGSLT.orderedSetToSet

/-- The forgetful morphism from the ordered map to the map. -/
def orderedMapToMap (key : α → K) (ρ : Resolution key) : orderedMap α key ρ ⟶ map α key ρ :=
  kindCovered (SpaceKindGSLT.orderedMapToMap key ρ)

end Objects

/-! ## Where laws coincide: the exact `FreshAlong` condition -/

section Fresh

variable [DecidableEq α] {K : Type*} {κ : Kind.{u, v} α} {key : α → K}

/-- **A keyed discipline** on a kind's view: removal takes one occurrence; an
add whose key no stored atom holds stores one more occurrence; an add whose key
is held does not grow the view. -/
structure KeyedDiscipline (κ : Kind.{u, v} α) (key : α → K) : Prop where
  remove : ∀ state x, κ.contents (κ.remove state x) = (κ.contents state).erase x
  fresh : ∀ state x, (∀ y ∈ κ.contents state, key y ≠ key x) →
    κ.contents (κ.add state x) = x ::ₘ κ.contents state
  held : ∀ state x, (∃ y ∈ κ.contents state, key y = key x) →
    Multiset.card (κ.contents (κ.add state x)) ≤ Multiset.card (κ.contents state)

/-- **The set has the discipline keyed by its atoms.** -/
theorem setKind_keyed : KeyedDiscipline (setKind (α := α)) id where
  remove := set_remove
  fresh stored x free := Finset.insert_val_of_notMem (s := stored) fun member => free x member rfl
  held stored x := by
    rintro ⟨y, member, same⟩
    have kept : setKind.contents (setKind.add stored x) = setKind.contents stored :=
      congrArg Finset.val (Finset.insert_eq_of_mem (s := stored) ((show y = x from same) ▸ member))
    exact (congrArg Multiset.card kept).le

/-- **The reference map has the discipline keyed by its key**, under every
resolution. -/
theorem mapKind_keyed [DecidableEq K] (key : α → K) (ρ : Resolution key) :
    KeyedDiscipline (mapKind key ρ) key where
  remove rows x := (Multiset.coe_erase rows x).symm
  fresh rows x free := by
    show ((mapAdd key ρ.resolve rows x : List α) : Multiset α) = x ::ₘ (rows : Multiset α)
    rw [mapAdd_of_fresh _ fun y inside => free y (Multiset.mem_coe.mpr inside), coe_append_singleton]
  held rows x := by
    rintro ⟨y, member, keyed⟩
    show Multiset.card ((mapAdd key ρ.resolve rows x : List α) : Multiset α) ≤
      Multiset.card (rows : Multiset α)
    rw [Multiset.coe_card, Multiset.coe_card]
    unfold mapAdd
    cases found : rows.find? (fun z => decide (key z = key x)) with
    | none => exact absurd keyed (find?_key_eq_none.mp found y (Multiset.mem_coe.mp member))
    | some _ => simp [List.length_replace]

theorem unorderedMapKind_keyed [DecidableEq K] (key : α → K) (ρ : Resolution key) :
    KeyedDiscipline (unorderedMapKind key ρ) key where
  remove _ _ := rfl
  fresh _ _ free := resolveIn_of_fresh _ free
  held rows x := by
    rintro ⟨y, member, keyed⟩
    show Multiset.card (resolveIn key ρ.resolve rows.1 x) ≤ Multiset.card rows.1
    rw [resolveIn_of_held _ rows.2 member keyed]
    exact (card_cons_erase member _).le

theorem orderedMapKind_keyed [DecidableEq K] (key : α → K) (ρ : Resolution key) :
    KeyedDiscipline (orderedMapKind key ρ) key where
  remove rows x := (Multiset.coe_erase rows.1 x).symm
  fresh rows x free := by
    show ((mapAdd key ρ.resolve rows.1 x : List α) : Multiset α) = x ::ₘ (rows.1 : Multiset α)
    rw [mapAdd_of_fresh _ fun y inside => free y (Multiset.mem_coe.mpr inside), coe_append_singleton]
  held rows x := by
    rintro ⟨y, member, keyed⟩
    show Multiset.card ((mapAdd key ρ.resolve rows.1 x : List α) : Multiset α) ≤
      Multiset.card (rows.1 : Multiset α)
    rw [mapAdd_of_held _ rows.2 (Multiset.mem_coe.mp member) keyed,
      coe_replace (Multiset.mem_coe.mp member)]
    exact (card_cons_erase member _).le

/-- The bag's run is `bagRun`. -/
theorem atom_run (start : Multiset α) (history : List (Command α)) :
    history.foldl (kindMachine (atomKind (α := α))).step start = bagRun start history := by
  induction history generalizing start with
  | nil => rfl
  | cons command rest ih => cases command <;> exact ih _

/-- The view of a configuration, as a configuration of the bag. -/
def toBag (κ : Kind.{u, v} α) (c : κ.State × List (Command α)) :
    (atomKind (α := α)).State × List (Command α) :=
  (κ.contents c.1, c.2)

/-- One step of the bag, on its view. -/
theorem bagRun_single (view : Multiset α) (command : Command α) :
    bagRun view [command] = (kindMachine (atomKind (α := α))).step view command := by
  cases command <;> rfl

/-- The first command of a fresh program is fresh. -/
theorem freshAlong_head {view : Multiset α} {command : Command α} {rest : List (Command α)}
    (fresh : FreshAlong key view (command :: rest)) : FreshAlong key view [command] := by
  cases command with
  | add x => exact ⟨fresh.1, trivial⟩
  | remove x => trivial

/-- **The forgetful map takes a step to a step exactly when the step removes an
atom or adds one of a free key.** -/
theorem toBag_step_iff (discipline : KeyedDiscipline κ key) (state : κ.State)
    (command : Command α) (rest : List (Command α)) :
    (kindGSLT (atomKind (α := α))).Step (toBag κ (state, command :: rest))
        (toBag κ ((kindMachine κ).step state command, rest)) ↔
      FreshAlong key (κ.contents state) [command] := by
  refine step_cons_iff.trans ?_
  cases command with
  | add x =>
      constructor
      · intro same
        have grows : κ.contents (κ.add state x) = x ::ₘ κ.contents state := congrArg Prod.fst same
        refine ⟨fun y member keyed => ?_, trivial⟩
        have small := discipline.held state x ⟨y, member, keyed⟩
        rw [grows, Multiset.card_cons] at small
        omega
      · intro fresh
        exact Prod.ext (discipline.fresh state x fresh.1) rfl
  | remove x => exact iff_of_true (Prod.ext (discipline.remove state x) rfl) trivial

/-- **Fresh configurations run to fresh configurations**, and their first step
runs the view as the bag does. -/
theorem fresh_step (discipline : KeyedDiscipline κ key) {state : κ.State} {command : Command α}
    {rest : List (Command α)} (fresh : FreshAlong key (κ.contents state) (command :: rest)) :
    FreshAlong key (κ.contents ((kindMachine κ).step state command)) rest ∧
      κ.contents ((kindMachine κ).step state command) = bagRun (κ.contents state) [command] := by
  cases command with
  | add x =>
      have grows : κ.contents (κ.add state x) = x ::ₘ κ.contents state :=
        discipline.fresh state x fresh.1
      refine ⟨?_, grows⟩
      show FreshAlong key (κ.contents (κ.add state x)) rest
      rw [grows]
      exact fresh.2
  | remove x =>
      have shrinks : κ.contents (κ.remove state x) = (κ.contents state).erase x :=
        discipline.remove state x
      refine ⟨?_, shrinks⟩
      show FreshAlong key (κ.contents (κ.remove state x)) rest
      rw [shrinks]
      exact fresh

/-- **The forgetful map takes every step along a run to a step exactly when the
program is fresh along it.** -/
theorem toBag_preserves_iff (discipline : KeyedDiscipline κ key) :
    ∀ (program : List (Command α)) (state : κ.State),
      (∀ d e, (kindGSLT κ).MultiStep (state, program) d → (kindGSLT κ).Step d e →
          (kindGSLT (atomKind (α := α))).Step (toBag κ d) (toBag κ e)) ↔
        FreshAlong key (κ.contents state) program := by
  intro program
  induction program with
  | nil =>
      intro state
      simp only [FreshAlong, iff_true]
      intro d e path step
      obtain ⟨pre, post, split, rfl⟩ := (multiStep_iff state [] d).mp path
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp split.symm
      exact absurd step (not_step_nil _ _)
  | cons command rest ih =>
      intro state
      have split :
          (∀ d e, (kindGSLT κ).MultiStep (state, command :: rest) d → (kindGSLT κ).Step d e →
              (kindGSLT (atomKind (α := α))).Step (toBag κ d) (toBag κ e)) ↔
            (kindGSLT (atomKind (α := α))).Step (toBag κ (state, command :: rest))
                (toBag κ ((kindMachine κ).step state command, rest)) ∧
              ∀ d e, (kindGSLT κ).MultiStep ((kindMachine κ).step state command, rest) d →
                (kindGSLT κ).Step d e → (kindGSLT (atomKind (α := α))).Step (toBag κ d) (toBag κ e) := by
        constructor
        · intro all
          exact ⟨all _ _ (.refl _) (step_cons state command rest),
            fun d e path step => all d e (.step (step_cons state command rest) path) step⟩
        · rintro ⟨first, later⟩ d e path step
          rcases multiStep_cons path with rfl | path
          · rw [step_cons_iff.mp step]
            exact first
          · exact later d e path step
      rw [split, ih, toBag_step_iff discipline]
      cases command with
      | add x =>
          simp only [FreshAlong, and_true]
          constructor
          · rintro ⟨fresh, later⟩
            have grows : κ.contents ((kindMachine κ).step state (.add x)) = x ::ₘ κ.contents state :=
              discipline.fresh state x fresh
            rw [grows] at later
            exact ⟨fresh, later⟩
          · rintro ⟨fresh, later⟩
            have grows : κ.contents ((kindMachine κ).step state (.add x)) = x ::ₘ κ.contents state :=
              discipline.fresh state x fresh
            rw [grows]
            exact ⟨fresh, later⟩
      | remove x =>
          simp only [FreshAlong, true_and]
          have shrinks : κ.contents ((kindMachine κ).step state (.remove x)) =
              (κ.contents state).erase x := discipline.remove state x
          rw [shrinks]

omit [DecidableEq α] in
theorem forall_prefixes_cons {β : Type*} {P : List β → Prop} (head : β) (rest : List β) :
    (∀ pre post, head :: rest = pre ++ post → P pre) ↔
      P [] ∧ ∀ pre post, rest = pre ++ post → P (head :: pre) := by
  constructor
  · intro all
    exact ⟨all [] _ rfl, fun pre post split => all (head :: pre) post (by rw [split]; rfl)⟩
  · rintro ⟨atNil, atCons⟩ pre post split
    cases pre with
    | nil => exact atNil
    | cons first pre =>
        obtain ⟨rfl, later⟩ := List.cons.inj split
        exact atCons pre post later

/-- The views along the two runs agree at every prefix exactly when the program
is fresh along them: the form, for runs from any state of a kind, of
`SpaceKindTheories.views_agree_iff_freshAlong`. -/
theorem views_along_iff (discipline : KeyedDiscipline κ key) :
    ∀ (program : List (Command α)) (state : κ.State),
      (∀ pre post, program = pre ++ post →
          κ.contents (pre.foldl (kindMachine κ).step state) = bagRun (κ.contents state) pre) ↔
        FreshAlong key (κ.contents state) program := by
  intro program
  induction program with
  | nil =>
      intro state
      simp only [FreshAlong, iff_true]
      intro pre post split
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp split.symm
      rfl
  | cons command rest ih =>
      intro state
      rw [forall_prefixes_cons, and_iff_right (show κ.contents
        (([] : List (Command α)).foldl (kindMachine κ).step state) = bagRun (κ.contents state) [] from
          rfl)]
      cases command with
      | add x =>
          by_cases fresh : ∀ y ∈ κ.contents state, key y ≠ key x
          · have grows : κ.contents (κ.add state x) = x ::ₘ κ.contents state :=
              discipline.fresh state x fresh
            have shifted := ih (κ.add state x)
            rw [grows] at shifted
            rw [show FreshAlong key (κ.contents state) (.add x :: rest) ↔
                FreshAlong key (x ::ₘ κ.contents state) rest from ⟨fun h => h.2, fun h => ⟨fresh, h⟩⟩]
            exact shifted
          · refine iff_of_false (fun all => ?_) (fun freshAlong => fresh freshAlong.1)
            obtain ⟨y, member, keyed⟩ : ∃ y ∈ κ.contents state, key y = key x := by simpa using fresh
            have small := discipline.held state x ⟨y, member, keyed⟩
            have grows : κ.contents (κ.add state x) = x ::ₘ κ.contents state := all [] rest rfl
            rw [grows, Multiset.card_cons] at small
            omega
      | remove x =>
          have shrinks : κ.contents (κ.remove state x) = (κ.contents state).erase x :=
            discipline.remove state x
          have shifted := ih (κ.remove state x)
          rw [shrinks] at shifted
          exact shifted

/-- **The two runs answer every `match` alike exactly when the program is fresh
along them**: at every pair of configurations the runs reach with the same
commands left, `match` gives the same answers. -/
theorem match_along_iff (discipline : KeyedDiscipline κ key) (state : κ.State)
    (program : List (Command α)) :
    (∀ d d', (kindGSLT κ).MultiStep (state, program) d →
        (kindGSLT (atomKind (α := α))).MultiStep (κ.contents state, program) d' → d.2 = d'.2 →
          ∀ answers : α → List α, matchAt κ answers d = matchAt atomKind answers d') ↔
      FreshAlong key (κ.contents state) program := by
  rw [← views_along_iff discipline program state]
  constructor
  · intro all pre post split
    exact (matchView_eq_iff.mp (all _ _ ((multiStep_iff state program _).mpr ⟨pre, post, split, rfl⟩)
      ((multiStep_iff _ program _).mpr ⟨pre, post, split, rfl⟩) rfl)).trans (atom_run _ pre)
  · intro all d d' path path' same answers
    obtain ⟨pre, post, split, rfl⟩ := (multiStep_iff state program d).mp path
    obtain ⟨pre', post', split', rfl⟩ := (multiStep_iff _ program d').mp path'
    obtain rfl : post = post' := same
    obtain rfl : pre = pre' := List.append_cancel_right (split.symm.trans split')
    exact congrArg (matchView answers) ((all pre post split).trans (atom_run _ pre).symm)

/-- The configurations whose program adds no atom of a held key along its run. -/
abbrev FreshConfiguration (κ : Kind.{u, v} α) (key : α → K) : Type (max v u) :=
  {c : κ.State × List (Command α) // FreshAlong key (κ.contents c.1) c.2}

/-- **The fresh part of a kind's GSLT**: its fresh configurations, with the
steps between them. -/
abbrev freshGSLT (κ : Kind.{u, v} α) (key : α → K) : GSLT.{max v u} :=
  equalityGSLT (FreshConfiguration κ key) (fun now next => Runs κ now.1 next.1)

/-- **On fresh configurations the forgetful map is a covered GSLT translation
into the bag.** -/
def freshToBag {κ : Kind.{u, u} α} (discipline : KeyedDiscipline κ key) :
    CoveredTranslation (freshGSLT κ key) (kindGSLT (atomKind (α := α))) where
  mapTerm c := toBag κ c.1
  mapEquiv := fun {left right} same => by
    change left = right at same
    subst same
    exact equiv_iff.mpr rfl
  cover :=
    { mapStep := by
        rintro ⟨⟨state, program⟩, fresh⟩ ⟨next, _⟩ ⟨command, rest, split, rfl⟩
        obtain rfl : program = command :: rest := split
        exact (toBag_step_iff discipline state command rest).mpr (freshAlong_head fresh)
      liftStep := by
        rintro ⟨⟨state, program⟩, fresh⟩ next bagStep
        obtain ⟨command, rest, split, rfl⟩ := bagStep
        obtain rfl : program = command :: rest := split
        obtain ⟨freshRest, step⟩ := fresh_step discipline fresh
        exact ⟨⟨((kindMachine κ).step state command, rest), freshRest⟩, ⟨command, rest, rfl, rfl⟩,
          Prod.ext (step.trans (bagRun_single _ _)) rfl⟩ }

/-- **`match` is kept on fresh configurations.** -/
theorem matchAt_freshToBag {κ : Kind.{u, u} α} {β : Type*} (discipline : KeyedDiscipline κ key)
    (answers : α → List β) (c : FreshConfiguration κ key) :
    matchAt atomKind answers ((freshToBag discipline).mapTerm c) = matchAt κ answers c.1 := rfl

end Fresh

/-! ## Every model runs as its kind's GSLT -/

section Models

variable [DecidableEq α]

/-- **Every model of the bag theory runs as the bag's GSLT**: from the empty
configuration of a program, the GSLT reaches the model's view after each
prefix. -/
theorem bag_model_run {B : Behaviour α} (bag : bagTheory.Holds B) (pre post : List (Command α)) :
    (kindGSLT (atomKind (α := α))).MultiStep ((0 : Multiset α), pre ++ post) (view B pre, post) := by
  rw [bag_view_eq_bagRun bag pre, ← atom_run]
  exact multiStep_prefix _ pre post

variable {K : Type*} [DecidableEq K] {key : α → K} {ρ : Resolution key}

theorem unorderedMap_contents_run {B : Behaviour α} (map : (mapTheory key ρ).Holds B)
    (history : List (Command α)) :
    (history.foldl (kindMachine (unorderedMapKind key ρ)).step (unorderedMapKind key ρ).empty).1 =
      view B history := by
  obtain ⟨empty, remove, fresh, resolve⟩ := (mapTheory_holds key ρ).mp map
  induction history using List.reverseRecOn with
  | nil => exact (view_nil empty).symm
  | append_singleton history command ih =>
      rw [List.foldl_append]
      generalize history.foldl (kindMachine (unorderedMapKind key ρ)).step
        (unorderedMapKind key ρ).empty = rows at ih ⊢
      cases command with
      | add x =>
          show resolveIn key ρ.resolve rows.1 x = _
          by_cases free : ∀ y ∈ rows.1, key y ≠ key x
          · rw [resolveIn_of_fresh _ free, fresh history x (ih ▸ free), ih]
          · obtain ⟨y, member, keyed⟩ : ∃ y ∈ rows.1, key y = key x := by simpa using free
            rw [resolveIn_of_held _ rows.2 member keyed, resolve history x y (ih ▸ member) keyed, ih]
      | remove x =>
          show rows.1.erase x = _
          rw [remove, ih]

/-- **Every model of the map theory runs as the map's GSLT**: from the empty
configuration of a program, the GSLT reaches a state whose view is the model's
after each prefix. -/
theorem map_model_run {B : Behaviour α} (map : (mapTheory key ρ).Holds B)
    (pre post : List (Command α)) :
    (kindGSLT (unorderedMapKind key ρ)).MultiStep ((unorderedMapKind key ρ).empty, pre ++ post)
        (pre.foldl (kindMachine (unorderedMapKind key ρ)).step (unorderedMapKind key ρ).empty, post) ∧
      (pre.foldl (kindMachine (unorderedMapKind key ρ)).step (unorderedMapKind key ρ).empty).1 =
        view B pre :=
  ⟨multiStep_prefix _ pre post, unorderedMap_contents_run map pre⟩

end Models

/-! ## Examples -/

namespace Controls

/-- The map keyed by the first component, refusing. -/
abbrev refusing : Kind ((ℕ × ℕ)) := mapKind (Prod.fst : ℕ × ℕ → ℕ) (.refuse _)

/-- **A fresh program**: every step of its run is a step of the bag, and the
two runs answer every `match` alike. -/
theorem fresh_example :
    FreshAlong (Prod.fst : ℕ × ℕ → ℕ) {(0, 1)} [.add (1, 2), .remove (0, 1), .add (0, 3)] ∧
      ∀ d e, (kindGSLT refusing).MultiStep ([(0, 1)], [.add (1, 2), .remove (0, 1), .add (0, 3)]) d →
        (kindGSLT refusing).Step d e → (kindGSLT atomKind).Step (toBag refusing d) (toBag refusing e) := by
  have fresh : FreshAlong (Prod.fst : ℕ × ℕ → ℕ) {(0, 1)} [.add (1, 2), .remove (0, 1), .add (0, 3)] := by
    decide
  exact ⟨fresh, ((toBag_preserves_iff (mapKind_keyed _ _)) _ [(0, 1)]).mpr fresh⟩

/-- **The minimal counterexample**: adding a row of a held key. The map refuses
it and keeps its view; the bag stores it; the step is not taken to a step. -/
theorem held_example :
    ¬ FreshAlong (Prod.fst : ℕ × ℕ → ℕ) {(0, 1)} [.add (0, 2)] ∧
      refusing.contents (refusing.add [(0, 1)] (0, 2)) = {(0, 1)} ∧
      ¬ (kindGSLT atomKind).Step (toBag refusing ([(0, 1)], [.add (0, 2)]))
        (toBag refusing ((kindMachine refusing).step [(0, 1)] (.add (0, 2)), [])) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [toBag_step_iff (mapKind_keyed _ _)]
  decide

/-- A set adds a held atom without growing; the bag grows. -/
theorem set_held_example :
    ¬ (kindGSLT (atomKind (α := ℕ))).Step (toBag setKind (({1} : Finset ℕ), [.add 1]))
      (toBag setKind ((kindMachine setKind).step ({1} : Finset ℕ) (.add 1), [])) := by
  intro step
  exact absurd ((toBag_step_iff setKind_keyed _ _ _).mp step) (by decide)

/-- **A model runs as the bag's GSLT; a set does not**: the bag GSLT reaches the
log's view after a doubled add, which the ordered set's view is not. -/
theorem model_run_examples :
    (kindGSLT (atomKind (α := ℕ))).MultiStep ((0 : Multiset ℕ), [.add 1, .add 1])
        (view (logMachine (α := ℕ) .front).behaviour [.add 1, .add 1], []) ∧
      view (logMachine (α := ℕ) .front).behaviour [.add 1, .add 1] = {1, 1} ∧
      view (orderedSetMachine (α := ℕ)).behaviour [.add 1, .add 1] = {1} := by
  refine ⟨bag_model_run (logMachine_models_bag .front) [.add 1, .add 1] [], by decide, by decide⟩

/-- The forgetful translations of the log and of the bag plan over CeTTa's
swap-removing storage keep the view of a configuration. -/
theorem translation_examples :
    matchAt atomKind (fun n : ℕ => [n, n + 10])
        ((kindTranslation (logToBag (α := ℕ) .front)).mapTerm (([1, 2, 1] : List ℕ), [])) =
      {1, 11, 2, 12, 1, 11} ∧
    matchAt atomKind (fun n : ℕ => [n])
        ((kindTranslation (bagPlanToBag (swapEngine_bagLaws (α := ℕ)))).mapTerm
          (([1, 2, 3] : List ℕ), [])) = {3, 2, 1} ∧
    matchAt (unorderedMapKind (Prod.fst : ℕ × ℕ → ℕ) (.replace _)) (fun p : ℕ × ℕ => [p.2])
        ((kindTranslation (orderedMapToMap (Prod.fst : ℕ × ℕ → ℕ) (.replace _))).mapTerm
          (⟨[(0, 1), (1, 2)], by decide⟩, [])) = {2, 1} := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.SpaceKindGSLT
