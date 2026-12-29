module

public import Mettapedia.Logic.Relation.IndependentProduct
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Order.RelIso.Basic

/-!
# Separating independent keys of a transition system

A key may have its own state type. A proposal can inspect the whole
store. It is local when changing the other keys preserves its result.
Thus a fixed read-only environment can be shared by all proposals.
The residual rules and the selected rules can be instances of the very
same declaration.

A partition of the keys gives an isomorphism of transition systems,
with no finiteness assumption and no choice of default values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.KeyedInterleaving

open _root_.Relation
open StrategyNeed (Terminates results)
open IndependentNormalization (Cyclic)

section Transport

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
    (e : R ≃r S) {x y : X}

theorem reach (h : ReflTransGen R x y) : ReflTransGen S (e x) (e y) :=
  ReflTransGen.lift (p := S) e (fun _ _ edge => e.map_rel_iff.mpr edge) _ _ h

theorem normal (h : IsNormal R x) : IsNormal S (e x) := by
  intro b step
  obtain ⟨a, rfl⟩ := e.surjective b
  exact h a (e.map_rel_iff.mp step)

theorem final_image {t : Y} : t ∈ results S (e x) ↔ ∃ z ∈ results R x, e z = t := by
  constructor
  · rintro ⟨path, done⟩
    refine ⟨e.symm t, ⟨?_, normal e.symm done⟩, e.apply_symm_apply t⟩
    simpa only [e.symm_apply_apply] using reach e.symm path
  · rintro ⟨z, ⟨path, stop⟩, rfl⟩
    exact ⟨reach e path, normal e stop⟩

theorem loop (h : Cyclic R x) : Cyclic S (e x) := by
  obtain ⟨y, path, cycle⟩ := h
  exact ⟨e y, reach e path, TransGen.lift (p := S) e (fun _ _ edge => e.map_rel_iff.mpr edge) _ _ cycle⟩

theorem terminating (h : Terminates R x) : Terminates S (e x) := by
  refine Acc.of_fibration e ?_ h
  intro a b edge
  obtain ⟨c, rfl⟩ := e.surjective b
  exact ⟨c, e.map_rel_iff.mp edge, rfl⟩

end Transport

universe u v
variable {Key : Type u} {Cell : Key → Type v}

/-- A transition changes one cell, under a proposal which may have
inspected any number of cells. -/
def update (proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop) (s t : ∀ i, Cell i) : Prop :=
  ∃ i, proposal i s (t i) ∧ ∀ j, j ≠ i → t j = s j

def Local (proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop) : Prop :=
  ∀ ⦃i s t value⦄, s i = t i → proposal i s value → proposal i t value

/-- One key's transitions, obtained by projecting all possible stores. -/
def fibre (proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop) (i : Key) (x y : Cell i) : Prop :=
  ∃ s, s i = x ∧ proposal i s y

def Step (move : ∀ i, Cell i → Cell i → Prop) (s t : ∀ i, Cell i) : Prop :=
  ∃ i, move i (s i) (t i) ∧ ∀ j, j ≠ i → t j = s j

theorem update_eq {proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop} (locality : Local proposal) :
    update proposal = Step (fibre proposal) := by
  funext s t
  apply propext
  constructor
  · rintro ⟨i, allowed, frame⟩
    exact ⟨i, ⟨s, rfl, allowed⟩, frame⟩
  · rintro ⟨i, ⟨u, same, allowed⟩, frame⟩
    exact ⟨i, locality same allowed, frame⟩

variable (move : ∀ i, Cell i → Cell i → Prop) (P : Key → Prop) [DecidablePred P]

def part (i : Subtype P) : Cell i.val → Cell i.val → Prop := move i.val

/-- A position belongs to exactly one side of the partition. No choice
or enumeration of a position in the other side is needed. -/
def separate : Step move ≃r Prod.GameAdd (Step (part move P)) (Step (part move (fun i => ¬ P i))) where
  toEquiv := Equiv.piEquivPiSubtypeProd P Cell
  map_rel_iff' := by
    intro s t
    rw [Prod.gameAdd_iff]
    constructor
    · rintro (⟨⟨i, action, frame⟩, equal⟩ | ⟨⟨i, action, frame⟩, equal⟩)
      · refine ⟨i.val, action, ?_⟩
        intro j different
        by_cases hit : P j
        · exact frame ⟨j, hit⟩ (fun eq => different (congrArg Subtype.val eq))
        · exact (congrFun equal ⟨j, hit⟩).symm
      · refine ⟨i.val, action, ?_⟩
        intro j different
        by_cases hit : P j
        · exact (congrFun equal ⟨j, hit⟩).symm
        · exact frame ⟨j, hit⟩ (fun eq => different (congrArg Subtype.val eq))
    · rintro ⟨i, action, frame⟩
      by_cases hit : P i
      · refine .inl ⟨⟨⟨i, hit⟩, action, fun j different =>
          frame j.val (fun eq => different (Subtype.ext eq))⟩, ?_⟩
        exact funext fun j => (frame j.val (fun eq => j.property (eq.symm ▸ hit))).symm
      · refine .inr ⟨⟨⟨i, hit⟩, action, fun j different =>
          frame j.val (fun eq => different (Subtype.ext eq))⟩, ?_⟩
        exact funext fun j => (frame j.val (fun eq => hit (eq ▸ j.property))).symm

/-- Terminal results on the two sides can be recombined freely, even
when both sides retain choices. -/
theorem results_iff (s t : ∀ i, Cell i) :
    t ∈ results (Step move) s ↔
      (separate move P t).1 ∈ results (Step (part move P)) (separate move P s).1 ∧
      (separate move P t).2 ∈ results (Step (part move (fun i => ¬ P i))) (separate move P s).2 := by
  let e := separate move P
  have mapped := final_image e (x := s) (t := e t)
  rw [IndependentProduct.results_eq] at mapped
  constructor
  · intro terminal
    exact mapped.mpr ⟨t, terminal, rfl⟩
  · intro both
    obtain ⟨t', terminal, eq⟩ := mapped.mp both
    exact e.injective eq ▸ terminal

theorem cycles_iff (s : ∀ i, Cell i) :
    Cyclic (Step move) s ↔
      Cyclic (Step (part move P)) (separate move P s).1 ∨
      Cyclic (Step (part move (fun i => ¬ P i))) (separate move P s).2 := by
  rw [← IndependentProduct.cyclic_iff]
  let e := separate move P
  refine ⟨loop e, fun cycles => ?_⟩
  have h := loop e.symm (x := e s) cycles
  rwa [e.symm_apply_apply] at h

theorem termination_iff (s : ∀ i, Cell i) :
    Terminates (Step move) s ↔
      Terminates (Step (part move P)) (separate move P s).1 ∧
      Terminates (Step (part move (fun i => ¬ P i))) (separate move P s).2 := by
  rw [← IndependentProduct.terminates_iff]
  let e := separate move P
  refine ⟨terminating e, fun finite => ?_⟩
  have h := terminating e.symm (x := e s) finite
  rwa [e.symm_apply_apply] at h

/-- An eligible set of whole keys has one result. Residual choices,
cycles and infinite acyclic runs are left to the other set of keys. -/
theorem selected (s : ∀ i, Cell i) {final : ∀ i : Subtype P, Cell i.val}
    (finite : Terminates (Step (part move P)) (separate move P s).1)
    (unique : results (Step (part move P)) (separate move P s).1 = {final}) :
    let remaining := Step (part move (fun i => ¬ P i))
    let start := (separate move P s).2
    (∀ t, t ∈ results (Step move) s ↔
      (separate move P t).1 = final ∧ (separate move P t).2 ∈ results remaining start) ∧
    (Cyclic (Step move) s ↔ Cyclic remaining start) ∧
    (Terminates (Step move) s ↔ Terminates remaining start) := by
  dsimp only
  constructor
  · intro t
    rw [results_iff move P, unique, Set.mem_singleton_iff]
  · simp only [cycles_iff move P, termination_iff move P, IndependentProduct.acyclic finite,
      false_or, finite, true_and]

namespace Controls

/-- The permission to write one cell depends on the other cell.
Projecting the proposal onto its output key alone creates a new step. -/
def gated (i : Bool) (s : Bool → Bool) (value : Bool) : Prop :=
  i = true ∧ s false = true ∧ s true = false ∧ value = true

theorem hidden_read : ¬ Local (Cell := fun _ : Bool => Bool) gated := by
  intro locality
  have move := locality (i := true) (s := fun k => !k) (t := fun _ => false)
    (value := true) rfl ⟨rfl, rfl, rfl, rfl⟩
  exact Bool.false_ne_true move.2.1

theorem projection_creates_step :
    IsNormal (update (Cell := fun _ : Bool => Bool) gated) (fun _ => false) ∧
    Step (fibre (Cell := fun _ : Bool => Bool) gated) (fun _ => false) id := by
  constructor
  · rintro _ ⟨_, blocked, _⟩
    exact Bool.false_ne_true blocked.2.1
  · refine ⟨true, ⟨fun k => !k, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro (_|_) ne
    · rfl
    · exact (ne rfl).elim

end Controls

end Mettapedia.Logic.Relation.KeyedInterleaving
