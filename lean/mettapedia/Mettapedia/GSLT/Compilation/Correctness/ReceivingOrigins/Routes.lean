module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Pack
public import Mettapedia.GSLT.Compilation.Correctness.CollectionMatchDescent
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Routes of stage maps acting on carrying derivations

Stages and the maps between them, a stage map acting on members (`Maps`). The receiving evidence of
a derivation along a stage map is every derivation that carries, on a pool presented in receiving
order, the images of exactly its members, step by step (`moves`). Its words are all those that
carry them.

* **Renamings compose** (`relabel_comp`): two later stages that rename constructors act as the
  renaming composite, inside members and collections too, because a bag or set is presented again
  in one canonical order.
* **Exactness on bags** (`moves_exact`): every pair related along a composite of stage maps passes
  through the intermediate stage, by the moved derivation (`after`). Between bag stages no route is
  strictly lax.
* **Two routes equalized only at a later stage** (`Equalized`): from `BagEntry`, the renaming of
  `Renamed` and the other renaming of `A` and `B` give `Observe` the words `[1,0,1]` and `[0,1,1]`
  on the pool `First, Last`; no derivation on that pool is an image along both. After identifying
  `First` and `Last` the two legs are equal, so they represent one ind-morphism, and its action
  relates the selection at `BagEntry` to both derivations with the words `[1,0,1]` and `[0,1,1]`,
  which stay distinct (`one_selection_to_both`).
* **An inclusion-only route** (`Shared`): reading the bag `{Tag(P(A,B)), Tag(P(B,A))}` of
  `BagACURich` as a set places its two equal members at one position (`merged_position`). Their
  inner derivations by `Root` read their inner bags with different words, `[1,0,1]` and `[0,1,1]`
  (`inner_words`). One receiving position keeps one derivation, so no intermediate match exists,
  while a later stage that erases the member admits the composite (`erasure_hides`). This is the
  record agreement of `CollectionMatchDescent` on stage data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Routes

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (ser ser_injective lexLe lexLe_refl lexLe_total
  lexLe_trans lexLe_antisymm)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.CategoryTheory (LaxRelFunctor IndDiagram)

/-! ## Renamings compose -/

/-- The presentation order of members. -/
def presented (a b : Pattern) : Prop := presentLe a b = true

instance : DecidableRel presented := fun a b => inferInstanceAs (Decidable (presentLe a b = true))

instance : Std.Total presented := ⟨fun a b => lexLe_total (ser a) (ser b)⟩

instance : IsTrans Pattern presented := ⟨fun _ _ _ h g => lexLe_trans _ _ _ h g⟩

instance : Std.Antisymm presented := ⟨fun _ _ h g => ser_injective (lexLe_antisymm _ _ h g)⟩

theorem sortBy_presented (l : List Pattern) : sortBy presentLe l = l.insertionSort presented := by
  have h := sortBy_eq presented l
  simp only [presented] at h
  exact h

theorem sortBy_sorted (l : List Pattern) : (sortBy presentLe l).Pairwise presented := by
  rw [sortBy_presented]
  exact List.pairwise_insertionSort presented l

/-- **A bag's presentation depends on its members only.** -/
theorem sortBy_perm_eq {l₁ l₂ : List Pattern} (h : l₁.Perm l₂) :
    sortBy presentLe l₁ = sortBy presentLe l₂ :=
  List.Perm.eq_of_pairwise' (sortBy_sorted l₁) (sortBy_sorted l₂)
    (((sortBy_perm presentLe l₁).trans h).trans (sortBy_perm presentLe l₂).symm)

theorem mem_squeeze {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ squeeze l ↔ x ∈ l
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | a :: b :: bs, x => by
    simp only [squeeze]
    split_ifs with h
    · rw [mem_squeeze (b :: bs) x, h]
      simp only [List.mem_cons, or_self_left]
    · rw [List.mem_cons, mem_squeeze (b :: bs) x, List.mem_cons (l := b :: bs)]

/-- Strictly increasing in the presentation order. -/
def strictly (a b : Pattern) : Prop := presented a b ∧ a ≠ b

instance : Std.Antisymm strictly := ⟨fun a b h g => Std.Antisymm.antisymm a b h.1 g.1⟩

instance : Std.Irrefl strictly := ⟨fun _ h => h.2 rfl⟩

theorem squeeze_strictly : ∀ l : List Pattern, l.Pairwise presented →
    (squeeze l).Pairwise strictly
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: bs, h => by
    have tail := squeeze_strictly (b :: bs) (List.pairwise_cons.mp h).2
    simp only [squeeze]
    split_ifs with hab
    · exact tail
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, tail⟩
      rw [mem_squeeze] at hy
      have le : presented a y := (List.pairwise_cons.mp h).1 y hy
      refine ⟨le, fun e => hab ?_⟩
      subst e
      rcases List.mem_cons.mp hy with same | later
      · exact same
      · exact Std.Antisymm.antisymm a b ((List.pairwise_cons.mp h).1 b List.mem_cons_self)
          ((List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 a later)

/-- **A set's presentation depends on which members occur only.** -/
theorem squeeze_sort_eq {l₁ l₂ : List Pattern} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    squeeze (sortBy presentLe l₁) = squeeze (sortBy presentLe l₂) :=
  List.Pairwise.eq_of_mem_iff (squeeze_strictly _ (sortBy_sorted l₁))
    (squeeze_strictly _ (sortBy_sorted l₂)) fun x => by
      rw [mem_squeeze, mem_squeeze, (sortBy_perm presentLe l₁).mem_iff,
        (sortBy_perm presentLe l₂).mem_iff]
      exact h x

theorem arrange_map (k : CollType) (f g : Pattern → Pattern) (es : List Pattern) :
    arrange k ((arrange k (es.map f)).map g) = arrange k (es.map (g ∘ f)) := by
  cases k with
  | vec => simp only [arrange, List.map_map]
  | hashBag =>
    simp only [arrange]
    apply sortBy_perm_eq
    rw [← List.map_map]
    exact (sortBy_perm presentLe (es.map f)).map g
  | hashSet =>
    simp only [arrange]
    apply squeeze_sort_eq
    intro x
    simp only [List.mem_map, mem_squeeze, (sortBy_perm presentLe _).mem_iff, Function.comp_apply]
    constructor
    · rintro ⟨y, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨f e, ⟨e, he, rfl⟩, rfl⟩

theorem relabelList_map (ρ : String → String) :
    ∀ xs : List Pattern, relabelList ρ xs = xs.map (relabel ρ)
  | [] => rfl
  | x :: xs => by rw [relabelList, relabelList_map ρ xs, List.map_cons]

/-- **Renamings compose.** Renaming twice is renaming by the composite, inside members and
collections too. -/
theorem relabel_comp (ρ₁ ρ₂ : String → String) (t : Pattern) :
    relabel ρ₂ (relabel ρ₁ t) = relabel (ρ₂ ∘ ρ₁) t := by
  induction t using Pattern.inductionOn with
  | hbvar => rfl
  | hfvar => rfl
  | happly h xs ih =>
    simp only [relabel, relabelList_map, List.map_map, Function.comp_apply]
    congr 1
    exact List.map_congr_left fun x hx => ih x hx
  | hlambda n b ih => simp only [relabel, ih]
  | hmultiLambda n ns b ih => simp only [relabel, ih]
  | hsubst b x ihb ihx => simp only [relabel, ihb, ihx]
  | hcollection k es rest ih =>
    simp only [relabel, relabelList_map]
    rw [arrange_map]
    congr 2
    exact List.map_congr_left fun x hx => ih x hx

/-! ## Members mapped through a derivation -/

variable {α β γ : Type}

/-- **The derivation with its members mapped**, steps, words and places unchanged. -/
def mapMembers (σ : α → β) : Derivations.Tree α → Derivations.Tree β
  | .step fields members word places premises =>
    .step fields (members.map (Multiset.map σ)) word places
      (premises.attach.map fun q => mapMembers σ q.val)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem q.property
  simp_wf
  omega

theorem mapMembers_step (σ : α → β) (fields : List Field) (members : List (Multiset α))
    (word : Word) (places : List ℕ) (premises : List (Derivations.Tree α)) :
    mapMembers σ (.step fields members word places premises) =
      .step fields (members.map (Multiset.map σ)) word places (premises.map (mapMembers σ)) := by
  rw [mapMembers]
  simp only [List.attach_map_val]

theorem mapMembers_comp (σ : α → β) (τ : β → γ) (t : Derivations.Tree α) :
    mapMembers τ (mapMembers σ t) = mapMembers (τ ∘ σ) t := by
  induction t using Derivations.Tree.inductionOn with
  | step fields members word places premises ih =>
    rw [mapMembers_step, mapMembers_step, mapMembers_step, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun ms _ => Multiset.map_map τ σ ms
    · exact List.map_congr_left fun q hq => ih q hq

theorem mapMembers_id (t : Derivations.Tree α) : mapMembers id t = t := by
  induction t using Derivations.Tree.inductionOn with
  | step fields members word places premises ih =>
    rw [mapMembers_step]
    congr 1
    · exact (List.map_congr_left fun ms _ => Multiset.map_id ms).trans (List.map_id _)
    · exact (List.map_congr_left fun q hq => ih q hq).trans (List.map_id _)

theorem erase_mapMembers (σ : α → β) (t : Derivations.Tree α) :
    (mapMembers σ t).erase = mapMembers σ t.erase := by
  induction t using Derivations.Tree.inductionOn with
  | step fields members word places premises ih =>
    rw [mapMembers_step, Derivations.Tree.erase_step, Derivations.Tree.erase_step,
      mapMembers_step, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun q hq => ih q hq

/-- **Moving a carrying derivation maps its members**: up to words it is the mapped derivation. -/
theorem erase_move [DecidableEq α] (kind : CollType) (m : Placement) (σ : α → β)
    (val : ℕ → α) : ∀ (t : Derivations.Tree α) (p : Pool),
      Derivations.carries kind val p t = true →
        (Derivations.move kind m σ p t).erase = (mapMembers σ t).erase := by
  intro t
  induction t using Derivations.Tree.inductionOn with
  | step fields members word places premises ih =>
    intro p h
    simp only [Derivations.carries] at h
    cases read : Packing.receives kind fields p word with
    | none => simp [read] at h
    | some groups =>
      simp only [read, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [Derivations.move, read, Option.getD_some, Derivations.Tree.erase_step, mapMembers_step,
        Derivations.Tree.erase_step, List.map_map]
      congr 1
      have all : ∀ (is : List ℕ) (ts : List (Derivations.Tree α)),
          (∀ q ∈ ts, q ∈ premises) → Derivations.carriesAll kind val groups is ts = true →
            (Derivations.moveAll kind m σ groups is ts).map Derivations.Tree.erase =
              ts.map (Derivations.Tree.erase ∘ mapMembers σ) := by
        intro is ts
        induction is generalizing ts with
        | nil =>
          cases ts with
          | nil => intro _ _; rfl
          | cons t ts => intro _ h; simp [Derivations.carriesAll] at h
        | cons i is ihs =>
          cases ts with
          | nil => intro _ h; simp [Derivations.carriesAll] at h
          | cons t ts =>
            intro within h
            simp only [Derivations.carriesAll, Bool.and_eq_true] at h
            obtain ⟨here, rest⟩ := h
            cases hg : groups[i]? with
            | none => simp [hg] at here
            | some g =>
              simp only [hg] at here
              have getD : groups.getD i ∅ = g := by
                rw [List.getD_eq_getElem?_getD, hg, Option.getD_some]
              simp only [Derivations.moveAll, List.map_cons, getD, Function.comp_apply]
              rw [ih t (within t List.mem_cons_self) g here,
                ihs ts (fun q hq => within q (List.mem_cons_of_mem _ hq)) rest]
      exact all places premises (fun _ hq => hq) h.2

/-! ## Stages and stage maps -/

/-- **Stages, with the maps between them acting on members.** -/
def Maps : Type := Unit

instance : Category.{0} Maps where
  Hom _ _ := Pattern → Pattern
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The stage that receives a bag. -/
def here : Maps := ()

/-- **A pool presented in receiving order**: its members sorted by their keys. -/
def Presented (x : Stages.Evidence) : Prop :=
  ∀ i j, i < j → j < x.size → lexLe (ckey x.depth 0 (x.val i)) (ckey x.depth 0 (x.val j)) = true

/-- **A received derivation**: carrying, on a pool presented in receiving order. -/
abbrev Received := {x : Stages.Evidence // Presented x}

/-- The moved derivation's pool is presented in receiving order. -/
theorem afterStage_presented (σ : Pattern → Pattern) (x : Stages.Evidence) :
    Presented (Stages.afterStage σ x) := by
  intro i j lt bound
  change j < x.size at bound
  let key := Stages.stageKey σ x
  let r : ℕ → ℕ → Prop := fun a b => Stages.keyOf key a ≤ Stages.keyOf key b
  have : Std.Total r := ⟨fun a b => le_total _ _⟩
  have : IsTrans ℕ r := ⟨fun _ _ _ h g => le_trans h g⟩
  have sorted : (bagOrder key x.size).Pairwise r := by
    rw [Stages.bagOrder_eq]
    exact List.pairwise_insertionSort r (List.range x.size)
  have len : (bagOrder key x.size).length = x.size := by
    rw [(bagOrder_perm _ _).length_eq, List.length_range]
  have hi : i < (bagOrder key x.size).length := by omega
  have hj : j < (bagOrder key x.size).length := by omega
  have step := (Stages.le_iff _ _).mp (List.pairwise_iff_getElem.mp sorted i j hi hj lt)
  change lexLe (ckey x.depth 0 (σ (x.val ((bagOrder key x.size).getD i 0))))
    (ckey x.depth 0 (σ (x.val ((bagOrder key x.size).getD j 0)))) = true
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact step

/-- The moved derivation, as a received derivation. -/
def after (σ : Pattern → Pattern) (x : Received) : Received :=
  ⟨Stages.afterStage σ x.1, afterStage_presented σ x.1⟩

/-- **Receiving evidence along a stage map**: a derivation that carries, step by step, the images
of exactly the members of the given one. -/
def Moves (σ : Pattern → Pattern) (x y : Received) : Prop :=
  y.1.tree.erase = (mapMembers σ x.1.tree).erase

/-- **The action of stage maps on received derivations.** -/
def moves : LaxRelFunctor.{0} Maps where
  obj _ := Received
  rel {_ _} σ x y := Moves σ x y
  rel_id _ x := by
    change x.1.tree.erase = (mapMembers id x.1.tree).erase
    rw [mapMembers_id]
  rel_comp {_ _ _} σ τ {x y z} h k := by
    change z.1.tree.erase = (mapMembers (τ ∘ σ) x.1.tree).erase
    change y.1.tree.erase = (mapMembers σ x.1.tree).erase at h
    change z.1.tree.erase = (mapMembers τ y.1.tree).erase at k
    rw [k, erase_mapMembers, h, erase_mapMembers, mapMembers_comp, ← erase_mapMembers]

/-- The moved derivation is receiving evidence. -/
theorem after_moves (σ : Pattern → Pattern) (x : Received) :
    (after σ x).1.tree.erase = (mapMembers σ x.1.tree).erase :=
  erase_move .hashBag _ σ x.1.val x.1.tree (Finset.range x.1.size) x.1.carried

theorem moves_after (σ τ : Pattern → Pattern) (x z : Received) :
    Moves (τ ∘ σ) x z ↔ Moves τ (after σ x) z := by
  unfold Moves
  have e : (mapMembers τ (after σ x).1.tree).erase = (mapMembers (τ ∘ σ) x.1.tree).erase := by
    rw [erase_mapMembers τ, after_moves σ x, erase_mapMembers σ, mapMembers_comp,
      erase_mapMembers (τ ∘ σ)]
  rw [e]

/-- **Exactness between bag stages.** Every pair related along a composite passes through the
intermediate stage, by the moved derivation. -/
theorem moves_exact {a b c : Maps} (σ : a ⟶ b) (τ : b ⟶ c) : moves.Exact σ τ :=
  fun x z h => ⟨after σ x, after_moves σ x, (moves_after σ τ x z).mp h⟩

/-- The moved derivation is cocartesian. -/
theorem after_cocartesian {a b : Maps} (σ : a ⟶ b) (x : Received) :
    moves.Cocartesian σ x (after σ x) :=
  fun _ z h => (moves_after σ _ x z).mp h

/-! ## Two routes equalized only at a later stage -/

namespace Equalized

/-- The other renaming of `A` and `B`: `A => First`, `B => Last`. -/
def otherNames (h : String) : String :=
  if h = "A" then "First" else if h = "B" then "Last" else h

/-- Identifying `First` and `Last`. -/
def mergeNames (h : String) : String := if h = "First" ∨ h = "Last" then "K" else h

def other : Pattern → Pattern := relabel otherNames

def merge : Pattern → Pattern := relabel mergeNames

/-- **The two renamings agree after the identification.** -/
theorem equalized : merge ∘ Stages.reorder = merge ∘ other := by
  funext t
  simp only [Function.comp_apply, merge, Stages.reorder, other, relabel_comp]
  congr 1
  funext h
  simp only [Function.comp_apply, mergeNames, Cases.reorderNames, otherNames]
  by_cases a : h = "A"
  · simp [a]
  · by_cases b : h = "B"
    · simp [b]
    · simp [a, b]

/-- The stage maps as arrows. -/
def mergeArrow : here ⟶ here := merge

def reorderArrow : here ⟶ here := Stages.reorder

def otherArrow : here ⟶ here := other

/-- `BagEntry`, one stage. -/
abbrev source : IndDiagram Maps where
  I := Fin 1
  F := ComposableArrows.mk₀ here

/-- The renamed stage, then the stage identifying `First` and `Last`. -/
abbrev target : IndDiagram Maps where
  I := Fin 2
  F := ComposableArrows.mk₁ mergeArrow

theorem target_map {i j : Fin 2} (u : i ⟶ j) :
    target.F.map u = if i < j then mergeArrow else 𝟙 here := by
  have le := leOfHom u
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd le (by decide)
  · rfl

/-- Derivations stay along the single source stage. -/
def sourceSteps : moves.Presentation source where
  step _ x := x
  step_id _ _ := rfl
  step_comp _ _ _ := rfl
  rel_step _ x := moves.rel_id here x

/-- Along the target the identification moves derivations. -/
def targetStep {i j : Fin 2} (_ : i ⟶ j) (x : Received) : Received :=
  if i < j then after merge x else x

def targetSteps : moves.Presentation target where
  step u x := targetStep u x
  step_id _ x := by simp [targetStep]
  step_comp {i j k} u w x := by
    have hij := leOfHom u
    have hjk := leOfHom w
    change targetStep (u ≫ w) x = targetStep w (targetStep u x)
    unfold targetStep
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    all_goals rfl
  rel_step {i j} u x := by
    change Moves (target.F.map u) x (targetStep u x)
    rw [target_map]
    by_cases c : i < j
    · simp only [targetStep, c, ↓reduceIte]
      exact after_moves merge x
    · simp only [targetStep, c, ↓reduceIte]
      exact moves.rel_id here x

theorem sourceSteps_cocartesian : sourceSteps.Cocartesian := by
  intro i j u x e b z h
  exact h

theorem targetSteps_cocartesian : targetSteps.Cocartesian := by
  intro i j u x e b z h
  change Moves (b ∘ target.F.map u) x z at h
  change Moves b (targetStep u x) z
  rw [target_map] at h
  by_cases c : i < j
  · simp only [targetStep, c, ↓reduceIte] at h ⊢
    exact (moves_after merge b x z).mp h
  · simp only [targetStep, c, ↓reduceIte] at h ⊢
    exact h

/-- The leg of the renaming of `Renamed`. -/
def viaReorder : IndDiagram.Family source target where
  stage _ := 0
  leg _ := reorderArrow
  commutes _ := ⟨0, 𝟙 _, 𝟙 _, rfl⟩

/-- The leg of the other renaming. -/
def viaOther : IndDiagram.Family source target where
  stage _ := 0
  leg _ := otherArrow
  commutes _ := ⟨0, 𝟙 _, 𝟙 _, rfl⟩

/-- The step to the identifying stage. -/
def toMerged : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- **The two legs represent one ind-morphism**: they agree after the identification. -/
theorem one_morphism : viaReorder.hom = viaOther.hom :=
  (IndDiagram.Family.hom_eq _ _).mpr fun _ => ⟨1, toMerged, toMerged, equalized⟩

/-! ### The derivations -/

/-- `Observe`'s derivation at `BagEntry`, presented in receiving order `A, B`. -/
def observe : Received := ⟨Stages.observeEvidence, by
  intro i j lt bound
  change j < 2 at bound
  have : i = 0 ∧ j = 1 := by omega
  obtain ⟨rfl, rfl⟩ := this
  decide +kernel⟩

/-- `Observe` with `Last` to `x` and `First` to `y`, on the pool `First, Last`. -/
def otherTree (word : Word) : Derivations.Tree Pattern :=
  .step ReceivingWords.binary [{Cases.c "Last"}, {Cases.c "First"}] word [] []

theorem other_carries :
    Derivations.carries .hashBag Stages.renamedVal (Finset.range 2) (otherTree [0, 1, 1]) =
      true := by
  rw [otherTree, Derivations.carries_binary]
  refine ⟨{1}, by decide, ?_, by decide, by simp [Derivations.carriesAll]⟩
  simp only [groupWord, positions, Finset.sort_range]
  decide

/-- The only derivation on the pool `First, Last` that receives along the renaming of `Renamed`
has the word `[1,0,1]`; along the other renaming, `[0,1,1]`. -/
theorem images_at_renamed (y : Received) (size : y.1.size = 2)
    (pool : Set.EqOn y.1.val Stages.renamedVal ↑(Finset.range 2)) :
    (Moves Stages.reorder observe y → y.1.tree = Stages.renamedTree [1, 0, 1]) ∧
      (Moves other observe y → y.1.tree = otherTree [0, 1, 1]) := by
  have carried : Derivations.carries .hashBag Stages.renamedVal (Finset.range 2) y.1.tree =
      true := by
    rw [← Derivations.carries_congr .hashBag _ _ _ _ pool, ← size]
    exact y.1.carried
  constructor
  · intro h
    have h' : y.1.tree.erase = (mapMembers Stages.reorder (Stages.observeTree [0, 1, 1])).erase := h
    have erased : (Stages.renamedTree [1, 0, 1]).erase = y.1.tree.erase := by
      rw [h']
      simp only [Stages.observeTree, Stages.renamedTree, mapMembers_step,
        Derivations.Tree.erase_step, List.map_nil, Derivations.Tree.step.injEq, and_true, true_and]
      decide +kernel
    exact (Derivations.carries_unique .hashBag Stages.renamedVal _ _ _ Stages.renamed_distinct
      Stages.renamed_carries carried erased).symm
  · intro h
    have h' : y.1.tree.erase = (mapMembers other (Stages.observeTree [0, 1, 1])).erase := h
    have erased : (otherTree [0, 1, 1]).erase = y.1.tree.erase := by
      rw [h']
      simp only [Stages.observeTree, otherTree, mapMembers_step, Derivations.Tree.erase_step,
        List.map_nil, Derivations.Tree.step.injEq, and_true, true_and]
      decide +kernel
    exact (Derivations.carries_unique .hashBag Stages.renamedVal _ _ _ Stages.renamed_distinct
      other_carries carried erased).symm

/-- **The two routes give different words at the renamed stage**: no derivation on the pool
`First, Last` receives along both. -/
theorem routes_differ (y : Received) (size : y.1.size = 2)
    (pool : Set.EqOn y.1.val Stages.renamedVal ↑(Finset.range 2)) :
    ¬ (Moves Stages.reorder observe y ∧ Moves other observe y) := by
  rintro ⟨first, second⟩
  have one := (images_at_renamed y size pool).1 first
  have two := (images_at_renamed y size pool).2 second
  rw [one, Stages.renamedTree, otherTree, Derivations.Tree.step.injEq] at two
  exact absurd two.2.2.1 (by decide)

/-- The pool `K, K` after the identification. -/
def mergedVal (k : ℕ) : Pattern := [Cases.c "K", Cases.c "K"].getD k absent

/-- `Observe` with `K` to each field. -/
def mergedTree (word : Word) : Derivations.Tree Pattern :=
  .step ReceivingWords.binary [{Cases.c "K"}, {Cases.c "K"}] word [] []

theorem merged_carries (S : Pool) (hS : S = {0} ∨ S = {1}) :
    Derivations.carries .hashBag mergedVal (Finset.range 2)
      (mergedTree (groupWord (Finset.range 2) S)) = true := by
  rw [mergedTree, Derivations.carries_binary]
  refine ⟨S, ?_, rfl, ?_, by simp [Derivations.carriesAll]⟩
  · rcases hS with rfl | rfl <;> decide
  · rcases hS with rfl | rfl <;> decide

/-- The derivation with `x` at position `0`, word `[1,0,1]`. -/
def mergedFirst : Received := ⟨⟨0, 2, mergedVal, mergedTree (groupWord (Finset.range 2) {0}),
  merged_carries {0} (.inl rfl)⟩, by
    intro i j lt bound
    change j < 2 at bound
    have : i = 0 ∧ j = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this
    decide +kernel⟩

/-- The derivation with `x` at position `1`, word `[0,1,1]`. -/
def mergedSecond : Received := ⟨⟨0, 2, mergedVal, mergedTree (groupWord (Finset.range 2) {1}),
  merged_carries {1} (.inr rfl)⟩, by
    intro i j lt bound
    change j < 2 at bound
    have : i = 0 ∧ j = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this
    decide +kernel⟩

theorem merged_words :
    groupWord (Finset.range 2) {0} = [1, 0, 1] ∧ groupWord (Finset.range 2) {1} = [0, 1, 1] := by
  simp only [groupWord, positions, Finset.sort_range]
  decide

theorem merged_moves (y : Received) (hy : y = mergedFirst ∨ y = mergedSecond) :
    Moves (merge ∘ Stages.reorder) observe y := by
  have members : ∀ w : Word, (mergedTree w).erase =
      (mapMembers (merge ∘ Stages.reorder) (Stages.observeTree [0, 1, 1])).erase := by
    intro w
    simp only [mergedTree, Stages.observeTree, mapMembers_step, Derivations.Tree.erase_step,
      List.map_nil, Derivations.Tree.step.injEq, and_true, true_and]
    decide +kernel
  rcases hy with rfl | rfl
  · exact members _
  · exact members _

theorem merged_distinct : targetSteps.ι 1 mergedFirst ≠ targetSteps.ι 1 mergedSecond := by
  intro h
  obtain ⟨k, u, w, e⟩ := (targetSteps.ι_eq_iff mergedFirst mergedSecond).mp h
  have hk : k = 1 := by
    have := leOfHom u
    fin_cases k
    · exact absurd this (by decide)
    · rfl
  subst hk
  change targetStep u mergedFirst = targetStep w mergedSecond at e
  simp only [targetStep, lt_irrefl, ↓reduceIte] at e
  have trees : mergedTree (groupWord (Finset.range 2) {0}) =
      mergedTree (groupWord (Finset.range 2) {1}) := congrArg (fun y : Received => y.1.tree) e
  rw [mergedTree, mergedTree, Derivations.Tree.step.injEq, merged_words.1, merged_words.2] at trees
  exact absurd trees.2.2.1 (by decide)

/-- **One selection, both images.** The ind-morphism represented by both renamings relates the
selection of `Observe` at `BagEntry` to the derivations with the words `[1,0,1]` and `[0,1,1]`
after the identification, which stay distinct. -/
theorem one_selection_to_both :
    LaxRelFunctor.Presentation.Act sourceSteps targetSteps viaReorder.hom
        (sourceSteps.ι 0 observe) (targetSteps.ι 1 mergedFirst) ∧
      LaxRelFunctor.Presentation.Act sourceSteps targetSteps viaReorder.hom
        (sourceSteps.ι 0 observe) (targetSteps.ι 1 mergedSecond) ∧
      LaxRelFunctor.Presentation.Act sourceSteps targetSteps viaOther.hom
        (sourceSteps.ι 0 observe) (targetSteps.ι 1 mergedFirst) ∧
      targetSteps.ι 1 mergedFirst ≠ targetSteps.ι 1 mergedSecond := by
  have leg := LaxRelFunctor.represents_transition (viaReorder.rep 0) toMerged
  refine ⟨⟨0, 1, _, observe, mergedFirst, leg, rfl, rfl, merged_moves _ (.inl rfl)⟩,
    ⟨0, 1, _, observe, mergedSecond, leg, rfl, rfl, merged_moves _ (.inr rfl)⟩, ?_,
    merged_distinct⟩
  rw [← one_morphism]
  exact ⟨0, 1, _, observe, mergedFirst, leg, rfl, rfl, merged_moves _ (.inl rfl)⟩

end Equalized

/-! ## An inclusion-only route -/

namespace Shared

open CollectionSelections.Descent

/-- The two members `Tag(P(A,B))` and `Tag(P(B,A))` of a bag of `BagACURich`. -/
def members : List Pattern :=
  [Cases.tag (Cases.p (Cases.c "A") (Cases.c "B")), Cases.tag (Cases.p (Cases.c "B") (Cases.c "A"))]

/-- Their keys at the packed stage. -/
def memberKey (k : ℕ) : List ℕ := ckey 0 0 (image Cases.bag (members.getD k absent))

/-- **The two members are equal at the packed stage**, and reading the bag as a set places both
at one position. -/
theorem merged_position :
    image Cases.bag (members.getD 0 absent) = image Cases.bag (members.getD 1 absent) ∧
      (placement .hashSet memberKey 2).position 0 = 0 ∧
      (placement .hashSet memberKey 2).position 1 = 0 := by
  decide +kernel

/-- **Their inner derivations read the inner bag differently**: `Root` on `P(A,B)` gives `x` the
member `A`, on `P(B,A)` the member `B`. -/
theorem inner_words :
    ruleWordAt Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "A") (Cases.c "B")) [] =
        some [1, 0, 1] ∧
      ruleWordAt Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) [] =
        some [0, 1, 1] := by
  decide +kernel

/-- The word of each member's inner derivation, `Root` on its pair, computed from the
declarations. -/
def innerWord (k : Fin 2) : Word :=
  (ruleWordAt Cases.bag (Cases.bagRule "Root")
    ([Cases.p (Cases.c "A") (Cases.c "B"), Cases.p (Cases.c "B") (Cases.c "A")].getD k absent)
    []).getD []

/-- The bag stage: two member positions, each with its inner derivation's word. -/
def atBag : Matching (Fin 2) (Fin 2) Word := ⟨Equiv.refl _, innerWord⟩

/-- The two member positions meet at the one position of the set (`merged_position`). -/
def toSet (_ : Fin 2) : Fin 1 := 0

/-- Through the set stage an inner derivation keeps its word: the inner bag is unchanged. -/
def keep (_ : Fin 2) (t u : Word) : Prop := u = t

/-- A later stage that erases the member keeps no inner word. -/
def erase (_ : Fin 1) (_ z : Word) : Prop := z = []

/-- After the erasure. -/
def erased : Matching (Fin 1) (Fin 1) Word := ⟨Equiv.refl _, fun _ => []⟩

/-- **When the set stage passes the members**: exactly when their inner derivations agree; a later
erasure accepts every member on its own. -/
theorem intermediate_iff (w : Fin 2 → Word) :
    (∃ mid : Matching (Fin 1) (Fin 1) Word,
        (⟨Equiv.refl _, w⟩ : Matching (Fin 2) (Fin 2) Word).Transfers toSet toSet keep mid ∧
          mid.Transfers id id erase erased) ↔ w 0 = w 1 := by
  rw [Matching.factor_iff (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)]
  constructor
  · rintro ⟨-, -, joint⟩
    obtain ⟨t, -, both⟩ := joint 0
    exact (both 0 rfl).symm.trans (both 1 rfl)
  · intro same
    refine ⟨fun x y => ?_, fun x => rfl, fun i => ⟨w 0, rfl, fun x _ => ?_⟩⟩
    · exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · fin_cases x
      · rfl
      · exact same

/-- **Inclusion only.** Along the composite every member's inner derivation reaches the erased
stage, while no match at the set stage passes both: its one position keeps one derivation, and the
two inner words, `[1,0,1]` and `[0,1,1]`, differ. -/
theorem erasure_hides :
    atBag.Transfers toSet toSet (fun x e z => ∃ t, keep x e t ∧ erase (toSet x) t z) erased ∧
      ¬ ∃ mid : Matching (Fin 1) (Fin 1) Word,
        atBag.Transfers toSet toSet keep mid ∧ mid.Transfers id id erase erased := by
  constructor
  · intro x
    exact ⟨rfl, atBag.child x, rfl, rfl⟩
  · intro h
    have same := (intermediate_iff innerWord).mp h
    have words : innerWord 0 = [1, 0, 1] ∧ innerWord 1 = [0, 1, 1] := by decide +kernel
    rw [words.1, words.2] at same
    exact absurd same (by decide)

end Shared

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Routes
