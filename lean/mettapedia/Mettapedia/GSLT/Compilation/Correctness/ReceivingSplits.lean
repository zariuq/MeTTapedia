module

public import Mettapedia.CategoryTheory.LaxRelDerivations
public import Mettapedia.GSLT.Compilation.Correctness.CollectionReindexing
public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Receiving collection splits together with their premise derivations

A rule that selects from a collection records a split of its members. An interpretation that
flattens nested collections and removes units lets each member contribute some number of live
occurrences: none, one or several. The split is carried contravariantly, since an occurrence
goes where its member went (`Reindex.Contributions.expand`). Among the splits of the live occurrences,
the carried split is the only one that keeps every disposition (`carried_unique`). The bare
target rule admits others.

Each inference of a derivation carries its own split. A premise's split is carried along the
premise's own contributions. These receiving derivations are an instance of `InferenceAction`
(`splits`) on source-order splits. Its images are unique (`functional`), each inference is
locally cocartesian (`locallyCocartesian`), and the action of ind-morphisms composes exactly
(`act_comp_iff`). Three model derivations show the shape of the evidence:
* a congruence under an interpretation that flattens the nested group, with independent splits
  for the outer group and the premise;
* a group typed with a unit member, which collapses onto the typing of its remaining member while
  the typing of the unit is erased;
* a vector, where the carried split is an initial segment.

The derivations here use source-order splits on hand-written source and target terms; they are
models of the shape of the evidence. The target words of `bag_inP0_cut`, `bag_typed_PBZ_A` and
`vec_typed_PAB_C`, computed from their declarations over sorted pool positions, are in
`ReceivingOrigins.Cases`. In the typed model below the typing of the unit is erased; the target of
`bag_typed_PBZ_A` keeps it: typing `P(B,Z)` binds `y` to the unit, which contributes no member, and
its typing premise remains (`ReceivingOrigins.Cases.typed_inner`). Members with binders are in
`ReceivingBinders`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingSplits

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (InferenceAction)
open Mettapedia.CategoryTheory.InferenceAction (Derivation Receives)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

/-! ## Carrying a split along contributions -/

section Carry

variable {w w' p : Pool} {o o' : ℕ → ℕ} {a b b' : Split} {s : Bool}

theorem split_ext (picked : b.picked = b'.picked) (rest : b.rest = b'.rest) : b = b' := by
  cases b
  cases b'
  cases picked
  cases rest
  rfl

theorem picked_iff (a : Split) (x : ℕ) : x ∈ a.picked ↔ a.action x ≠ 0 := by
  unfold Split.action
  split_ifs <;> simp_all

theorem both_iff (a : Split) (x : ℕ) : x ∈ a.picked ∧ x ∈ a.rest ↔ a.action x = 2 := by
  unfold Split.action
  split_ifs <;> simp_all

/-- Two splits of one pool with the same disposition at every position are equal. -/
theorem eq_of_action (hb : b.covers s p) (hb' : b'.covers s p)
    (same : ∀ x ∈ p, b.action x = b'.action x) : b = b' := by
  have inside (c : Split) (hc : c.covers s p) (x : ℕ) (h : x ∈ c.picked ∨ x ∈ c.rest) :
      x ∈ p := by
    rw [← hc.1]
    exact Finset.mem_union.mpr h
  have picked (c c' : Split) (hc : c.covers s p) (sm : ∀ x ∈ p, c.action x = c'.action x)
      (x : ℕ) (h : x ∈ c.picked) : x ∈ c'.picked := by
    have hx := inside c hc x (Or.inl h)
    rw [picked_iff] at h ⊢
    rwa [← sm x hx]
  have rest (c c' : Split) (hc : c.covers s p) (hc' : c'.covers s p)
      (sm : ∀ x ∈ p, c.action x = c'.action x) (x : ℕ) (h : x ∈ c.rest) : x ∈ c'.rest := by
    have hx := inside c hc x (Or.inr h)
    by_cases hp : x ∈ c.picked
    · have two := (both_iff c x).mp ⟨hp, h⟩
      rw [sm x hx] at two
      exact ((both_iff c' x).mpr two).2
    · have hx' : x ∈ c'.picked ∪ c'.rest := hc'.1 ▸ hx
      rcases Finset.mem_union.mp hx' with h' | h'
      · have back := picked c' c hc' (fun y hy => (sm y hy).symm) x h'
        exact absurd back hp
      · exact h'
  have sm' : ∀ x ∈ p, b'.action x = b.action x := fun x hx => (same x hx).symm
  exact split_ext (Finset.ext fun x => ⟨picked b b' hb same x, picked b' b hb' sm' x⟩)
    (Finset.ext fun x => ⟨rest b b' hb hb' same x, rest b' b hb' hb sm' x⟩)

/-- **The carried split is the only split of the live contributions that keeps the disposition
of every occurrence's member.** -/
theorem carried_unique (ha : a.covers s p) (hb : b.covers s (Reindex.Contributions.over w o p))
    (keeps : ∀ i ∈ w, b.action i = a.action (o i)) : b = Reindex.Contributions.expand w o a :=
  eq_of_action hb (Reindex.Contributions.covers w o ha) fun i hi =>
    (keeps i (Finset.mem_filter.mp hi).1).trans
      (Reindex.Contributions.action a (Finset.mem_filter.mp hi).1).symm

/-- Carrying along two contributions in turn is carrying along their composite. -/
theorem expand_expand (maps : ∀ i ∈ w', o' i ∈ w) (a : Split) :
    Reindex.Contributions.expand w' o' (Reindex.Contributions.expand w o a) =
      Reindex.Contributions.expand w' (o ∘ o') a := by
  have over (g : Pool) : Reindex.Contributions.over w' o' (Reindex.Contributions.over w o g) =
      Reindex.Contributions.over w' (o ∘ o') g := by
    ext i
    simp only [Reindex.Contributions.over, Finset.mem_filter, Function.comp_apply]
    exact ⟨fun ⟨hi, _, h⟩ => ⟨hi, h⟩, fun ⟨hi, h⟩ => ⟨hi, maps i hi, h⟩⟩
  simp only [Reindex.Contributions.expand, over]

end Carry

/-! ## Contributions given by the sizes of their fibres -/

/-- Member `i` contributes `sizes[i]` live occurrences, in order. -/
def originList (sizes : List ℕ) : List ℕ :=
  (List.range sizes.length).flatMap fun i => List.replicate (sizes.getD i 0) i

/-- The member that a live occurrence comes from. -/
def origin (sizes : List ℕ) (k : ℕ) : ℕ := (originList sizes).getD k 0

/-- The live occurrences. -/
def live (sizes : List ℕ) : Pool := Finset.range (originList sizes).length

/-- The split carried from a split of the members. -/
def carried (sizes : List ℕ) (a : Split) : Split :=
  Reindex.Contributions.expand (live sizes) (origin sizes) a

/-- `P(P(B,A),C)`: the inner pair contributes two occurrences, `C` contributes one. -/
theorem nested_left : carried [2, 1] ⟨{0}, {1}⟩ = ⟨{0, 1}, {2}⟩ := by decide

/-- `P(P(B,Z),A)`: the unit is removed, so the inner pair contributes only `B`. -/
theorem unit_inside : carried [1, 1] ⟨{0}, {1}⟩ = ⟨{0}, {1}⟩ := by decide

/-- `P(Z,P(B,A))`: the unit member contributes nothing, so its group is empty. -/
theorem unit_member : carried [0, 2] ⟨{0}, {1}⟩ = ⟨∅, {0, 1}⟩ := by decide

/-- Every picked position precedes every remaining one: the splits a vector can make. -/
def IsPrefix (a : Split) : Prop := ∀ x ∈ a.picked, ∀ y ∈ a.rest, x < y

/-- For a vector the carried split is the initial segment of length two. -/
theorem vector_prefix : IsPrefix (carried [2, 1] ⟨{0}, {1}⟩) ∧
    (carried [2, 1] ⟨{0}, {1}⟩).picked.card = 2 := by
  unfold IsPrefix
  decide

/-- The bare target rule also admits other splits of the same live occurrences: a different
bag split and the vector prefix of length one. -/
theorem bare_splits :
    (⟨{0, 2}, {1}⟩ : Split).covers false (live [2, 1]) ∧
      (⟨{0, 2}, {1}⟩ : Split) ≠ carried [2, 1] ⟨{0}, {1}⟩ ∧
      (⟨{0}, {1, 2}⟩ : Split).covers false (live [2, 1]) ∧
      IsPrefix ⟨{0}, {1, 2}⟩ ∧
      (⟨{0}, {1, 2}⟩ : Split) ≠ carried [2, 1] ⟨{0}, {1}⟩ := by
  unfold Split.covers IsPrefix
  decide

/-! ## Inferences with their own splits -/

/-- The rules of the three examples. -/
inductive Rule
  /-- A congruence at the first member: the premise is a step of that member. -/
  | cut
  /-- `P(x,y) ~> Done`. -/
  | root
  /-- A rewrite with one typing premise. -/
  | flip
  /-- The typing of a pair, one premise per component. -/
  | pair
  /-- The typing of a collection, one premise per member. -/
  | group
  /-- The typing of an atom. -/
  | atom (name : String)
  deriving DecidableEq

@[reducible] def Rule.arity : Rule → ℕ
  | .cut => 1
  | .root => 0
  | .flip => 1
  | .pair => 2
  | .group => 2
  | .atom _ => 0

/-- An inference: its rule, the fibre sizes of the members it selects from, and its split. -/
structure Step where
  rule : Rule
  sizes : List ℕ
  split : Split
  deriving DecidableEq

/-- Interpretation: the members flatten into live occurrences, and the split is carried. -/
def Step.image (a : Step) : Step :=
  ⟨a.rule, List.replicate (originList a.sizes).length 1, carried a.sizes a.split⟩

/-- A typing of a group whose members leave exactly one live occurrence, from member `k`. -/
def Step.Collapses (a : Step) (k : ℕ) : Prop := a.rule = .group ∧ originList a.sizes = [k]

/-- Stage `0` is the source theory; every later stage is the target. -/
def Step.after (i j : ℕ) (a : Step) : Step := if i = 0 ∧ 0 < j then a.image else a

theorem Step.after_rule (i j : ℕ) (a : Step) : (a.after i j).rule = a.rule := by
  unfold Step.after
  split_ifs <;> rfl

theorem Step.after_after {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (a : Step) :
    (a.after i j).after j k = a.after i k := by
  unfold Step.after
  split_ifs <;> first | rfl | omega

/-- An image along `i ≤ j`: the step after interpretation, premises in their order, and no
image for a group that collapses. -/
def Moves (i j : ℕ) (a b : Step) (σ : Fin b.rule.arity → Fin a.rule.arity) : Prop :=
  (∀ k, (σ k).val = k.val) ∧ b = a.after i j ∧
    (i = 0 → 0 < j → ∀ k : Fin a.rule.arity, ¬ a.Collapses k.val)

/-- **Receiving derivations with carried splits**, on the stages `ℕ`. -/
abbrev splits : InferenceAction.{0} ℕ where
  Inference _ := Step
  arity a := a.rule.arity
  Image {i j} _ a b σ := Moves i j a b σ
  Collapse {i j} _ a k := i = 0 ∧ 0 < j ∧ a.Collapses k.val
  image_id a := by
    refine ⟨fun _ => rfl, ?_, fun h h' => absurd h' (by omega)⟩
    unfold Step.after
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  image_comp := by
    intro i j k f g a b z σ τ h h'
    have hij := leOfHom f
    have hjk := leOfHom g
    obtain ⟨hσ, rfl, hb⟩ := h
    obtain ⟨hτ, rfl, hz⟩ := h'
    refine ⟨fun m => by simp [hσ, hτ], Step.after_after hij hjk a, fun h0 hk => ?_⟩
    by_cases hj : 0 < j
    · exact hb h0 hj
    · have j0 : j = 0 := by omega
      have same : a.after i j = a := by
        unfold Step.after
        split_ifs with c
        · exact absurd c.2 hj
        · rfl
      intro m hc
      have lt : m.val < (a.after i j).rule.arity :=
        lt_of_lt_of_eq m.isLt (congrArg Rule.arity (Step.after_rule i j a)).symm
      have moved : (a.after i j).Collapses m.val :=
        ⟨(congrArg Step.rule same).trans hc.1,
          (congrArg (fun s : Step => originList s.sizes) same).trans hc.2⟩
      exact hz j0 hk ⟨m.val, lt⟩ moved
  collapse_after := by
    intro i j k f g a b σ m h hc
    obtain ⟨hσ, rfl, _⟩ := h
    obtain ⟨j0, hk, hm⟩ := hc
    have i0 : i = 0 := by have := leOfHom f; omega
    have same : a.after i j = a := by
      unfold Step.after
      split_ifs with c
      · exact absurd c.2 (by omega)
      · rfl
    refine ⟨i0, hk, ?_, ?_⟩
    · exact (congrArg Step.rule same).symm.trans hm.1
    · rw [hσ m]
      exact (congrArg (fun s : Step => originList s.sizes) same).symm.trans hm.2
  collapse_before := by
    intro i j k f g a m h
    exact ⟨h.1, lt_of_lt_of_le h.2.1 (leOfHom g), h.2.2⟩

/-- Every interpretation step has exactly one image or collapses onto exactly one premise. -/
theorem functional {i j : ℕ} (f : i ⟶ j) : InferenceAction.LocallyFunctional (N := splits) f where
  total a := by
    by_cases c : i = 0 ∧ 0 < j ∧ ∃ m : Fin a.rule.arity, a.Collapses m.val
    · obtain ⟨i0, hj, m, hm⟩ := c
      exact Or.inr ⟨m, i0, hj, hm⟩
    · refine Or.inl ⟨a.after i j, fun k => ⟨k.val, by
          have := k.isLt
          change k.val < (a.after i j).rule.arity at this
          rwa [Step.after_rule] at this⟩, fun _ => rfl, rfl, fun i0 hj m hm => ?_⟩
      exact c ⟨i0, hj, m, hm⟩
  image := by
    intro a b b' σ σ' h h'
    obtain ⟨hσ, rfl, _⟩ := h
    obtain ⟨hσ', rfl, _⟩ := h'
    have : σ = σ' := funext fun k => Fin.ext ((hσ k).trans (hσ' k).symm)
    rw [this]
  collapse := by
    intro a m m' h h'
    have e := h.2.2.2.symm.trans h'.2.2.2
    exact Fin.ext (List.singleton_inj.mp e)
  apart := by
    intro a b σ m h hc
    exact h.2.2 hc.1 hc.2.1 m hc.2.2

/-! ## The three cases -/

/-- The interpretation from the source theory to the target. -/
def interpret : (0 : ℕ) ⟶ 1 := homOfLE (by omega)

def leafStep (name : String) : Step := ⟨.atom name, [], ⟨∅, ∅⟩⟩

def leafAt {c : ℕ} (name : String) : splits.Derivation c := .node (leafStep name) fun k => k.elim0

theorem leaf_after (name : String) : (leafStep name).after 0 1 = leafStep name := by
  have empty : carried [] ⟨∅, ∅⟩ = ⟨∅, ∅⟩ := by decide
  unfold Step.after
  split_ifs with c
  · unfold Step.image leafStep
    rw [empty]
    rfl
  · exact absurd ⟨rfl, by omega⟩ c

theorem leaf_receives (name : String) :
    Receives (N := splits) interpret (leafAt name) (leafAt name) :=
  Or.inl ⟨id, ⟨fun _ => rfl, (leaf_after name).symm, fun _ _ k => k.elim0⟩, fun k => k.elim0⟩

/-! ### A congruence under a flattening interpretation

When the interpretation flattens the nested group, the outer split is `{B,A} | {C}`. The target
of `bag_inP0_cut` flattens; its words over sorted positions, `[1,1,0,1]` and `[0,1,1]`, are
computed from its declarations in `ReceivingOrigins.Cases.cut_words`. -/

/-- The cut congruence on `P(P(B,A),C)`, with the root step of `P(B,A)` as its premise. -/
def cutSource : splits.Derivation 0 :=
  .node ⟨.cut, [2, 1], ⟨{0}, {1}⟩⟩ fun _ => .node ⟨.root, [1, 1], ⟨{0}, {1}⟩⟩ fun k => k.elim0

/-- The receiving derivation: `{B,A} | {C}` outside, `{B} | {A}` in the premise. -/
def cutTarget : splits.Derivation 1 :=
  .node ⟨.cut, [1, 1, 1], ⟨{0, 1}, {2}⟩⟩ fun _ => .node ⟨.root, [1, 1], ⟨{0}, {1}⟩⟩ fun k => k.elim0

/-- The outer selection reused for the premise. -/
def cutOneSelection : splits.Derivation 1 :=
  .node ⟨.cut, [1, 1, 1], ⟨{0, 1}, {2}⟩⟩ fun _ =>
    .node ⟨.root, [1, 1, 1], ⟨{0, 1}, {2}⟩⟩ fun k => k.elim0

theorem cut_receives : Receives (N := splits) interpret cutSource cutTarget :=
  Or.inl ⟨id, ⟨fun _ => rfl, by decide, fun _ _ k h => by
      simp [Step.Collapses] at h⟩, fun _ =>
    Or.inl ⟨id, ⟨fun _ => rfl, by decide, fun _ _ k => k.elim0⟩, fun k => k.elim0⟩⟩

theorem cut_unique (t : splits.Derivation 1) (h : Receives (N := splits) interpret cutSource t) :
    t = cutTarget :=
  InferenceAction.receives_univalent (functional interpret) _ _ _ h cut_receives

/-- **Two selections.** Reusing the outer selection for the premise is not received. -/
theorem cut_one_selection : ¬ Receives (N := splits) interpret cutSource cutOneSelection := by
  intro h
  have e := cut_unique _ h
  unfold cutOneSelection cutTarget at e
  have kids := (Derivation.node.inj e).2
  have premise := congrFun (eq_of_heq kids) 0
  have steps := (Derivation.node.inj premise).1
  exact absurd steps (by decide)

/-! ### A typed group with a unit member

In this model the typing of the unit is erased and the group collapses. The target of
`bag_typed_PBZ_A` keeps the unit's typing premise (`ReceivingOrigins.Cases.typed_inner`); its word
`[0,1,1]` is computed in `ReceivingOrigins.Cases.typed_words`. -/

/-- The typed rewrite on `P(P(B,Z),A)`. Its premise types the pair; the first component is the
group `P(B,Z)`, typed from `B : T` and `Z : T`. -/
def unitSource : splits.Derivation 0 :=
  .node ⟨.flip, [1, 1], ⟨{0}, {1}⟩⟩ fun _ =>
    .node ⟨.pair, [1, 1], ⟨{0}, {1}⟩⟩ ![
      .node ⟨.group, [1, 0], ⟨{0}, {1}⟩⟩ ![leafAt "B", leafAt "Z"],
      leafAt "A"]

/-- The receiving derivation: `{B} | {A}`, and the group collapses onto `B : T`. -/
def unitTarget : splits.Derivation 1 :=
  .node ⟨.flip, [1, 1], ⟨{0}, {1}⟩⟩ fun _ =>
    .node ⟨.pair, [1, 1], ⟨{0}, {1}⟩⟩ ![leafAt "B", leafAt "A"]

theorem unit_receives : Receives (N := splits) interpret unitSource unitTarget := by
  refine Or.inl ⟨id, ⟨fun _ => rfl, by decide, fun _ _ k h => by simp [Step.Collapses] at h⟩,
    fun _ => Or.inl ⟨id, ⟨fun _ => rfl, by decide, fun _ _ k h => by
      simp [Step.Collapses] at h⟩, fun k => ?_⟩⟩
  match k with
  | 0 => exact Or.inr ⟨0, ⟨rfl, by omega, rfl, by decide⟩, leaf_receives "B"⟩
  | 1 => exact leaf_receives "A"

/-- The group step of `P(B,Z)` has no image: it collapses. -/
theorem unit_collapses :
    splits.Collapse interpret (⟨.group, [1, 0], ⟨{0}, {1}⟩⟩ : Step) 0 ∧
      ∀ b σ, ¬ splits.Image interpret (⟨.group, [1, 0], ⟨{0}, {1}⟩⟩ : Step) b σ :=
  ⟨⟨rfl, by omega, rfl, by decide⟩, fun _ _ h => h.2.2 rfl (by omega) 0 ⟨rfl, by decide⟩⟩

/-! ### A vector: the carried prefix

The word of `vec_typed_PAB_C`, `[2,1]`, is computed from its declarations in
`ReceivingOrigins.Cases.typed_words`. -/

def vectorSource : splits.Derivation 0 :=
  .node ⟨.flip, [2, 1], ⟨{0}, {1}⟩⟩ fun _ =>
    .node ⟨.pair, [2, 1], ⟨{0}, {1}⟩⟩ ![
      .node ⟨.group, [1, 1], ⟨{0}, {1}⟩⟩ ![leafAt "A", leafAt "B"],
      leafAt "C"]

/-- The receiving derivation splits after `A, B`, and types the group `A, B` with its own split. -/
def vectorTarget : splits.Derivation 1 :=
  .node ⟨.flip, [1, 1, 1], ⟨{0, 1}, {2}⟩⟩ fun _ =>
    .node ⟨.pair, [1, 1, 1], ⟨{0, 1}, {2}⟩⟩ ![
      .node ⟨.group, [1, 1], ⟨{0}, {1}⟩⟩ ![leafAt "A", leafAt "B"],
      leafAt "C"]

/-- The bare split after `A`. -/
def vectorBare : splits.Derivation 1 :=
  .node ⟨.flip, [1, 1, 1], ⟨{0}, {1, 2}⟩⟩ fun _ =>
    .node ⟨.pair, [1, 1, 1], ⟨{0}, {1, 2}⟩⟩ ![
      .node ⟨.group, [1, 1], ⟨{0}, {1}⟩⟩ ![leafAt "A", leafAt "B"],
      leafAt "C"]

theorem vector_receives : Receives (N := splits) interpret vectorSource vectorTarget := by
  refine Or.inl ⟨id, ⟨fun _ => rfl, by decide, fun _ _ k h => by simp [Step.Collapses] at h⟩,
    fun _ => Or.inl ⟨id, ⟨fun _ => rfl, by decide, fun _ _ k h => by
      simp [Step.Collapses] at h⟩, fun k => ?_⟩⟩
  match k with
  | 0 => exact Or.inl ⟨id, ⟨fun _ => rfl, by decide, fun _ _ m h => by
      have two : (originList [1, 1]).length = 2 := by decide
      have lengths := congrArg List.length h.2
      rw [two] at lengths
      simp at lengths⟩, fun m => by
        match m with
        | 0 => exact leaf_receives "A"
        | 1 => exact leaf_receives "B"⟩
  | 1 => exact leaf_receives "C"

/-- **The bare prefix is not received.** -/
theorem vector_bare : ¬ Receives (N := splits) interpret vectorSource vectorBare := by
  intro h
  have e := InferenceAction.receives_univalent (functional interpret) _ _ _ h vector_receives
  unfold vectorBare vectorTarget at e
  have steps := (Derivation.node.inj e).1
  exact absurd steps (by decide)

/-- Every receiving pair along these interpretations is cocartesian. -/
theorem cocartesian {i j : ℕ} (f : i ⟶ j) (t : splits.Derivation i) (t' : splits.Derivation j)
    (h : Receives (N := splits) f t t') :
    (InferenceAction.derivations splits).Cocartesian f t t' := by
  intro k g z hz
  obtain ⟨y, hy⟩ := InferenceAction.receives_total (functional g).total t'
  have direct := InferenceAction.receives_comp f g t t' y h hy
  have same := InferenceAction.receives_univalent (functional (f ≫ g)) t z y hz direct
  rw [same]
  exact hy

/-! ## Locally cocartesian inferences -/

/-- Every step's image determines its composite images, so the local criteria of
`InferenceAction` apply. -/
theorem locallyCocartesian : InferenceAction.LocallyCocartesian splits where
  image := by
    intro i j k f g a b z σ ρ h h'
    have hij := leOfHom f
    have hjk := leOfHom g
    obtain ⟨hσ, rfl, hb⟩ := h
    obtain ⟨hρ, hz, hz'⟩ := h'
    have arity : z.rule.arity = (a.after i j).rule.arity := by
      rw [hz, Step.after_rule, Step.after_rule]
    have lt (m : Fin z.rule.arity) : m.val < (a.after i j).rule.arity :=
      lt_of_lt_of_eq m.isLt arity
    refine ⟨fun m => ⟨m.val, lt m⟩, ⟨fun _ => rfl, ?_, fun j0 hk m hm => ?_⟩,
      funext fun m => Fin.ext ((hσ _).trans (hρ m).symm)⟩
    · rw [hz, Step.after_after hij hjk]
    · have i0 : i = 0 := by omega
      have same : a.after i j = a := by
        unfold Step.after
        split_ifs with c
        · exact absurd c.2 (by omega)
        · rfl
      have lt' : m.val < a.rule.arity :=
        lt_of_lt_of_eq m.isLt (congrArg Rule.arity (Step.after_rule i j a))
      exact hz' i0 hk ⟨m.val, lt'⟩ ((congrArg (fun s : Step => s.Collapses m.val) same).mp hm)
  collapse := by
    intro i j k f g a b σ m h hc
    have hij := leOfHom f
    obtain ⟨hσ, rfl, hb⟩ := h
    obtain ⟨i0, hk, hm⟩ := hc
    by_cases hj : 0 < j
    · exact absurd hm (hb i0 hj m)
    · have same : a.after i j = a := by
        unfold Step.after
        split_ifs with c
        · exact absurd c.2 hj
        · rfl
      have lt : m.val < (a.after i j).rule.arity := by
        rw [Step.after_rule]
        exact m.isLt
      refine ⟨⟨m.val, lt⟩, ⟨by omega, hk, ?_⟩, Fin.ext (hσ _)⟩
      exact (congrArg (fun s : Step => s.Collapses m.val) same).mpr hm
  no_image := by
    intro i j k f g a m z ρ h h'
    exact h'.2.2 h.1 (lt_of_lt_of_le h.2.1 (leOfHom g)) m h.2.2
  same := by
    intro i j k f g a m m' h h'
    exact Fin.ext (List.singleton_inj.mp (h'.2.2.2.symm.trans h.2.2.2))

/-- The action of ind-morphisms on these derivations composes exactly. -/
theorem act_comp_iff {X Y Z : Mettapedia.CategoryTheory.IndDiagram ℕ}
    (P : (InferenceAction.derivations splits).Presentation X)
    (Q : (InferenceAction.derivations splits).Presentation Y)
    (S : (InferenceAction.derivations splits).Presentation Z)
    {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value} (p : P.Evidence) (r : S.Evidence) :
    Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act P S (f ≫ g) p r ↔
      ∃ q, Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act P Q f p q ∧
        Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act Q S g q r :=
  InferenceAction.act_comp_iff_of_local locallyCocartesian P Q S
    (fun _ _ a _ => (functional a).total) p r

/-- Deterministic transport of these derivations, as a functor on the stages. -/
noncomputable def transport : ℕ ⥤ Type := InferenceAction.transport (N := splits) functional

end Mettapedia.GSLT.Compilation.Correctness.ReceivingSplits
