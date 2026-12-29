module

public import Mettapedia.Machines.BinderImages

/-!
# Binding-aware suspended places

A `Place` is a lazy, binding-aware handle to a term stored behind a pinned
`Backing` (such as an in-memory expression arena, flat node table, or file-offset
store). Closures carry a de Bruijn environment together with the ambient depth
`origin` at which the closure was formed, and open bound variables are injected
as de Bruijn *levels* (`.rigid lvl`).

Because de Bruijn levels are invariant under entering further binders:
* Weakening across arbitrary binder extensions `d ≤ d'` is O(0) on the place
  itself and coincides semantically with lifting at cutoff `0` (`denoteAt_weaken`).
* Entering `k` binders prepends `k` fresh rigids without shifting the existing
  environment (`Place.enterBinders`, `openLayer_denoteAt`).
* Single-binder beta instantiation replaces the freshly entered rigid by a place
  in O(1) (`clos_beta_denote`).
* Layered structural equality (`placeImageMachine`, `eqPlaceAt_iff`) decides
  denotational equality without materializing any term of the target syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places

open Mettapedia.Machines.ImageAgreement
open Mettapedia.Machines.ImageAgreement.Binders

/-! ## 1. Node forms and generic binding syntax -/

/-- One exposed syntax layer: either a de Bruijn variable index or an operator
head with ordered `(binderCount, child)` fields. -/
inductive NodeForm (H A : Type) where
  | bvar (idx : Nat)
  | op (head : H) (fields : List (Nat × A))

namespace NodeForm

variable {H A B C : Type}

/-- Map a function across the children, preserving binder counts. -/
def map (f : A → B) : NodeForm H A → NodeForm H B
  | .bvar i => .bvar i
  | .op h fields => .op h (fields.map fun p => (p.1, f p.2))

/-- Map a binder-count-aware function across the children. -/
def mapWithBinders (f : Nat → A → B) : NodeForm H A → NodeForm H B
  | .bvar i => .bvar i
  | .op h fields => .op h (fields.map fun p => (p.1, f p.1 p.2))

/-- The `(binderCount, child)` fields of a node form (empty for variables). -/
def fields : NodeForm H A → List (Nat × A)
  | .bvar _ => []
  | .op _ fs => fs

/-- Project a node form to an `ImageAgreement.Layer` with binder arities recorded
in the label. -/
def toLayer : NodeForm H A → Layer (Label H) A
  | .bvar i => ⟨.index i, []⟩
  | .op h fs => ⟨.node h (fs.map Prod.fst), fs.map Prod.snd⟩

theorem map_id (nf : NodeForm H A) : nf.map id = nf := by
  cases nf with
  | bvar _ => rfl
  | op h fs =>
    simp only [map, id]
    congr 1
    induction fs with
    | nil => rfl
    | cons p ps ih => cases p; simp [ih]

theorem map_comp (g : B → C) (f : A → B) (nf : NodeForm H A) :
    (nf.map f).map g = nf.map (g ∘ f) := by
  cases nf with
  | bvar _ => rfl
  | op h fs => simp [map, List.map_map, Function.comp_def]

theorem map_eq_mapWithBinders (f : A → B) (nf : NodeForm H A) :
    nf.map f = nf.mapWithBinders (fun _ a => f a) := by
  cases nf <;> rfl

theorem toLayer_children (nf : NodeForm H A) :
    nf.toLayer.children = nf.fields.map Prod.snd := by
  cases nf <;> rfl

theorem toLayer_map (f : A → B) (nf : NodeForm H A) :
    (nf.map f).toLayer = nf.toLayer.read f := by
  cases nf with
  | bvar _ => rfl
  | op h fs =>
    simp [map, toLayer, Layer.read, List.map_map, Function.comp_def]

theorem toLayer_injective : Function.Injective (toLayer (H := H) (A := A)) := by
  intro u v eq
  cases u <;> cases v <;> simp only [toLayer, Layer.mk.injEq, Label.index.injEq,
    Label.node.injEq] at eq
  · rw [eq.1]
  · cases eq.1
  · cases eq.1
  · obtain ⟨⟨rfl, same⟩, children⟩ := eq
    congr 1
    have zip_eq : ∀ xs : List (Nat × A), (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p ps ih => cases p; simp [ih]
    exact (zip_eq _).symm.trans (by rw [same, children, zip_eq])

end NodeForm

/-- Shift a parallel substitution `σ` under `k` binders: `0` is definitionally
the identity on `σ`, while `k + 1` leaves indices `< k + 1` unchanged and lifts
indices `≥ k + 1` by `k + 1`. -/
def upN {T : Type} (lift : Nat → Nat → T → T) (mkVar : Nat → T) :
    Nat → (Nat → T) → Nat → T
  | 0, σ => σ
  | k + 1, σ => fun i => if i < k + 1 then mkVar i else lift 0 (k + 1) (σ (i - (k + 1)))

private theorem mem_le_sum {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have := ih hmem
      omega

private theorem map_attach_eq {α β : Type} (f : α → β) (xs : List α) :
    xs.attach.map (fun x => f x.1) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [List.attach_cons, List.map_map, Function.comp_def, ih]

/-- Abstract de Bruijn binding syntax over operator heads `H` and terms `T`.

The algebra of lifting and parallel substitution (`lift_zero`, `lift_comp`,
`lift_lift_comm`, `subst_congr`, `subst_id`, `lift_subst`, `subst_lift_shift`,
`subst_single_lift`, `subst_comp`) is derived generically from `split_lift`,
`split_subst`, `split_injective`, and `nodes_lt`. -/
structure BindingSyntax (H T : Type) where
  validShape : H → List Nat → Prop
  mkVar : Nat → T
  mkNode : H → List (Nat × T) → T
  split : T → NodeForm H T
  split_injective : Function.Injective split
  split_valid : ∀ t h fs, split t = .op h fs → validShape h (fs.map Prod.fst)
  split_mkVar : ∀ i, split (mkVar i) = .bvar i
  split_mkNode : ∀ h fs, validShape h (fs.map Prod.fst) → split (mkNode h fs) = .op h fs
  nodes : T → Nat
  nodes_lt : ∀ t, (((split t).fields.map Prod.snd).map nodes).sum < nodes t
  lift : Nat → Nat → T → T
  subst : (Nat → T) → T → T
  split_lift : ∀ c n t,
    split (lift c n t) =
      match split t with
      | .bvar i => .bvar (if i < c then i else i + n)
      | .op h fs => .op h (fs.map fun p => (p.1, lift (c + p.1) n p.2))
  split_subst : ∀ σ t,
    split (subst σ t) =
      match split t with
      | .bvar i => split (σ i)
      | .op h fs => .op h (fs.map fun p => (p.1, subst (upN lift mkVar p.1 σ) p.2))

namespace BindingSyntax

variable {H T : Type} (S : BindingSyntax H T)

/-- Shift substitution `σ` under `k` binders. -/
abbrev up (k : Nat) (σ : Nat → T) : Nat → T := upN S.lift S.mkVar k σ

/-- Single-variable substitution replacing index `0` by `a` and lowering all
higher indices by `1`. -/
def singleSubst (a : T) : Nat → T
  | 0 => a
  | i + 1 => S.mkVar i

/-- Instantiate index `0` of `t` with `a`. -/
def inst0 (t a : T) : T := S.subst (S.singleSubst a) t

theorem nodes_pos (t : T) : 0 < S.nodes t :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (S.nodes_lt t)

theorem nodes_child_lt {t : T} {h : H} {fs : List (Nat × T)}
    (hs : S.split t = .op h fs) {kc : Nat × T} (hmem : kc ∈ fs) :
    S.nodes kc.2 < S.nodes t := by
  have hlt := S.nodes_lt t
  rw [hs, NodeForm.fields] at hlt
  have hle : S.nodes kc.2 ≤ ((fs.map Prod.snd).map S.nodes).sum := by
    apply mem_le_sum
    exact List.mem_map.mpr ⟨kc.2, List.mem_map.mpr ⟨kc, hmem, rfl⟩, rfl⟩
  omega

theorem lift_var (c n i : Nat) :
    S.lift c n (S.mkVar i) = S.mkVar (if i < c then i else i + n) := by
  apply S.split_injective
  rw [S.split_lift, S.split_mkVar, S.split_mkVar]

theorem subst_var (σ : Nat → T) (i : Nat) :
    S.subst σ (S.mkVar i) = σ i := by
  apply S.split_injective
  rw [S.split_subst, S.split_mkVar]

theorem lift_node {h : H} {fs : List (Nat × T)}
    (hv : S.validShape h (fs.map Prod.fst)) (c n : Nat) :
    S.lift c n (S.mkNode h fs) =
      S.mkNode h (fs.map fun p => (p.1, S.lift (c + p.1) n p.2)) := by
  apply S.split_injective
  rw [S.split_lift, S.split_mkNode h fs hv, S.split_mkNode]
  simpa [List.map_map, Function.comp_def] using hv

theorem subst_node {h : H} {fs : List (Nat × T)}
    (hv : S.validShape h (fs.map Prod.fst)) (σ : Nat → T) :
    S.subst σ (S.mkNode h fs) =
      S.mkNode h (fs.map fun p => (p.1, S.subst (S.up p.1 σ) p.2)) := by
  apply S.split_injective
  rw [S.split_subst, S.split_mkNode h fs hv, S.split_mkNode]
  simpa [List.map_map, Function.comp_def] using hv

theorem lift_zero (c : Nat) (t : T) : S.lift c 0 t = t := by
  induction hn : S.nodes t using Nat.strongRecOn generalizing t c with
  | ind m ih =>
    apply S.split_injective
    rw [S.split_lift]
    cases hs : S.split t with
    | bvar i =>
      dsimp only
      split <;> simp
    | op h fs =>
      dsimp only
      congr 1
      have hmap : fs.map (fun p => (p.1, S.lift (c + p.1) 0 p.2)) = fs.map id := by
        apply List.map_congr_left
        intro p hp
        have hlt : S.nodes p.2 < m := hn ▸ S.nodes_child_lt hs hp
        simp [ih _ hlt (c + p.1) p.2 rfl]
      rw [hmap, List.map_id]

theorem upN_eq (k : Nat) (σ : Nat → T) (i : Nat) :
    upN S.lift S.mkVar k σ i = if i < k then S.mkVar i else S.lift 0 k (σ (i - k)) := by
  cases k with
  | zero =>
    simp only [upN, Nat.not_lt_zero, ite_false, Nat.sub_zero, S.lift_zero]
  | succ k => rfl

theorem up_eq (k : Nat) (σ : Nat → T) (i : Nat) :
    S.up k σ i = if i < k then S.mkVar i else S.lift 0 k (σ (i - k)) :=
  S.upN_eq k σ i

theorem lift_lift_merge (t : T) (m n c k : Nat) (h1 : c ≤ k) (h2 : k ≤ c + m) :
    S.lift k n (S.lift c m t) = S.lift c (m + n) t := by
  induction hsz : S.nodes t using Nat.strongRecOn generalizing t c k with
  | ind sz ih =>
    apply S.split_injective
    rw [S.split_lift, S.split_lift, S.split_lift]
    cases hs : S.split t with
    | bvar i =>
      dsimp only
      congr 1
      by_cases hi : i < c
      · have : i < k := by omega
        simp [hi, this]
      · have : ¬ i + m < k := by omega
        simp [hi, this]; omega
    | op h fs =>
      dsimp only
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlt : S.nodes p.2 < sz := hsz ▸ S.nodes_child_lt hs hp
      exact Prod.ext rfl (ih _ hlt p.2 (c + p.1) (k + p.1) (by omega) (by omega) rfl)

theorem lift_comp (t : T) (c m n : Nat) :
    S.lift c n (S.lift c m t) = S.lift c (m + n) t :=
  S.lift_lift_merge t m n c c (Nat.le_refl c) (Nat.le_add_right c m)

theorem lift_lift_comm (t : T) (m n j k : Nat) (h : j ≤ k) :
    S.lift (k + m) n (S.lift j m t) = S.lift j m (S.lift k n t) := by
  induction hsz : S.nodes t using Nat.strongRecOn generalizing t j k with
  | ind sz ih =>
    apply S.split_injective
    rw [S.split_lift, S.split_lift, S.split_lift, S.split_lift]
    cases hs : S.split t with
    | bvar i =>
      dsimp only
      congr 1
      by_cases hij : i < j
      · have hik : i < k := by omega
        have hikm : i < k + m := by omega
        simp [hij, hik, hikm]
      · by_cases hik : i < k
        · have : i + m < k + m := by omega
          simp [hij, hik, this]
        · have h3 : ¬ i + m < k + m := by omega
          have h4 : ¬ i + n < j := by omega
          simp [hij, hik, h3, h4]; omega
    | op hd fs =>
      dsimp only
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlt : S.nodes p.2 < sz := hsz ▸ S.nodes_child_lt hs hp
      have hrec := ih _ hlt p.2 (j + p.1) (k + p.1) (by omega) rfl
      rw [show k + p.1 + m = k + m + p.1 by omega] at hrec
      exact Prod.ext rfl hrec

theorem up_congr {k : Nat} {σ τ : Nat → T} (h : ∀ i, σ i = τ i) (i : Nat) :
    S.up k σ i = S.up k τ i := by
  rw [S.up_eq, S.up_eq]
  split
  · rfl
  · rw [h]

theorem subst_congr {σ τ : Nat → T} (h : ∀ i, σ i = τ i) (t : T) :
    S.subst σ t = S.subst τ t := by
  induction hsz : S.nodes t using Nat.strongRecOn generalizing t σ τ with
  | ind sz ih =>
    apply S.split_injective
    rw [S.split_subst, S.split_subst]
    cases hs : S.split t with
    | bvar i =>
      dsimp only
      rw [h]
    | op hd fs =>
      dsimp only
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlt : S.nodes p.2 < sz := hsz ▸ S.nodes_child_lt hs hp
      exact Prod.ext rfl (ih _ hlt (S.up_congr h) p.2 rfl)

theorem up_mkVar (k i : Nat) : S.up k S.mkVar i = S.mkVar i := by
  rw [S.up_eq]
  split
  · rfl
  · rename_i h
    rw [S.lift_var, ite_eq_right (Nat.not_lt_zero _)]
    congr 1
    omega

theorem subst_id (t : T) : S.subst S.mkVar t = t := by
  induction hsz : S.nodes t using Nat.strongRecOn generalizing t with
  | ind sz ih =>
    apply S.split_injective
    rw [S.split_subst]
    cases hs : S.split t with
    | bvar i => exact S.split_mkVar i
    | op hd fs =>
      dsimp only
      congr 1
      have hmap : fs.map (fun p => (p.1, S.subst (S.up p.1 S.mkVar) p.2)) = fs.map id := by
        apply List.map_congr_left
        intro p hp
        have hlt : S.nodes p.2 < sz := hsz ▸ S.nodes_child_lt hs hp
        rw [S.subst_congr (S.up_mkVar p.1), ih _ hlt p.2 rfl]
        rfl
      rw [hmap, List.map_id]

theorem lift_subst_gen {n : Nat} {k : Nat} {σ τ : Nat → T}
    (h : ∀ i, S.lift k n (σ i) = τ i) (t : T) :
    S.lift k n (S.subst σ t) = S.subst τ t := by
  induction hsz : S.nodes t using Nat.strongRecOn generalizing t k σ τ with
  | ind sz ih =>
    apply S.split_injective
    rw [S.split_lift, S.split_subst, S.split_subst]
    cases hs : S.split t with
    | bvar i =>
      dsimp only
      rw [← S.split_lift, h]
    | op hd fs =>
      dsimp only
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlt : S.nodes p.2 < sz := hsz ▸ S.nodes_child_lt hs hp
      refine Prod.ext rfl (ih _ hlt (k := k + p.1) (σ := S.up p.1 σ) (τ := S.up p.1 τ) ?_ p.2 rfl)
      intro i
      rw [S.up_eq, S.up_eq]
      split
      · rename_i hi
        rw [S.lift_var, ite_eq_left (by omega)]
      · rw [S.lift_lift_comm _ p.1 n 0 k (Nat.zero_le k), h]

theorem lift_subst (n : Nat) (σ : Nat → T) (t : T) :
    S.lift 0 n (S.subst σ t) = S.subst (fun i => S.lift 0 n (σ i)) t :=
  S.lift_subst_gen (fun _ => rfl) t

theorem subst_lift_gen {c n : Nat} {σ τ : Nat → T}
    (h : ∀ i, σ (if i < c then i else i + n) = τ i) (t : T) :
    S.subst σ (S.lift c n t) = S.subst τ t := by
  induction hsz : S.nodes t using Nat.strongRecOn generalizing t c σ τ with
  | ind sz ih =>
    apply S.split_injective
    rw [S.split_subst, S.split_lift, S.split_subst]
    cases hs : S.split t with
    | bvar i =>
      dsimp only
      rw [h]
    | op hd fs =>
      dsimp only
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlt : S.nodes p.2 < sz := hsz ▸ S.nodes_child_lt hs hp
      refine Prod.ext rfl (ih _ hlt (c := c + p.1) (σ := S.up p.1 σ) (τ := S.up p.1 τ) ?_ p.2 rfl)
      intro i
      rw [S.up_eq, S.up_eq]
      by_cases hib : i < p.1
      · have hic : i < c + p.1 := by omega
        simp [hib, hic]
      · by_cases hic : i < c + p.1
        · have hsub : i - p.1 < c := by omega
          have heq := h (i - p.1)
          rw [ite_eq_left hsub] at heq
          simp [hib, hic, heq]
        · have hsub : ¬ i - p.1 < c := by omega
          have heq := h (i - p.1)
          rw [ite_eq_right hsub] at heq
          have hin : ¬ i + n < p.1 := by omega
          rw [ite_eq_right hic, ite_eq_right hin, ite_eq_right hib,
            show i + n - p.1 = i - p.1 + n by omega, heq]

theorem subst_lift_shift (n : Nat) (σ : Nat → T) (t : T) :
    S.subst σ (S.lift 0 n t) = S.subst (fun i => σ (i + n)) t :=
  S.subst_lift_gen (fun i => by rw [ite_eq_right (Nat.not_lt_zero i)]) t

theorem subst_single_lift (t a : T) :
    S.inst0 (S.lift 0 1 t) a = t := by
  rw [inst0, S.subst_lift_shift]
  exact (S.subst_congr (fun _ => rfl) t).trans (S.subst_id t)

theorem subst_comp (τ σ : Nat → T) (t : T) :
    S.subst τ (S.subst σ t) = S.subst (fun i => S.subst τ (σ i)) t := by
  induction hsz : S.nodes t using Nat.strongRecOn generalizing t τ σ with
  | ind sz ih =>
    apply S.split_injective
    rw [S.split_subst, S.split_subst, S.split_subst]
    cases hs : S.split t with
    | bvar i =>
      dsimp only
      rw [← S.split_subst]
    | op hd fs =>
      dsimp only
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlt : S.nodes p.2 < sz := hsz ▸ S.nodes_child_lt hs hp
      have hrec := ih _ hlt (S.up p.1 τ) (S.up p.1 σ) p.2 rfl
      refine Prod.ext rfl (hrec.trans (S.subst_congr ?_ p.2))
      intro i
      rw [S.up_eq p.1 σ i, S.upN_eq p.1 (fun j => S.subst τ (σ j)) i]
      split
      · rename_i hi
        rw [S.subst_var, S.up_eq, ite_eq_left hi]
      · rw [S.subst_lift_shift, S.lift_subst]
        apply S.subst_congr
        intro j
        rw [S.up_eq, ite_eq_right (by omega : ¬ j + p.1 < p.1), Nat.add_sub_cancel]

end BindingSyntax

/-! ## 2. Pinned backing stores -/

/-- A pinned backing store `B` with handle type `Node` (memory indices, file
offsets, or direct syntax trees) interpreting handles into syntax `S`. -/
structure Backing {H T : Type} (S : BindingSyntax H T) (B Node : Type) where
  denoteNode : B → Node → T
  inspect : B → Node → NodeForm H Node
  inspect_sound : ∀ b n, (inspect b n).map (denoteNode b) = S.split (denoteNode b n)

/-- Every `BindingSyntax` is its own direct in-memory `Backing`. -/
def Backing.identity {H T : Type} (S : BindingSyntax H T) : Backing S Unit T where
  denoteNode _ t := t
  inspect _ t := S.split t
  inspect_sound _ t := NodeForm.map_id (S.split t)

/-! ## 3. Places, scope well-formedness, and zero-shift binder entry -/

/-- A binding-aware suspended place over node handles `Node` and operator heads `H`.
* `clos node env origin`: a closure of `node` under environment `env` (`env[0]` is
  the newest binder), formed at ambient depth `origin`.
* `rigid lvl`: a de Bruijn level `< d` denoting index `d - 1 - lvl` at depth `d`.
* `app head args`: a strictly 0-binder synthetic node so scope well-formedness is
  monotone in ambient depth `d`. -/
inductive Place (Node H : Type) where
  | clos (node : Node) (env : List (Place Node H)) (origin : Nat)
  | rigid (lvl : Nat)
  | app (head : H) (args : List (Place Node H))

namespace Place

variable {Node H T : Type}

/-- Scope well-formedness of a place at ambient binder depth `d`. -/
def WF (d : Nat) : Place Node H → Prop
  | .rigid lvl => lvl < d
  | .clos _ env origin => origin ≤ d ∧ ∀ q ∈ env, q.WF d
  | .app _ args => ∀ a ∈ args, a.WF d

/-- Shape well-formedness of synthetic `.app` nodes against syntax `S`.
Independent of ambient depth `d`. -/
def WellShaped (S : BindingSyntax H T) : Place Node H → Prop
  | .rigid _ => True
  | .clos _ env _ => ∀ q ∈ env, q.WellShaped S
  | .app head args => S.validShape head (List.replicate args.length 0) ∧
      ∀ a ∈ args, a.WellShaped S

/-- Combined scope and shape validity of a place at depth `d`. -/
def Valid (S : BindingSyntax H T) (d : Nat) (p : Place Node H) : Prop :=
  p.WF d ∧ p.WellShaped S

@[simp] theorem wf_rigid (d lvl : Nat) :
    (Place.rigid (Node := Node) (H := H) lvl).WF d ↔ lvl < d := by
  rw [WF]

@[simp] theorem wf_clos (d origin : Nat) (node : Node) (env : List (Place Node H)) :
    (Place.clos node env origin).WF d ↔ origin ≤ d ∧ ∀ q ∈ env, q.WF d := by
  rw [WF]

@[simp] theorem wf_app (d : Nat) (head : H) (args : List (Place Node H)) :
    (Place.app head args).WF d ↔ ∀ a ∈ args, a.WF d := by
  rw [WF]

@[simp] theorem wellShaped_rigid (S : BindingSyntax H T) (lvl : Nat) :
    (Place.rigid (Node := Node) (H := H) lvl).WellShaped S ↔ True := by
  rw [WellShaped]

@[simp] theorem wellShaped_clos (S : BindingSyntax H T) (node : Node)
    (env : List (Place Node H)) (origin : Nat) :
    (Place.clos node env origin).WellShaped S ↔ ∀ q ∈ env, q.WellShaped S := by
  rw [WellShaped]

@[simp] theorem wellShaped_app (S : BindingSyntax H T) (head : H)
    (args : List (Place Node H)) :
    (Place.app head args).WellShaped S ↔
      S.validShape head (List.replicate args.length 0) ∧ ∀ a ∈ args, a.WellShaped S := by
  rw [WellShaped]

theorem wf_mono {d d' : Nat} (hle : d ≤ d') {p : Place Node H} (h : p.WF d) : p.WF d' := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid lvl =>
      rw [wf_rigid] at h ⊢
      exact Nat.lt_of_lt_of_le h hle
    | clos node env origin =>
      rw [wf_clos] at h ⊢
      refine ⟨Nat.le_trans h.1 hle, fun q hq => ?_⟩
      have hlt : sizeOf q < n := by
        have := List.sizeOf_lt_of_mem hq
        simp only [Place.clos.sizeOf_spec] at hn
        omega
      exact ih _ hlt (h.2 q hq) rfl
    | app head args =>
      rw [wf_app] at h ⊢
      intro a ha
      have hlt : sizeOf a < n := by
        have := List.sizeOf_lt_of_mem ha
        simp only [Place.app.sizeOf_spec] at hn
        omega
      exact ih _ hlt (h a ha) rfl

theorem valid_mono {S : BindingSyntax H T} {d d' : Nat} (hle : d ≤ d')
    {p : Place Node H} (hv : p.Valid S d) : p.Valid S d' :=
  ⟨wf_mono hle hv.1, hv.2⟩

theorem wellShaped_of_unconstrained {S : BindingSyntax H T}
    (huniv : ∀ h bs, S.validShape h bs) (p : Place Node H) : p.WellShaped S := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid _ => rw [wellShaped_rigid]; trivial
    | clos _ env _ =>
      rw [wellShaped_clos]
      intro q hq
      have hlt : sizeOf q < n := by
        have := List.sizeOf_lt_of_mem hq
        simp only [Place.clos.sizeOf_spec] at hn
        omega
      exact ih _ hlt q rfl
    | app h args =>
      rw [wellShaped_app]
      refine ⟨huniv h _, fun a ha => ?_⟩
      have hlt : sizeOf a < n := by
        have := List.sizeOf_lt_of_mem ha
        simp only [Place.app.sizeOf_spec] at hn
        omega
      exact ih _ hlt a rfl

end Place

/-- `k` fresh de Bruijn levels for entering `k` binders from ambient depth `d`,
ordered newest binder first: `[.rigid (d+k-1), ..., .rigid d]`. -/
def freshRigids {Node H : Type} (d : Nat) : Nat → List (Place Node H)
  | 0 => []
  | k + 1 => .rigid (d + k) :: freshRigids d k

theorem freshRigids_length {Node H : Type} (d k : Nat) :
    (freshRigids (Node := Node) (H := H) d k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [freshRigids, ih]

theorem freshRigids_getElem? {Node H : Type} (d k i : Nat) (hi : i < k) :
    (freshRigids (Node := Node) (H := H) d k)[i]? = some (.rigid (d + k - 1 - i)) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp [freshRigids]
    | succ j =>
      simp only [freshRigids, List.getElem?_cons_succ]
      rw [ih j (by omega)]
      congr 2
      omega

theorem freshRigids_mem_wf {Node H : Type} (d k : Nat) :
    ∀ q ∈ freshRigids (Node := Node) (H := H) d k, q.WF (d + k) := by
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | htail
    · rw [Place.wf_rigid]; omega
    · exact Place.wf_mono (by omega) (ih q htail)

theorem freshRigids_mem_wellShaped {Node H T : Type} (S : BindingSyntax H T) (d k : Nat) :
    ∀ q ∈ freshRigids (Node := Node) (H := H) d k, q.WellShaped S := by
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | htail
    · rw [Place.wellShaped_rigid]; trivial
    · exact ih q htail

/-- Enter `k` binders from depth `d` without shifting `env`: prepend `k` fresh
rigid levels to the closure environment. -/
def Place.enterBinders {Node H : Type} (d k : Nat) (c : Node)
    (env : List (Place Node H)) (orig : Nat) : Place Node H :=
  .clos c (freshRigids d k ++ env) orig

theorem Place.enterBinders_wf {Node H : Type} {d k orig : Nat} {c : Node}
    {env : List (Place Node H)} (horig : orig ≤ d) (henv : ∀ q ∈ env, q.WF d) :
    (Place.enterBinders d k c env orig).WF (d + k) := by
  rw [Place.enterBinders, Place.wf_clos]
  refine ⟨by omega, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hf | he
  · exact freshRigids_mem_wf d k q hf
  · exact Place.wf_mono (Nat.le_add_right d k) (henv q he)

theorem Place.enterBinders_wellShaped {Node H T : Type} {S : BindingSyntax H T}
    {d k orig : Nat} {c : Node} {env : List (Place Node H)}
    (hsh : ∀ q ∈ env, q.WellShaped S) :
    (Place.enterBinders d k c env orig).WellShaped S := by
  rw [Place.enterBinders, Place.wellShaped_clos]
  intro q hq
  rcases List.mem_append.mp hq with hf | he
  · exact freshRigids_mem_wellShaped S d k q hf
  · exact hsh q he

/-! ## 4. Denotation and single-layer opening -/

section Semantics

variable {H T B Node : Type} {S : BindingSyntax H T}

/-- Denotation of a `Place` at ambient binder depth `d` into syntax `T`.
Total by `sizeOf p`. -/
def denoteAt (V : Backing S B Node) (b : B) (d : Nat) : Place Node H → T
  | .rigid lvl => S.mkVar (d - 1 - lvl)
  | .clos node env origin =>
    let σ : Nat → T := fun i =>
      if h : i < env.length then
        denoteAt V b d env[i]
      else
        S.mkVar (i - env.length + (d - origin))
    S.subst σ (V.denoteNode b node)
  | .app head args =>
    S.mkNode head (args.attach.map fun ⟨a, _⟩ => (0, denoteAt V b d a))
termination_by p => sizeOf p
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem (List.getElem_mem h)
    simp only [Place.clos.sizeOf_spec]
    omega
  · rename_i hmem
    have hlt := List.sizeOf_lt_of_mem hmem
    simp only [Place.app.sizeOf_spec]
    omega

theorem denoteAt_rigid (V : Backing S B Node) (b : B) (d lvl : Nat) :
    denoteAt V b d (.rigid lvl) = S.mkVar (d - 1 - lvl) := by
  rw [denoteAt]

theorem denoteAt_app (V : Backing S B Node) (b : B) (d : Nat)
    (head : H) (args : List (Place Node H)) :
    denoteAt V b d (.app head args) =
      S.mkNode head (args.map fun a => (0, denoteAt V b d a)) := by
  rw [denoteAt]
  congr 1
  exact map_attach_eq (fun a => (0, denoteAt V b d a)) args

theorem denoteAt_clos (V : Backing S B Node) (b : B) (d : Nat)
    (node : Node) (env : List (Place Node H)) (origin : Nat) :
    denoteAt V b d (.clos node env origin) =
      S.subst
        (fun i =>
          match env[i]? with
          | some q => denoteAt V b d q
          | none => S.mkVar (i - env.length + (d - origin)))
        (V.denoteNode b node) := by
  rw [denoteAt]
  apply S.subst_congr
  intro i
  by_cases h : i < env.length
  · rw [dite_eq_left h, List.getElem?_eq_getElem h]
  · rw [dite_eq_right h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Expose one layer of a `Place` at ambient depth `d` without materializing any
term of `T`. Total by `sizeOf p`. -/
def openLayer (V : Backing S B Node) (b : B) (d : Nat) :
    Place Node H → NodeForm H (Place Node H)
  | .rigid lvl => .bvar (d - 1 - lvl)
  | .app head args => .op head (args.map fun a => (0, a))
  | .clos node env origin =>
    match V.inspect b node with
    | .bvar i =>
      if h : i < env.length then
        openLayer V b d env[i]
      else
        .bvar (i - env.length + (d - origin))
    | .op head fields =>
      .op head (fields.map fun p => (p.1, Place.enterBinders d p.1 p.2 env origin))
termination_by p => sizeOf p
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem h)
  simp only [Place.clos.sizeOf_spec]
  omega

/-- The head operator exposed at the root of `p`, if `p` is not a variable. -/
def Place.head (V : Backing S B Node) (b : B) (d : Nat) (p : Place Node H) : Option H :=
  match openLayer V b d p with
  | .bvar _ => none
  | .op h _ => some h

/-- The `idx`-th child field `(binderCount, childPlace)` of `p`, if in range. -/
def Place.arg (V : Backing S B Node) (b : B) (d : Nat) (p : Place Node H) (idx : Nat) :
    Option (Nat × Place Node H) :=
  (openLayer V b d p).fields[idx]?

/-! ## 5. Core laws: under-binder lift, layer soundness, and beta instantiation -/

/-- **Under-binder lift law (O(0) weakening):** raising ambient depth from `d` to
`d'` lifts the denoted term at cutoff `0` by `d' - d` without touching `env`. -/
theorem denoteAt_weaken (V : Backing S B Node) (b : B) {d d' : Nat} (hle : d ≤ d')
    {p : Place Node H} (hwf : p.WF d) (hsh : p.WellShaped S) :
    denoteAt V b d' p = S.lift 0 (d' - d) (denoteAt V b d p) := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid lvl =>
      rw [Place.wf_rigid] at hwf
      rw [denoteAt_rigid, denoteAt_rigid, S.lift_var, ite_eq_right (Nat.not_lt_zero _)]
      congr 1
      omega
    | app head args =>
      rw [Place.wf_app] at hwf
      rw [Place.wellShaped_app] at hsh
      rw [denoteAt_app, denoteAt_app]
      have hv : S.validShape head ((args.map fun a => (0, denoteAt V b d a)).map Prod.fst) := by
        simpa [List.map_map, Function.comp_def, List.map_const'] using hsh.1
      rw [S.lift_node hv, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      have hlt : sizeOf a < n := by
        have := List.sizeOf_lt_of_mem ha
        simp only [Place.app.sizeOf_spec] at hn
        omega
      exact Prod.ext rfl (ih _ hlt (hwf a ha) (hsh.2 a ha) rfl)
    | clos node env origin =>
      rw [Place.wf_clos] at hwf
      rw [Place.wellShaped_clos] at hsh
      rw [denoteAt_clos, denoteAt_clos, S.lift_subst]
      apply S.subst_congr
      intro i
      cases hi : env[i]? with
      | some q =>
        dsimp only
        have hmem := List.mem_of_getElem? hi
        have hlt : sizeOf q < n := by
          have := List.sizeOf_lt_of_mem hmem
          simp only [Place.clos.sizeOf_spec] at hn
          omega
        exact ih _ hlt (hwf.2 q hmem) (hsh q hmem) rfl
      | none =>
        dsimp only
        rw [S.lift_var, ite_eq_right (Nat.not_lt_zero _)]
        congr 1
        have horig : origin ≤ d := hwf.1
        omega

/-- Opening a well-formed place produces well-formed children at their shifted
binder depths. -/
theorem openLayer_wf (V : Backing S B Node) (b : B) (d : Nat) {p : Place Node H}
    (hwf : p.WF d) :
    ∀ kc ∈ (openLayer V b d p).fields, kc.2.WF (d + kc.1) := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid _ =>
      rw [openLayer, NodeForm.fields]
      intro _ h; cases h
    | app head args =>
      rw [Place.wf_app] at hwf
      rw [openLayer, NodeForm.fields]
      intro kc hkc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hkc
      simpa using hwf a ha
    | clos node env origin =>
      rw [Place.wf_clos] at hwf
      rw [openLayer]
      cases hinsp : V.inspect b node with
      | bvar i =>
        dsimp only
        split
        · rename_i hi
          have hmem := List.getElem_mem hi
          have hlt : sizeOf env[i] < n := by
            have := List.sizeOf_lt_of_mem hmem
            simp only [Place.clos.sizeOf_spec] at hn
            omega
          exact ih _ hlt (hwf.2 env[i] hmem) rfl
        · rw [NodeForm.fields]
          intro _ h; cases h
      | op head fields =>
        rw [NodeForm.fields]
        intro kc hkc
        obtain ⟨fc, _, rfl⟩ := List.mem_map.mp hkc
        exact Place.enterBinders_wf hwf.1 hwf.2

/-- Opening a well-shaped place produces well-shaped children. -/
theorem openLayer_wellShaped (V : Backing S B Node) (b : B) (d : Nat) {p : Place Node H}
    (hsh : p.WellShaped S) :
    ∀ kc ∈ (openLayer V b d p).fields, kc.2.WellShaped S := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid _ =>
      rw [openLayer, NodeForm.fields]
      intro _ h; cases h
    | app head args =>
      rw [Place.wellShaped_app] at hsh
      rw [openLayer, NodeForm.fields]
      intro kc hkc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hkc
      exact hsh.2 a ha
    | clos node env origin =>
      rw [Place.wellShaped_clos] at hsh
      rw [openLayer]
      cases hinsp : V.inspect b node with
      | bvar i =>
        dsimp only
        split
        · rename_i hi
          have hmem := List.getElem_mem hi
          have hlt : sizeOf env[i] < n := by
            have := List.sizeOf_lt_of_mem hmem
            simp only [Place.clos.sizeOf_spec] at hn
            omega
          exact ih _ hlt (hsh env[i] hmem) rfl
        · rw [NodeForm.fields]
          intro _ h; cases h
      | op head fields =>
        rw [NodeForm.fields]
        intro kc hkc
        obtain ⟨fc, _, rfl⟩ := List.mem_map.mp hkc
        exact Place.enterBinders_wellShaped hsh

/-- **Layer soundness:** exposing one layer of `p` at depth `d` agrees exactly
with splitting `denoteAt V b d p`. -/
theorem openLayer_denoteAt (V : Backing S B Node) (b : B) (d : Nat) {p : Place Node H}
    (hwf : p.WF d) (hsh : p.WellShaped S) :
    (openLayer V b d p).mapWithBinders (fun k c => denoteAt V b (d + k) c) =
      S.split (denoteAt V b d p) := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid lvl =>
      rw [openLayer, NodeForm.mapWithBinders, denoteAt_rigid, S.split_mkVar]
    | app head args =>
      rw [Place.wellShaped_app] at hsh
      rw [openLayer, NodeForm.mapWithBinders, denoteAt_app]
      have hv : S.validShape head ((args.map fun a => (0, denoteAt V b d a)).map Prod.fst) := by
        simpa [List.map_map, Function.comp_def, List.map_const'] using hsh.1
      rw [S.split_mkNode head _ hv, List.map_map]
      rfl
    | clos node env origin =>
      rw [Place.wf_clos] at hwf
      rw [Place.wellShaped_clos] at hsh
      rw [openLayer, denoteAt_clos, S.split_subst]
      have hins := V.inspect_sound b node
      cases hV : V.inspect b node with
      | bvar i =>
        rw [hV, NodeForm.map] at hins
        rw [← hins]
        dsimp only
        by_cases hi : i < env.length
        · rw [dite_eq_left hi, List.getElem?_eq_getElem hi]
          have hmem := List.getElem_mem hi
          have hlt : sizeOf env[i] < n := by
            have := List.sizeOf_lt_of_mem hmem
            simp only [Place.clos.sizeOf_spec] at hn
            omega
          exact ih _ hlt (hwf.2 env[i] hmem) (hsh env[i] hmem) rfl
        · rw [dite_eq_right hi, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            NodeForm.mapWithBinders, S.split_mkVar]
      | op head fields =>
        rw [hV, NodeForm.map] at hins
        rw [← hins]
        simp only [NodeForm.mapWithBinders, List.map_map]
        congr 1
        apply List.map_congr_left
        intro fc _
        refine Prod.ext rfl ?_
        dsimp only [Function.comp_def, Place.enterBinders]
        rw [denoteAt_clos]
        apply S.subst_congr
        intro i
        by_cases hik : i < fc.1
        · have hget : (freshRigids (Node := Node) (H := H) d fc.1 ++ env)[i]? =
              some (.rigid (d + fc.1 - 1 - i)) := by
            rw [List.getElem?_append_left (by rw [freshRigids_length]; exact hik)]
            exact freshRigids_getElem? d fc.1 i hik
          rw [hget]
          dsimp only
          rw [denoteAt_rigid, S.upN_eq, ite_eq_left hik]
          congr 1
          omega
        · have hget : (freshRigids (Node := Node) (H := H) d fc.1 ++ env)[i]? = env[i - fc.1]? := by
            rw [List.getElem?_append_right (by rw [freshRigids_length]; omega), freshRigids_length]
          rw [hget, S.upN_eq, ite_eq_right hik]
          cases hq : env[i - fc.1]? with
          | some q =>
            dsimp only
            have hmem := List.mem_of_getElem? hq
            have hwk := denoteAt_weaken V b (Nat.le_add_right d fc.1) (hwf.2 q hmem) (hsh q hmem)
            simpa [Nat.add_sub_cancel_left] using hwk
          | none =>
            dsimp only
            rw [S.lift_var, ite_eq_right (Nat.not_lt_zero _), List.length_append, freshRigids_length]
            congr 1
            have horig : origin ≤ d := hwf.1
            omega

theorem Place.head_sound (V : Backing S B Node) (b : B) (d : Nat) {p : Place Node H}
    (hwf : p.WF d) (hsh : p.WellShaped S) :
    Place.head V b d p =
      match S.split (denoteAt V b d p) with
      | .bvar _ => none
      | .op h _ => some h := by
  rw [Place.head, ← openLayer_denoteAt V b d hwf hsh]
  cases openLayer V b d p <;> rfl

theorem Place.arg_sound (V : Backing S B Node) (b : B) (d : Nat) {p : Place Node H}
    (hwf : p.WF d) (hsh : p.WellShaped S) {idx k : Nat} {c : Place Node H}
    (harg : Place.arg V b d p idx = some (k, c)) :
    c.WF (d + k) ∧ c.WellShaped S ∧
      (S.split (denoteAt V b d p)).fields[idx]? = some (k, denoteAt V b (d + k) c) := by
  have hmem : (k, c) ∈ (openLayer V b d p).fields := List.mem_of_getElem? harg
  refine ⟨openLayer_wf V b d hwf (k, c) hmem, openLayer_wellShaped V b d hsh (k, c) hmem, ?_⟩
  rw [← openLayer_denoteAt V b d hwf hsh]
  cases ho : openLayer V b d p with
  | bvar _ =>
    rw [Place.arg, ho, NodeForm.fields] at harg
    cases harg
  | op head fs =>
    rw [Place.arg, ho, NodeForm.fields] at harg
    simp only [NodeForm.mapWithBinders, NodeForm.fields, List.getElem?_map, harg, Option.map_some]

/-- **Single-binder beta denotation:** instantiating an entered 1-binder closure
(`freshRigids d 1 ++ env = .rigid d :: env`) at argument `a` equals extending the
closure environment in O(1) to `a :: env`. -/
theorem clos_beta_denote (V : Backing S B Node) (b : B) (d : Nat)
    (body : Node) (env : List (Place Node H)) (orig : Nat) (a : Place Node H)
    (horig : orig ≤ d) (henv : ∀ q ∈ env, q.WF d) (hsh : ∀ q ∈ env, q.WellShaped S) :
    S.inst0 (denoteAt V b (d + 1) (Place.enterBinders d 1 body env orig)) (denoteAt V b d a) =
      denoteAt V b d (.clos body (a :: env) orig) := by
  simp only [Place.enterBinders, freshRigids, Nat.add_zero, List.singleton_append,
    BindingSyntax.inst0]
  rw [denoteAt_clos, denoteAt_clos, S.subst_comp]
  apply S.subst_congr
  intro i
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, denoteAt_rigid, Nat.add_sub_cancel, Nat.sub_self,
      S.subst_var, BindingSyntax.singleSubst]
  | succ j =>
    simp only [List.getElem?_cons_succ]
    cases hj : env[j]? with
    | some q =>
      dsimp only
      have hmem := List.mem_of_getElem? hj
      have hwk := denoteAt_weaken V b (Nat.le_succ d) (henv q hmem) (hsh q hmem)
      rw [show Nat.succ d = d + 1 from rfl, Nat.add_sub_cancel_left] at hwk
      rw [hwk]
      exact S.subst_single_lift (denoteAt V b d q) (denoteAt V b d a)
    | none =>
      dsimp only
      simp only [List.length_cons, S.subst_var]
      have hsub : j + 1 - (env.length + 1) + (d + 1 - orig) = (j - env.length + (d - orig)) + 1 := by
        omega
      rw [hsub, BindingSyntax.singleSubst]
      congr 1
      omega

/-! ## 6. Connection to `ImageAgreement.Machine` -/

/-- A bundled scope- and shape-valid place together with its ambient depth. -/
structure WFPlace {H T : Type} (S : BindingSyntax H T) (Node : Type) where
  depth : Nat
  place : Place Node H
  wf : place.WF depth
  shaped : place.WellShaped S

/-- Expose a `WFPlace` as a single `ImageAgreement.Layer` of child `WFPlace`s. -/
def exposeWFPlace (V : Backing S B Node) (b : B) (v : WFPlace S Node) :
    Layer (Label H) (WFPlace S Node) :=
  match h : openLayer V b v.depth v.place with
  | .bvar i => ⟨.index i, []⟩
  | .op head fields =>
    ⟨.node head (fields.map Prod.fst),
      fields.attach.map fun ⟨kc, hmem⟩ =>
        ⟨v.depth + kc.1, kc.2,
          openLayer_wf V b v.depth v.wf kc (by rw [h]; exact hmem),
          openLayer_wellShaped V b v.depth v.shaped kc (by rw [h]; exact hmem)⟩⟩

theorem exposeWFPlace_reveals (V : Backing S B Node) (b : B) (v : WFPlace S Node) :
    (exposeWFPlace V b v).read (fun w => denoteAt V b w.depth w.place) =
      (S.split (denoteAt V b v.depth v.place)).toLayer := by
  rw [← openLayer_denoteAt V b v.depth v.wf v.shaped]
  unfold exposeWFPlace
  split
  · rename_i i h
    rw [h]
    rfl
  · rename_i head fs h
    conv_rhs => rw [h]
    simp only [Layer.read, NodeForm.mapWithBinders, NodeForm.toLayer, List.map_map]
    congr 1
    exact map_attach_eq (fun p : Nat × Place Node H => denoteAt V b (v.depth + p.1) p.2) fs

/-- Connect `Place` directly to `Mettapedia.Machines.ImageAgreement.Machine`, with
a caller-supplied sound shortcut predicate (e.g. handle/pointer equality). -/
def placeImageMachineWith [DecidableEq H] (V : Backing S B Node) (b : B)
    (shared : WFPlace S Node → WFPlace S Node → Bool)
    (shortcut : ∀ x y, shared x y = true →
      denoteAt V b x.depth x.place = denoteAt V b y.depth y.place) :
    Machine T (WFPlace S Node) (Label H) where
  split t := (S.split t).toLayer
  recover := NodeForm.toLayer_injective.comp S.split_injective
  nodes := S.nodes
  size t := by
    rw [NodeForm.toLayer_children]
    exact S.nodes_lt t
  read v := denoteAt V b v.depth v.place
  expose := exposeWFPlace V b
  reveals := exposeWFPlace_reveals V b
  compare := sameLabel (fun a b => decide (a = b))
  labels := label_iff (fun _ _ => decide_eq_true_iff)
  shared := shared
  shortcut := shortcut

/-- Built-in fast shortcut for `placeImageMachine`: matching rigid variables at
equivalent de Bruijn indices skip layer opening. -/
def rigidShortcut (x y : WFPlace S Node) : Bool :=
  match x.place, y.place with
  | .rigid l₁, .rigid l₂ => (x.depth - 1 - l₁) == (y.depth - 1 - l₂)
  | _, _ => false

theorem rigidShortcut_sound (V : Backing S B Node) (b : B) (x y : WFPlace S Node)
    (h : rigidShortcut x y = true) :
    denoteAt V b x.depth x.place = denoteAt V b y.depth y.place := by
  rcases x with ⟨d₁, p₁, _, _⟩
  rcases y with ⟨d₂, p₂, _, _⟩
  cases p₁ <;> cases p₂ <;> simp only [rigidShortcut] at h
  case rigid.rigid =>
    simp only [beq_iff_eq] at h
    rw [denoteAt_rigid, denoteAt_rigid, h]
  all_goals contradiction

/-- Canonical `ImageAgreement.Machine` instance for `Place`s. Automatically
inherits `Machine.sound`, `Machine.bounded`, and `Machine.compareWith_eq`. -/
def placeImageMachine [DecidableEq H] (V : Backing S B Node) (b : B) :
    Machine T (WFPlace S Node) (Label H) :=
  placeImageMachineWith V b rigidShortcut (rigidShortcut_sound V b)

theorem placeImageMachine_sound [DecidableEq H] (V : Backing S B Node) (b : B)
    {limit : Nat} {x y : WFPlace S Node}
    (ok : (placeImageMachine V b).agrees limit x y = true) :
    denoteAt V b x.depth x.place = denoteAt V b y.depth y.place :=
  (placeImageMachine V b).sound ok

theorem placeImageMachine_bounded [DecidableEq H] (V : Backing S B Node) (b : B)
    {limit : Nat} {x y : WFPlace S Node}
    (enough : S.nodes (denoteAt V b x.depth x.place) ≤ limit) :
    (placeImageMachine V b).agrees limit x y = true ↔
      denoteAt V b x.depth x.place = denoteAt V b y.depth y.place :=
  (placeImageMachine V b).bounded enough

/-! ## 7. Total syntactic equality on places without materialization -/

/-- Maximum element of a list of natural numbers (`0` on `[]`). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax_of_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) :
    x ≤ listMax xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [listMax]
    rcases List.mem_cons.mp h with rfl | htail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htail) (Nat.le_max_right _ _)

theorem listMax_append (xs ys : List Nat) :
    listMax (xs ++ ys) = max (listMax xs) (listMax ys) := by
  induction xs with
  | nil => simp [listMax]
  | cons x xs ih => simp [listMax, ih, Nat.max_assoc]

/-- Unfolding height bound of a `Place`. Used solely to justify well-founded
termination of `eqPlaceAt` (completely erased at runtime). -/
def placeHeight (V : Backing S B Node) (b : B) : Place Node H → Nat
  | .rigid _ => 1
  | .app _ args => 1 + listMax (args.attach.map fun ⟨a, _⟩ => placeHeight V b a)
  | .clos node env _ =>
    S.nodes (V.denoteNode b node) +
      max 1 (listMax (env.attach.map fun ⟨q, _⟩ => placeHeight V b q))
termination_by p => sizeOf p
decreasing_by
  · rename_i hmem
    have hlt := List.sizeOf_lt_of_mem hmem
    simp only [Place.app.sizeOf_spec]
    omega
  · rename_i hmem
    have hlt := List.sizeOf_lt_of_mem hmem
    simp only [Place.clos.sizeOf_spec]
    omega

theorem placeHeight_app (V : Backing S B Node) (b : B) (head : H) (args : List (Place Node H)) :
    placeHeight V b (.app head args) = 1 + listMax (args.map (placeHeight V b)) := by
  rw [placeHeight]
  congr 2
  exact map_attach_eq (placeHeight V b) args

theorem placeHeight_clos (V : Backing S B Node) (b : B) (node : Node)
    (env : List (Place Node H)) (origin : Nat) :
    placeHeight V b (.clos node env origin) =
      S.nodes (V.denoteNode b node) + max 1 (listMax (env.map (placeHeight V b))) := by
  rw [placeHeight]
  congr 3
  exact map_attach_eq (placeHeight V b) env

private theorem listMax_freshRigids_le (V : Backing S B Node) (b : B) (d k : Nat) :
    listMax ((freshRigids (Node := Node) (H := H) d k).map (placeHeight V b)) ≤ 1 := by
  induction k with
  | zero => simp [freshRigids, listMax]
  | succ k ih =>
    simp only [freshRigids, List.map_cons, placeHeight, listMax]
    exact Nat.max_le.mpr ⟨Nat.le_refl 1, ih⟩

/-- Every child returned by `openLayer` has strictly smaller `placeHeight`,
unconditionally (even for ill-formed places). -/
theorem openLayer_height_lt (V : Backing S B Node) (b : B) (d : Nat) (p : Place Node H) :
    ∀ kc ∈ (openLayer V b d p).fields, placeHeight V b kc.2 < placeHeight V b p := by
  induction hn : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | rigid _ =>
      rw [openLayer, NodeForm.fields]
      intro _ h; cases h
    | app head args =>
      rw [openLayer, NodeForm.fields, placeHeight_app]
      intro kc hkc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hkc
      have hle : placeHeight V b a ≤ listMax (args.map (placeHeight V b)) :=
        le_listMax_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
      dsimp only
      omega
    | clos node env origin =>
      rw [openLayer]
      cases hV : V.inspect b node with
      | bvar i =>
        dsimp only
        split
        · rename_i hi
          intro kc hkc
          have hmem := List.getElem_mem hi
          have hlt : sizeOf env[i] < n := by
            have := List.sizeOf_lt_of_mem hmem
            simp only [Place.clos.sizeOf_spec] at hn
            omega
          have hrec := ih _ hlt env[i] rfl kc hkc
          have hle : placeHeight V b env[i] ≤ listMax (env.map (placeHeight V b)) :=
            le_listMax_of_mem (List.mem_map.mpr ⟨env[i], hmem, rfl⟩)
          have hpos := S.nodes_pos (V.denoteNode b node)
          rw [placeHeight_clos]
          omega
        · rw [NodeForm.fields]
          intro _ h; cases h
      | op head fields =>
        rw [NodeForm.fields, placeHeight_clos]
        intro kc hkc
        obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hkc
        dsimp only [Place.enterBinders]
        rw [placeHeight_clos, List.map_append, listMax_append]
        have hfr := listMax_freshRigids_le V b d fc.1
        have hmax :
            max 1 (max (listMax ((freshRigids d fc.1).map (placeHeight V b)))
              (listMax (env.map (placeHeight V b)))) =
            max 1 (listMax (env.map (placeHeight V b))) := by
          omega
        rw [hmax]
        have hins := V.inspect_sound b node
        rw [hV, NodeForm.map] at hins
        have hlt : S.nodes (V.denoteNode b fc.2) < S.nodes (V.denoteNode b node) :=
          S.nodes_child_lt hins.symm (List.mem_map.mpr ⟨fc, hfc, rfl⟩)
        omega

/-- Lockstep comparison of `(binderCount, child)` field lists carrying an erased
termination invariant `P`. -/
def eqFieldListP {A : Type} (P : Nat × A → Prop)
    (eqChild : (kc : Nat × A) → P kc → A → Bool) :
    (xs : List (Nat × A)) → (∀ x ∈ xs, P x) → List (Nat × A) → Bool
  | [], _, [] => true
  | (k₁, c₁) :: r₁, h₁, (k₂, c₂) :: r₂ =>
    (k₁ == k₂) && eqChild (k₁, c₁) (h₁ _ List.mem_cons_self) c₂ &&
      eqFieldListP P eqChild r₁ (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) r₂
  | _, _, _ => false

theorem eqFieldListP_iff {A : Type} {P : Nat × A → Prop}
    {eqChild : (kc : Nat × A) → P kc → A → Bool}
    {R : Nat → A → A → Prop}
    (hchild : ∀ kc h c₂, eqChild kc h c₂ = true ↔ R kc.1 kc.2 c₂) :
    ∀ (xs : List (Nat × A)) (hxs : ∀ x ∈ xs, P x) (ys : List (Nat × A)),
      eqFieldListP P eqChild xs hxs ys = true ↔
        List.Forall₂ (fun x y => x.1 = y.1 ∧ R x.1 x.2 y.2) xs ys
  | [], _, [] => by simp [eqFieldListP]
  | [], _, _ :: _ => by simp only [eqFieldListP, Bool.false_eq_true, false_iff]; intro h; cases h
  | _ :: _, _, [] => by simp only [eqFieldListP, Bool.false_eq_true, false_iff]; intro h; cases h
  | (k₁, c₁) :: r₁, h₁, (k₂, c₂) :: r₂ => by
    simp only [eqFieldListP, Bool.and_eq_true, beq_iff_eq, hchild, List.forall₂_cons, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      eqFieldListP_iff hchild r₁ _ r₂

/-- Total syntactic equality on `Place`s without materialization.
Compares exposed layers lazily; terminates unconditionally by `placeHeight`. -/
def eqPlaceAt [DecidableEq H] (V : Backing S B Node) (b : B)
    (d₁ : Nat) (p₁ : Place Node H) (d₂ : Nat) (p₂ : Place Node H) : Bool :=
  match h₁ : openLayer V b d₁ p₁, openLayer V b d₂ p₂ with
  | .bvar i₁, .bvar i₂ => i₁ == i₂
  | .op head₁ fs₁, .op head₂ fs₂ =>
    decide (head₁ = head₂) &&
      eqFieldListP
        (fun kc => placeHeight V b kc.2 < placeHeight V b p₁)
        (fun kc _ c₂ => eqPlaceAt V b (d₁ + kc.1) kc.2 (d₂ + kc.1) c₂)
        fs₁
        (fun kc hmem => openLayer_height_lt V b d₁ p₁ kc (by rw [h₁]; exact hmem))
        fs₂
  | _, _ => false
termination_by placeHeight V b p₁

private theorem list_map_eq_iff_forall₂ {A B : Type} (f g : A → B) :
    ∀ (xs ys : List A),
      xs.map f = ys.map g ↔ List.Forall₂ (fun x y => f x = g y) xs ys
  | [], [] => by simp
  | [], _ :: _ => by simp only [List.map_nil, List.map_cons, reduceCtorEq, false_iff]; intro h; cases h
  | _ :: _, [] => by simp only [List.map_nil, List.map_cons, reduceCtorEq, false_iff]; intro h; cases h
  | x :: xs, y :: ys => by
    simp [list_map_eq_iff_forall₂ f g xs ys]

/-- **Total syntactic equality correctness:** for well-formed, well-shaped places,
`eqPlaceAt` decides denotational equality without ever constructing a term of `T`. -/
theorem eqPlaceAt_iff [DecidableEq H] (V : Backing S B Node) (b : B)
    {d₁ d₂ : Nat} {p₁ p₂ : Place Node H}
    (hwf₁ : p₁.WF d₁) (hsh₁ : p₁.WellShaped S)
    (hwf₂ : p₂.WF d₂) (hsh₂ : p₂.WellShaped S) :
    eqPlaceAt V b d₁ p₁ d₂ p₂ = true ↔ denoteAt V b d₁ p₁ = denoteAt V b d₂ p₂ := by
  induction hht : placeHeight V b p₁ using Nat.strongRecOn generalizing d₁ p₁ d₂ p₂ with
  | ind ht ih =>
    rw [eqPlaceAt]
    have hs₁ := openLayer_denoteAt V b d₁ hwf₁ hsh₁
    have hs₂ := openLayer_denoteAt V b d₂ hwf₂ hsh₂
    have heq : denoteAt V b d₁ p₁ = denoteAt V b d₂ p₂ ↔
        (openLayer V b d₁ p₁).mapWithBinders (fun k c => denoteAt V b (d₁ + k) c) =
        (openLayer V b d₂ p₂).mapWithBinders (fun k c => denoteAt V b (d₂ + k) c) := by
      rw [hs₁, hs₂, S.split_injective.eq_iff]
    rw [heq]
    split
    · rename_i i₁ i₂ hl₁ hl₂
      rw [hl₁, hl₂]
      simp [NodeForm.mapWithBinders]
    · rename_i head₁ fs₁ head₂ fs₂ hl₁ hl₂
      conv_rhs => rw [hl₁, hl₂]
      simp only [Bool.and_eq_true, decide_eq_true_eq, NodeForm.mapWithBinders,
        NodeForm.op.injEq]
      refine and_congr_right fun _ => ?_
      have hwf_fs₁ : ∀ kc ∈ fs₁, kc.2.WF (d₁ + kc.1) := fun kc hmem =>
        openLayer_wf V b d₁ hwf₁ kc (by rw [hl₁]; exact hmem)
      have hsh_fs₁ : ∀ kc ∈ fs₁, kc.2.WellShaped S := fun kc hmem =>
        openLayer_wellShaped V b d₁ hsh₁ kc (by rw [hl₁]; exact hmem)
      have hwf_fs₂ : ∀ kc ∈ fs₂, kc.2.WF (d₂ + kc.1) := fun kc hmem =>
        openLayer_wf V b d₂ hwf₂ kc (by rw [hl₂]; exact hmem)
      have hsh_fs₂ : ∀ kc ∈ fs₂, kc.2.WellShaped S := fun kc hmem =>
        openLayer_wellShaped V b d₂ hsh₂ kc (by rw [hl₂]; exact hmem)
      have hstep :
          eqFieldListP
            (fun kc => placeHeight V b kc.2 < placeHeight V b p₁)
            (fun kc _ c₂ => eqPlaceAt V b (d₁ + kc.1) kc.2 (d₂ + kc.1) c₂)
            fs₁
            (fun kc hmem => openLayer_height_lt V b d₁ p₁ kc (by rw [hl₁]; exact hmem))
            fs₂ = true ↔
          List.Forall₂
            (fun x y => x.1 = y.1 ∧
              (eqPlaceAt V b (d₁ + x.1) x.2 (d₂ + x.1) y.2 = true))
            fs₁ fs₂ :=
        eqFieldListP_iff (R := fun k c₁ c₂ => eqPlaceAt V b (d₁ + k) c₁ (d₂ + k) c₂ = true)
          (fun _ _ _ => Iff.rfl) fs₁ _ fs₂
      rw [hstep, list_map_eq_iff_forall₂]
      have hrel :
          ∀ (xs ys : List (Nat × Place Node H)),
            (∀ x ∈ xs, placeHeight V b x.2 < ht ∧ x.2.WF (d₁ + x.1) ∧ x.2.WellShaped S) →
            (∀ y ∈ ys, y.2.WF (d₂ + y.1) ∧ y.2.WellShaped S) →
            (List.Forall₂ (fun x y => x.1 = y.1 ∧
              eqPlaceAt V b (d₁ + x.1) x.2 (d₂ + x.1) y.2 = true) xs ys ↔
             List.Forall₂ (fun x y =>
              (x.1, denoteAt V b (d₁ + x.1) x.2) = (y.1, denoteAt V b (d₂ + y.1) y.2)) xs ys) := by
        intro xs ys hxs hys
        induction xs generalizing ys with
        | nil =>
          cases ys with
          | nil => simp
          | cons _ _ => constructor <;> (intro h; cases h)
        | cons x xs ihx =>
          cases ys with
          | nil => constructor <;> (intro h; cases h)
          | cons y ys =>
            simp only [List.forall₂_cons]
            refine and_congr ?_ (ihx ys
              (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
              (fun z hz => hys z (List.mem_cons_of_mem _ hz)))
            rw [Prod.mk.injEq]
            refine and_congr_right fun hkeq => ?_
            obtain ⟨hlt, hwx, hsx⟩ := hxs x List.mem_cons_self
            obtain ⟨hwy, hsy⟩ := hys y List.mem_cons_self
            rw [← hkeq] at hwy ⊢
            exact ih _ hlt hwx hsx hwy hsy rfl
      exact hrel fs₁ fs₂
        (fun x hx => ⟨hht ▸ openLayer_height_lt V b d₁ p₁ x (by rw [hl₁]; exact hx),
          hwf_fs₁ x hx, hsh_fs₁ x hx⟩)
        (fun y hy => ⟨hwf_fs₂ y hy, hsh_fs₂ y hy⟩)
    · rename_i hne1 hne2
      cases hl₁ : openLayer V b d₁ p₁ <;> cases hl₂ : openLayer V b d₂ p₂
      · exact False.elim (hne1 _ _ hl₁ hl₂)
      · simp [NodeForm.mapWithBinders]
      · simp [NodeForm.mapWithBinders]
      · exact False.elim (hne2 _ _ _ _ hl₁ hl₂)

end Semantics

/-! ## 8. Concrete positive and negative examples -/

namespace Examples

/-- Minimal untyped lambda calculus terms to exercise binding-aware `Place`s. -/
inductive LamTerm where
  | var (idx : Nat)
  | app (f a : LamTerm)
  | lam (body : LamTerm)
  deriving DecidableEq

/-- Operator heads of `LamTerm`. -/
inductive LamHead where
  | app
  | lam
  deriving DecidableEq

def lamValidShape : LamHead → List Nat → Prop
  | .app, bs => bs = [0, 0]
  | .lam, bs => bs = [1]

def lamSplit : LamTerm → NodeForm LamHead LamTerm
  | .var i => .bvar i
  | .app f a => .op .app [(0, f), (0, a)]
  | .lam b => .op .lam [(1, b)]

def lamMkNode : LamHead → List (Nat × LamTerm) → LamTerm
  | .app, [(0, f), (0, a)] => .app f a
  | .lam, [(1, b)] => .lam b
  | _, _ => .lam (.var 0)

def lamNodes : LamTerm → Nat
  | .var _ => 1
  | .app f a => lamNodes f + lamNodes a + 1
  | .lam b => lamNodes b + 1

def lamLift (c n : Nat) : LamTerm → LamTerm
  | .var i => .var (if i < c then i else i + n)
  | .app f a => .app (lamLift c n f) (lamLift c n a)
  | .lam b => .lam (lamLift (c + 1) n b)

def lamSubst (σ : Nat → LamTerm) : LamTerm → LamTerm
  | .var i => σ i
  | .app f a => .app (lamSubst σ f) (lamSubst σ a)
  | .lam b => .lam (lamSubst (upN lamLift LamTerm.var 1 σ) b)

def lamSyntax : BindingSyntax LamHead LamTerm where
  validShape := lamValidShape
  mkVar := LamTerm.var
  mkNode := lamMkNode
  split := lamSplit
  split_injective := by
    intro x y h
    cases x <;> cases y <;> simp [lamSplit] at h
    · rw [h]
    · rw [h.1, h.2]
    · rw [h]
  split_valid := by
    intro t h fs hs
    cases t <;> simp [lamSplit] at hs
    · obtain ⟨rfl, rfl⟩ := hs; rfl
    · obtain ⟨rfl, rfl⟩ := hs; rfl
  split_mkVar _ := rfl
  split_mkNode := by
    intro h fs hv
    cases h <;> simp [lamValidShape] at hv
    · rcases fs with _ | ⟨⟨k₁, f⟩, _ | ⟨⟨k₂, a⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, b⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
  nodes := lamNodes
  nodes_lt := by
    intro t
    cases t <;> simp [lamSplit, NodeForm.fields, lamNodes]
  lift := lamLift
  subst := lamSubst
  split_lift := by
    intro c n t
    cases t <;> rfl
  split_subst := by
    intro σ t
    cases t <;> rfl

def lamBacking : Backing lamSyntax Unit LamTerm := Backing.identity lamSyntax

/-- **Positive example 1:** two syntactically distinct `Place`s (different node
ASTs, different environments, different origins) denote the exact same open term
`λ. (bvar 0) (bvar 2)` at depth `2`, agree under `eqPlaceAt`, and agree under
`placeImageMachine`. -/
def posPlace1 : Place LamTerm LamHead :=
  .clos (.lam (.app (.var 0) (.var 1))) [.rigid 0] 1

def posPlace2 : Place LamTerm LamHead :=
  .clos (.lam (.app (.var 0) (.var 2))) [] 2

theorem posPlace1_denote :
    denoteAt lamBacking () 2 posPlace1 = .lam (.app (.var 0) (.var 2)) := by
  simp [posPlace1, denoteAt_clos, denoteAt_rigid, lamBacking, Backing.identity,
    lamSyntax, lamSubst, lamLift, upN]

theorem posPlace2_denote :
    denoteAt lamBacking () 2 posPlace2 = .lam (.app (.var 0) (.var 2)) := by
  simp [posPlace2, denoteAt_clos, lamBacking, Backing.identity,
    lamSyntax, lamSubst, lamLift, upN]

theorem posPlace1_wf : posPlace1.WF 2 := by
  rw [posPlace1, Place.wf_clos]
  exact ⟨by omega, fun q hq => by
    simp only [List.mem_singleton] at hq
    subst hq; rw [Place.wf_rigid]; omega⟩

theorem posPlace1_shaped : posPlace1.WellShaped lamSyntax := by
  rw [posPlace1, Place.wellShaped_clos]
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq; rw [Place.wellShaped_rigid]; trivial

theorem posPlace2_wf : posPlace2.WF 2 := by
  rw [posPlace2, Place.wf_clos]
  exact ⟨Nat.le_refl 2, fun _ h => nomatch h⟩

theorem posPlace2_shaped : posPlace2.WellShaped lamSyntax := by
  rw [posPlace2, Place.wellShaped_clos]
  intro _ h; cases h

theorem positive_distinct_places_agree :
    posPlace1 ≠ posPlace2 ∧
    denoteAt lamBacking () 2 posPlace1 = denoteAt lamBacking () 2 posPlace2 ∧
    eqPlaceAt lamBacking () 2 posPlace1 2 posPlace2 = true := by
  have hne : posPlace1 ≠ posPlace2 := by
    intro h
    cases h
  have heq : denoteAt lamBacking () 2 posPlace1 = denoteAt lamBacking () 2 posPlace2 :=
    posPlace1_denote.trans posPlace2_denote.symm
  exact ⟨hne, heq, (eqPlaceAt_iff lamBacking () posPlace1_wf posPlace1_shaped
    posPlace2_wf posPlace2_shaped).mpr heq⟩

/-- **Positive example 2:** bounded `placeImageMachine` trial agrees on the two
distinct places within a budget of `10`. -/
theorem positive_imageMachine_agrees :
    (placeImageMachine lamBacking ()).agrees 10
      ⟨2, posPlace1, posPlace1_wf, posPlace1_shaped⟩
      ⟨2, posPlace2, posPlace2_wf, posPlace2_shaped⟩ = true := by
  have heq : denoteAt lamBacking () 2 posPlace1 = denoteAt lamBacking () 2 posPlace2 :=
    posPlace1_denote.trans posPlace2_denote.symm
  refine (placeImageMachine_bounded lamBacking () (limit := 10) ?_).mpr heq
  rw [posPlace1_denote]
  decide

/-- **Positive example 3:** O(1) beta instantiation via `clos_beta_denote`:
entering `λ x. x y` at depth `1` (where `y = .rigid 0`) and instantiating at
argument `z = .app .app [.rigid 0, .rigid 0]` equals extending the closure env
directly to `z :: [.rigid 0]`. -/
theorem positive_clos_beta_example :
    let body := LamTerm.app (.var 0) (.var 1)
    let arg : Place LamTerm LamHead := .app .app [.rigid 0, .rigid 0]
    lamSyntax.inst0
        (denoteAt lamBacking () 2 (Place.enterBinders 1 1 body [.rigid 0] 1))
        (denoteAt lamBacking () 1 arg) =
      denoteAt lamBacking () 1 (.clos body (arg :: [.rigid 0]) 1) :=
  clos_beta_denote lamBacking () 1 (.app (.var 0) (.var 1)) [.rigid 0] 1
    (.app .app [.rigid 0, .rigid 0]) (Nat.le_refl 1)
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; rw [Place.wf_rigid]; omega)
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; rw [Place.wellShaped_rigid]; trivial)

/-- **Negative example 1:** an ill-formed closure with `origin > d` (`origin = 2`,
`d = 1`) fails `Place.WF 1` and breaks `denoteAt_weaken` when weakened to `d' = 2`. -/
theorem negative_ill_formed_origin_breaks_weaken :
    let p : Place LamTerm LamHead := .clos (.var 0) [] 2
    ¬ p.WF 1 ∧
    denoteAt lamBacking () 2 p ≠
      lamSyntax.lift 0 (2 - 1) (denoteAt lamBacking () 1 p) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Place.wf_clos] at h
    have := h.1
    omega
  · have h1 : denoteAt lamBacking () 2 (.clos (.var 0) [] 2) = .var 0 := by
      simp [denoteAt_clos, lamBacking, Backing.identity, lamSyntax, lamSubst]
    have h2 : lamSyntax.lift 0 (2 - 1) (denoteAt lamBacking () 1 (.clos (.var 0) [] 2)) = .var 1 := by
      simp [denoteAt_clos, lamBacking, Backing.identity, lamSyntax, lamSubst, lamLift]
    rw [h1, h2] at h
    cases h

/-- **Negative example 2:** an ill-formed rigid level (`lvl = 1 ≥ 1 = d`) fails
`Place.WF 1` and breaks `denoteAt_weaken` when weakened to `d' = 2`. -/
theorem negative_ill_formed_rigid_breaks_weaken :
    let p : Place LamTerm LamHead := .rigid 1
    ¬ p.WF 1 ∧
    denoteAt lamBacking () 2 p ≠
      lamSyntax.lift 0 (2 - 1) (denoteAt lamBacking () 1 p) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Place.wf_rigid] at h
    omega
  · have h1 : denoteAt lamBacking () 2 (.rigid 1) = .var 0 := by
      rw [denoteAt_rigid]; rfl
    have h2 : lamSyntax.lift 0 (2 - 1) (denoteAt lamBacking () 1 (.rigid 1)) = .var 1 := by
      rw [denoteAt_rigid]; rfl
    rw [h1, h2] at h
    cases h

/-- **Negative example 3:** `eqPlaceAt` rejects places with distinct denotations. -/
theorem negative_distinct_denotations_rejected :
    eqPlaceAt lamBacking () 2 (.rigid 0) 2 (.rigid 1) = false ∧
    denoteAt lamBacking () 2 (.rigid 0) ≠ denoteAt lamBacking () 2 (.rigid 1) := by
  have h1 : denoteAt lamBacking () 2 (.rigid 0) = .var 1 := by rw [denoteAt_rigid]; rfl
  have h2 : denoteAt lamBacking () 2 (.rigid 1) = .var 0 := by rw [denoteAt_rigid]; rfl
  have hne : denoteAt lamBacking () 2 (.rigid 0) ≠ denoteAt lamBacking () 2 (.rigid 1) := by
    rw [h1, h2]; intro h; cases h
  have hfalse : eqPlaceAt lamBacking () 2 (.rigid 0) 2 (.rigid 1) = false := by
    cases hb : eqPlaceAt lamBacking () 2 (.rigid 0) 2 (.rigid 1) with
    | false => rfl
    | true =>
      exact absurd ((eqPlaceAt_iff lamBacking ()
        (by rw [Place.wf_rigid]; omega) (by rw [Place.wellShaped_rigid]; trivial)
        (by rw [Place.wf_rigid]; omega) (by rw [Place.wellShaped_rigid]; trivial)).mp hb) hne
  exact ⟨hfalse, hne⟩

end Examples

end Mettapedia.Machines.Places
