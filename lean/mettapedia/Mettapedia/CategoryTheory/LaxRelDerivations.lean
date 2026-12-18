module

public import Mettapedia.CategoryTheory.IndLaxRelComparisons

/-!
# Receiving derivations through interpretations that copy, erase and collapse

A derivation is a tree of inferences. An interpretation acts on each inference in one of two
ways.
* It gives an image inference. Each premise of the image names the source premise it comes
  from. A source premise can feed any number of receiving premises, including none. Premises
  are therefore copied or erased.
* It replaces the inference by one of its own premises, as a unit law does.

Both actions can have several admissible results. A receiving derivation applies them at every
inference, and each copy of a premise receives its own image.

* Receiving derivations form a lax functor into relations, by induction on derivations
  (`derivations`).
* Through a given intermediate inference, the composite factors exactly when each intermediate
  premise has one image serving all of its copies (`factor_of_joint`, `joint_of_factor`). A
  premise that the second step erases still needs an image.
* When each inference is locally cocartesian, so is every receiving derivation, whatever is
  copied, erased or collapsed (`cocartesian_of_local`). Every presentation of a diagram is then
  cocartesian, so the action of ind-morphisms composes exactly (`act_comp_iff_of_local`).
* A local factorization whose second step copies nothing, together with local totality, makes
  composition exact (`exact_of_local`).
* Unique local images give a function on derivations: deterministic transport
  (`functional_of_local`).
* Copying a premise whose images are not unique breaks exactness (`Controls.copying_conflict`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory

open _root_.CategoryTheory

universe w v u

/-- How interpretations act on single inferences. -/
structure InferenceAction (C : Type u) [Category.{v} C] where
  /-- The inferences available at each object. -/
  Inference : C → Type w
  /-- The number of premises of an inference. -/
  arity : {c : C} → Inference c → ℕ
  /-- An admissible image inference. Each receiving premise names its source premise. -/
  Image : {c d : C} → (c ⟶ d) → (a : Inference c) → (b : Inference d) →
    (Fin (arity b) → Fin (arity a)) → Prop
  /-- The interpretation replaces the inference by the named premise. -/
  Collapse : {c d : C} → (c ⟶ d) → (a : Inference c) → Fin (arity a) → Prop
  image_id : ∀ {c : C} (a : Inference c), Image (𝟙 c) a a id
  image_comp : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) {a : Inference c} {b : Inference d}
    {z : Inference e} {σ : Fin (arity b) → Fin (arity a)} {τ : Fin (arity z) → Fin (arity b)},
    Image f a b σ → Image g b z τ → Image (f ≫ g) a z (σ ∘ τ)
  collapse_after : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) {a : Inference c} {b : Inference d}
    {σ : Fin (arity b) → Fin (arity a)} {j : Fin (arity b)},
    Image f a b σ → Collapse g b j → Collapse (f ≫ g) a (σ j)
  collapse_before : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) {a : Inference c}
    {i : Fin (arity a)}, Collapse f a i → Collapse (f ≫ g) a i

namespace InferenceAction

variable {C : Type u} [Category.{v} C] (N : InferenceAction.{w} C)

/-- Derivations: finite trees of inferences. -/
inductive Derivation (c : C) : Type w
  | node (a : N.Inference c) (premises : Fin (N.arity a) → Derivation c)

variable {N}

/-- Receiving derivations along an interpretation. An image inference receives the images of
the premises it names. A collapsed inference is received as its premise. Copies of one premise
receive independent images: evidence that must share one choice, such as several uses of one bag
(`ReceivingBundles.bagUses`), is not yet bundled inside derivations. -/
def Receives {c d : C} (f : c ⟶ d) : N.Derivation c → N.Derivation d → Prop
  | .node a ps, .node b qs =>
      (∃ σ : Fin (N.arity b) → Fin (N.arity a),
          N.Image f a b σ ∧ ∀ k, Receives f (ps (σ k)) (qs k)) ∨
        ∃ i, N.Collapse f a i ∧ Receives f (ps i) (.node b qs)

theorem receives_node {c d : C} (f : c ⟶ d) (a : N.Inference c)
    (ps : Fin (N.arity a) → N.Derivation c) (b : N.Inference d)
    (qs : Fin (N.arity b) → N.Derivation d) :
    Receives f (.node a ps) (.node b qs) ↔
      (∃ σ : Fin (N.arity b) → Fin (N.arity a),
          N.Image f a b σ ∧ ∀ k, Receives f (ps (σ k)) (qs k)) ∨
        ∃ i, N.Collapse f a i ∧ Receives f (ps i) (.node b qs) := by
  rw [Receives]

theorem receives_id {c : C} : ∀ t : N.Derivation c, Receives (𝟙 c) t t
  | .node a ps => Or.inl ⟨id, N.image_id a, fun k => receives_id (ps k)⟩

theorem receives_comp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) :
    ∀ (t : N.Derivation c) (t' : N.Derivation d) (t'' : N.Derivation e),
      Receives f t t' → Receives g t' t'' → Receives (f ≫ g) t t''
  | .node a ps, .node b qs, .node z rs, h, k => by
    rcases h with ⟨σ, img, kids⟩ | ⟨i, col, kid⟩
    · rcases k with ⟨τ, img', kids'⟩ | ⟨j, col', kid'⟩
      · exact Or.inl ⟨σ ∘ τ, N.image_comp f g img img', fun m =>
          receives_comp f g (ps (σ (τ m))) (qs (τ m)) (rs m) (kids (τ m)) (kids' m)⟩
      · exact Or.inr ⟨σ j, N.collapse_after f g img col',
          receives_comp f g (ps (σ j)) (qs j) (.node z rs) (kids j) kid'⟩
    · exact Or.inr ⟨i, N.collapse_before f g col,
        receives_comp f g (ps i) (.node b qs) (.node z rs) kid k⟩

/-- **Receiving derivations form a lax functor into relations.** -/
abbrev derivations (N : InferenceAction.{w} C) : LaxRelFunctor.{w} C where
  obj := N.Derivation
  rel f := Receives f
  rel_id _ t := receives_id t
  rel_comp := by
    intro _ _ _ f g x y z h k
    exact receives_comp f g x y z h k

/-! ## Joint images through an intermediate inference -/

/-- **Joint images.** Through an intermediate inference `b`, the composite factors when each
premise of `b` has one image serving all of its copies. A premise of `b` that the second step
erases still needs an image. -/
theorem factor_of_joint {c d e : C} (f : c ⟶ d) (g : d ⟶ e) {a : N.Inference c}
    {ps : Fin (N.arity a) → N.Derivation c} {z : N.Inference e}
    {rs : Fin (N.arity z) → N.Derivation e} (b : N.Inference d)
    (σ : Fin (N.arity b) → Fin (N.arity a)) (τ : Fin (N.arity z) → Fin (N.arity b))
    (hf : N.Image f a b σ) (hg : N.Image g b z τ)
    (joint : ∀ j, ∃ t', Receives f (ps (σ j)) t' ∧ ∀ k, τ k = j → Receives g t' (rs k)) :
    ∃ t', Receives f (.node a ps) t' ∧ Receives g t' (.node z rs) := by
  choose mid first second using joint
  exact ⟨.node b mid, Or.inl ⟨σ, hf, first⟩, Or.inl ⟨τ, hg, fun k => second (τ k) k rfl⟩⟩

/-- An intermediate derivation through image inferences supplies joint images. -/
theorem joint_of_factor {c d e : C} {f : c ⟶ d} {g : d ⟶ e} {a : N.Inference c}
    {ps : Fin (N.arity a) → N.Derivation c} {b : N.Inference d}
    {qs : Fin (N.arity b) → N.Derivation d} {z : N.Inference e}
    {rs : Fin (N.arity z) → N.Derivation e} {σ : Fin (N.arity b) → Fin (N.arity a)}
    {τ : Fin (N.arity z) → Fin (N.arity b)}
    (kids : ∀ j, Receives f (ps (σ j)) (qs j)) (kids' : ∀ k, Receives g (qs (τ k)) (rs k)) :
    ∀ j, ∃ t', Receives f (ps (σ j)) t' ∧ ∀ k, τ k = j → Receives g t' (rs k) := by
  intro j
  refine ⟨qs j, kids j, ?_⟩
  rintro k rfl
  exact kids' k

/-! ## Cocartesian derivations -/

/-- Each image of an inference determines every composite image of it. -/
structure LocallyCocartesian (N : InferenceAction.{w} C) : Prop where
  image : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) {a : N.Inference c} {b : N.Inference d}
    {z : N.Inference e} {σ : Fin (N.arity b) → Fin (N.arity a)}
    {ρ : Fin (N.arity z) → Fin (N.arity a)},
    N.Image f a b σ → N.Image (f ≫ g) a z ρ → ∃ τ, N.Image g b z τ ∧ σ ∘ τ = ρ
  collapse : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) {a : N.Inference c} {b : N.Inference d}
    {σ : Fin (N.arity b) → Fin (N.arity a)} {i : Fin (N.arity a)},
    N.Image f a b σ → N.Collapse (f ≫ g) a i → ∃ j, N.Collapse g b j ∧ σ j = i
  no_image : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) {a : N.Inference c} {i : Fin (N.arity a)}
    {z : N.Inference e} {ρ : Fin (N.arity z) → Fin (N.arity a)},
    N.Collapse f a i → ¬ N.Image (f ≫ g) a z ρ
  same : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) {a : N.Inference c} {i i' : Fin (N.arity a)},
    N.Collapse f a i → N.Collapse (f ≫ g) a i' → i' = i

/-- **Copying, erasure and collapse keep cocartesian evidence.** -/
theorem cocartesian_of_local (h : N.LocallyCocartesian) {c d : C} (f : c ⟶ d) :
    ∀ (t : N.Derivation c) (t' : N.Derivation d), Receives f t t' →
      (derivations N).Cocartesian f t t'
  | .node a ps, .node b qs, r => by
    intro g t'' composite
    change Receives (f ≫ g) (.node a ps) t'' at composite
    change Receives g (.node b qs) t''
    cases t'' with
    | node z rs =>
      rcases r with ⟨σ, img, kids⟩ | ⟨i, col, kid⟩
      · rcases composite with ⟨ρ, img', kids'⟩ | ⟨i, col', kid'⟩
        · obtain ⟨τ, hτ, rfl⟩ := h.image f g img img'
          exact Or.inl ⟨τ, hτ, fun k =>
            cocartesian_of_local h f (ps (σ (τ k))) (qs (τ k)) (kids (τ k)) g (rs k) (kids' k)⟩
        · obtain ⟨j, hj, rfl⟩ := h.collapse f g img col'
          exact Or.inr ⟨j, hj, cocartesian_of_local h f (ps (σ j)) (qs j) (kids j) g _ kid'⟩
      · rcases composite with ⟨ρ, img', _⟩ | ⟨i', col', kid'⟩
        · exact absurd img' (h.no_image f g col)
        · obtain rfl := h.same f g col col'
          exact cocartesian_of_local h f _ (.node b qs) kid g _ kid'

/-! ## Exactness from single inferences -/

/-- Some image of every inference. -/
def LocallyTotal {c d : C} (f : c ⟶ d) : Prop :=
  ∀ a : N.Inference c, (∃ (b : N.Inference d) (σ : Fin (N.arity b) → Fin (N.arity a)),
    N.Image f a b σ) ∨ ∃ i, N.Collapse f a i

theorem receives_total {c d : C} {f : c ⟶ d} (total : LocallyTotal (N := N) f) :
    ∀ t : N.Derivation c, ∃ t', Receives f t t'
  | .node a ps => by
    have kids := fun i => receives_total total (ps i)
    choose img hi using kids
    rcases total a with ⟨b, σ, hb⟩ | ⟨i, hc⟩
    · exact ⟨.node b fun k => img (σ k), Or.inl ⟨σ, hb, fun k => hi (σ k)⟩⟩
    · cases h : img i with
      | node b' qs' => exact ⟨.node b' qs', Or.inr ⟨i, hc, h ▸ hi i⟩⟩

section Ind

variable {M : InferenceAction.{v} C}

/-- Every presentation of a diagram of derivations is cocartesian when each inference is. -/
theorem presentation_cocartesian (h : M.LocallyCocartesian) {X : IndDiagram C}
    (P : (derivations M).Presentation X) : P.Cocartesian :=
  fun u x => cocartesian_of_local h _ x _ (P.rel_step u x)

/-- With locally cocartesian inferences, and legs of the first ind-morphism along which every
inference has an image, the action of ind-morphisms on derivations composes exactly. -/
theorem act_comp_iff_of_local (h : M.LocallyCocartesian) {X Y Z : IndDiagram C}
    (P : (derivations M).Presentation X) (Q : (derivations M).Presentation Y)
    (S : (derivations M).Presentation Z) {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    (legs : ∀ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j),
      IndDiagram.Represents f i j a → LocallyTotal (N := M) a)
    (p : P.Evidence) (r : S.Evidence) :
    LaxRelFunctor.Presentation.Act P S (f ≫ g) p r ↔
      ∃ q, LaxRelFunctor.Presentation.Act P Q f p q ∧
        LaxRelFunctor.Presentation.Act Q S g q r :=
  P.act_comp_iff_of_cocartesian_legs Q S (presentation_cocartesian h P)
    (presentation_cocartesian h Q)
    (fun i j a ha x => by
      obtain ⟨y, hy⟩ := receives_total (legs i j a ha) x
      exact ⟨y, hy, cocartesian_of_local h a x y hy⟩) p r

end Ind

/-- Each composite image factors through an image whose second step copies nothing, and
each composite collapse comes from one of the two steps. -/
structure LocallyExact {c d e : C} (f : c ⟶ d) (g : d ⟶ e) : Prop where
  image : ∀ {a : N.Inference c} {z : N.Inference e} {ρ : Fin (N.arity z) → Fin (N.arity a)},
    N.Image (f ≫ g) a z ρ → ∃ (b : N.Inference d) (σ : Fin (N.arity b) → Fin (N.arity a))
      (τ : Fin (N.arity z) → Fin (N.arity b)),
        N.Image f a b σ ∧ N.Image g b z τ ∧ σ ∘ τ = ρ ∧ Function.Injective τ
  collapse : ∀ {a : N.Inference c} {i : Fin (N.arity a)}, N.Collapse (f ≫ g) a i →
    N.Collapse f a i ∨ ∃ (b : N.Inference d) (σ : Fin (N.arity b) → Fin (N.arity a))
      (j : Fin (N.arity b)), N.Image f a b σ ∧ N.Collapse g b j ∧ σ j = i
  total : LocallyTotal (N := N) f

/-- **Exactness from single inferences.** -/
theorem exact_of_local {c d e : C} {f : c ⟶ d} {g : d ⟶ e} (h : LocallyExact (N := N) f g) :
    ∀ (t : N.Derivation c) (t'' : N.Derivation e), Receives (f ≫ g) t t'' →
      ∃ t', Receives f t t' ∧ Receives g t' t''
  | .node a ps, .node z rs, r => by
    have other := fun i => receives_total h.total (ps i)
    choose spare hspare using other
    rcases r with ⟨ρ, img, kids⟩ | ⟨i, col, kid⟩
    · obtain ⟨b, σ, τ, hf, hg, rfl, inj⟩ := h.image img
      have mid := fun k => exact_of_local h (ps (σ (τ k))) (rs k) (kids k)
      choose m hm using mid
      let qs : Fin (N.arity b) → N.Derivation d := Function.extend τ m fun j => spare (σ j)
      have at_image (k : Fin (N.arity z)) : qs (τ k) = m k := inj.extend_apply m _ k
      refine ⟨.node b qs, Or.inl ⟨σ, hf, fun j => ?_⟩, Or.inl ⟨τ, hg, fun k => ?_⟩⟩
      · by_cases hj : ∃ k, τ k = j
        · obtain ⟨k, rfl⟩ := hj
          rw [at_image]
          exact (hm k).1
        · have outside : qs j = spare (σ j) := Function.extend_apply' _ _ _ hj
          rw [outside]
          exact hspare (σ j)
      · rw [at_image]
        exact (hm k).2
    · rcases h.collapse col with col' | ⟨b, σ, j, hf, hg, rfl⟩
      · obtain ⟨t', h₁, h₂⟩ := exact_of_local h (ps i) (.node z rs) kid
        cases t' with
        | node b' qs' => exact ⟨.node b' qs', Or.inr ⟨i, col', h₁⟩, h₂⟩
      · obtain ⟨t', h₁, h₂⟩ := exact_of_local h (ps (σ j)) (.node z rs) kid
        let qs : Fin (N.arity b) → N.Derivation d := Function.update (fun j => spare (σ j)) j t'
        refine ⟨.node b qs, Or.inl ⟨σ, hf, fun j' => ?_⟩, Or.inr ⟨j, hg, ?_⟩⟩
        · by_cases hj : j' = j
          · subst hj
            have here : qs j' = t' := Function.update_self _ _ _
            rw [here]
            exact h₁
          · have away : qs j' = spare (σ j') := Function.update_of_ne hj _ _
            rw [away]
            exact hspare (σ j')
        · have here : qs j = t' := Function.update_self _ _ _
          rw [here]
          exact h₂

/-! ## Deterministic transport -/

/-- Every inference has exactly one image together with its premise origins, or collapses to
exactly one premise, and never both. -/
structure LocallyFunctional {c d : C} (f : c ⟶ d) : Prop where
  total : LocallyTotal (N := N) f
  image : ∀ {a : N.Inference c} {b b' : N.Inference d} {σ : Fin (N.arity b) → Fin (N.arity a)}
    {σ' : Fin (N.arity b') → Fin (N.arity a)}, N.Image f a b σ → N.Image f a b' σ' →
      (⟨b, σ⟩ : Σ b : N.Inference d, Fin (N.arity b) → Fin (N.arity a)) = ⟨b', σ'⟩
  collapse : ∀ {a : N.Inference c} {i i' : Fin (N.arity a)},
    N.Collapse f a i → N.Collapse f a i' → i = i'
  apart : ∀ {a : N.Inference c} {b : N.Inference d} {σ : Fin (N.arity b) → Fin (N.arity a)}
    {i : Fin (N.arity a)}, N.Image f a b σ → ¬ N.Collapse f a i

theorem receives_univalent {c d : C} {f : c ⟶ d} (h : LocallyFunctional (N := N) f) :
    ∀ (t : N.Derivation c) (t₁ t₂ : N.Derivation d), Receives f t t₁ → Receives f t t₂ → t₁ = t₂
  | .node a ps, .node b qs, .node b' qs', r, r' => by
    rcases r with ⟨σ, hb, kids⟩ | ⟨i, hc, kid⟩
    · rcases r' with ⟨σ', hb', kids'⟩ | ⟨i', hc', _⟩
      · have e := h.image hb hb'
        cases e
        exact congrArg (Derivation.node b) (funext fun k =>
          receives_univalent h (ps (σ k)) (qs k) (qs' k) (kids k) (kids' k))
      · exact absurd hc' (h.apart hb)
    · rcases r' with ⟨σ', hb', _⟩ | ⟨i', hc', kid'⟩
      · exact absurd hc (h.apart hb')
      · obtain rfl := h.collapse hc hc'
        exact receives_univalent h (ps i) _ _ kid kid'

/-- **Deterministic transport.** Unique local images make the receiving relation the graph of a
function on derivations. -/
theorem functional_of_local (h : ∀ {c d : C} (f : c ⟶ d), LocallyFunctional (N := N) f)
    {c d : C} (f : c ⟶ d) (t : N.Derivation c) : ∃! t', (derivations N).rel f t t' := by
  obtain ⟨t', ht'⟩ := receives_total (h f).total t
  exact ⟨t', ht', fun t₂ h₂ => receives_univalent (h f) t t₂ t' h₂ ht'⟩

/-- The deterministic transport of derivations, as a functor. -/
noncomputable def transport (h : ∀ {c d : C} (f : c ⟶ d), LocallyFunctional (N := N) f) :
    C ⥤ Type w :=
  (derivations N).toFunctor (functional_of_local h)

end InferenceAction

/-! ## Copying a premise with two images -/

namespace InferenceAction.Controls

/-- Leaves with a label, one unary and one binary inference. -/
inductive Kind
  | leaf (label : Bool)
  | unary
  | binary

@[reducible] def Kind.arity : Kind → ℕ
  | .leaf _ => 0
  | .unary => 1
  | .binary => 2

/-- Labels can change only when leaving stage `0`. A unary inference can be copied into a binary
one when moving from a stage below `2` to a stage from `2` on. -/
def Kind.Image (i j : ℕ) : (a b : Kind) → (Fin b.arity → Fin a.arity) → Prop
  | .leaf l, .leaf l', _ => i = 0 ∨ l = l'
  | .unary, .unary, _ => True
  | .unary, .binary, _ => i < 2 ∧ 2 ≤ j
  | .binary, .binary, σ => σ = id
  | _, _, _ => False

/-- The inference action on the stages `ℕ`. -/
abbrev copying : InferenceAction.{0} ℕ where
  Inference _ := Kind
  arity a := a.arity
  Image {i j} _ a b σ := Kind.Image i j a b σ
  Collapse _ _ _ := False
  image_id a := by
    cases a with
    | leaf l => exact Or.inr rfl
    | unary => trivial
    | binary => rfl
  image_comp := by
    intro i j k f g a b z σ τ h h'
    have hij := leOfHom f
    have hjk := leOfHom g
    cases a <;> cases b <;> cases z <;> simp only [Kind.Image] at h h' ⊢
    · rcases h with h | h
      · exact Or.inl h
      · rcases h' with h' | h'
        · exact Or.inl (by omega)
        · exact Or.inr (h.trans h')
    · exact ⟨lt_of_le_of_lt hij h'.1, h'.2⟩
    · exact ⟨h.1, h.2.trans hjk⟩
    · subst h h'
      rfl
  collapse_after := by
    intro _ _ _ _ _ _ _ _ _ _ h
    exact h.elim
  collapse_before := by
    intro _ _ _ _ _ _ _ h
    exact h.elim

def leaf {c : ℕ} (l : Bool) : copying.Derivation c := .node (Kind.leaf l) fun k => k.elim0

def source : copying.Derivation 0 := .node Kind.unary fun _ => leaf true

/-- Two copies with different labels. -/
def split : copying.Derivation 2 := .node Kind.binary fun k => leaf (decide (k.val = 0))

def first : (0 : ℕ) ⟶ 1 := homOfLE (by omega)

def second : (1 : ℕ) ⟶ 2 := homOfLE (by omega)

theorem receives_leaf {i j : ℕ} (f : i ⟶ j) (l l' : Bool) :
    Receives (N := copying) f (leaf l) (leaf l') ↔ i = 0 ∨ l = l' := by
  constructor
  · rintro (⟨_, h, _⟩ | ⟨k, _, _⟩)
    · exact h
    · exact k.elim0
  · intro h
    exact Or.inl ⟨fun k => k.elim0, h, fun k => k.elim0⟩

/-- Only a leaf is received as a leaf along `second`. -/
theorem leaf_of_receives (a : Kind) (ps : Fin a.arity → copying.Derivation 1) (l : Bool)
    (h : Receives (N := copying) second (.node a ps) (leaf l)) :
    ∃ l', Derivation.node (N := copying) a ps = leaf l' := by
  cases a with
  | leaf l' => exact ⟨l', congrArg (Derivation.node _) (funext fun k => k.elim0)⟩
  | unary =>
    rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact h.elim
    · exact h.elim
  | binary =>
    rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact h.elim
    · exact h.elim

/-- **Copying needs a joint image.** The composite copies the premise and labels the two copies
differently. Every intermediate derivation has one premise, which the second step copies with
its label. -/
theorem copying_conflict :
    (derivations copying).rel (first ≫ second) source split ∧
      ¬ ∃ t, (derivations copying).rel first source t ∧ (derivations copying).rel second t split := by
  refine ⟨Or.inl ⟨fun _ => 0, ⟨by omega, le_rfl⟩, fun k => ?_⟩, ?_⟩
  · exact (receives_leaf _ _ _).mpr (Or.inl rfl)
  · rintro ⟨⟨b, qs⟩, h₁, h₂⟩
    rcases h₁ with ⟨σ, hb, _⟩ | ⟨i, hc, _⟩
    · cases b with
      | leaf l => exact hb.elim
      | binary => exact absurd hb.2 (by omega)
      | unary =>
        rcases h₂ with ⟨τ, _, kids⟩ | ⟨j, hc, _⟩
        · have same : τ 1 = τ 0 := Subsingleton.elim _ _
          have yes : Receives second (qs (τ 0)) (leaf true) := kids 0
          have no : Receives second (qs (τ 0)) (leaf false) := same ▸ kids 1
          generalize qs (τ 0) = t at yes no
          obtain ⟨a, ps⟩ := t
          obtain ⟨l, e⟩ := leaf_of_receives a ps true yes
          rw [e] at yes no
          rcases (receives_leaf second l true).mp yes with y | y
          · exact absurd y (by omega)
          rcases (receives_leaf second l false).mp no with n | n
          · exact absurd n (by omega)
          exact absurd (y.symm.trans n) (by decide)
        · exact hc.elim
    · exact hc.elim

end InferenceAction.Controls

end Mettapedia.CategoryTheory
