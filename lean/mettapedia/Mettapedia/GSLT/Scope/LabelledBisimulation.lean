module

public import Mettapedia.GSLT.Scope.InteractionStructures
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# The coarsest memory of a labelled system is its bisimilarity quotient

A labelled system offers labels in each state, accepts responses to each
offered label, and moves to a next state (`Labelled`): a labelled transition
system whose transitions are command–response pairs, presenting an interaction
structure.  An abstraction function keeps the stated observations when the
observation of the state, the offered labels and the accepted responses factor
through it, and states with equal abstraction reach states with equal
abstraction by the same labels (`KeepsObservables`).

* **Bisimilarity is the coarsest abstraction keeping the observations** (Park
  1981; Milner 1989; for coalgebras, Rutten 2000).
  - Bisimilarity for the stated observations is a bisimulation and an
    equivalence (`bisimilar_isBisimulation`, `bisimilar_equivalence`).
  - The kernel of every abstraction that keeps the observations is a
    bisimulation (`kernel_isBisimulation`), so states with equal abstraction
    are bisimilar (`kernel_le_bisimilar`).
  - The quotient by bisimilarity itself keeps the observations
    (`quotient_keeps`).
  - It is terminal among surjective abstractions that keep the observations:
    each factors through it by a unique map (`factors_through_bisimilarity`).
* **Morphisms of labelled systems** (functional bisimulations, `Morphism`)
  preserve and reflect bisimilarity (`Morphism.bisimilar_iff`, from
  `Morphism.image` and `Morphism.preimage`), so they induce injective maps of
  observational quotients (`Morphism.quotient_injective`).
* **The observational quotient is the reflection into simple systems.** It is
  itself a labelled system (`quotientSystem`), taking classes is a morphism onto
  it (`quotient_morphism`), it is simple: bisimilar classes are equal
  (`quotient_simple`), and every morphism into a simple system factors through it
  by a unique map, which is a morphism (`Morphism.factors_through_quotient`).
* **Comparing two presentations.** Side by side as alternatives
  (`Labelled.disjoint`), a state of one presentation and a state of the other
  can be bisimilar (`CrossBisimilar`); a morphism relates each state to its
  image (`Morphism.crossBisimilar`). When every state of each presentation is
  matched in the other (`PresentationsEquivalent`, given for instance by a
  surjective morphism, `Morphism.presentationsEquivalent`), matching is a
  bijection of observational quotients
  (`PresentationsEquivalent.quotients`): the two present the same language.
  Cross-bisimilarity is identification by a cospan of morphisms
  (`crossBisimilar_iff_cospan`, from `Morphism.comp` and `Morphism.copair`).
* **Exact memories compose over independent state.** Side by side, with each
  label acting on its own component (`Labelled.parallel`), composite states are
  bisimilar exactly when their components are (`parallel_bisimilar_iff`).
* **On one shared state, separately computed memories compose exactly when the
  features respect each other's memory.** With the labels of both acting on one
  state (`Labelled.sum`), the joint memory is always at least as fine as each
  separate one (`sum_bisimilar_both`), and it is their intersection if and only
  if each feature's steps preserve the other's memory on states both identify
  (`sum_memory_iff`, `MutuallyRespect`).
* **The labels are part of the statement.**  Two states that offer differently
  named single commands are not bisimilar, and become bisimilar once the names
  are not observed (`Controls.renaming_coarsens`).

This generalizes `DynamicTheories.dynamicTheory_coarsest` from deterministic
labelled updates to state-dependent availability and responses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.LabelledBisimulation

open Mettapedia.GSLT.Scope.InteractionStructures
open Mettapedia.GSLT.Core.NonFactorization

universe uW uL uR uO uV

/-- **A labelled system**: the labels a state offers, the response labels an
offered label accepts, and the next state. -/
structure Labelled (W : Type uW) (L : Type uL) (R : Type uR) where
  offers : W → L → Prop
  accepts : W → L → R → Prop
  next : (w : W) → (l : L) → offers w l → (r : R) → accepts w l r → W

variable {W : Type uW} {L : Type uL} {R : Type uR} {O : Type uO}

/-- The interaction structure it presents. -/
def Labelled.toInteractionStructure (J : Labelled W L R) : InteractionStructure.{uW, uL, uR} W where
  Action w := {l : L // J.offers w l}
  Response w a := {r : R // J.accepts w a.1 r}
  next w a r := J.next w a.1 a.2 r.1 r.2

/-- **A bisimulation for the stated observations.** -/
structure IsBisimulation (J : Labelled W L R) (observe : W → O) (rel : W → W → Prop) : Prop where
  observe_eq : ∀ {w w'}, rel w w' → observe w = observe w'
  offers_eq : ∀ {w w'}, rel w w' → J.offers w = J.offers w'
  accepts_eq : ∀ {w w'}, rel w w' → J.accepts w = J.accepts w'
  next_rel : ∀ {w w'} (related : rel w w') (l : L) (offered : J.offers w l) (r : R)
      (accepted : J.accepts w l r),
    rel (J.next w l offered r accepted)
      (J.next w' l ((congrFun (offers_eq related) l).mp offered) r
        ((congrFun (congrFun (accepts_eq related) l) r).mp accepted))

/-- **Bisimilarity**: related by some bisimulation. -/
def Bisimilar (J : Labelled W L R) (observe : W → O) (w w' : W) : Prop :=
  ∃ rel, IsBisimulation J observe rel ∧ rel w w'

theorem bisimilar_isBisimulation (J : Labelled W L R) (observe : W → O) :
    IsBisimulation J observe (Bisimilar J observe) where
  observe_eq := fun ⟨_, bisim, related⟩ => bisim.observe_eq related
  offers_eq := fun ⟨_, bisim, related⟩ => bisim.offers_eq related
  accepts_eq := fun ⟨_, bisim, related⟩ => bisim.accepts_eq related
  next_rel := fun ⟨rel, bisim, related⟩ l offered r accepted =>
    ⟨rel, bisim, bisim.next_rel related l offered r accepted⟩

theorem eq_isBisimulation (J : Labelled W L R) (observe : W → O) :
    IsBisimulation J observe Eq where
  observe_eq := fun related => related ▸ rfl
  offers_eq := fun related => related ▸ rfl
  accepts_eq := fun related => related ▸ rfl
  next_rel := fun related _ _ _ _ => by
    subst related
    rfl

theorem converse_isBisimulation {J : Labelled W L R} {observe : W → O} {rel : W → W → Prop}
    (bisim : IsBisimulation J observe rel) :
    IsBisimulation J observe (fun w w' => rel w' w) where
  observe_eq := fun related => (bisim.observe_eq related).symm
  offers_eq := fun related => (bisim.offers_eq related).symm
  accepts_eq := fun related => (bisim.accepts_eq related).symm
  next_rel := fun related l _ r _ => bisim.next_rel related l _ r _

theorem comp_isBisimulation {J : Labelled W L R} {observe : W → O} {rel rel' : W → W → Prop}
    (bisim : IsBisimulation J observe rel) (bisim' : IsBisimulation J observe rel') :
    IsBisimulation J observe (fun w w'' => ∃ w', rel w w' ∧ rel' w' w'') where
  observe_eq := fun ⟨_, first, second⟩ => (bisim.observe_eq first).trans (bisim'.observe_eq second)
  offers_eq := fun ⟨_, first, second⟩ => (bisim.offers_eq first).trans (bisim'.offers_eq second)
  accepts_eq := fun ⟨_, first, second⟩ => (bisim.accepts_eq first).trans (bisim'.accepts_eq second)
  next_rel := fun ⟨_, first, second⟩ l offered r accepted =>
    ⟨_, bisim.next_rel first l offered r accepted, bisim'.next_rel second l _ r _⟩

theorem bisimilar_equivalence (J : Labelled W L R) (observe : W → O) :
    Equivalence (Bisimilar J observe) where
  refl _ := ⟨Eq, eq_isBisimulation J observe, rfl⟩
  symm := fun ⟨_, bisim, related⟩ => ⟨_, converse_isBisimulation bisim, related⟩
  trans := fun ⟨_, bisim, first⟩ ⟨_, bisim', second⟩ =>
    ⟨_, comp_isBisimulation bisim bisim', _, first, second⟩

/-- Bisimilarity as a setoid. -/
def bisimSetoid (J : Labelled W L R) (observe : W → O) : Setoid W :=
  ⟨Bisimilar J observe, bisimilar_equivalence J observe⟩

/-- **An abstraction keeps the stated observations** when the observation, the
offered labels and the accepted responses factor through it, and states with
equal abstraction reach states with equal abstraction by the same labels. -/
structure KeepsObservables (J : Labelled W L R) (observe : W → O) {V : Type uV}
    (memory : W → V) : Prop where
  observe_factors : Factors memory observe
  offers_factors : Factors memory J.offers
  accepts_factors : Factors memory J.accepts
  next_respects : ∀ {w w'}, memory w = memory w' → ∀ (l : L) (offered : J.offers w l)
      (offered' : J.offers w' l) (r : R) (accepted : J.accepts w l r) (accepted' : J.accepts w' l r),
    memory (J.next w l offered r accepted) = memory (J.next w' l offered' r accepted')

/-- **The kernel of an abstraction keeping the observations is a bisimulation.** -/
theorem kernel_isBisimulation {J : Labelled W L R} {observe : W → O} {V : Type uV}
    {memory : W → V} (keeps : KeepsObservables J observe memory) :
    IsBisimulation J observe (fun w w' => memory w = memory w') where
  observe_eq := fun same => keeps.observe_factors.constantOnFibers _ _ same
  offers_eq := fun same => keeps.offers_factors.constantOnFibers _ _ same
  accepts_eq := fun same => keeps.accepts_factors.constantOnFibers _ _ same
  next_rel := fun same l offered r accepted => keeps.next_respects same l offered _ r accepted _

/-- **The quotient keeps the observations.** -/
theorem quotient_keeps (J : Labelled W L R) (observe : W → O) :
    KeepsObservables J observe (Quotient.mk (bisimSetoid J observe)) where
  observe_factors := ⟨Quotient.lift observe fun _ _ related =>
    (bisimilar_isBisimulation J observe).observe_eq related, fun _ => rfl⟩
  offers_factors := ⟨Quotient.lift J.offers fun _ _ related =>
    (bisimilar_isBisimulation J observe).offers_eq related, fun _ => rfl⟩
  accepts_factors := ⟨Quotient.lift J.accepts fun _ _ related =>
    (bisimilar_isBisimulation J observe).accepts_eq related, fun _ => rfl⟩
  next_respects := fun same l offered _ r accepted _ =>
    Quotient.sound ((bisimilar_isBisimulation J observe).next_rel (Quotient.exact same) l offered r
      accepted)

/-- **The bisimilarity quotient is the coarsest abstraction keeping the
observations**: states with equal abstraction are bisimilar, so they have
equal classes. -/
theorem kernel_le_bisimilar {J : Labelled W L R} {observe : W → O} {V : Type uV} {memory : W → V}
    (keeps : KeepsObservables J observe memory) {w w' : W} (same : memory w = memory w') :
    Quotient.mk (bisimSetoid J observe) w = Quotient.mk (bisimSetoid J observe) w' :=
  Quotient.sound ⟨_, kernel_isBisimulation keeps, same⟩

/-- **The bisimilarity quotient is terminal among observation-keeping abstractions**: every
surjective abstraction that keeps the observations factors through it by a unique map. -/
theorem factors_through_bisimilarity {J : Labelled W L R} {observe : W → O} {V : Type uV}
    {memory : W → V} (keeps : KeepsObservables J observe memory) (onto : Function.Surjective memory) :
    ∃! g : V → Quotient (bisimSetoid J observe), ∀ w, g (memory w) = Quotient.mk _ w := by
  refine ⟨fun v => Quotient.mk _ (Classical.choose (onto v)), fun w => ?_, fun g hg => ?_⟩
  · exact kernel_le_bisimilar keeps (Classical.choose_spec (onto (memory w)))
  · funext v
    obtain ⟨w, rfl⟩ := onto v
    rw [hg w]
    exact (kernel_le_bisimilar keeps (Classical.choose_spec (onto (memory w)))).symm

/-! ## Morphisms and observational quotients -/

universe uW' uW''

section Morphisms

variable {W' : Type uW'}

/-- **A morphism of labelled systems** (a functional bisimulation): it preserves the observation,
the offered labels, the accepted responses and the transitions. -/
structure Morphism (J : Labelled W L R) (observe : W → O) (J' : Labelled W' L R) (observe' : W' → O)
    (f : W → W') : Prop where
  observe_eq : ∀ w, observe' (f w) = observe w
  offers_eq : ∀ w, J'.offers (f w) = J.offers w
  accepts_eq : ∀ w, J'.accepts (f w) = J.accepts w
  next_eq : ∀ w (l : L) (offered : J.offers w l) (r : R) (accepted : J.accepts w l r),
    f (J.next w l offered r accepted) =
      J'.next (f w) l ((congrFun (offers_eq w) l).mpr offered) r
        ((congrFun (congrFun (accepts_eq w) l) r).mpr accepted)

variable {J : Labelled W L R} {observe : W → O} {J' : Labelled W' L R} {observe' : W' → O}
  {f : W → W'}

/-- **Preimages of bisimulations under a morphism are bisimulations.** -/
theorem Morphism.preimage (hf : Morphism J observe J' observe' f) {rel' : W' → W' → Prop}
    (bisim : IsBisimulation J' observe' rel') :
    IsBisimulation J observe (fun w v => rel' (f w) (f v)) where
  observe_eq := fun related =>
    (hf.observe_eq _).symm.trans ((bisim.observe_eq related).trans (hf.observe_eq _))
  offers_eq := fun related =>
    (hf.offers_eq _).symm.trans ((bisim.offers_eq related).trans (hf.offers_eq _))
  accepts_eq := fun related =>
    (hf.accepts_eq _).symm.trans ((bisim.accepts_eq related).trans (hf.accepts_eq _))
  next_rel := fun {w v} related l offered r accepted => by
    rw [hf.next_eq, hf.next_eq]
    exact bisim.next_rel related l _ r _

/-- **Images of bisimulations under a morphism are bisimulations.** -/
theorem Morphism.image (hf : Morphism J observe J' observe' f) {rel : W → W → Prop}
    (bisim : IsBisimulation J observe rel) :
    IsBisimulation J' observe' (fun x y => ∃ w v, f w = x ∧ f v = y ∧ rel w v) where
  observe_eq := fun ⟨w, v, hw, hv, related⟩ => by
    subst hw hv
    rw [hf.observe_eq, hf.observe_eq]
    exact bisim.observe_eq related
  offers_eq := fun ⟨w, v, hw, hv, related⟩ => by
    subst hw hv
    rw [hf.offers_eq, hf.offers_eq]
    exact bisim.offers_eq related
  accepts_eq := fun ⟨w, v, hw, hv, related⟩ => by
    subst hw hv
    rw [hf.accepts_eq, hf.accepts_eq]
    exact bisim.accepts_eq related
  next_rel := fun {x y} ⟨w, v, hw, hv, related⟩ l offered r accepted => by
    subst hw hv
    exact ⟨_, _, by rw [hf.next_eq], by rw [hf.next_eq],
      bisim.next_rel related l ((congrFun (hf.offers_eq w) l).mp offered) r
        ((congrFun (congrFun (hf.accepts_eq w) l) r).mp accepted)⟩

/-- **Morphisms preserve and reflect bisimilarity.** -/
theorem Morphism.bisimilar_iff (hf : Morphism J observe J' observe' f) {w v : W} :
    Bisimilar J observe w v ↔ Bisimilar J' observe' (f w) (f v) := by
  constructor
  · rintro ⟨rel, bisim, related⟩
    exact ⟨_, hf.image bisim, w, v, rfl, rfl, related⟩
  · intro related'
    exact ⟨_, hf.preimage (bisimilar_isBisimulation J' observe'), related'⟩

/-- **A morphism induces an injective map of observational quotients.** -/
theorem Morphism.quotient_injective (hf : Morphism J observe J' observe' f) :
    ∃ g : Quotient (bisimSetoid J observe) → Quotient (bisimSetoid J' observe'),
      (∀ w, g (Quotient.mk _ w) = Quotient.mk _ (f w)) ∧ Function.Injective g := by
  refine ⟨Quotient.map f (fun _ _ related => hf.bisimilar_iff.mp related), fun _ => rfl, ?_⟩
  intro a b same
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound (hf.bisimilar_iff.mpr (Quotient.exact same))

end Morphisms

/-! ## The observational quotient as a labelled system -/

section Reflection

variable {W' : Type uW'}

/-- A labelled system is **simple** when bisimilar states are equal. -/
def Simple (J : Labelled W L R) (observe : W → O) : Prop :=
  ∀ w w', Bisimilar J observe w w' → w = w'

variable (J : Labelled W L R) (observe : W → O)

/-- The observational quotient: states up to bisimilarity. -/
abbrev Observational : Type uW := Quotient (bisimSetoid J observe)

/-- A function constant on bisimilarity classes reads a class through any member. -/
theorem lift_out {β : Sort _} (f : W → β) (h : ∀ a b, Bisimilar J observe a b → f a = f b)
    (q : Observational J observe) : Quotient.lift f h q = f q.out := by
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

/-- The observation of a class. -/
def quotientObserve : Observational J observe → O :=
  Quotient.lift observe fun _ _ related => (bisimilar_isBisimulation J observe).observe_eq related

/-- **The observational quotient is a labelled system**: a class offers and accepts what its members
do, and moves to the class of a member's next state. -/
noncomputable def quotientSystem : Labelled (Observational J observe) L R where
  offers := Quotient.lift J.offers fun _ _ related =>
    (bisimilar_isBisimulation J observe).offers_eq related
  accepts := Quotient.lift J.accepts fun _ _ related =>
    (bisimilar_isBisimulation J observe).accepts_eq related
  next q l offered r accepted :=
    Quotient.mk _ (J.next q.out l ((congrFun (lift_out J observe J.offers _ q) l).mp offered) r
      ((congrFun (congrFun (lift_out J observe J.accepts _ q) l) r).mp accepted))

/-- **Taking classes is a morphism onto the observational quotient.** -/
theorem quotient_morphism :
    Morphism J observe (quotientSystem J observe) (quotientObserve J observe) (Quotient.mk _) where
  observe_eq _ := rfl
  offers_eq _ := rfl
  accepts_eq _ := rfl
  next_eq w l offered r accepted := by
    have member : Bisimilar J observe (Quotient.mk (bisimSetoid J observe) w).out w :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (bisimSetoid J observe) w))
    have related : Bisimilar J observe w (Quotient.mk (bisimSetoid J observe) w).out :=
      (bisimilar_equivalence J observe).symm member
    exact Quotient.sound ((bisimilar_isBisimulation J observe).next_rel related l offered r accepted)

/-- **The observational quotient is simple.** -/
theorem quotient_simple : Simple (quotientSystem J observe) (quotientObserve J observe) := by
  intro q q' related
  obtain ⟨w, rfl⟩ := Quotient.exists_rep q
  obtain ⟨w', rfl⟩ := Quotient.exists_rep q'
  exact Quotient.sound ((quotient_morphism J observe).bisimilar_iff.mpr related)

variable {J observe}

/-- **The observational quotient is the reflection into simple systems**: every morphism into a
simple system factors through it by a unique map, and the factor is a morphism. -/
theorem Morphism.factors_through_quotient {J' : Labelled W' L R} {observe' : W' → O} {f : W → W'}
    (hf : Morphism J observe J' observe' f) (simple : Simple J' observe') :
    ∃ g : Observational J observe → W',
      Morphism (quotientSystem J observe) (quotientObserve J observe) J' observe' g ∧
        (∀ w, g (Quotient.mk _ w) = f w) ∧
        ∀ g' : Observational J observe → W', (∀ w, g' (Quotient.mk _ w) = f w) → g' = g := by
  have respects : ∀ a b, Bisimilar J observe a b → f a = f b :=
    fun _ _ related => simple _ _ (hf.bisimilar_iff.mp related)
  have along : ∀ (x y : W') (same : x = y) (l : L) (offered : J'.offers x l) (r : R)
      (accepted : J'.accepts x l r) (offered' : J'.offers y l) (accepted' : J'.accepts y l r),
      J'.next x l offered r accepted = J'.next y l offered' r accepted' := by
    intro x y same
    subst same
    intros
    rfl
  refine ⟨Quotient.lift f respects, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro q
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    exact hf.observe_eq w
  · intro q
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    exact hf.offers_eq w
  · intro q
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    exact hf.accepts_eq w
  · intro q l offered r accepted
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    have related : Bisimilar J observe (Quotient.mk (bisimSetoid J observe) w).out w :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (bisimSetoid J observe) w))
    have member : f (Quotient.mk (bisimSetoid J observe) w).out = f w := respects _ _ related
    change f (J.next _ l _ r _) = _
    rw [hf.next_eq]
    exact along _ _ member l _ r _ _ _
  · intro g' agrees
    funext q
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    exact agrees w

end Reflection

/-! ## Independent composition -/

section Parallel

universe uW₁ uW₂ uL₁ uL₂ uR₁ uR₂ uO₁ uO₂

variable {W₁ : Type uW₁} {W₂ : Type uW₂} {L₁ : Type uL₁} {L₂ : Type uL₂} {R₁ : Type uR₁}
  {R₂ : Type uR₂} {O₁ : Type uO₁} {O₂ : Type uO₂}

/-- **Independent composition**: two labelled systems side by side, each label acting on its own
component. -/
def Labelled.parallel (J₁ : Labelled W₁ L₁ R₁) (J₂ : Labelled W₂ L₂ R₂) :
    Labelled (W₁ × W₂) (L₁ ⊕ L₂) (R₁ ⊕ R₂) where
  offers w l := match l with
    | .inl l => J₁.offers w.1 l
    | .inr l => J₂.offers w.2 l
  accepts w l r := match l, r with
    | .inl l, .inl r => J₁.accepts w.1 l r
    | .inr l, .inr r => J₂.accepts w.2 l r
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False
  next w l offered r accepted := match l, r, offered, accepted with
    | .inl l, .inl r, offered, accepted => (J₁.next w.1 l offered r accepted, w.2)
    | .inr l, .inr r, offered, accepted => (w.1, J₂.next w.2 l offered r accepted)
    | .inl _, .inr _, _, accepted => accepted.elim
    | .inr _, .inl _, _, accepted => accepted.elim

/-- The observation of both components. -/
def observeBoth (observe₁ : W₁ → O₁) (observe₂ : W₂ → O₂) (w : W₁ × W₂) : O₁ × O₂ :=
  (observe₁ w.1, observe₂ w.2)

variable {J₁ : Labelled W₁ L₁ R₁} {J₂ : Labelled W₂ L₂ R₂} {observe₁ : W₁ → O₁}
  {observe₂ : W₂ → O₂}

/-- Related pairs of a composite bisimulation have bisimilar first components. -/
theorem parallel_first {rel : W₁ × W₂ → W₁ × W₂ → Prop}
    (bisim : IsBisimulation (J₁.parallel J₂) (observeBoth observe₁ observe₂) rel) :
    IsBisimulation J₁ observe₁ (fun a b => ∃ c d, rel (a, c) (b, d)) where
  observe_eq := fun ⟨_, _, related⟩ => congrArg Prod.fst (bisim.observe_eq related)
  offers_eq := fun ⟨_, _, related⟩ => funext fun l => congrFun (bisim.offers_eq related) (.inl l)
  accepts_eq := fun ⟨_, _, related⟩ => funext fun l => funext fun r =>
    congrFun (congrFun (bisim.accepts_eq related) (.inl l)) (.inl r)
  next_rel := fun ⟨c, d, related⟩ l offered r accepted =>
    ⟨c, d, bisim.next_rel related (.inl l) offered (.inl r) accepted⟩

/-- Related pairs of a composite bisimulation have bisimilar second components. -/
theorem parallel_second {rel : W₁ × W₂ → W₁ × W₂ → Prop}
    (bisim : IsBisimulation (J₁.parallel J₂) (observeBoth observe₁ observe₂) rel) :
    IsBisimulation J₂ observe₂ (fun a b => ∃ c d, rel (c, a) (d, b)) where
  observe_eq := fun ⟨_, _, related⟩ => congrArg Prod.snd (bisim.observe_eq related)
  offers_eq := fun ⟨_, _, related⟩ => funext fun l => congrFun (bisim.offers_eq related) (.inr l)
  accepts_eq := fun ⟨_, _, related⟩ => funext fun l => funext fun r =>
    congrFun (congrFun (bisim.accepts_eq related) (.inr l)) (.inr r)
  next_rel := fun ⟨c, d, related⟩ l offered r accepted =>
    ⟨c, d, bisim.next_rel related (.inr l) offered (.inr r) accepted⟩

/-- Componentwise bisimilarity is a bisimulation of the composite. -/
theorem parallel_both :
    IsBisimulation (J₁.parallel J₂) (observeBoth observe₁ observe₂)
      (fun x y => Bisimilar J₁ observe₁ x.1 y.1 ∧ Bisimilar J₂ observe₂ x.2 y.2) where
  observe_eq := fun ⟨first, second⟩ => Prod.ext
    ((bisimilar_isBisimulation J₁ observe₁).observe_eq first)
    ((bisimilar_isBisimulation J₂ observe₂).observe_eq second)
  offers_eq := fun ⟨first, second⟩ => funext fun l => by
    cases l with
    | inl l => exact congrFun ((bisimilar_isBisimulation J₁ observe₁).offers_eq first) l
    | inr l => exact congrFun ((bisimilar_isBisimulation J₂ observe₂).offers_eq second) l
  accepts_eq := fun ⟨first, second⟩ => funext fun l => funext fun r => by
    cases l with
    | inl l =>
        cases r with
        | inl r => exact congrFun (congrFun ((bisimilar_isBisimulation J₁ observe₁).accepts_eq first) l) r
        | inr r => rfl
    | inr l =>
        cases r with
        | inl r => rfl
        | inr r => exact congrFun (congrFun ((bisimilar_isBisimulation J₂ observe₂).accepts_eq second) l) r
  next_rel := fun {x y} ⟨first, second⟩ l offered r accepted => by
    cases l with
    | inl l =>
        cases r with
        | inl r => exact ⟨(bisimilar_isBisimulation J₁ observe₁).next_rel first l offered r accepted, second⟩
        | inr r => exact accepted.elim
    | inr l =>
        cases r with
        | inl r => exact accepted.elim
        | inr r => exact ⟨first, (bisimilar_isBisimulation J₂ observe₂).next_rel second l offered r accepted⟩

/-- **The exact memory of an independent composition is the product of the exact memories**:
composite states are bisimilar exactly when their components are. -/
theorem parallel_bisimilar_iff {w₁ v₁ : W₁} {w₂ v₂ : W₂} :
    Bisimilar (J₁.parallel J₂) (observeBoth observe₁ observe₂) (w₁, w₂) (v₁, v₂) ↔
      Bisimilar J₁ observe₁ w₁ v₁ ∧ Bisimilar J₂ observe₂ w₂ v₂ := by
  constructor
  · rintro ⟨rel, bisim, related⟩
    exact ⟨⟨_, parallel_first bisim, w₂, v₂, related⟩, ⟨_, parallel_second bisim, w₁, v₁, related⟩⟩
  · intro both
    exact ⟨_, parallel_both, both⟩

end Parallel

/-! ## Two features on one state -/

section Shared

universe uL₁ uL₂ uR₁ uR₂ uO₁ uO₂

variable {L₁ : Type uL₁} {L₂ : Type uL₂} {R₁ : Type uR₁} {R₂ : Type uR₂} {O₁ : Type uO₁}
  {O₂ : Type uO₂}

/-- **Two features on one state**: the labels of either act on the same state. -/
def Labelled.sum (J₁ : Labelled W L₁ R₁) (J₂ : Labelled W L₂ R₂) : Labelled W (L₁ ⊕ L₂) (R₁ ⊕ R₂) where
  offers w l := match l with
    | .inl l => J₁.offers w l
    | .inr l => J₂.offers w l
  accepts w l r := match l, r with
    | .inl l, .inl r => J₁.accepts w l r
    | .inr l, .inr r => J₂.accepts w l r
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False
  next w l offered r accepted := match l, r, offered, accepted with
    | .inl l, .inl r, offered, accepted => J₁.next w l offered r accepted
    | .inr l, .inr r, offered, accepted => J₂.next w l offered r accepted
    | .inl _, .inr _, _, accepted => accepted.elim
    | .inr _, .inl _, _, accepted => accepted.elim

/-- Both observations of one state. -/
def observePair (observe₁ : W → O₁) (observe₂ : W → O₂) (w : W) : O₁ × O₂ :=
  (observe₁ w, observe₂ w)

variable {J₁ : Labelled W L₁ R₁} {J₂ : Labelled W L₂ R₂} {observe₁ : W → O₁} {observe₂ : W → O₂}

/-- **The joint memory is at least as fine as each separate one.** -/
theorem sum_bisimilar_both {w v : W}
    (related : Bisimilar (J₁.sum J₂) (observePair observe₁ observe₂) w v) :
    Bisimilar J₁ observe₁ w v ∧ Bisimilar J₂ observe₂ w v := by
  obtain ⟨rel, bisim, holds⟩ := related
  refine ⟨⟨rel, ?_, holds⟩, ⟨rel, ?_, holds⟩⟩
  · exact
      { observe_eq := fun r => congrArg Prod.fst (bisim.observe_eq r)
        offers_eq := fun r => funext fun l => congrFun (bisim.offers_eq r) (.inl l)
        accepts_eq := fun r => funext fun l => funext fun x =>
          congrFun (congrFun (bisim.accepts_eq r) (.inl l)) (.inl x)
        next_rel := fun r l offered x accepted => bisim.next_rel r (.inl l) offered (.inl x) accepted }
  · exact
      { observe_eq := fun r => congrArg Prod.snd (bisim.observe_eq r)
        offers_eq := fun r => funext fun l => congrFun (bisim.offers_eq r) (.inr l)
        accepts_eq := fun r => funext fun l => funext fun x =>
          congrFun (congrFun (bisim.accepts_eq r) (.inr l)) (.inr x)
        next_rel := fun r l offered x accepted => bisim.next_rel r (.inr l) offered (.inr x) accepted }

/-- **Each feature respects the other's memory**: on states that both memories identify, a step
of either feature reaches states that the other's memory identifies. -/
def MutuallyRespect (J₁ : Labelled W L₁ R₁) (observe₁ : W → O₁) (J₂ : Labelled W L₂ R₂)
    (observe₂ : W → O₂) : Prop :=
  (∀ w v, Bisimilar J₁ observe₁ w v → Bisimilar J₂ observe₂ w v →
    ∀ l (offered : J₂.offers w l) r (accepted : J₂.accepts w l r) (offered' : J₂.offers v l)
      (accepted' : J₂.accepts v l r),
      Bisimilar J₁ observe₁ (J₂.next w l offered r accepted) (J₂.next v l offered' r accepted')) ∧
  (∀ w v, Bisimilar J₁ observe₁ w v → Bisimilar J₂ observe₂ w v →
    ∀ l (offered : J₁.offers w l) r (accepted : J₁.accepts w l r) (offered' : J₁.offers v l)
      (accepted' : J₁.accepts v l r),
      Bisimilar J₂ observe₂ (J₁.next w l offered r accepted) (J₁.next v l offered' r accepted'))

/-- **Separately computed memories compose exactly when the features respect each other's
memory**: the joint memory is the intersection of the separate ones if and only if each feature's
steps preserve the other's memory on states both identify. -/
theorem sum_memory_iff :
    (∀ w v, Bisimilar (J₁.sum J₂) (observePair observe₁ observe₂) w v ↔
        Bisimilar J₁ observe₁ w v ∧ Bisimilar J₂ observe₂ w v) ↔
      MutuallyRespect J₁ observe₁ J₂ observe₂ := by
  constructor
  · intro joint
    refine ⟨fun w v first second l offered r accepted offered' accepted' => ?_,
      fun w v first second l offered r accepted offered' accepted' => ?_⟩
    · have both := (joint w v).mpr ⟨first, second⟩
      have step := (bisimilar_isBisimulation _ _).next_rel both (.inr l) offered (.inr r) accepted
      exact ((joint _ _).mp step).1
    · have both := (joint w v).mpr ⟨first, second⟩
      have step := (bisimilar_isBisimulation _ _).next_rel both (.inl l) offered (.inl r) accepted
      exact ((joint _ _).mp step).2
  · rintro ⟨respects₁, respects₂⟩ w v
    refine ⟨sum_bisimilar_both, fun both => ⟨fun x y => Bisimilar J₁ observe₁ x y ∧
      Bisimilar J₂ observe₂ x y, ?_, both⟩⟩
    exact
      { observe_eq := fun ⟨first, second⟩ => Prod.ext
          ((bisimilar_isBisimulation J₁ observe₁).observe_eq first)
          ((bisimilar_isBisimulation J₂ observe₂).observe_eq second)
        offers_eq := fun ⟨first, second⟩ => funext fun l => by
          cases l with
          | inl l => exact congrFun ((bisimilar_isBisimulation J₁ observe₁).offers_eq first) l
          | inr l => exact congrFun ((bisimilar_isBisimulation J₂ observe₂).offers_eq second) l
        accepts_eq := fun ⟨first, second⟩ => funext fun l => funext fun r => by
          cases l with
          | inl l =>
              cases r with
              | inl r =>
                  exact congrFun (congrFun ((bisimilar_isBisimulation J₁ observe₁).accepts_eq first) l) r
              | inr r => rfl
          | inr l =>
              cases r with
              | inl r => rfl
              | inr r =>
                  exact congrFun (congrFun ((bisimilar_isBisimulation J₂ observe₂).accepts_eq second) l) r
        next_rel := fun {x y} ⟨first, second⟩ l offered r accepted => by
          cases l with
          | inl l =>
              cases r with
              | inl r =>
                  exact ⟨(bisimilar_isBisimulation J₁ observe₁).next_rel first l offered r accepted,
                    respects₂ x y first second l offered r accepted _ _⟩
              | inr r => exact accepted.elim
          | inr l =>
              cases r with
              | inl r => exact accepted.elim
              | inr r =>
                  exact ⟨respects₁ x y first second l offered r accepted _ _,
                    (bisimilar_isBisimulation J₂ observe₂).next_rel second l offered r accepted⟩ }

end Shared

/-! ## Comparing two presentations -/

section Presentations

variable {W' : Type uW'}

/-- **Two presentations side by side**, as alternatives: a state is a state of either. -/
def Labelled.disjoint (J : Labelled W L R) (J' : Labelled W' L R) : Labelled (W ⊕ W') L R where
  offers w l := match w with
    | .inl w => J.offers w l
    | .inr w => J'.offers w l
  accepts w l r := match w with
    | .inl w => J.accepts w l r
    | .inr w => J'.accepts w l r
  next w l offered r accepted := match w, offered, accepted with
    | .inl w, offered, accepted => .inl (J.next w l offered r accepted)
    | .inr w, offered, accepted => .inr (J'.next w l offered r accepted)

variable {J : Labelled W L R} {observe : W → O} {J' : Labelled W' L R} {observe' : W' → O}

/-- **Cross-system bisimilarity**: a state of the first presentation and a state of the second are
bisimilar as alternatives. -/
def CrossBisimilar (J : Labelled W L R) (observe : W → O) (J' : Labelled W' L R) (observe' : W' → O)
    (w : W) (w' : W') : Prop :=
  Bisimilar (J.disjoint J') (Sum.elim observe observe') (.inl w) (.inr w')

theorem inl_morphism :
    Morphism J observe (J.disjoint J') (Sum.elim observe observe') Sum.inl where
  observe_eq _ := rfl
  offers_eq _ := rfl
  accepts_eq _ := rfl
  next_eq _ _ _ _ _ := rfl

theorem inr_morphism :
    Morphism J' observe' (J.disjoint J') (Sum.elim observe observe') Sum.inr where
  observe_eq _ := rfl
  offers_eq _ := rfl
  accepts_eq _ := rfl
  next_eq _ _ _ _ _ := rfl

/-- **A morphism relates each state to its image.** -/
theorem Morphism.crossBisimilar {f : W → W'} (hf : Morphism J observe J' observe' f) (w : W) :
    CrossBisimilar J observe J' observe' w (f w) := by
  refine ⟨fun x y => ∃ v, x = .inl v ∧ y = .inr (f v), ?_, w, rfl, rfl⟩
  exact
    { observe_eq := by
        rintro _ _ ⟨v, rfl, rfl⟩
        exact (hf.observe_eq v).symm
      offers_eq := by
        rintro _ _ ⟨v, rfl, rfl⟩
        exact (hf.offers_eq v).symm
      accepts_eq := by
        rintro _ _ ⟨v, rfl, rfl⟩
        exact (hf.accepts_eq v).symm
      next_rel := by
        rintro _ _ ⟨v, rfl, rfl⟩ l offered r accepted
        exact ⟨J.next v l offered r accepted, rfl, congrArg Sum.inr (hf.next_eq v l offered r accepted).symm⟩ }

/-- **Observationally equivalent presentations**: every state of each is cross-bisimilar to a state
of the other. -/
def PresentationsEquivalent (J : Labelled W L R) (observe : W → O) (J' : Labelled W' L R)
    (observe' : W' → O) : Prop :=
  (∀ w, ∃ w', CrossBisimilar J observe J' observe' w w') ∧
    ∀ w', ∃ w, CrossBisimilar J observe J' observe' w w'

/-- **A surjective morphism makes two presentations equivalent.** -/
theorem Morphism.presentationsEquivalent {f : W → W'} (hf : Morphism J observe J' observe' f)
    (onto : Function.Surjective f) : PresentationsEquivalent J observe J' observe' :=
  ⟨fun w => ⟨f w, hf.crossBisimilar w⟩, fun w' => by
    obtain ⟨w, rfl⟩ := onto w'
    exact ⟨w, hf.crossBisimilar w⟩⟩

/-- Cross-bisimilarity respects bisimilarity on each side. -/
theorem crossBisimilar_trans {w₁ w₂ : W} {w₁' w₂' : W'}
    (cross₁ : CrossBisimilar J observe J' observe' w₁ w₁')
    (cross₂ : CrossBisimilar J observe J' observe' w₂ w₂') :
    Bisimilar J observe w₁ w₂ ↔ Bisimilar J' observe' w₁' w₂' := by
  have eqv := bisimilar_equivalence (J.disjoint J') (Sum.elim observe observe')
  constructor
  · intro same
    have lifted := (inl_morphism (J' := J') (observe' := observe')).bisimilar_iff.mp same
    exact (inr_morphism (J := J) (observe := observe)).bisimilar_iff.mpr
      (eqv.trans (eqv.symm cross₁) (eqv.trans lifted cross₂))
  · intro same
    have lifted := (inr_morphism (J := J) (observe := observe)).bisimilar_iff.mp same
    exact (inl_morphism (J' := J') (observe' := observe')).bisimilar_iff.mpr
      (eqv.trans cross₁ (eqv.trans lifted (eqv.symm cross₂)))

/-- **Equivalent presentations have the same observational quotient**: matching each state with a
cross-bisimilar state of the other presentation is a bijection of observational quotients. -/
theorem PresentationsEquivalent.quotients
    (equivalent : PresentationsEquivalent J observe J' observe') :
    ∃ e : Observational J observe ≃ Observational J' observe',
      ∀ w w', CrossBisimilar J observe J' observe' w w' → e (Quotient.mk _ w) = Quotient.mk _ w' := by
  classical
  obtain ⟨forth, back⟩ := equivalent
  let g : W → Observational J' observe' := fun w => Quotient.mk _ (Classical.choose (forth w))
  have respects : ∀ a b, Bisimilar J observe a b → g a = g b := fun a b same =>
    Quotient.sound ((crossBisimilar_trans (Classical.choose_spec (forth a))
      (Classical.choose_spec (forth b))).mp same)
  let e₀ : Observational J observe → Observational J' observe' := Quotient.lift g respects
  have matched : ∀ w w', CrossBisimilar J observe J' observe' w w' → e₀ (Quotient.mk _ w) = Quotient.mk _ w' :=
    fun w w' cross => Quotient.sound ((crossBisimilar_trans (Classical.choose_spec (forth w)) cross).mp
      ((bisimilar_equivalence J observe).refl w))
  refine ⟨Equiv.ofBijective e₀ ⟨fun q q' same => ?_, fun q' => ?_⟩, matched⟩
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q'
    exact Quotient.sound ((crossBisimilar_trans (Classical.choose_spec (forth a))
      (Classical.choose_spec (forth b))).mpr (Quotient.exact same))
  · obtain ⟨w', rfl⟩ := Quotient.exists_rep q'
    obtain ⟨w, cross⟩ := back w'
    exact ⟨Quotient.mk _ w, matched w w' cross⟩

/-- **Morphisms compose.** -/
theorem Morphism.comp {W'' : Type uW''} {J'' : Labelled W'' L R} {observe'' : W'' → O}
    {f : W → W'} {g : W' → W''} (hf : Morphism J observe J' observe' f)
    (hg : Morphism J' observe' J'' observe'' g) : Morphism J observe J'' observe'' (g ∘ f) where
  observe_eq w := (hg.observe_eq (f w)).trans (hf.observe_eq w)
  offers_eq w := (hg.offers_eq (f w)).trans (hf.offers_eq w)
  accepts_eq w := (hg.accepts_eq (f w)).trans (hf.accepts_eq w)
  next_eq w l offered r accepted := by
    change g (f (J.next w l offered r accepted)) = _
    rw [hf.next_eq, hg.next_eq]
    rfl

/-- **Two morphisms into one system copair** into a morphism from the alternatives. -/
theorem Morphism.copair {W'' : Type uW''} {K : Labelled W'' L R} {observeK : W'' → O}
    {f : W → W''} {g : W' → W''} (hf : Morphism J observe K observeK f)
    (hg : Morphism J' observe' K observeK g) :
    Morphism (J.disjoint J') (Sum.elim observe observe') K observeK (Sum.elim f g) where
  observe_eq w := by cases w with
    | inl w => exact hf.observe_eq w
    | inr w => exact hg.observe_eq w
  offers_eq w := by cases w with
    | inl w => exact hf.offers_eq w
    | inr w => exact hg.offers_eq w
  accepts_eq w := by cases w with
    | inl w => exact hf.accepts_eq w
    | inr w => exact hg.accepts_eq w
  next_eq w l offered r accepted := by cases w with
    | inl w => exact hf.next_eq w l offered r accepted
    | inr w => exact hg.next_eq w l offered r accepted

/-- **Cross-bisimilarity is identification by a cospan of morphisms** (Rutten 2000): two states are
cross-bisimilar exactly when some pair of morphisms into one system sends them to the same state. -/
theorem crossBisimilar_iff_cospan {w : W} {w' : W'} :
    CrossBisimilar J observe J' observe' w w' ↔
      ∃ (V : Type (max uW uW')) (K : Labelled V L R) (observeK : V → O) (f : W → V) (g : W' → V),
        Morphism J observe K observeK f ∧ Morphism J' observe' K observeK g ∧ f w = g w' := by
  constructor
  · intro cross
    refine ⟨_, quotientSystem (J.disjoint J') (Sum.elim observe observe'),
      quotientObserve (J.disjoint J') (Sum.elim observe observe'),
      Quotient.mk _ ∘ Sum.inl, Quotient.mk _ ∘ Sum.inr,
      inl_morphism.comp (quotient_morphism _ _), inr_morphism.comp (quotient_morphism _ _),
      Quotient.sound cross⟩
  · rintro ⟨V, K, observeK, f, g, hf, hg, same⟩
    refine (hf.copair hg).bisimilar_iff.mpr ?_
    change Bisimilar K observeK (f w) (g w')
    rw [same]
    exact (bisimilar_equivalence K observeK).refl _

end Presentations

namespace Controls

/-- Each state offers one command named by itself. -/
def named : Labelled.{0, 0, 0} Bool Bool Unit where
  offers w l := l = w
  accepts _ _ _ := True
  next w _ _ _ _ := w

/-- The same, with the command names not observed. -/
def unnamed : Labelled.{0, 0, 0} Bool Unit Unit where
  offers _ _ := True
  accepts _ _ _ := True
  next w _ _ _ _ := w

/-- **Not observing names coarsens the coarsest abstraction.** -/
theorem renaming_coarsens :
    ¬ Bisimilar named (fun _ => ()) true false ∧ Bisimilar unnamed (fun _ => ()) true false := by
  refine ⟨fun ⟨_, bisim, related⟩ => ?_, ⟨fun _ _ => True, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ _ _ => trivial⟩, trivial⟩⟩
  have offered := congrFun (bisim.offers_eq related) true
  change (true = true) = (true = false) at offered
  exact absurd (offered ▸ rfl) (by decide)

end Controls

end Mettapedia.GSLT.Scope.LabelledBisimulation
