module

public import Mettapedia.GSLT.Scope.LabelledBisimulation

/-!
# The capacity of an observer and the niches it serves

A niche is a labelled system (`LabelledBisimulation.Labelled`) together with what its consumer observes.
An agent with memory states `V` serves the niche when some memory of the state into `V` keeps those
observations (`Serves`).

* **Capacity is the number of classes.**  An agent serves a niche exactly when the niche's bisimilarity
  classes embed into its memory states (`serves_iff`).  Every serving memory separates the classes
  (`classes_embed`), and the classes themselves serve (`quotient_serves`).
* **Shared updates compose.**  For two consumers of one system, the joint classes are always the
  intersection of the separate ones (`shared_joint`).
* **Mixed actions compose exactly under mutual respect.**  When two niches act on one state, the joint
  classes are the intersection exactly when each niche's actions preserve the other's classes
  (`LabelledBisimulation.sum_memory_iff`).  A specialist must keep the classes of everything that acts
  on the state it reads, at least as fine as its niche's alone (`specialist_mixed`).
* **Plurality forced by capacity** (`plurality_of_capacity`).  When the joint classes do not embed into
  an agent's memory states but each niche's classes do, no one agent serves both, and two specialists do.

The two-bit controls, with and without interfering actions, are in
`PrimeComparisons.Atlas.JointMemory`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.NicheCapacity

open Mettapedia.GSLT.Scope.LabelledBisimulation
open Mettapedia.GSLT.Core.NonFactorization (Factors)

universe uW uL uR uO uV uL₂ uR₂ uO₂

variable {W : Type uW} {L : Type uL} {R : Type uR} {O : Type uO}

/-- **An agent with memory states `V` serves a niche** when some memory of the state into `V` keeps the
niche's observations. -/
def Serves (J : Labelled W L R) (observe : W → O) (V : Type uV) : Prop :=
  ∃ memory : W → V, KeepsObservables J observe memory

/-- **Every serving memory separates the classes of the niche.** -/
theorem classes_embed {J : Labelled W L R} {observe : W → O} {V : Type uV} {memory : W → V}
    (keeps : KeepsObservables J observe memory) :
    Function.Injective fun c : Observational J observe => memory c.out := by
  intro c c' same
  have classes := kernel_le_bisimilar keeps same
  rwa [Quotient.out_eq, Quotient.out_eq] at classes

theorem serves_embeds {J : Labelled W L R} {observe : W → O} {V : Type uV} :
    Serves J observe V → Nonempty (Observational J observe ↪ V) := by
  rintro ⟨_, keeps⟩
  exact ⟨⟨_, classes_embed keeps⟩⟩

/-- **The classes serve.** -/
theorem quotient_serves (J : Labelled W L R) (observe : W → O) : Serves J observe (Observational J observe) :=
  ⟨_, quotient_keeps J observe⟩

/-- **An agent whose memory states contain the classes serves the niche.** -/
theorem serves_of_embedding [Nonempty W] {J : Labelled W L R} {observe : W → O} {V : Type uV}
    (embedding : Observational J observe ↪ V) : Serves J observe V := by
  classical
  have : Nonempty (Observational J observe) := Nonempty.map (Quotient.mk (bisimSetoid J observe)) inferInstance
  have keeps := quotient_keeps J observe
  have back : ∀ w, Quotient.mk (bisimSetoid J observe) w =
      Function.invFun embedding (embedding (Quotient.mk (bisimSetoid J observe) w)) :=
    fun w => (Function.leftInverse_invFun embedding.injective _).symm
  refine ⟨fun w => embedding (Quotient.mk (bisimSetoid J observe) w), ?_, ?_, ?_, ?_⟩
  · exact Factors.of_coarsening back keeps.observe_factors
  · exact Factors.of_coarsening back keeps.offers_factors
  · exact Factors.of_coarsening back keeps.accepts_factors
  · intro w w' same l offered offered' r accepted accepted'
    exact congrArg embedding
      (keeps.next_respects (embedding.injective same) l offered offered' r accepted accepted')

/-- **Capacity**: an agent with memory states `V` serves a niche exactly when the niche's classes embed
into `V`. -/
theorem serves_iff [Nonempty W] (J : Labelled W L R) (observe : W → O) (V : Type uV) :
    Serves J observe V ↔ Nonempty (Observational J observe ↪ V) :=
  ⟨serves_embeds, fun ⟨embedding⟩ => serves_of_embedding embedding⟩

/-- **Shared updates compose**: for two consumers of one system, the joint classes are the intersection
of the separate ones. -/
theorem shared_joint {O₂ : Type uO₂} (J : Labelled W L R) (observe₁ : W → O) (observe₂ : W → O₂)
    (w v : W) :
    Bisimilar J (observePair observe₁ observe₂) w v ↔ Bisimilar J observe₁ w v ∧ Bisimilar J observe₂ w v := by
  constructor
  · rintro ⟨rel, bisim, holds⟩
    exact ⟨⟨rel,
        { observe_eq := fun r => congrArg Prod.fst (bisim.observe_eq r)
          offers_eq := bisim.offers_eq
          accepts_eq := bisim.accepts_eq
          next_rel := bisim.next_rel }, holds⟩,
      ⟨rel,
        { observe_eq := fun r => congrArg Prod.snd (bisim.observe_eq r)
          offers_eq := bisim.offers_eq
          accepts_eq := bisim.accepts_eq
          next_rel := bisim.next_rel }, holds⟩⟩
  · rintro ⟨first, second⟩
    have one := bisimilar_isBisimulation J observe₁
    have two := bisimilar_isBisimulation J observe₂
    exact ⟨fun x y => Bisimilar J observe₁ x y ∧ Bisimilar J observe₂ x y,
      { observe_eq := fun r => Prod.ext (one.observe_eq r.1) (two.observe_eq r.2)
        offers_eq := fun r => one.offers_eq r.1
        accepts_eq := fun r => one.accepts_eq r.1
        next_rel := fun r l offered x accepted =>
          ⟨one.next_rel r.1 l offered x accepted, two.next_rel r.2 l offered x accepted⟩ },
      first, second⟩

/-- **A specialist must keep the classes of everything that acts on the state it reads**: under mixed
actions, its classes are at least as fine as its niche's alone. -/
theorem specialist_mixed {L₂ : Type uL₂} {R₂ : Type uR₂} {J : Labelled W L R} (J₂ : Labelled W L₂ R₂)
    {observe : W → O} {w v : W} (related : Bisimilar (J.sum J₂) observe w v) : Bisimilar J observe w v := by
  obtain ⟨rel, bisim, holds⟩ := related
  exact ⟨rel,
    { observe_eq := bisim.observe_eq
      offers_eq := fun r => funext fun l => congrFun (bisim.offers_eq r) (.inl l)
      accepts_eq := fun r => funext fun l => funext fun x =>
        congrFun (congrFun (bisim.accepts_eq r) (.inl l)) (.inl x)
      next_rel := fun r l offered x accepted => bisim.next_rel r (.inl l) offered (.inl x) accepted },
    holds⟩

/-- **Plurality forced by capacity**: when the joint classes of two consumers do not embed into an agent's
memory states but each consumer's classes do, no one agent serves both, and two specialists do. -/
theorem plurality_of_capacity [Nonempty W] {O₂ : Type uO₂} {V : Type uV} (J : Labelled W L R)
    (observe₁ : W → O) (observe₂ : W → O₂)
    (joint : IsEmpty (Observational J (observePair observe₁ observe₂) ↪ V))
    (first : Nonempty (Observational J observe₁ ↪ V)) (second : Nonempty (Observational J observe₂ ↪ V)) :
    ¬ Serves J (observePair observe₁ observe₂) V ∧ Serves J observe₁ V ∧ Serves J observe₂ V :=
  ⟨fun serves => joint.false (serves_embeds serves).some,
    (serves_iff J observe₁ V).mpr first, (serves_iff J observe₂ V).mpr second⟩

end Mettapedia.GSLT.Scope.NicheCapacity
