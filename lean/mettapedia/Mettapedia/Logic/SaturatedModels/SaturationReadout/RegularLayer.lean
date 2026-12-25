module

public import Mettapedia.Logic.LP.Semantics
public import Mettapedia.Logic.SaturatedModels.RegularQuotientModel

/-!
# A tree automaton as the least model of a definite program

Let `A` be a deterministic bottom-up tree automaton (`Regular.DTA`): it gives every closed term a state
and accepts an atom when the states of its arguments are accepted for its predicate. `A.interp` is the
set of accepted closed atoms. This file proves when `A.interp` is the least Herbrand model of a definite
program `prog`, and that membership is then decided by running the automaton.

* `Reps`: a representative closed term for each state that has one, closed under the transitions. Then
  every state of a closed term has a representative, so a check over represented states covers all
  closed terms.
* `ClosedUnder`: for every clause and every assignment of represented states to the variables, accepted
  conditions give an accepted conclusion. This makes `A.interp` a model (`isModel_of_closed`), hence it
  contains the least model. A model alone is an over-approximation: absence from the least model is not
  read from it.
* `Justified`: every accepted atom is the conclusion of a clause instance whose conditions are accepted
  and smaller: of lower rank, or of equal rank and smaller size. This gives the converse
  (`interp_subset_least`), by well-founded induction on (rank, size). Conditions with variables that do
  not occur in the conclusion are allowed exactly when they are of lower rank.
* `exact`: both together; `decideLeast` evaluates a closed atom by running `A`.

The conditions are propositions about the certificate. For a concrete certificate over finite data they
are decided by the kernel (see `Template`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular

universe u v w

variable {σ : LPSignature.{u, u, v, u}} {Q : Type w}

/-! ## Sizes -/

/-- The number of symbols of a closed term. -/
def gsize : GroundTerm σ → ℕ
  | .const _ => 1
  | .app _ ts => 1 + ∑ i, gsize (ts i)

/-- The size of a closed atom: the sum of the sizes of its arguments. -/
def aweight (a : GroundAtom σ) : ℕ := ∑ i, gsize (a.args i)

/-! ## Represented states -/

/-- A representative for some states, closed under the transitions of `A`. -/
structure Reps (A : DTA σ Q) where
  rep : Q → Option (GroundTerm σ)
  rep_state : ∀ q t, rep q = some t → A.evalGround t = q
  const_closed : ∀ c, (rep (A.constState c)).isSome
  fun_closed : ∀ f (qs : Fin (σ.functionArity f) → Q), (∀ i, (rep (qs i)).isSome) →
    (rep (A.funState f qs)).isSome

variable {A : DTA σ Q}

/-- A represented state. -/
def Reps.Inh (R : Reps A) (q : Q) : Prop := (R.rep q).isSome

instance Reps.decInh (R : Reps A) (q : Q) : Decidable (R.Inh q) :=
  inferInstanceAs (Decidable ((R.rep q).isSome = true))

/-- The state of every closed term is represented. -/
theorem Reps.reached (R : Reps A) : ∀ t : GroundTerm σ, R.Inh (A.evalGround t)
  | .const c => R.const_closed c
  | .app f ts => R.fun_closed f _ fun i => R.reached (ts i)

/-- A represented state is the state of a closed term. -/
theorem Reps.witness (R : Reps A) {q : Q} (h : R.Inh q) : ∃ t : GroundTerm σ, A.evalGround t = q := by
  unfold Reps.Inh at h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  exact ⟨t, R.rep_state q t ht⟩

/-! ## Accepting atoms -/

/-- Acceptance of an open atom under a state assignment. -/
def acceptsAt (A : DTA σ Q) (qρ : σ.vars → Q) (a : Atom σ) : Bool :=
  A.relState a.symbol (fun i => A.evalTerm qρ (a.args i))

theorem groundAtom_mem_interp (g : Grounding σ) (a : Atom σ) :
    g.groundAtom a ∈ A.interp ↔ acceptsAt A (fun x => A.evalGround (g x)) a = true := by
  change A.relState a.symbol (fun i => A.evalGround (g.groundTerm (a.args i))) = true ↔ _
  simp only [acceptsAt, DTA.evalGround_groundTerm]

/-! ## Closure: `A.interp` is a model -/

/-- For every clause and every assignment of represented states, accepted conditions give an accepted
conclusion. -/
def ClosedUnder (A : DTA σ Q) (R : Reps A) (prog : Program σ) : Prop :=
  ∀ c ∈ prog, ∀ qρ : σ.vars → Q, (∀ x, R.Inh (qρ x)) →
    (∀ b ∈ c.body, acceptsAt A qρ b = true) → acceptsAt A qρ c.head = true

/-- The knowledge base of a program without separate facts. -/
def kbOf (prog : Program σ) : KnowledgeBase σ := ⟨prog, ∅⟩

theorem isModel_of_closed {R : Reps A} {prog : Program σ} (h : ClosedUnder A R prog) :
    isModel (kbOf prog) A.interp := by
  rw [isModel, T_P_LP_le_iff]
  refine ⟨Set.empty_subset _, ?_⟩
  intro c g hc hbody
  rw [groundAtom_mem_interp]
  exact h c hc _ (fun x => R.reached (g x)) fun b hb => (groundAtom_mem_interp g b).mp (hbody b hb)

/-- The least model is contained in `A.interp`. -/
theorem least_subset_interp {R : Reps A} {prog : Program σ} (h : ClosedUnder A R prog) :
    leastHerbrandModel (kbOf prog) ⊆ A.interp :=
  leastHerbrandModel_is_least _ _ (isModel_of_closed h)

/-! ## Justification: `A.interp` is contained in the least model -/

/-- The measure of an atom: its rank, then its size. -/
def measure (rank : σ.relationSymbols → ℕ) (a : GroundAtom σ) : ℕ ×ₗ ℕ :=
  toLex (rank a.symbol, aweight a)

theorem measure_lt_of_rank {rank : σ.relationSymbols → ℕ} {a b : GroundAtom σ}
    (h : rank b.symbol < rank a.symbol) : measure rank b < measure rank a :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

theorem measure_lt_of_weight {rank : σ.relationSymbols → ℕ} {a b : GroundAtom σ}
    (h₁ : rank b.symbol = rank a.symbol) (h₂ : aweight b < aweight a) : measure rank b < measure rank a :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h₁, h₂⟩)

/-- Every atom of `I` is the conclusion of a clause instance whose conditions are in `I` and smaller. -/
def JustifiedSet (I : Interpretation σ) (prog : Program σ) (rank : σ.relationSymbols → ℕ) : Prop :=
  ∀ a ∈ I, ∃ c ∈ prog, ∃ g : Grounding σ, g.groundAtom c.head = a ∧
    ∀ b ∈ c.body, g.groundAtom b ∈ I ∧ measure rank (g.groundAtom b) < measure rank a

/-- A justified set is contained in the least model. -/
theorem subset_least_of_justified {I : Interpretation σ} {prog : Program σ} {rank : σ.relationSymbols → ℕ}
    (h : JustifiedSet I prog rank) : I ⊆ leastHerbrandModel (kbOf prog) := by
  have wf : WellFounded (fun a b : GroundAtom σ => measure rank a < measure rank b) :=
    InvImage.wf (measure rank) wellFounded_lt
  intro a ha
  induction a using wf.induction with
  | _ a ih =>
    obtain ⟨c, hc, g, rfl, hbody⟩ := h _ ha
    exact leastHerbrandModel_clause _ c hc g fun b hb => ih _ (hbody b hb).2 (hbody b hb).1

/-- Composition of layers: a model of the program all of whose atoms are justified is the least model.
The layers may be read off differently (an automaton below, a recursion above); only these two
properties of their union are needed. -/
theorem least_eq_of_model_justified {I : Interpretation σ} {prog : Program σ} {rank : σ.relationSymbols → ℕ}
    (hm : isModel (kbOf prog) I) (hj : JustifiedSet I prog rank) : leastHerbrandModel (kbOf prog) = I :=
  Set.Subset.antisymm (leastHerbrandModel_is_least _ _ hm) (subset_least_of_justified hj)

/-- Every accepted atom is the conclusion of a clause instance with accepted, smaller conditions. -/
def Justified (A : DTA σ Q) (prog : Program σ) (rank : σ.relationSymbols → ℕ) : Prop :=
  JustifiedSet A.interp prog rank

theorem interp_subset_least {prog : Program σ} {rank : σ.relationSymbols → ℕ}
    (h : Justified A prog rank) : A.interp ⊆ leastHerbrandModel (kbOf prog) :=
  subset_least_of_justified h

/-- Closure and justification: the automaton is the least model. -/
theorem exact {R : Reps A} {prog : Program σ} {rank : σ.relationSymbols → ℕ}
    (hc : ClosedUnder A R prog) (hj : Justified A prog rank) :
    leastHerbrandModel (kbOf prog) = A.interp :=
  Set.Subset.antisymm (least_subset_interp hc) (interp_subset_least hj)

/-- Running the automaton decides the least model. -/
def decideLeast (A : DTA σ Q) (a : GroundAtom σ) : Bool :=
  A.relState a.symbol (fun i => A.evalGround (a.args i))

theorem decideLeast_iff {R : Reps A} {prog : Program σ} {rank : σ.relationSymbols → ℕ}
    (hc : ClosedUnder A R prog) (hj : Justified A prog rank) (a : GroundAtom σ) :
    decideLeast A a = true ↔ a ∈ leastHerbrandModel (kbOf prog) := by
  rw [exact hc hj]
  rfl

end Mettapedia.Logic.SaturatedModels.SaturationReadout
