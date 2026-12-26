module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-!
# Local choice, affected parties and voluntary play

Two boundaries of a discretionary activity. Who needs a voice when a
participant chooses it? Can a participant still withdraw after later moves?
These models leave evidence, thresholds, permissions and intrinsic values
as parameters. They do not identify a participant's experience from behavior.

For the motivating notion of acting for the pleasure of the activity see
David Graeber, *What's the Point If We Can't Have Fun?* (2014).
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.VoluntaryPlay

variable {Person World State : Type}

/-- Include the chooser and anyone materially affected in at least one
credible world. Impact measures magnitude in a party-specific scale.
Membership means standing in the decision, without assigning veto power. -/
def scope (actor : Person) (credible : Set World)
    (impact : World → Person → ℚ) (threshold : Person → ℚ) : Set Person :=
  {p | p = actor ∨ ∃ w ∈ credible, threshold p < impact w p}

/-- Exact least scope that covers all credible worlds. The evidence model
and the threshold for each party remain substantive choices. -/
theorem covers_iff (actor : Person) (credible : Set World)
    (impact : World → Person → ℚ) (threshold : Person → ℚ) (group : Set Person) :
    scope actor credible impact threshold ⊆ group ↔
      actor ∈ group ∧ ∀ w ∈ credible, ∀ p, threshold p < impact w p → p ∈ group := by
  constructor
  · intro h
    exact ⟨h (Or.inl rfl), fun w hw p hp => h (Or.inr ⟨w, hw, hp⟩)⟩
  · rintro ⟨ha, he⟩ p (rfl | ⟨w, hw, hp⟩)
    · exact ha
    · exact he w hw p hp

theorem local_iff (actor : Person) (credible : Set World)
    (impact : World → Person → ℚ) (threshold : Person → ℚ) :
    scope actor credible impact threshold = {actor} ↔
      ∀ p, p ≠ actor → ∀ w ∈ credible, impact w p ≤ threshold p := by
  constructor
  · intro h p hp w hw
    by_contra! hgt
    have mem : p ∈ scope actor credible impact threshold := Or.inr ⟨w, hw, hgt⟩
    exact hp (h ▸ mem : p ∈ ({actor} : Set Person))
  · intro h
    apply Set.Subset.antisymm
    · rintro p (rfl | ⟨w, hw, hp⟩)
      · exact Set.mem_singleton _
      · by_contra ne
        exact (not_lt.mpr (h p ne w hw)) hp
    · exact Set.singleton_subset_iff.mpr (Or.inl rfl)

/-- Greater uncertainty or a lower threshold can only widen this scope. -/
theorem scope_mono (actor : Person) {a b : Set World} (worlds : a ⊆ b)
    (impact : World → Person → ℚ) {high low : Person → ℚ}
    (cut : ∀ p, low p ≤ high p) :
    scope actor a impact high ⊆ scope actor b impact low := by
  rintro p (h | ⟨w, hw, hp⟩)
  · exact Or.inl h
  · exact Or.inr ⟨w, worlds hw, (cut p).trans_lt hp⟩

/-- All feasible moves in this session, including another participant's
moves. The exit predicate can require a practical and penalty-free exit. -/
def CanLeave (move : State → State → Prop) (exit : State → Prop) (s : State) :=
  ∀ t, Relation.ReflTransGen move s t → exit t

theorem canLeave_iff (move : State → State → Prop) (exit : State → Prop) (s : State) :
    CanLeave move exit s ↔ exit s ∧ ∀ t, move s t → CanLeave move exit t := by
  constructor
  · intro h
    exact ⟨h s .refl, fun t m u more => h u (more.head m)⟩
  · intro h t path
    rcases path.cases_head with rfl | ⟨u, m, more⟩
    · exact h.1
    · exact h.2 u m t more

/-- The largest invariant region in which withdrawal remains possible.
An implementation can certify a smaller region by checking its steps. -/
theorem certify {move : State → State → Prop} {exit region : State → Prop}
    (can : ∀ s, region s → exit s)
    (closed : ∀ s t, region s → move s t → region t)
    {s : State} (start : region s) : CanLeave move exit s := by
  intro t path
  apply can
  induction path with
  | refl => exact start
  | tail _ step ih => exact closed _ _ ih step

/-- A choice to enter is insufficient if one move can remove the exit. -/
theorem consent_at_entry_insufficient :
    let move := fun s t : Bool => s = false ∧ t = true
    let exit := fun s : Bool => s = false
    exit false ∧ ¬ CanLeave move exit false := by
  exact ⟨rfl, fun h => Bool.noConfusion (h true (.single ⟨rfl, rfl⟩))⟩

/-- The outside option can include the value of rest. A common external
payoff cancels. No instrumental learning benefit is required. -/
theorem for_its_own_sake (external enjoyment cost rest : ℚ) :
    external + rest < external + enjoyment - cost ↔ cost + rest < enjoyment := by
  constructor <;> intro <;> linarith

/-! ## One-step control

In the deterministic, noiseless case the distinct reachable observations
form an alphabet the participant can deliberately select from. Count
distinguishable outcomes, rather than multiple labels for the same action.
This is the operational alphabet size, not a stochastic channel model.
-/

variable {Action Outcome : Type} [DecidableEq Outcome]

def options (see : Action → Outcome) (menu : Finset Action) := menu.image see

/-- Any observation codebook drawn from the action menu can be decoded
without error only up to the number of reachable outcomes. Conversely
each reachable outcome can be produced on demand. -/
theorem alphabet (see : Action → Outcome) (menu : Finset Action) :
    (∀ codes : Finset Outcome,
      (∀ y ∈ codes, ∃ a ∈ menu, see a = y) → codes.card ≤ (options see menu).card) ∧
    (∀ y ∈ options see menu, ∃ a ∈ menu, see a = y) := by
  exact ⟨fun _ h => Finset.card_le_card fun _ hy => Finset.mem_image.mpr (h _ hy),
    fun _ hy => Finset.mem_image.mp hy⟩

/-- Offering an additional move increases one-step control exactly when
it adds a distinguishable consequence. -/
theorem more_options [DecidableEq Action] (see : Action → Outcome)
    (menu : Finset Action) (a : Action) :
    (options see menu).card < (options see (insert a menu)).card ↔
      see a ∉ options see menu := by
  unfold options
  rw [Finset.image_insert]
  by_cases h : see a ∈ menu.image see
  · simp [Finset.insert_eq_of_mem h, h]
  · simp [Finset.card_insert_of_notMem h, h]

/-- A requested intervention can give its requester a new option while
removing one from a different person. The action sets have equal size. -/
theorem control_can_shift :
    ∃ before after : Bool → Bool → Bool,
      (options (before true) Finset.univ).card < (options (after true) Finset.univ).card ∧
      (options (after false) Finset.univ).card < (options (before false) Finset.univ).card := by
  exact ⟨fun p a => !p && a, fun p a => p && a, by decide⟩

end Mettapedia.CognitiveArchitecture.VoluntaryPlay
