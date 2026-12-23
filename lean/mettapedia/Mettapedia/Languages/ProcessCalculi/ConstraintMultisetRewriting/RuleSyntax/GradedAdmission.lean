module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Core
public import Mathlib.Algebra.Order.Quantale

/-!
# The step over a quantale: graded sameness, graded guards, and a resolver

`Firing.Admits` asks two questions of a firing's information: is it solvable, and does the guard hold at
every solution. Both are the two-valued case of a degree. This module gives the degrees over any
commutative quantale `Q` with a unit, lets a resolver decide from them which firings are admitted, and
proves that the step of a program is the case in which every value is the unit or `⊥`.

## The reading

* **Sameness** (`Sameness`) gives two terms of one frame a degree in `Q`. No law is assumed of it: it need
  not be transitive, and it need not be preserved by substitution. An equation store is read by it as a
  product, one factor for each equation (`storeDegree`).
* **Solvability** becomes a supremum over solutions (`solvableDegree`), **entailment** an infimum of
  residuals (`entailDegree`), and a **guard** any `Q`-valued function of the solution, so a guard may be a
  weight.
* **The degree of a firing** (`degree`) is the product of the two when its shapes hold and its selection is
  enabled, and `⊥` otherwise.

## The graded step

A `Grading` of a program is a sameness, a guard for each firing and a **resolver**, which decides from the
degrees of all the firings at the state: a threshold (`threshold`) tests one firing, the best choice
(`best`) compares it with the others. `Grading.Admits` asks for the shapes, the enabled selection and the
resolver's decision, and `Grading.Transition` moves to the result of `RuleSyntax.Core`. States, rules,
openings, selections, information and results are those of `RuleSyntax.Core`. Nothing asks the information
to be solvable exactly, so a near match can fire; the equation it adds stays in the knowledge, with its
degree.

* **Degrees decide** (`weight_decides`): for one firing at one state, a heavier guard admits what a lighter
  one refuses.
* **Knowledge multiplies along a firing** (`storeDegree_result`), for every sameness: at each
  instantiation the degree of the result's knowledge is that of the knowledge before, times the degrees of
  the equations of the takes, the reads and the tells. Where the unit is the greatest value, knowledge
  only refines (`storeDegree_result_le`).

## The step of a program is an instance

* `degree_crisp`: at the indicators of the frame's equality and of the guard, over every commutative
  quantale with a unit, the degree is the indicator of `Firing.Admits`.
* `threshold_crisp`, `best_crisp`, `transition_crisp`: so under either resolver the graded step and the
  step of the program admit the same firings, and reach the same states.
* `toStep_admits_iff`: at the frame's equality, with any guards, every graded step whose resolver refuses
  `⊥` is an `Interface.Step`. The interface asks for knowledge that is solvable exactly, which a near match
  does not leave.

## What each law costs

* Telling is multiplication (`storeDegree_append`), and can only lower a degree when the unit is the
  greatest value (`storeDegree_append_le`).
* Telling one equation twice squares its degree (`storeDegree_twice`). Where the product is not idempotent
  a repeated equation counts twice, so evidence has to be told apart by its occurrence.
* The frame's own equality stays exact: freshness of an opening is stated with it, and the sameness is a
  function beside it. A sameness cut at a threshold need not be the equality of any `Frames`
  (`GradedAdmissionControls.near_not_frames`).

`GradedAdmissionControls` has the instances: one token that a weight admits or refuses, and a row that
only a graded sameness matches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax

open Interface (Frames)
open Interface.Frames (Solution)
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open scoped Quantale

universe uO uT uH uE uOcc uSite uQ uF

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}

namespace GradedAdmission

/-! ## Degrees of stores -/

/-- **A graded sameness**: the degree to which two terms of one frame are the same. No law is assumed. -/
abbrev Sameness (Tm : Obj → Type uT) (Q : Type uQ) := (a : Obj) → Tm a → Tm a → Q

section Degrees

variable {Q : Type uQ} [CommMonoid Q] (X : Frames Tm Hom) (κ : Sameness Tm Q)

/-- The degree to which a solution solves a store: the product over its equations. -/
def storeDegree {a b : Obj} (σ : Hom a b) (store : EquationStore (Tm a)) : Q :=
  (store.map fun e => κ b (X.act σ e.1) (X.act σ e.2)).prod

@[simp] theorem storeDegree_nil {a b : Obj} (σ : Hom a b) : storeDegree X κ σ [] = 1 := rfl

@[simp] theorem storeDegree_cons {a b : Obj} (σ : Hom a b) (e : Equation (Tm a))
    (store : EquationStore (Tm a)) :
    storeDegree X κ σ (e :: store) = κ b (X.act σ e.1) (X.act σ e.2) * storeDegree X κ σ store := by
  simp [storeDegree]

/-- **Telling is multiplication.** -/
theorem storeDegree_append {a b : Obj} (σ : Hom a b) (one two : EquationStore (Tm a)) :
    storeDegree X κ σ (one ++ two) = storeDegree X κ σ one * storeDegree X κ σ two := by
  simp [storeDegree]

/-- **Telling one equation twice squares its degree.** -/
theorem storeDegree_twice {a b : Obj} (σ : Hom a b) (e : Equation (Tm a)) :
    storeDegree X κ σ [e, e] = storeDegree X κ σ [e] * storeDegree X κ σ [e] := by
  simp

variable [CompleteLattice Q]

/-- **The degree of solvability**: the best degree of a solution. -/
def solvableDegree {a : Obj} (store : EquationStore (Tm a)) : Q :=
  ⨆ σ : Solution Hom a, storeDegree X κ σ.2 store

/-- **The degree of entailment**: the worst residual of the observation by the store. -/
def entailDegree {a : Obj} (store : EquationStore (Tm a)) (observation : (b : Obj) → Hom a b → Q) : Q :=
  ⨅ σ : Solution Hom a, storeDegree X κ σ.2 store ⇨ₗ observation σ.1 σ.2

variable [IsQuantale Q]

/-- **Asking to a threshold** is an inequality at each solution. -/
theorem le_entailDegree_iff {a : Obj} (store : EquationStore (Tm a))
    (observation : (b : Obj) → Hom a b → Q) (θ : Q) :
    θ ≤ entailDegree X κ store observation ↔
      ∀ (b : Obj) (σ : Hom a b), θ * storeDegree X κ σ store ≤ observation b σ := by
  unfold entailDegree
  rw [le_iInf_iff]
  constructor
  · intro all b σ
    exact Quantale.leftMulResiduation_le_iff_mul_le.mp (all ⟨b, σ⟩)
  · rintro all ⟨b, σ⟩
    exact Quantale.leftMulResiduation_le_iff_mul_le.mpr (all b σ)

/-- A heavier observation is entailed to a higher degree. -/
theorem entailDegree_mono {a : Obj} (store : EquationStore (Tm a))
    {light heavy : (b : Obj) → Hom a b → Q} (below : ∀ b σ, light b σ ≤ heavy b σ) :
    entailDegree X κ store light ≤ entailDegree X κ store heavy :=
  (le_entailDegree_iff X κ store heavy _).mpr fun b σ =>
    ((le_entailDegree_iff X κ store light _).mp le_rfl b σ).trans (below b σ)

/-- **Where the unit is the greatest value, telling only lowers the degree of a solution.** -/
theorem storeDegree_append_le (integral : (1 : Q) = ⊤) {a b : Obj} (σ : Hom a b)
    (one two : EquationStore (Tm a)) : storeDegree X κ σ (one ++ two) ≤ storeDegree X κ σ one := by
  rw [storeDegree_append]
  calc storeDegree X κ σ one * storeDegree X κ σ two
      ≤ storeDegree X κ σ one * 1 := mul_le_mul_right (integral ▸ le_top) _
    _ = storeDegree X κ σ one := mul_one _

end Degrees

/-! ## The two-valued reading -/

section Crisp

variable {Q : Type uQ} [CommMonoid Q] [CompleteLattice Q]

open Classical in
/-- A proposition as a degree: the unit when it holds, `⊥` when it does not. -/
noncomputable def indicator (p : Prop) : Q := if p then 1 else ⊥

theorem indicator_true {p : Prop} (holds : p) : (indicator p : Q) = 1 := ite_eq_left holds

theorem indicator_false {p : Prop} (fails : ¬ p) : (indicator p : Q) = ⊥ := ite_eq_right fails

theorem indicator_le_one (p : Prop) : (indicator p : Q) ≤ 1 := by
  by_cases h : p
  · exact (indicator_true h).le
  · exact (indicator_false h).trans_le bot_le

/-- The sameness of two values: the frame's own equality. -/
noncomputable def crisp (X : Frames Tm Hom) : Sameness Tm Q := fun _ s t => indicator (X.E s t)

variable [IsQuantale Q] (X : Frames Tm Hom)

theorem indicator_mul (p q : Prop) : (indicator p * indicator q : Q) = indicator (p ∧ q) := by
  by_cases hp : p
  · by_cases hq : q
    · rw [indicator_true hp, indicator_true hq, indicator_true ⟨hp, hq⟩, one_mul]
    · rw [indicator_false hq, indicator_false (show ¬ (p ∧ q) from fun h => hq h.2), Quantale.mul_bot]
  · rw [indicator_false hp, indicator_false (show ¬ (p ∧ q) from fun h => hp h.1), Quantale.bot_mul]

theorem one_residual (w : Q) : (1 : Q) ⇨ₗ w = w := by
  apply le_antisymm
  · have below := Quantale.leftMulResiduation_le_iff_mul_le.mp (le_refl ((1 : Q) ⇨ₗ w))
    rwa [mul_one] at below
  · exact Quantale.leftMulResiduation_le_iff_mul_le.mpr (mul_one w).le

theorem bot_residual (w : Q) : (⊥ : Q) ⇨ₗ w = ⊤ :=
  top_unique (Quantale.leftMulResiduation_le_iff_mul_le.mpr (Quantale.mul_bot.trans_le bot_le))

/-- Read by the frame's equality, a store has degree one at its solutions and `⊥` elsewhere. -/
theorem storeDegree_crisp {a b : Obj} (σ : Hom a b) (store : EquationStore (Tm a)) :
    storeDegree X (crisp X) σ store = (indicator (X.Models σ store) : Q) := by
  induction store with
  | nil => exact (indicator_true (Frames.models_nil (X := X) σ)).symm
  | cons e store ih =>
      rw [storeDegree_cons, ih, crisp, indicator_mul]
      congr 1
      simp [Frames.Models, Frames.Solves]

theorem solvableDegree_crisp {a : Obj} (store : EquationStore (Tm a)) :
    solvableDegree X (crisp X) store = (indicator (X.Solvable store) : Q) := by
  unfold solvableDegree
  simp only [storeDegree_crisp]
  by_cases h : X.Solvable store
  · rw [indicator_true h]
    obtain ⟨b, σ, solved⟩ := h
    exact le_antisymm (iSup_le fun τ => indicator_le_one _)
      (le_iSup_of_le (⟨b, σ⟩ : Solution Hom a) (indicator_true solved).ge)
  · rw [indicator_false h]
    exact iSup_eq_bot.mpr fun τ => indicator_false fun solved => h ⟨τ.1, τ.2, solved⟩

/-- Read by the frame's equality, a store entails a guard to the guard's degree at its worst solution. -/
theorem entailDegree_crisp {a : Obj} (store : EquationStore (Tm a))
    (observation : (b : Obj) → Hom a b → Q) :
    entailDegree X (crisp X) store observation =
      ⨅ (σ : Solution Hom a) (_ : X.Models σ.2 store), observation σ.1 σ.2 := by
  unfold entailDegree
  refine iInf_congr fun σ => ?_
  rw [storeDegree_crisp]
  by_cases h : X.Models σ.2 store
  · rw [indicator_true h, one_residual, iInf_pos h]
  · rw [indicator_false h, bot_residual, iInf_neg h]

end Crisp

/-! ## The degree of a firing -/

section Firing

variable {Q : Type uQ} [CommMonoid Q] [CompleteLattice Q]
variable (X : Frames Tm Hom) {O : Type uOcc} [DecidableEq O] {E : Extensions.{uO, uH, uE} Hom}
  {P : Program.{uO, uT, uSite} Tm} (κ : Sameness Tm Q) (s : State Tm O) (f : Firing O E P s.frame)

open Classical in
/-- **The degree of a firing**, for a guard valued in `Q`. -/
noncomputable def degree (guard : (b : Obj) → Hom (E.target f.ext) b → Q) : Q :=
  if f.Shapes X s ∧ Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) then
    solvableDegree X κ (f.information X s) * entailDegree X κ (f.information X s) guard
  else ⊥

variable [IsQuantale Q]

/-- A heavier guard never lowers the degree of a firing. -/
theorem degree_mono {light heavy : (b : Obj) → Hom (E.target f.ext) b → Q}
    (below : ∀ b σ, light b σ ≤ heavy b σ) :
    degree X κ s f light ≤ degree X κ s f heavy := by
  unfold degree
  split
  · exact mul_le_mul_right (entailDegree_mono X κ _ below) _
  · exact le_rfl

/-- A prepared firing has its guard's degree at the worst solution of its information. -/
theorem degree_of_prepared (prepared : (step X O E P).Prepares f)
    (guard : (b : Obj) → Hom (E.target f.ext) b → Q) :
    degree X (crisp X) s f guard =
      ⨅ (σ : Solution Hom (E.target f.ext)) (_ : X.Models σ.2 (f.information X s)), guard σ.1 σ.2 := by
  rw [degree, ite_eq_left ⟨prepared.1, prepared.2.1⟩, solvableDegree_crisp,
    indicator_true (show X.Solvable (f.information X s) from prepared.2.2), one_mul, entailDegree_crisp]

/-- **A prepared firing with a constant guard has the guard's weight as its degree.** -/
theorem degree_weight (prepared : (step X O E P).Prepares f) (weight : Q) :
    degree X (crisp X) s f (fun _ _ => weight) = weight := by
  rw [degree_of_prepared X s f prepared]
  obtain ⟨b, σ, solved⟩ := prepared.2.2
  exact le_antisymm (iInf₂_le_of_le (⟨b, σ⟩ : Solution Hom (E.target f.ext)) solved le_rfl)
    (le_iInf₂ fun _ _ => le_rfl)

/-- **The two-valued degree is admission**, over every commutative quantale with a unit. -/
theorem degree_crisp :
    degree X (crisp X) s f (fun _ σ => indicator (f.Holds X s σ)) = (indicator (f.Admits X s) : Q) := by
  by_cases prepared : (step X O E P).Prepares f
  · rw [degree_of_prepared X s f prepared]
    obtain ⟨b, σ, solved⟩ := prepared.2.2
    by_cases entailed : X.Entails (f.information X s) (fun _ σ => f.Holds X s σ)
    · rw [indicator_true (show f.Admits X s from ⟨prepared.1, prepared.2.1, prepared.2.2, entailed⟩)]
      exact le_antisymm
        (iInf₂_le_of_le (⟨b, σ⟩ : Solution Hom (E.target f.ext)) solved (indicator_le_one _))
        (le_iInf₂ fun τ holds => (indicator_true (entailed τ.1 τ.2 holds)).ge)
    · rw [indicator_false fun admitted : f.Admits X s => entailed admitted.2.2.2]
      simp only [Frames.Entails, not_forall] at entailed
      obtain ⟨c, τ, solves, fails⟩ := entailed
      exact le_bot_iff.mp
        (iInf₂_le_of_le (⟨c, τ⟩ : Solution Hom (E.target f.ext)) solves (indicator_false fails).le)
  · rw [indicator_false fun admitted : f.Admits X s =>
      prepared ⟨admitted.1, admitted.2.1, admitted.2.2.1⟩]
    unfold degree
    split
    · rename_i shaped
      rw [solvableDegree_crisp, indicator_false (show ¬ X.Solvable (f.information X s) from
        fun solvable => prepared ⟨shaped.1, shaped.2, solvable⟩), Quantale.bot_mul]
    · rfl

end Firing

/-! ## Resolvers and the graded step -/

section Resolvers

variable {Q : Type uQ} [CompleteLattice Q] {F : Type uF}

/-- **A threshold** tests each candidate by its own degree. -/
def threshold (θ : Q) (degrees : F → Q) (f : F) : Prop := θ ≤ degrees f

/-- **The best choice** compares a candidate with all the others: its degree is above `⊥`, and no
candidate has a degree above its own. -/
def best (degrees : F → Q) (f : F) : Prop := degrees f ≠ ⊥ ∧ ∀ g, ¬ degrees f < degrees g

end Resolvers

section Step

variable (O : Type uOcc) [DecidableEq O] (E : Extensions.{uO, uH, uE} Hom)
  (P : Program.{uO, uT, uSite} Tm)

/-- **A grading of a program**: the sameness that reads its equations, the guard of each firing, and the
resolver that decides from the degrees of all the firings at a state. -/
structure Grading (Q : Type uQ) where
  same : Sameness Tm Q
  guard : (s : State Tm O) → (f : Firing O E P s.frame) → (b : Obj) → Hom (E.target f.ext) b → Q
  resolve : (s : State Tm O) → (Firing O E P s.frame → Q) → Firing O E P s.frame → Prop

variable {O E P} {Q : Type uQ} [CommMonoid Q] [CompleteLattice Q] (X : Frames Tm Hom)

namespace Grading

/-- The degree of a firing under a grading. -/
noncomputable def degreeAt (G : Grading O E P Q) (s : State Tm O) (f : Firing O E P s.frame) : Q :=
  degree X G.same s f (G.guard s f)

/-- **Graded admission**: the shapes, the enabled selection, and the resolver's decision. -/
def Admits (G : Grading O E P Q) (s : State Tm O) (f : Firing O E P s.frame) : Prop :=
  f.Shapes X s ∧ Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) ∧
    G.resolve s (G.degreeAt X s) f

/-- **The graded transition**: an admitted firing, to the result of `RuleSyntax.Core`. -/
def Transition (G : Grading O E P Q) (s t : State Tm O) : Prop :=
  ∃ f : Firing O E P s.frame, G.Admits X s f ∧ f.result X s = t

end Grading

/-- Replacement semantics. The scalar is the entire guard. This operation
discards the written checks and collect claims. For a mandatory condition,
use `addThreshold` from GradedGuards or restrict already admitted occurrences.
`GradedRunControls.replacing_changes_admission` separates the readings. -/
noncomputable def weighted (weight : (s : State Tm O) → Firing O E P s.frame → Q) (θ : Q) :
    Grading O E P Q :=
  ⟨crisp X, fun s f _ _ => weight s f, fun _ => threshold θ⟩

/-- The two-valued grading of a program, under a resolver. -/
noncomputable def twoValued (resolve : (s : State Tm O) → (Firing O E P s.frame → Q) →
    Firing O E P s.frame → Prop) : Grading O E P Q :=
  ⟨crisp X, fun s f _ σ => indicator (f.Holds X s σ), resolve⟩

section Knowledge

variable (κ : Sameness Tm Q) (s : State Tm O) (f : Firing O E P s.frame)

omit [CompleteLattice Q] in
/-- A store carried along a morphism has, at an instantiation, the degree of the store at the composite. -/
theorem storeDegree_applyStore {a b c : Obj} (g : Hom a b) (σ : Hom b c) (store : EquationStore (Tm a)) :
    storeDegree X κ σ (X.applyStore g store) = storeDegree X κ (X.comp σ g) store := by
  simp [storeDegree, Frames.applyStore, Function.comp_def, X.act_comp]

omit [CompleteLattice Q] in
/-- **Knowledge multiplies along a firing**: the degree of the knowledge before, times the degrees of the
equations of the takes, the reads and the tells. -/
theorem storeDegree_result {b : Obj} (σ : Hom (E.target f.ext) b) :
    storeDegree X κ (a := E.target f.ext) σ (f.result X s).knowledge =
      storeDegree X κ (X.comp σ (E.weaken f.ext)) s.knowledge *
        storeDegree X κ σ (f.matching X s (f.opened X).take f.selection.taken) *
        storeDegree X κ σ (f.matching X s (f.opened X).read f.selection.read) *
        storeDegree X κ σ (f.opened X).tell := by
  show storeDegree X κ σ (f.information X s) = _
  rw [Firing.information, storeDegree_append, storeDegree_append, storeDegree_append,
    storeDegree_applyStore]

variable [IsQuantale Q]

/-- **Where the unit is the greatest value, knowledge only refines along a firing.** -/
theorem storeDegree_result_le (integral : (1 : Q) = ⊤) {b : Obj} (σ : Hom (E.target f.ext) b) :
    storeDegree X κ (a := E.target f.ext) σ (f.result X s).knowledge ≤
      storeDegree X κ (X.comp σ (E.weaken f.ext)) s.knowledge := by
  show storeDegree X κ σ (f.information X s) ≤ _
  rw [← storeDegree_applyStore, Firing.information, List.append_assoc, List.append_assoc]
  exact storeDegree_append_le X κ integral σ _ _

/-- With a guard that holds everywhere, the degree of a firing is the degree to which its information is
solvable. -/
theorem degree_of_open_guard (integral : (1 : Q) = ⊤) (shaped : f.Shapes X s)
    (enabled : Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit))) :
    degree X κ s f (fun _ _ => 1) = solvableDegree X κ (f.information X s) := by
  have entailed : entailDegree X κ (f.information X s) (fun _ _ => (1 : Q)) = 1 := by
    refine (integral ▸ le_top : _ ≤ (1 : Q)).antisymm ((le_entailDegree_iff X κ _ _ _).mpr fun b σ => ?_)
    rw [integral]
    exact le_top
  rw [degree, ite_eq_left ⟨shaped, enabled⟩, entailed, mul_one]

end Knowledge

section Instances

variable [IsQuantale Q] {s : State Tm O}

/-- **A weight decides a firing.** At one state, for one prepared firing and one threshold, a weight
below the threshold refuses the firing and a weight above it admits it. -/
theorem weight_decides {f : Firing O E P s.frame} (prepared : (step X O E P).Prepares f)
    {θ : Q} {light heavy : (s : State Tm O) → Firing O E P s.frame → Q} (below : ¬ θ ≤ light s f)
    (above : θ ≤ heavy s f) :
    ¬ (weighted X light θ).Admits X s f ∧ (weighted X heavy θ).Admits X s f := by
  have same : ∀ weight : (s : State Tm O) → Firing O E P s.frame → Q,
      (weighted X weight θ).degreeAt X s f = weight s f := fun weight =>
    degree_weight X s f prepared (weight s f)
  refine ⟨fun ⟨_, _, decided⟩ => below ?_, prepared.1, prepared.2.1, ?_⟩
  · exact (same light) ▸ decided
  · exact above.trans (same heavy).ge

theorem degreeAt_twoValued (resolve : (s : State Tm O) → (Firing O E P s.frame → Q) →
    Firing O E P s.frame → Prop) (s : State Tm O) (f : Firing O E P s.frame) :
    (twoValued X resolve).degreeAt X s f = indicator (f.Admits X s) :=
  degree_crisp X s f

/-- **At a threshold, the step of the program is the two-valued graded step.** -/
theorem threshold_crisp {θ : Q} (positive : ¬ θ ≤ ⊥) (bounded : θ ≤ 1) (f : Firing O E P s.frame) :
    (twoValued X fun _ => threshold θ).Admits X s f ↔ (step X O E P).Admits f := by
  constructor
  · rintro ⟨-, -, above⟩
    by_contra refused
    have low : θ ≤ (twoValued X fun _ => threshold θ).degreeAt X s f := above
    rw [degreeAt_twoValued, indicator_false (show ¬ f.Admits X s from refused)] at low
    exact positive low
  · intro admitted
    refine ⟨admitted.1, admitted.2.1, ?_⟩
    show θ ≤ (twoValued X fun _ => threshold θ).degreeAt X s f
    rw [degreeAt_twoValued, indicator_true (show f.Admits X s from admitted)]
    exact bounded

/-- **Under the best choice, the step of the program is the two-valued graded step.** -/
theorem best_crisp (proper : (1 : Q) ≠ ⊥) (f : Firing O E P s.frame) :
    (twoValued (Q := Q) X fun _ => best).Admits X s f ↔ (step X O E P).Admits f := by
  constructor
  · rintro ⟨-, -, chosen⟩
    by_contra refused
    have high : (twoValued (Q := Q) X fun _ => best).degreeAt X s f ≠ ⊥ := chosen.1
    rw [degreeAt_twoValued] at high
    exact high (indicator_false (show ¬ f.Admits X s from refused))
  · intro admitted
    refine ⟨admitted.1, admitted.2.1, ?_, fun g => ?_⟩
    · rw [degreeAt_twoValued, indicator_true (show f.Admits X s from admitted)]
      exact proper
    · rw [degreeAt_twoValued, degreeAt_twoValued, indicator_true (show f.Admits X s from admitted)]
      exact (indicator_le_one _).not_gt

/-- **The transition relation of the program is that of its two-valued graded step.** -/
theorem transition_crisp {θ : Q} (positive : ¬ θ ≤ ⊥) (bounded : θ ≤ 1) (s t : State Tm O) :
    (twoValued (O := O) (E := E) (P := P) X fun _ => threshold θ).Transition X s t ↔
      Transition X O E P s t := by
  constructor
  · rintro ⟨f, admitted, reached⟩
    exact ⟨f, (threshold_crisp X positive bounded f).mp admitted, reached⟩
  · rintro ⟨f, admitted, reached⟩
    exact ⟨f, (threshold_crisp X positive bounded f).mpr admitted, reached⟩

/-- The graded step over the effects of the step of the program. -/
noncomputable def Grading.toStep (G : Grading O E P Q) :
    Interface.Step X O (State Tm O) (fun s => Firing O E P s.frame) :=
  Interface.Step.ofEffect (step X O E P).toEffectCore fun {s} f _ => G.Admits X s f

/-- **At the frame's equality, with any guards, a graded step whose resolver refuses `⊥` is a step of the
interface**: nothing it admits is lost there. -/
theorem toStep_admits_iff (G : Grading O E P Q) (exact : G.same = crisp X)
    (positive : ∀ (s : State Tm O) (degrees : Firing O E P s.frame → Q) (f : Firing O E P s.frame),
      G.resolve s degrees f → degrees f ≠ ⊥) (f : Firing O E P s.frame) :
    (G.toStep X).Admits f ↔ G.Admits X s f := by
  constructor
  · rintro ⟨-, admitted⟩
    exact admitted
  · intro admitted
    refine ⟨⟨admitted.1, admitted.2.1, ?_⟩, admitted⟩
    by_contra unsolvable
    refine positive s _ f admitted.2.2 ?_
    show degree X G.same s f (G.guard s f) = ⊥
    rw [degree, ite_eq_left ⟨admitted.1, admitted.2.1⟩, exact, solvableDegree_crisp,
      indicator_false (show ¬ X.Solvable (f.information X s) from unsolvable), Quantale.bot_mul]

end Instances

end Step

end GradedAdmission

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
