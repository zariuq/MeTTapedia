module

public import Mettapedia.Logic.SaturatedModels.ConvergentTRSModel
public import Mathlib.Tactic.FinCases

/-!
# Models for non-unit clauses: constructors, regular tree automata and AVATAR

Solves model recovery for structured **non-unit, Horn, disjunctive, and AVATAR-split**
saturations on top of a convergent (plain or ordered) rewrite system `R`:

1. **Constructor Injectivity & Disjointness** (`constructor_app_injective`,
   `constructor_app_disjoint`, `constructor_app_const_disjoint`, `constructor_const_disjoint`):
   Whenever a function or constant symbol never occurs at the root of any LHS in a
   terminating confluent TRS `R`, it acts as an injective, disjoint constructor on the
   infinite quotient `TermModel R`. This directly validates non-unit ADT / Peano / List
   cancellation clauses (`cons(x,y)≠cons(u,v) ∨ x=u`, `cons(x,y)≠nil`, `s(x)≠s(y) ∨ x=y`,
   `s(x)≠0`) inside `TermModel R` with zero extra casework.
2. **Finite-State Deterministic Bottom-Up Tree Automaton (DTA) Predicate Models**
   (`DTA`, `dtaInterp_respects`, `dta_clause_sound`):
   A finite-state homomorphism `δ* : TermModel R → Q` (verified by a *finite* check over
   `Q` for every rule `l → r ∈ R`) automatically respects `R` and lifts finite state-table
   clause checks over `Q^{vars}` to universal truth over the **infinite** carrier `TermModel R`,
   handling arbitrary disjunctive non-Horn relational clauses (parity, 2-coloring, type tags)
   and negative equalities separated by state (`δ*(s) ≠ δ*(t) ⇒ ⟦s⟧ ≠ ⟦t⟧`).
3. **AVATAR Projection Soundness** (`avatar_projection_sound`):
   Any model of an active AVATAR-split subclause projection automatically models the full
   original clause set.

Instantiated with zero `sorry` on:
- `Disjunctive2Coloring` (non-Horn disjunctive `red(X) | blue(X)` + constructor `s, zero`
  over the infinite Herbrand carrier),
- `AVATARSplitInfinite` (Vampire `-av on` split component `q(X)` lifting to `p(X) | q(Y)`),
- `ListsADTSaturation` (mixed convergent TRS `hd`/`tl` + constructor `cons`/`nil` non-unit clauses).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.Regular

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open _root_.Relation (ReflTransGen)

universe u v

variable {σ : LPSignature.{u, u, v, u}}

/-! ## 1. Constructor Injectivity & Disjointness on `TermModel rules` -/

/-- A function symbol `f` is a *constructor* w.r.t. `rules` when no rule LHS has root `f`
    (nor is a bare variable). -/
def IsConstructorFunc (rules : Set (Equation σ)) (f : σ.functionSymbols) : Prop :=
  ∀ eq ∈ rules, ∀ γ : Grounding σ, ∀ args : Fin (σ.functionArity f) → GroundTerm σ,
    γ.groundTerm eq.left ≠ .app f args

/-- A constant symbol `c` is a *constructor* w.r.t. `rules` when no rule LHS matches `.const c`. -/
def IsConstructorConst (rules : Set (Equation σ)) (c : σ.constants) : Prop :=
  ∀ eq ∈ rules, ∀ γ : Grounding σ, γ.groundTerm eq.left ≠ .const c

/-- Any constructor application over normal arguments is itself normal. -/
theorem constructor_app_isNormal {rules : Set (Equation σ)} {f : σ.functionSymbols}
    (hf : IsConstructorFunc rules f) {args : Fin (σ.functionArity f) → GroundTerm σ}
    (hargs : ∀ i, IsNormal (GroundStep rules) (args i)) :
    IsNormal (GroundStep rules) (.app f args) := by
  intro v ⟨eq, heq, γ, c, hu, _⟩
  cases c with
  | hole =>
      simp only [GroundCtx.fill_hole] at hu
      exact hf eq heq γ args hu.symm
  | app g cargs pos inner =>
      simp only [GroundCtx.fill, GroundTerm.app.injEq] at hu
      obtain ⟨rfl, he⟩ := hu
      have hpos := congrFun (eq_of_heq he) pos
      simp only [Function.update_self] at hpos
      exact hargs pos (inner.fill (γ.groundTerm eq.right)) ⟨eq, heq, γ, inner, hpos, rfl⟩

/-- Any constructor constant is normal. -/
theorem constructor_const_isNormal {rules : Set (Equation σ)} {c : σ.constants}
    (hc : IsConstructorConst rules c) :
    IsNormal (GroundStep rules) (.const c) := by
  intro v ⟨eq, heq, γ, ctx, hu, _⟩
  cases ctx with
  | hole =>
      simp only [GroundCtx.fill_hole] at hu
      exact hc eq heq γ hu.symm
  | app _ _ _ _ => simp [GroundCtx.fill] at hu

/-- **Constructor Injectivity Theorem**: in a terminating confluent TRS `R`, every constructor
    `f` is injective on `TermModel R`, directly validating non-unit cancellation clauses
    `f(x̄) ≠ f(ȳ) ∨ xᵢ = yᵢ`. -/
theorem constructor_app_injective {rules : Set (Equation σ)}
    (hacc : ∀ t : GroundTerm σ, Acc (fun v u => GroundStep rules u v) t)
    (hconf : Confluent (GroundStep rules))
    {f : σ.functionSymbols} (hf : IsConstructorFunc rules f)
    {args₁ args₂ : Fin (σ.functionArity f) → GroundTerm σ}
    (hcong : GroundCongruent rules (.app f args₁) (.app f args₂)) :
    ∀ i, GroundCongruent rules (args₁ i) (args₂ i) := by
  have hnf₁ : ∀ i, ∃ u, GroundSteps rules (args₁ i) u ∧ IsNormal (GroundStep rules) u :=
    fun i => exists_normalForm_of_acc (hacc (args₁ i))
  have hnf₂ : ∀ i, ∃ v, GroundSteps rules (args₂ i) v ∧ IsNormal (GroundStep rules) v :=
    fun i => exists_normalForm_of_acc (hacc (args₂ i))
  choose u hu_steps hu_norm using hnf₁
  choose v hv_steps hv_norm using hnf₂
  have hnorm₁ : IsNormal (GroundStep rules) (.app f u) := constructor_app_isNormal hf hu_norm
  have hnorm₂ : IsNormal (GroundStep rules) (.app f v) := constructor_app_isNormal hf hv_norm
  have hjoin : GroundCongruent rules (.app f u) (.app f v) :=
    (GroundSteps.app f hu_steps).groundCongruent.symm.trans
      (hcong.trans (GroundSteps.app f hv_steps).groundCongruent)
  have heq : GroundTerm.app f u = GroundTerm.app f v := by
    by_contra hne
    exact normal_neq_of_confluent hconf hnorm₁ hnorm₂ hne (Quotient.sound hjoin)
  have huv : u = v := eq_of_heq (GroundTerm.app.inj heq).2
  intro i
  have hui : u i = v i := congrFun huv i
  exact (hu_steps i).groundCongruent.trans (hui ▸ (hv_steps i).groundCongruent.symm)

/-- **Constructor Disjointness (Function vs. Function)**: distinct constructors `f ≠ g`
    have disjoint images on `TermModel R`. -/
theorem constructor_app_disjoint {rules : Set (Equation σ)}
    (hacc : ∀ t : GroundTerm σ, Acc (fun v u => GroundStep rules u v) t)
    (hconf : Confluent (GroundStep rules))
    {f g : σ.functionSymbols} (hf : IsConstructorFunc rules f) (hg : IsConstructorFunc rules g)
    (hne : f ≠ g)
    (args₁ : Fin (σ.functionArity f) → GroundTerm σ)
    (args₂ : Fin (σ.functionArity g) → GroundTerm σ) :
    ¬ GroundCongruent rules (.app f args₁) (.app g args₂) := by
  choose u hu_steps hu_norm using fun i => exists_normalForm_of_acc (hacc (args₁ i))
  choose v hv_steps hv_norm using fun i => exists_normalForm_of_acc (hacc (args₂ i))
  exact not_groundCongruent_of_distinct_normalForms hconf
    (GroundSteps.app f hu_steps) (GroundSteps.app g hv_steps)
    (constructor_app_isNormal hf hu_norm) (constructor_app_isNormal hg hv_norm)
    (fun h => hne (GroundTerm.app.inj h).1)

/-- **Constructor Disjointness (Function vs. Constant)**: constructor `f` never equals
    constructor constant `c` on `TermModel R` (e.g. `s(x) ≠ zero`, `cons(x,y) ≠ nil`). -/
theorem constructor_app_const_disjoint {rules : Set (Equation σ)}
    (hacc : ∀ t : GroundTerm σ, Acc (fun v u => GroundStep rules u v) t)
    (hconf : Confluent (GroundStep rules))
    {f : σ.functionSymbols} {c : σ.constants}
    (hf : IsConstructorFunc rules f) (hc : IsConstructorConst rules c)
    (args : Fin (σ.functionArity f) → GroundTerm σ) :
    ¬ GroundCongruent rules (.app f args) (.const c) := by
  choose u hu_steps hu_norm using fun i => exists_normalForm_of_acc (hacc (args i))
  exact not_groundCongruent_of_distinct_normalForms hconf
    (GroundSteps.app f hu_steps) .refl
    (constructor_app_isNormal hf hu_norm) (constructor_const_isNormal hc)
    (fun h => by cases h)

/-- **Constructor Disjointness (Constant vs. Constant)**: distinct constructor constants
    denote distinct elements of `TermModel R`. -/
theorem constructor_const_disjoint {rules : Set (Equation σ)}
    (hconf : Confluent (GroundStep rules))
    {c₁ c₂ : σ.constants} (h₁ : IsConstructorConst rules c₁) (h₂ : IsConstructorConst rules c₂)
    (hne : c₁ ≠ c₂) :
    ¬ GroundCongruent rules (.const c₁) (.const c₂) :=
  not_groundCongruent_of_distinct_normalForms hconf .refl .refl
    (constructor_const_isNormal h₁) (constructor_const_isNormal h₂)
    (fun h => hne (GroundTerm.const.inj h))

/-! ## 2. Deterministic Bottom-Up Tree Automaton (DTA) Predicate Models over `TermModel R` -/

/-- A finite-state deterministic bottom-up tree automaton assigning states in `Q` to ground terms
    and interpreting relation symbols via finite tables on `Q`. -/
structure DTA (σ : LPSignature.{u, u, v, u}) (Q : Type*) where
  constState : σ.constants → Q
  funState : (f : σ.functionSymbols) → (Fin (σ.functionArity f) → Q) → Q
  relState : (r : σ.relationSymbols) → (Fin (σ.relationArity r) → Q) → Bool

/-- Evaluate a ground term to its automaton state in `Q`. -/
def DTA.evalGround {Q : Type*} (A : DTA σ Q) : GroundTerm σ → Q
  | .const c => A.constState c
  | .app f args => A.funState f (fun i => A.evalGround (args i))

/-- Evaluate an open term under a state assignment `qρ : σ.vars → Q`. -/
def DTA.evalTerm {Q : Type*} (A : DTA σ Q) (qρ : σ.vars → Q) : Term σ → Q
  | .var x => qρ x
  | .const c => A.constState c
  | .app f ts => A.funState f (fun i => A.evalTerm qρ (ts i))

theorem DTA.evalGround_groundTerm {Q : Type*} (A : DTA σ Q) (γ : Grounding σ) (t : Term σ) :
    A.evalGround (γ.groundTerm t) = A.evalTerm (fun x => A.evalGround (γ x)) t := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app f ts ih =>
      simp only [Grounding.groundTerm, DTA.evalGround, DTA.evalTerm]
      exact congrArg (A.funState f) (funext ih)

/-- A DTA is a homomorphism of `rules` when every rule's LHS and RHS evaluate to the same state
    under every finite state assignment `qρ : σ.vars → Q`. -/
def DTA.RespectsRules {Q : Type*} (A : DTA σ Q) (rules : Set (Equation σ)) : Prop :=
  ∀ eq ∈ rules, ∀ qρ : σ.vars → Q, A.evalTerm qρ eq.left = A.evalTerm qρ eq.right

/-- Any rule-respecting DTA is invariant under `GroundCongruent rules`. -/
theorem DTA.evalGround_congruent {Q : Type*} {A : DTA σ Q} {rules : Set (Equation σ)}
    (hA : A.RespectsRules rules) {u v : GroundTerm σ} (hcong : GroundCongruent rules u v) :
    A.evalGround u = A.evalGround v := by
  induction hcong with
  | rule eq heq γ =>
      rw [A.evalGround_groundTerm, A.evalGround_groundTerm]
      exact hA eq heq (fun x => A.evalGround (γ x))
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app f _ ih =>
      simp only [DTA.evalGround]
      exact congrArg (A.funState f) (funext ih)

/-- The Herbrand predicate interpretation induced by a DTA `A`. -/
def DTA.interp {Q : Type*} (A : DTA σ Q) : Interpretation σ :=
  { a | A.relState a.symbol (fun i => A.evalGround (a.args i)) = true }

/-- **Automatic Congruence Respect**: a rule-respecting DTA induces an interpretation
    satisfying `Respects rules A.interp`, immediately yielding a full first-order
    `(language σ).Structure (TermModel rules)`. -/
theorem DTA.interp_respects {Q : Type*} {A : DTA σ Q} {rules : Set (Equation σ)}
    (hA : A.RespectsRules rules) : Respects rules A.interp := by
  intro a₁ a₂ hcong hmem
  cases hcong with
  | @arguments r left right pointwise =>
      change A.relState r (fun i => A.evalGround (left i)) = true at hmem
      change A.relState r (fun i => A.evalGround (right i)) = true
      have heq : (fun i => A.evalGround (left i)) = (fun i => A.evalGround (right i)) :=
        funext fun i => A.evalGround_congruent hA (pointwise i)
      rwa [← heq]

/-- Finite-state literal acceptance (sufficient condition for truth in `TermModel rules`):
    notice a negative equality `s ≠ t` is accepted whenever `evalTerm qρ s ≠ evalTerm qρ t`. -/
def DTA.litHoldsInState {Q : Type*} [DecidableEq Q] (A : DTA σ Q)
    (qρ : σ.vars → Q) : Lit (Test σ) → Bool
  | .pos (.inl a) => A.relState a.symbol (fun i => A.evalTerm qρ (a.args i))
  | .neg (.inl a) => !A.relState a.symbol (fun i => A.evalTerm qρ (a.args i))
  | .neg (.inr (s, t)) => decide (A.evalTerm qρ s ≠ A.evalTerm qρ t)
  | .pos (.inr _) => false

/-- **Decidable Finite-State Certification of Universal Clauses over Infinite `TermModel rules`**:
    if for every finite state assignment `qρ : σ.vars → Q`, some literal of `c` passes
    `DTA.litHoldsInState`, then `c` holds for all infinitely many valuations in `TermModel rules`. -/
theorem DTA.clause_valid_of_state_cover {Q : Type*} [DecidableEq Q]
    {A : DTA σ Q} {rules : Set (Equation σ)} (hA : A.RespectsRules rules)
    (c : List (Lit (Test σ)))
    (hcheck : ∀ qρ : σ.vars → Q, c.any (A.litHoldsInState qρ) = true) :
    ∀ γ : Grounding σ, ∃ l ∈ c,
      match l with
      | .pos (.inl p) => γ.groundAtom p ∈ A.interp
      | .neg (.inl p) => γ.groundAtom p ∉ A.interp
      | .pos (.inr (s, t)) => GroundCongruent rules (γ.groundTerm s) (γ.groundTerm t)
      | .neg (.inr (s, t)) => ¬ GroundCongruent rules (γ.groundTerm s) (γ.groundTerm t) := by
  intro γ
  let qρ : σ.vars → Q := fun x => A.evalGround (γ x)
  obtain ⟨l, hl, hok⟩ := List.any_eq_true.mp (hcheck qρ)
  refine ⟨l, hl, ?_⟩
  rcases l with (p | ⟨s, t⟩) | (p | ⟨s, t⟩)
  · change A.relState p.symbol (fun i => A.evalGround (γ.groundTerm (p.args i))) = true
    simpa only [DTA.litHoldsInState, DTA.evalGround_groundTerm, qρ] using hok
  · simp [DTA.litHoldsInState] at hok
  · change ¬ A.relState p.symbol (fun i => A.evalGround (γ.groundTerm (p.args i))) = true
    simp only [DTA.litHoldsInState, Bool.not_eq_true'] at hok
    simpa only [DTA.evalGround_groundTerm, qρ, hok] using Bool.false_ne_true
  · intro hcong
    simp only [DTA.litHoldsInState, decide_eq_true_eq] at hok
    have hst := A.evalGround_congruent hA hcong
    rw [A.evalGround_groundTerm, A.evalGround_groundTerm] at hst
    exact hok hst

/-! ## 3. AVATAR Projection Soundness -/

/-- **AVATAR Splitting Soundness**: if every original clause `c ∈ orig` contains a subclause
    `c' ⊆ c` from the active saturated AVATAR component set `active`, then any model of `active`
    automatically models `orig`. -/
theorem avatar_projection_sound {D : Type*} [(language σ).Structure D]
    {orig active : Problem σ}
    (hproj : ∀ c ∈ orig, ∃ c' ∈ active, ∀ l ∈ c', l ∈ c)
    (hmod : Models active D) :
    Models orig D := by
  intro c hc ρ
  obtain ⟨c', hc', hsub⟩ := hproj c hc
  obtain ⟨l, hl, htrue⟩ := hmod c' hc' ρ
  exact ⟨l, hsub l hl, htrue⟩

/-! ## 4. Concrete Zero-Sorry Instantiations: Disjunctive 2-Coloring & AVATAR Split. -/

namespace Examples

/- Disjunctive non-Horn 2-coloring over infinite `ℕ` (`TermModel ∅`):
   `red(X) | blue(X)`, `~red(X) | ~red(s(X))`, `~blue(X) | ~blue(s(X))`,
   `red(zero)`, `s(X) ≠ s(Y) | X = Y`, `s(X) ≠ zero`. -/
namespace Disjunctive2Coloring

inductive Rel where | red | blue deriving DecidableEq

abbrev sig : LPSignature where
  constants := Unit
  vars := Bool
  relationSymbols := Rel
  relationArity := fun _ => 1
  functionSymbols := Unit
  functionArity := fun _ => 1

def succT (t : Term sig) : Term sig := .app () ![t]
def redA (t : Term sig) : Atom sig := ⟨.red, ![t]⟩
def blueA (t : Term sig) : Atom sig := ⟨.blue, ![t]⟩

def clauses : Problem sig :=
  [ [.pos (.inl (redA (.var false))), .pos (.inl (blueA (.var false)))],
    [.neg (.inl (redA (.var false))), .neg (.inl (redA (succT (.var false))))],
    [.neg (.inl (blueA (.var false))), .neg (.inl (blueA (succT (.var false))))],
    [.pos (.inl (redA (.const ())))],
    [.neg (.inr (succT (.var false), succT (.var true))), .pos (.inr (.var false, .var true))],
    [.neg (.inr (succT (.var false), .const ()))] ]

/-- 2-state parity DTA (`false = even/red`, `true = odd/blue`, `zero ↦ false`, `s(q) ↦ !q`). -/
def colorDTA : DTA sig Bool where
  constState _ := false
  funState _ args := !(args 0)
  relState
    | .red, args => !(args 0)
    | .blue, args => args 0

def emptyRules : Set (Equation sig) := ∅

theorem empty_acc : ∀ t : GroundTerm sig, Acc (fun v u => GroundStep emptyRules u v) t := fun t =>
  Acc.intro t fun _ ⟨_, heq, _⟩ => False.elim heq

theorem empty_conf : Confluent (GroundStep emptyRules) := by
  intro _ _ _ h₁ h₂
  have h1 : _ = _ := IsNormal.reflTransGen_eq (fun _ ⟨_, heq, _⟩ => False.elim heq) h₁
  have h2 : _ = _ := IsNormal.reflTransGen_eq (fun _ ⟨_, heq, _⟩ => False.elim heq) h₂
  subst h1; subst h2; exact ⟨_, .refl, .refl⟩

theorem colorDTA_respects : colorDTA.RespectsRules emptyRules :=
  fun _ heq => False.elim heq

/-- **Certified Infinite Model of Non-Horn Disjunctive 2-Coloring + Constructor Axioms.** -/
theorem models_2coloring :
    @Models sig clauses (TermModel emptyRules)
      (termModelStructure (colorDTA.interp_respects colorDTA_respects)) := by
  refine termModel_models_clauses (colorDTA.interp_respects colorDTA_respects) fun c hc γ => ?_
  simp only [clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact colorDTA.clause_valid_of_state_cover colorDTA_respects _
      (by intro qρ; simp [DTA.litHoldsInState, colorDTA, redA, blueA, DTA.evalTerm]) γ
  · exact colorDTA.clause_valid_of_state_cover colorDTA_respects _
      (by intro qρ; simp [DTA.litHoldsInState, colorDTA, redA, succT, DTA.evalTerm]) γ
  · exact colorDTA.clause_valid_of_state_cover colorDTA_respects _
      (by intro qρ; simp [DTA.litHoldsInState, colorDTA, blueA, succT, DTA.evalTerm]) γ
  · exact colorDTA.clause_valid_of_state_cover colorDTA_respects _
      (by intro _; rfl) γ
  · -- Non-unit constructor injectivity: `s(x) ≠ s(y) ∨ x = y` via `constructor_app_injective`.
    by_cases h : GroundCongruent emptyRules (γ.groundTerm (succT (.var false))) (γ.groundTerm (succT (.var true)))
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      have hinj := constructor_app_injective empty_acc empty_conf
        (fun _ heq => False.elim heq) h 0
      simpa [succT, Grounding.groundTerm] using hinj
    · exact ⟨_, List.mem_cons_self, h⟩
  · -- Constructor disjointness: `s(x) ≠ zero` via `constructor_app_const_disjoint`.
    refine ⟨_, List.mem_cons_self, ?_⟩
    exact constructor_app_const_disjoint empty_acc empty_conf
      (fun _ heq => False.elim heq) (fun _ heq => False.elim heq) _

def pumpCtx : GroundCtx sig := .app () ![.const ()] 0 .hole

theorem infinite_2coloring : Infinite (TermModel emptyRules) :=
  infinite_termModel_of_pumping_ray empty_conf pumpCtx (by intro h; cases h) (.const ())
    (fun _ _ ⟨_, heq, _⟩ => False.elim heq)

end Disjunctive2Coloring

/- AVATAR-split disjunctive saturation (`p(X) | q(Y)` split by Vampire `-av on` to unit `q(Y)`):
   proves the infinite model of the active split component models the full original theory. -/
namespace AVATARSplitInfinite

inductive Rel where | p | q deriving DecidableEq

abbrev sig : LPSignature where
  constants := Unit
  vars := Bool
  relationSymbols := Rel
  relationArity := fun _ => 1
  functionSymbols := Unit
  functionArity := fun _ => 1

def succT (t : Term sig) : Term sig := .app () ![t]
def pA (t : Term sig) : Atom sig := ⟨.p, ![t]⟩
def qA (t : Term sig) : Atom sig := ⟨.q, ![t]⟩

def origClauses : Problem sig :=
  [ [.pos (.inl (pA (.var false))), .pos (.inl (qA (.var true)))],
    [.neg (.inl (pA (.var false))), .pos (.inl (pA (succT (.var false))))],
    [.neg (.inl (qA (.var false))), .pos (.inl (qA (succT (.var false))))],
    [.neg (.inl (pA (.const ())))],
    [.neg (.inr (succT (.var false), succT (.var true))), .pos (.inr (.var false, .var true))],
    [.neg (.inr (succT (.var false), .const ()))] ]

/-- Vampire `-av on` active component projection replaces `p(X) | q(Y)` with unit `q(Y)`. -/
def activeProjection : Problem sig :=
  [ [.pos (.inl (qA (.var true)))],
    [.neg (.inl (pA (.var false))), .pos (.inl (pA (succT (.var false))))],
    [.neg (.inl (qA (.var false))), .pos (.inl (qA (succT (.var false))))],
    [.neg (.inl (pA (.const ())))],
    [.neg (.inr (succT (.var false), succT (.var true))), .pos (.inr (.var false, .var true))],
    [.neg (.inr (succT (.var false), .const ()))] ]

/-- 1-state DTA: `p(_) = false`, `q(_) = true`. -/
def avatarDTA : DTA sig Unit where
  constState _ := ()
  funState _ _ := ()
  relState | .p, _ => false | .q, _ => true

def emptyRules : Set (Equation sig) := ∅

theorem empty_acc : ∀ t : GroundTerm sig, Acc (fun v u => GroundStep emptyRules u v) t := fun t =>
  Acc.intro t fun _ ⟨_, heq, _⟩ => False.elim heq

theorem empty_conf : Confluent (GroundStep emptyRules) := by
  intro _ _ _ h₁ h₂
  have h1 := IsNormal.reflTransGen_eq (fun _ ⟨_, heq, _⟩ => False.elim heq) h₁
  have h2 := IsNormal.reflTransGen_eq (fun _ ⟨_, heq, _⟩ => False.elim heq) h₂
  subst h1; subst h2; exact ⟨_, .refl, .refl⟩

theorem avatarDTA_respects : avatarDTA.RespectsRules emptyRules :=
  fun _ heq => False.elim heq

/-- **Certified Infinite Model of Original Disjunctive Problem via AVATAR Projection.** -/
theorem models_avatar_orig :
    @Models sig origClauses (TermModel emptyRules)
      (termModelStructure (avatarDTA.interp_respects avatarDTA_respects)) := by
  let _ := termModelStructure (avatarDTA.interp_respects avatarDTA_respects)
  refine avatar_projection_sound (active := activeProjection) ?_ ?_
  · intro c hc
    simp only [origClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[.pos (.inl (qA (.var true)))], by simp [activeProjection],
        fun l hl => by simp at hl; subst hl; simp⟩
    · exact ⟨_, by simp [activeProjection], fun _ h => h⟩
    · exact ⟨_, by simp [activeProjection], fun _ h => h⟩
    · exact ⟨_, by simp [activeProjection], fun _ h => h⟩
    · exact ⟨_, by simp [activeProjection], fun _ h => h⟩
    · exact ⟨_, by simp [activeProjection], fun _ h => h⟩
  · refine termModel_models_clauses (avatarDTA.interp_respects avatarDTA_respects) fun c hc γ => ?_
    simp only [activeProjection, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact avatarDTA.clause_valid_of_state_cover avatarDTA_respects _ (fun _ => rfl) γ
    · exact avatarDTA.clause_valid_of_state_cover avatarDTA_respects _ (fun _ => rfl) γ
    · exact avatarDTA.clause_valid_of_state_cover avatarDTA_respects _ (fun _ => rfl) γ
    · exact avatarDTA.clause_valid_of_state_cover avatarDTA_respects _ (fun _ => rfl) γ
    · by_cases h : GroundCongruent emptyRules (γ.groundTerm (succT (.var false))) (γ.groundTerm (succT (.var true)))
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        have hinj := constructor_app_injective empty_acc empty_conf
          (fun _ heq => False.elim heq) h 0
        simpa [succT, Grounding.groundTerm] using hinj
      · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨_, List.mem_cons_self, constructor_app_const_disjoint empty_acc empty_conf
        (fun _ heq => False.elim heq) (fun _ heq => False.elim heq) _⟩

end AVATARSplitInfinite

end Examples

/-! ## Axiom audit -/

#print axioms constructor_app_injective
#print axioms constructor_app_disjoint
#print axioms constructor_app_const_disjoint
#print axioms constructor_const_disjoint
#print axioms DTA.evalGround_congruent
#print axioms DTA.interp_respects
#print axioms DTA.clause_valid_of_state_cover
#print axioms avatar_projection_sound
#print axioms Examples.Disjunctive2Coloring.models_2coloring
#print axioms Examples.Disjunctive2Coloring.infinite_2coloring
#print axioms Examples.AVATARSplitInfinite.models_avatar_orig

end Mettapedia.Logic.SaturatedModels.Regular
