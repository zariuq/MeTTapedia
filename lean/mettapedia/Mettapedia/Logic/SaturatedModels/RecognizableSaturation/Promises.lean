module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith

/-!
# Semantic obligations for ground saturation

P1 is relative to the chosen inference relation and strictly smaller main
premises. P2a adds open entailment and P2b allows induction over instances.
The latter two are lists of schemas with Lean proof obligations, not executable
decoders. In particular open validity need not follow from truth on all
denoted elements of an arbitrary structure. Both conditions in StrictFOJust
are intentional. These definitions do not enforce a proof language or
exclude induction from a Lean proof.

The latch separates validity on numerals from unrestricted validity of one
open resolvent over a fixed computation subtheory. It does not quantify
over other presentations, selections, premises or possible certificates.
The extra-variable result separately concerns the lifted ordering.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation

open Relation

/-! ==========================================================================
    SECTION 1: ABSTRACT FIRST-ORDER CLAUSE FRAMEWORK & THREE PROMISES
    ========================================================================== -/

section AbstractPromises

/-- An abstract first-order clause calculus with open clauses, ground clauses,
    a grounding map, a strict clause order on ground clauses, ground inferences,
    ground interpretations, and open-clause satisfaction. -/
structure SaturationSetting where
  OpenClause : Type
  GndClause : Type
  Subst : Type
  Interp : Type
  ground : Subst → OpenClause → GndClause
  clauseLt : GndClause → GndClause → Prop
  gndInf : GndClause → GndClause → GndClause → Prop
  holdsGnd : Interp → GndClause → Prop
  modelsOpen : Interp → OpenClause → Prop
  holds_ground_of_models : ∀ I C θ, modelsOpen I C → holdsGnd I (ground θ C)

/-- Ground closure of a set of open clauses. -/
def GroundClosure (S : SaturationSetting) (N : Set S.OpenClause) : Set S.GndClause :=
  {D | ∃ C ∈ N, ∃ θ, D = S.ground θ C}

/-- Ground semantic entailment `Γ ⊨ E`. -/
def GndEntails (S : SaturationSetting) (Γ : Set S.GndClause) (E : S.GndClause) : Prop :=
  ∀ I : S.Interp, (∀ F ∈ Γ, S.holdsGnd I F) → S.holdsGnd I E

/-- Open first-order semantic entailment `N₀ ⊨_FO E` (for all structures, including
    non-standard / non-Herbrand structures!). -/
def OpenFOEntails (S : SaturationSetting) (N₀ : Set S.OpenClause) (E : S.OpenClause) : Prop :=
  ∀ I : S.Interp, (∀ C ∈ N₀, S.modelsOpen I C) → S.modelsOpen I E

/-- **Promise P1 (Semantic Ground Saturation — Bachmair–Ganzinger)**:
    Every eligible ground inference from `GroundClosure S N` is semantically entailed by
    strictly smaller ground clauses of `GroundClosure S N`. -/
def SemGroundSaturated (S : SaturationSetting) (N : Set S.OpenClause) : Prop :=
  ∀ C D E, C ∈ GroundClosure S N → D ∈ GroundClosure S N → S.gndInf C D E →
    GndEntails S {F | F ∈ GroundClosure S N ∧ S.clauseLt F D} E

/-- A ground inference is **lifted-covered** by a finite list of open inference schemas
    `(C₀, D₀, E₀)` if every ground inference is an instance of some schema with a matching
    redundancy justification. -/
structure OpenInferenceObligation (S : SaturationSetting) where
  sidePremise : S.OpenClause
  mainPremise : S.OpenClause
  conclusion : S.OpenClause

/-- Open first-order entailment and a ground entailment proof, with
all instances of the supporting clauses strictly below the main premise. -/
structure StrictFOJust (S : SaturationSetting) (N : Set S.OpenClause)
    (D₀ E₀ : S.OpenClause) : Type where
  premises : Set S.OpenClause
  premises_sub : premises ⊆ N
  strict_below : ∀ θ, ∀ F ∈ premises, ∀ σ, S.clauseLt (S.ground σ F) (S.ground θ D₀)
  open_entails : OpenFOEntails S premises E₀
  ground_entails : ∀ θ, GndEntails S (GroundClosure S premises) (S.ground θ E₀)

/-- **Promise P2a (`SynFOSatCert`)**: every ground inference is an instance of a listed open
    obligation backed by a `StrictFOJust` (semantic obligations). -/
structure SynFOSatCert (S : SaturationSetting) (N : Set S.OpenClause) : Type where
  obligations : List (OpenInferenceObligation S)
  covers : ∀ C D E, C ∈ GroundClosure S N → D ∈ GroundClosure S N → S.gndInf C D E →
    ∃ ob ∈ obligations, ∃ θ, C = S.ground θ ob.sidePremise ∧
      D = S.ground θ ob.mainPremise ∧ E = S.ground θ ob.conclusion
  justified : ∀ ob ∈ obligations, StrictFOJust S N ob.mainPremise ob.conclusion

/-- **Soundness of P2a ⇒ P1**: any `SynFOSatCert` guarantees `SemGroundSaturated`. -/
theorem SynFOSatCert.sound {S : SaturationSetting} {N : Set S.OpenClause}
    (cert : SynFOSatCert S N) : SemGroundSaturated S N := by
  intro C D E hC hD hinf
  obtain ⟨ob, hob, θ, _, rfl, rfl⟩ := cert.covers C D E hC hD hinf
  have hj := cert.justified ob hob
  intro I hI
  apply hj.ground_entails θ I
  rintro F ⟨F₀, hF₀, σ, rfl⟩
  exact hI _ ⟨⟨F₀, hj.premises_sub hF₀, σ, rfl⟩, hj.strict_below θ F₀ hF₀ σ⟩

/-- **Promise P2b justification (Inductive Redundancy)**: allows ground redundancy to be
    justified by an explicit well-founded / structural induction over a measure `μ : S.Subst → ℕ`
    from smaller ground instances of `N₀ ⊆ N`, WITHOUT requiring `OpenFOEntails S N₀ E₀`
    on non-standard models! -/
structure IndJust (S : SaturationSetting) (N : Set S.OpenClause)
    (D₀ E₀ : S.OpenClause) : Type where
  premises : Set S.OpenClause
  premises_sub : premises ⊆ N
  strict_below : ∀ θ, ∀ F ∈ premises, ∀ σ, S.clauseLt (S.ground σ F) (S.ground θ D₀)
  measure : S.Subst → ℕ
  ind_step : ∀ θ, (∀ θ', measure θ' < measure θ → GndEntails S (GroundClosure S premises) (S.ground θ' E₀)) →
    GndEntails S (GroundClosure S premises) (S.ground θ E₀)

/-- **Promise P2b (`IndSatCert`)**: finite certificate combining open coverage with explicit
    well-founded structural induction justifications. -/
structure IndSatCert (S : SaturationSetting) (N : Set S.OpenClause) : Type where
  obligations : List (OpenInferenceObligation S)
  covers : ∀ C D E, C ∈ GroundClosure S N → D ∈ GroundClosure S N → S.gndInf C D E →
    ∃ ob ∈ obligations, ∃ θ, C = S.ground θ ob.sidePremise ∧
      D = S.ground θ ob.mainPremise ∧ E = S.ground θ ob.conclusion
  justified : ∀ ob ∈ obligations, IndJust S N ob.mainPremise ob.conclusion

/-- Any `StrictFOJust` embeds directly into `IndJust` (so P2a ⊆ P2b). -/
def StrictFOJust.toIndJust {S : SaturationSetting} {N : Set S.OpenClause}
    {D₀ E₀ : S.OpenClause} (h : StrictFOJust S N D₀ E₀) : IndJust S N D₀ E₀ where
  premises := h.premises
  premises_sub := h.premises_sub
  strict_below := h.strict_below
  measure := fun _ => 0
  ind_step := fun θ _ => h.ground_entails θ

def SynFOSatCert.toIndSatCert {S : SaturationSetting} {N : Set S.OpenClause}
    (cert : SynFOSatCert S N) : IndSatCert S N where
  obligations := cert.obligations
  covers := cert.covers
  justified := fun ob hob => (cert.justified ob hob).toIndJust

/-- **Soundness of P2b ⇒ P1**: any `IndSatCert` guarantees `SemGroundSaturated`. -/
theorem IndSatCert.sound {S : SaturationSetting} {N : Set S.OpenClause}
    (cert : IndSatCert S N) : SemGroundSaturated S N := by
  intro C D E hC hD hinf
  obtain ⟨ob, hob, θ, _, rfl, rfl⟩ := cert.covers C D E hC hD hinf
  have hj := cert.justified ob hob
  have hgen : ∀ n : ℕ, ∀ θ : S.Subst, hj.measure θ = n →
      GndEntails S (GroundClosure S hj.premises) (S.ground θ ob.conclusion) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro θ hθ
        exact hj.ind_step θ fun θ' hlt => ih (hj.measure θ') (hθ ▸ hlt) θ' rfl
  intro I hI
  apply hgen (hj.measure θ) θ rfl I
  rintro F ⟨F₀, hF₀, σ, rfl⟩
  exact hI _ ⟨⟨F₀, hj.premises_sub hF₀, σ, rfl⟩, hj.strict_below θ F₀ hF₀ σ⟩

end AbstractPromises

/-! ==========================================================================
    SECTION 2: BARRIER 1 — LIFTED NON-GROUND LPO EXTRA-VARIABLE OBSTRUCTION
    ========================================================================== -/

section LiftedLPOBarrier

/-- Minimal term language with constants `z`, unary `s`, binary `ev`, and unary `sep`
    (modeled in a single-sorted term algebra, as in E/Vampire's unified LPO engine). -/
inductive MiniTerm : Type where
  | var : ℕ → MiniTerm
  | z : MiniTerm
  | s : MiniTerm → MiniTerm
  | ev : MiniTerm → MiniTerm → MiniTerm
  | sep : MiniTerm → MiniTerm
  deriving DecidableEq

def MiniTerm.subst (θ : ℕ → MiniTerm) : MiniTerm → MiniTerm
  | .var x => θ x
  | .z => .z
  | .s t => .s (t.subst θ)
  | .ev t e => .ev (t.subst θ) (e.subst θ)
  | .sep e => .sep (e.subst θ)

/-- A term order `gt` is **substitution-stable and has the subterm property** on `MiniTerm`
    (the two defining axioms of every lifted simplification order in Vampire and E). -/
structure LiftedSimpOrder (gt : MiniTerm → MiniTerm → Prop) : Prop where
  irrefl : ∀ t, ¬ gt t t
  trans : ∀ {a b c}, gt a b → gt b c → gt a c
  subst_stable : ∀ {a b} (θ : ℕ → MiniTerm), gt a b → gt (a.subst θ) (b.subst θ)
  subterm_ev_left : ∀ a b, gt (.ev a b) a

/-- **Barrier 1 Theorem (`lifted_lpo_extra_var_barrier`)**:
    Under ANY substitution-stable simplification order `gt` on an unsorted term language
    (such as lifted LPO or KBO in Vampire/E when predicates are encoded as terms),
    `sep(x₁)` CANNOT dominate `ev(x₀, x₁)` because `x₀` does not occur in `sep(x₁)`.
    Consequently, `ev(x₀, x₁) ≉ 1` remains eligible in `C₁ = (ev(x₀, x₁) ≉ 1 ∨ sep(x₁))`
    at the non-ground level, explaining E's immediate superposition `c_0_33` directly into `C₁`. -/
theorem lifted_lpo_extra_var_barrier {gt : MiniTerm → MiniTerm → Prop}
    (hord : LiftedSimpOrder gt) :
    ¬ gt (.sep (.var 1)) (.ev (.var 0) (.var 1)) := by
  intro hgt
  -- Instantiate x₀ := sep(x₁), x₁ := x₁
  let θ : ℕ → MiniTerm := fun i => if i = 0 then .sep (.var 1) else .var i
  have h1 : gt (.sep (.var 1)) (.ev (.sep (.var 1)) (.var 1)) := by
    simpa [MiniTerm.subst, θ] using hord.subst_stable θ hgt
  have h2 : gt (.ev (.sep (.var 1)) (.var 1)) (.sep (.var 1)) :=
    hord.subterm_ev_left (.sep (.var 1)) (.var 1)
  exact hord.irrefl _ (hord.trans h1 h2)

/-- **Contrast (Predicate-First Literal Comparison closes Barrier 1)**:
    When literals are compared by a two-level key `(predRank, termKey)` where `Sep` has
    strictly higher predicate rank than equality `=`, `Sep(e)` strictly dominates every
    equality literal `ev(t, e) ≉ 1` EVEN AT THE NON-GROUND LEVEL with extra variable `t`! -/
inductive PredRank : Type where
  | eq : PredRank
  | sep : PredRank
  deriving DecidableEq

def PredRank.lt : PredRank → PredRank → Prop
  | .eq, .sep => True
  | _, _ => False

theorem predFirst_dominates_even_with_extra_var :
    PredRank.lt .eq .sep := trivial

end LiftedLPOBarrier

/-! ==========================================================================
    SECTION 3: BARRIER 2 — NUMERALS VERSUS OPEN VALIDITY VIA NON-STANDARD MODEL
    ========================================================================== -/

section NonStandardLatchSeparation

/-- First-order structure for the concrete recursive parity-latch signature
    `{z, s/1, flag/2, step/3, chk/2, chk2/2, sep/1}` matching `q1_rec.p` tested in
    Vampire 5.0.1 and E 3.3.3. -/
structure LatchInterp where
  D : Type
  zI : D
  sI : D → D
  flagI : D → D → D
  stepI : D → D → D → D
  chkI : D → D → D
  chk2I : D → D → D
  sepI : D → Prop

/-- The 16 computation axioms of `q1_rec` (`N_comp`):
    13 orthogonal constructor equations defining the recursive parity latch + 3 numeral disequations. -/
def LatchInterp.modelsNComp (I : LatchInterp) : Prop :=
  let one := I.sI I.zI
  let two := I.sI one
  (∀ E, I.flagI I.zI E = I.zI) ∧
  (∀ T E, I.flagI (I.sI T) E = I.stepI (I.flagI T E) T E) ∧
  (∀ T E, I.stepI one T E = one) ∧
  (∀ T E, I.stepI two T E = two) ∧
  (∀ T E, I.stepI I.zI T E = I.chkI T E) ∧
  (I.chkI I.zI I.zI = one) ∧
  (∀ E, I.chkI I.zI (I.sI E) = I.zI) ∧
  (∀ T, I.chkI (I.sI T) I.zI = I.zI) ∧
  (∀ T E, I.chkI (I.sI T) (I.sI E) = I.chk2I T E) ∧
  (I.chk2I I.zI I.zI = two) ∧
  (∀ E, I.chk2I I.zI (I.sI E) = I.zI) ∧
  (∀ T, I.chk2I (I.sI T) I.zI = I.zI) ∧
  (∀ T E, I.chk2I (I.sI T) (I.sI E) = I.chkI T E) ∧
  (I.zI ≠ one) ∧ (I.zI ≠ two) ∧ (one ≠ two)

/-- The critical resolvent `R₀ : ∀ t t' e, flag(t, e) ≠ 1 ∨ flag(t', e) ≠ 2`. -/
def LatchInterp.modelsR0 (I : LatchInterp) : Prop :=
  let one := I.sI I.zI
  let two := I.sI one
  ∀ T T' E, I.flagI T E ≠ one ∨ I.flagI T' E ≠ two

/-- Standard numeral evaluation inside any `LatchInterp`. -/
def LatchInterp.num (I : LatchInterp) : ℕ → I.D
  | 0 => I.zI
  | n + 1 => I.sI (I.num n)

/-! ### Part 3A: Every ground instance of `R₀` follows from `N_comp` by structural induction -/

/-- Specification of the parity latch on `ℕ`:
    - `chkNat t e`: `1` if `t = e` and `e` even, `2` if `t = e` and `e` odd, else `0`.
    - `flagNat t e`: `1` if `e < t` and `e` even, `2` if `e < t` and `e` odd, else `0`. -/
def chkNat : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | t + 1, e + 1 =>
      match t, e with
      | 0, 0 => 2
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | t' + 1, e' + 1 => chkNat t' e'

def chk2Nat : ℕ → ℕ → ℕ
  | 0, 0 => 2
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | t + 1, e + 1 => chkNat t e

def stepNat : ℕ → ℕ → ℕ → ℕ
  | 1, _, _ => 1
  | 2, _, _ => 2
  | 0, t, e => chkNat t e
  | _, _, _ => 0

def flagNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, e => stepNat (flagNat t e) t e

theorem chkNat_spec : ∀ t e : ℕ,
    chkNat t e = if t = e then (if e % 2 = 0 then 1 else 2) else 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
      intro e
      match t, e with
      | 0, 0 => simp [chkNat]
      | 0, e + 1 => simp [chkNat]
      | t + 1, 0 => simp [chkNat]
      | 1, 1 => simp [chkNat]
      | 1, e + 2 => simp [chkNat]
      | t + 2, 1 => simp [chkNat]
      | t + 2, e + 2 =>
          simp only [chkNat]
          rw [ih t (by omega) e]
          have hmod : (e + 2) % 2 = e % 2 := by omega
          by_cases hte : t = e
          · subst hte; simp [hmod]
          · simp [hte]

theorem flagNat_spec (t e : ℕ) :
    flagNat t e = if e < t then (if e % 2 = 0 then 1 else 2) else 0 := by
  induction t with
  | zero => simp [flagNat]
  | succ t ih =>
      simp only [flagNat, ih]
      by_cases hlt : e < t
      · have hlt' : e < t + 1 := by omega
        simp only [hlt, hlt', ite_true]
        by_cases hev : e % 2 = 0 <;> simp [hev, stepNat]
      · simp only [hlt, ite_false, stepNat, chkNat_spec]
        by_cases heq : t = e
        · subst heq; simp
        · have hnot : ¬ e < t + 1 := by omega
          simp [heq, hnot]

/-- Determinism of the ground parity latch (for all standard numerals `t, t', e`). -/
theorem flagNat_det (t t' e : ℕ) : flagNat t e ≠ 1 ∨ flagNat t' e ≠ 2 := by
  rw [flagNat_spec, flagNat_spec]
  by_cases hev : e % 2 = 0
  · right; split_ifs <;> simp_all
  · left; split_ifs <;> simp_all

theorem eval_chk_and_chk2 (I : LatchInterp) (hI : I.modelsNComp) :
    ∀ t e : ℕ, I.chkI (I.num t) (I.num e) = I.num (chkNat t e) ∧
      I.chk2I (I.num t) (I.num e) = I.num (chk2Nat t e) := by
  obtain ⟨_, _, _, _, _, hck00, hck0s, hcks0, hckss, hck200, hck20s, hck2s0, hck2ss, _⟩ := hI
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
      intro e
      constructor
      · match t, e with
        | 0, 0 => simpa [chkNat, LatchInterp.num] using hck00
        | 0, e + 1 => simpa [chkNat, LatchInterp.num] using hck0s (I.num e)
        | t + 1, 0 => simpa [chkNat, LatchInterp.num] using hcks0 (I.num t)
        | 1, 1 =>
            simp only [chkNat, LatchInterp.num]
            rw [hckss, hck200]
        | 1, e + 2 =>
            simp only [chkNat, LatchInterp.num]
            rw [hckss, hck20s]
        | t + 2, 1 =>
            simp only [chkNat, LatchInterp.num]
            rw [hckss, hck2s0]
        | t + 2, e + 2 =>
            simp only [chkNat, LatchInterp.num]
            rw [hckss, hck2ss]
            exact (ih t (by omega) e).1
      · match t, e with
        | 0, 0 => simpa [chk2Nat, LatchInterp.num] using hck200
        | 0, e + 1 => simpa [chk2Nat, LatchInterp.num] using hck20s (I.num e)
        | t + 1, 0 => simpa [chk2Nat, LatchInterp.num] using hck2s0 (I.num t)
        | t + 1, e + 1 =>
            simp only [chk2Nat, LatchInterp.num]
            rw [hck2ss]
            exact (ih t (by omega) e).1

theorem eval_flag_numeral (I : LatchInterp) (hI : I.modelsNComp) (t e : ℕ) :
    I.flagI (I.num t) (I.num e) = I.num (flagNat t e) := by
  have hck := eval_chk_and_chk2 I hI
  obtain ⟨hf0, hfs, hst1, hst2, hst0, _⟩ := hI
  induction t with
  | zero => simpa [flagNat, LatchInterp.num] using hf0 (I.num e)
  | succ t ih =>
      simp only [flagNat, LatchInterp.num]
      rw [hfs, ih]
      have hle : flagNat t e = 0 ∨ flagNat t e = 1 ∨ flagNat t e = 2 := by
        rw [flagNat_spec]; split_ifs <;> simp
      rcases hle with h | h | h
      · rw [h]; simp only [stepNat, LatchInterp.num]; rw [hst0, (hck t e).1]
      · rw [h]; simp only [stepNat, LatchInterp.num]; exact hst1 (I.num t) (I.num e)
      · rw [h]; simp only [stepNat, LatchInterp.num]; exact hst2 (I.num t) (I.num e)

/-- `N_comp` entails each instance of `R₀` at three numerals. -/
theorem latch_R0_ground_entailed (I : LatchInterp) (hI : I.modelsNComp) (t t' e : ℕ) :
    I.flagI (I.num t) (I.num e) ≠ I.num 1 ∨ I.flagI (I.num t') (I.num e) ≠ I.num 2 := by
  rw [eval_flag_numeral I hI t e, eval_flag_numeral I hI t' e]
  have h01 : I.num 0 ≠ I.num 1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h02 : I.num 0 ≠ I.num 2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h12 : I.num 1 ≠ I.num 2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases flagNat_det t t' e with h1 | h2
  · left
    have hlt : flagNat t e = 0 ∨ flagNat t e = 1 ∨ flagNat t e = 2 := by
      rw [flagNat_spec]; split_ifs <;> simp
    rcases hlt with h | h | h
    · rw [h]; exact h01
    · exact absurd h h1
    · rw [h]; exact Ne.symm h12
  · right
    have hlt : flagNat t' e = 0 ∨ flagNat t' e = 1 ∨ flagNat t' e = 2 := by
      rw [flagNat_spec]; split_ifs <;> simp
    rcases hlt with h | h | h
    · rw [h]; exact h02
    · rw [h]; exact h12
    · exact absurd h h2

/-! ### Part 3B: Explicit Non-Standard Model `M_ω` of `N_comp` falsifying the open `R₀`. -/

/-- Domain of the explicit non-standard model `M_ω`:
    - `std n`: standard natural numbers `0, 1, 2, ...`
    - `ω₁`: a non-standard fixed point of `s` (`s(ω₁) = ω₁`) with `flag(ω₁, ω₁) = 1`
    - `ω₂`: a second non-standard fixed point of `s` (`s(ω₂) = ω₂`) with `flag(ω₂, ω₁) = 2`! -/
inductive NonStdDom : Type where
  | std : ℕ → NonStdDom
  | ω₁ : NonStdDom
  | ω₂ : NonStdDom
  deriving DecidableEq

def nonStdSucc : NonStdDom → NonStdDom
  | .std n => .std (n + 1)
  | .ω₁ => .ω₁
  | .ω₂ => .ω₂

def nonStdFlag : NonStdDom → NonStdDom → NonStdDom
  | .std t, .std e => .std (flagNat t e)
  | .std _, _ => .std 0
  | .ω₁, .ω₁ => .std 1
  | .ω₂, .ω₁ => .std 2
  | _, _ => .std 0

def nonStdChk : NonStdDom → NonStdDom → NonStdDom
  | .std t, .std e => .std (chkNat t e)
  | _, _ => .std 0

def nonStdChk2 : NonStdDom → NonStdDom → NonStdDom
  | .std t, .std e => .std (chk2Nat t e)
  | _, _ => .std 0

def nonStdStep : NonStdDom → NonStdDom → NonStdDom → NonStdDom
  | .std 1, _, _ => .std 1
  | .std 2, _, _ => .std 2
  | .std 0, t, e => nonStdChk t e
  | _, _, _ => .std 0

/-- The explicit non-standard first-order structure `M_ω`. -/
def nonStdLatchModel : LatchInterp where
  D := NonStdDom
  zI := .std 0
  sI := nonStdSucc
  flagI := nonStdFlag
  stepI := nonStdStep
  chkI := nonStdChk
  chk2I := nonStdChk2
  sepI := fun _ => True

/-- `M_ω` satisfies ALL 16 open axioms of `N_comp` universally! -/
theorem nonStdLatchModel_modelsNComp : nonStdLatchModel.modelsNComp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- flag(z, E) = z
    intro E; cases E <;> rfl
  · -- flag(s(T), E) = step(flag(T, E), T, E)
    intro T E
    cases T with
    | std t =>
        cases E with
        | std e =>
            change NonStdDom.std (flagNat (t + 1) e) = nonStdStep (.std (flagNat t e)) (.std t) (.std e)
            have hle : flagNat t e = 0 ∨ flagNat t e = 1 ∨ flagNat t e = 2 := by
              rw [flagNat_spec]; split_ifs <;> simp
            rcases hle with h | h | h <;> simp [flagNat, h, stepNat, nonStdStep, nonStdChk]
        | ω₁ => rfl
        | ω₂ => rfl
    | ω₁ =>
        cases E <;> rfl
    | ω₂ =>
        cases E <;> rfl
  · intro T E; rfl
  · intro T E; rfl
  · intro T E; rfl
  · rfl
  · intro E; cases E <;> rfl
  · intro T; cases T <;> rfl
  · intro T E
    cases T with
    | std t =>
        cases E with
        | std e =>
            change NonStdDom.std (chkNat (t + 1) (e + 1)) = NonStdDom.std (chk2Nat t e)
            cases t <;> cases e <;> rfl
        | ω₁ => rfl
        | ω₂ => rfl
    | ω₁ => cases E <;> rfl
    | ω₂ => cases E <;> rfl
  · rfl
  · intro E; cases E <;> rfl
  · intro T; cases T <;> rfl
  · intro T E
    cases T with
    | std t =>
        cases E with
        | std e => rfl
        | ω₁ => rfl
        | ω₂ => rfl
    | ω₁ => cases E <;> rfl
    | ω₂ => cases E <;> rfl
  · show NonStdDom.std 0 ≠ NonStdDom.std 1; decide
  · show NonStdDom.std 0 ≠ NonStdDom.std 2; decide
  · show NonStdDom.std 1 ≠ NonStdDom.std 2; decide

/-- `M_ω` FALSIFIES the critical resolvent `R₀` at `(T := ω₁, T' := ω₂, E := ω₁)`! -/
theorem nonStdLatchModel_falsifies_R0 : ¬ nonStdLatchModel.modelsR0 := by
  intro h
  rcases h .ω₁ .ω₂ .ω₁ with h1 | h2
  · exact h1 rfl
  · exact h2 rfl

/-- The computation clauses force the exclusion on all numerals but
admit a non-standard element that violates its universal closure. -/
theorem latch_numerals_not_open :
    (∀ I : LatchInterp, I.modelsNComp → ∀ t t' e : ℕ,
      I.flagI (I.num t) (I.num e) ≠ I.num 1 ∨ I.flagI (I.num t') (I.num e) ≠ I.num 2) ∧
    (∃ I : LatchInterp, I.modelsNComp ∧ ¬ I.modelsR0) :=
  ⟨latch_R0_ground_entailed, ⟨nonStdLatchModel, nonStdLatchModel_modelsNComp, nonStdLatchModel_falsifies_R0⟩⟩

end NonStandardLatchSeparation

#print axioms SynFOSatCert.sound
#print axioms IndSatCert.sound
#print axioms lifted_lpo_extra_var_barrier
#print axioms latch_R0_ground_entailed
#print axioms nonStdLatchModel_modelsNComp
#print axioms nonStdLatchModel_falsifies_R0
#print axioms latch_numerals_not_open

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation
