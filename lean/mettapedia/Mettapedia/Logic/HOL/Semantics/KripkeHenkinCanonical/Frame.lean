module

public import Mettapedia.Logic.HOL.Semantics.KripkeHenkinCanonical.Membership

/-!
# Supported canonical frame atoms

The supported canonical preorder, scheduler provider interface, atomic forcing,
and level-local truth-clause interfaces used by the recursive canonical forcing
construction.

## Literature context

The stratified canonical-world construction follows the standard Kripke
completeness method for intuitionistic logic with witness parameters
(Kripke 1965, *Semantical Analysis of Intuitionistic Logic I*;
Aczel 1968, *Saturated Intuitionistic Theories*;
Fitting 1969, *Intuitionistic Logic, Model Theory and Forcing*;
Gabbay 1981, *Semantical Investigations in Heyting's Intuitionistic Logic*;
Troelstra & van Dalen 1988, *Constructivism in Mathematics*, Vol. I, Ch. 2.5).
Because every counterexample successor constructed by the alternating stage
limit strictly increases the parameter level (`LevelLe ⊆ Le`), a single
three-step implication cycle establishes both the carrier-inclusion (`Le`) and
level-monotone (`LevelLe`) Kripke truth clauses for `→`, `¬`, `∀`, and `∃`,
while negation reduces directly to implication into `⊥`.
-/


@[expose] public section

namespace Mettapedia.Logic.HOL

universe u v w

variable {Base : Type u} {Const : Ty Base → Type v}

open Mettapedia.Logic.HOL.WithParams

namespace KripkeHenkin
/-! ## Supported canonical frame atoms -/

namespace SupportedCanonicalFrame

open ClosedTheorySet

abbrev World (Const : Ty Base → Type v) :=
  ClosedTheorySet.SupportedPresentedIntuitionisticWorld Const

/-- A supply of fair raw alternating schedulers at every parameter layer.  This
packages the fairness/enumeration data needed by the canonical implication,
negation, and universal clauses without hiding it inside the independent
`KripkeHenkin` interface. -/
structure SchedulerProvider (Const : Ty Base → Type v) where
  scheduler :
    ∀ ℓ : Nat, ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) ℓ

/-- The canonical preorder on supported presented worlds: carrier inclusion. -/
def Le (W V : World Const) : Prop :=
  ∀ {φ : ClosedFormula (WithParams Const)}, φ ∈ W.carrier → φ ∈ V.carrier

/-- The level-aware canonical preorder used by total recursive canonical
forcing: worlds grow both their language budget and their closed carrier. -/
def LevelLe (W V : World Const) : Prop :=
  W.level ≤ V.level ∧ Le W V

theorem le_refl (W : World Const) : Le W W :=
  fun hφ => hφ

theorem le_trans {U V W : World Const} (hUV : Le U V) (hVW : Le V W) : Le U W :=
  fun hφ => hVW (hUV hφ)

theorem levelLe_refl (W : World Const) : LevelLe W W :=
  ⟨Nat.le_refl W.level, le_refl W⟩

theorem levelLe_trans {U V W : World Const} (hUV : LevelLe U V) (hVW : LevelLe V W) :
    LevelLe U W :=
  ⟨Nat.le_trans hUV.1 hVW.1, le_trans hUV.2 hVW.2⟩

/-- Canonical atomic valuation: atomic formulas are read as carrier membership. -/
def Atom (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  φ ∈ W.carrier

theorem atom_mono {W V : World Const} {φ : ClosedFormula (WithParams Const)}
    (hWV : Le W V) (hφ : Atom W φ) : Atom V φ :=
  hWV hφ

/-- Canonical equality valuation: equality formulas are read as carrier membership. -/
def EqVal {τ : Ty Base} (W : World Const) (s t : ClosedTerm (WithParams Const) τ) : Prop :=
  (.eq s t : ClosedFormula (WithParams Const)) ∈ W.carrier

theorem eqVal_mono {τ : Ty Base} {W V : World Const}
    {s t : ClosedTerm (WithParams Const) τ}
    (hWV : Le W V) (hst : EqVal W s t) : EqVal V s t :=
  hWV hst

/-- Canonical forcing readout for the membership frame.  The full
`KripkeHenkin` instance additionally needs the implication and universal
successor clauses. -/
def Forces (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  φ ∈ W.carrier

/-- A formula is inside a supported world's current parameter layer budget. -/
def SupportedAt (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  maxParam φ ≤ W.level

theorem supportedAt_mono {W V : World Const} {φ : ClosedFormula (WithParams Const)}
    (hWV : LevelLe W V) (hφ : SupportedAt W φ) : SupportedAt V φ :=
  Nat.le_trans hφ hWV.1

theorem forces_mono {W V : World Const} {φ : ClosedFormula (WithParams Const)}
    (hWV : Le W V) (hφ : Forces W φ) : Forces V φ :=
  hWV hφ

theorem supported_or_left {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (h : SupportedAt W (.or φ ψ)) : SupportedAt W φ :=
  Nat.le_trans (le_max_left _ _) (by simpa [SupportedAt, maxParam] using h)

theorem supported_or_right {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (h : SupportedAt W (.or φ ψ)) : SupportedAt W ψ :=
  Nat.le_trans (le_max_right _ _) (by simpa [SupportedAt, maxParam] using h)

theorem supported_imp_left {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (h : SupportedAt W (.imp φ ψ)) : SupportedAt W φ :=
  Nat.le_trans (le_max_left _ _) (by simpa [SupportedAt, maxParam] using h)

theorem supported_imp_right {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (h : SupportedAt W (.imp φ ψ)) : SupportedAt W ψ :=
  Nat.le_trans (le_max_right _ _) (by simpa [SupportedAt, maxParam] using h)

theorem supported_not {W : World Const} {φ : ClosedFormula (WithParams Const)}
    (h : SupportedAt W (.not φ)) : SupportedAt W φ := by
  simpa [SupportedAt, maxParam] using h

theorem supported_all_body {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (h : SupportedAt W (.all φ : ClosedFormula (WithParams Const))) :
    maxParam φ ≤ W.level := by
  simpa [SupportedAt, maxParam] using h

theorem supported_ex_body {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (h : SupportedAt W (.ex φ : ClosedFormula (WithParams Const))) :
    maxParam φ ≤ W.level := by
  simpa [SupportedAt, maxParam] using h

theorem le_of_raw_subset {W V : World Const}
    (hRaw : ∀ {φ : ClosedFormula (WithParams Const)}, φ ∈ W.raw → φ ∈ V.carrier) :
    Le W V := fun hφ =>
  V.closed (ClosedTheorySet.provable_mono (Const := WithParams Const)
    (T := W.raw) (U := V.carrier) (fun hψ => hRaw hψ) hφ)

theorem levelLe_of_raw_subset {W V : World Const}
    (hLevel : W.level ≤ V.level)
    (hRaw : ∀ {φ : ClosedFormula (WithParams Const)}, φ ∈ W.raw → φ ∈ V.carrier) :
    LevelLe W V :=
  ⟨hLevel, le_of_raw_subset hRaw⟩

/-! ### Internal sub-preorder cycle combinators -/

private theorem iff_pair_of_cycle {A B C : Prop}
    (hAB : A → B) (hBC : B → C) (hCA : C → A) : (A ↔ B) ∧ (A ↔ C) :=
  ⟨⟨hAB, fun h => hCA (hBC h)⟩, ⟨fun h => hBC (hAB h), hCA⟩⟩

private theorem avoids_of_maxParam_le {m : Nat} {φ : ClosedFormula (WithParams Const)}
    (h : maxParam φ ≤ m) :
    ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) m φ :=
  ClosedTheorySet.FormulaAvoidsParamLayersFrom.mono h
    (ClosedTheorySet.FormulaAvoidsParamLayersFrom.of_maxParam φ)

private theorem forces_imp_pair_of_counterworld
    {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hCounter : (.imp φ ψ : ClosedFormula (WithParams Const)) ∉ W.carrier →
      ∃ V : World Const, LevelLe W V ∧ Forces V φ ∧ ¬ Forces V ψ) :
    (Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ) ∧
    (Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ) :=
  iff_pair_of_cycle
    (fun hImp V hWV hφV => SupportedCanonicalMembership.imp_mp_mem (W := V) (hWV hImp) hφV)
    (fun h V hWV hφV => h V hWV.2 hφV)
    (fun hKripke => by
      by_contra hNotMem
      obtain ⟨W', hWV, hφMem, hψNot⟩ := hCounter hNotMem
      exact hψNot (hKripke W' hWV hφMem))

private theorem not_mem_of_imp_bot_mem {W : World Const} {φ : ClosedFormula (WithParams Const)}
    (hImp : Forces W (.imp φ .bot)) : Forces W (.not φ) := by
  change ClosedTheorySet.Provable (Const := WithParams Const) W.raw (.imp φ .bot) at hImp
  rcases hImp with ⟨Γ, hΓ, dImp⟩
  change ClosedTheorySet.Provable (Const := WithParams Const) W.raw (.not φ)
  refine ⟨Γ, hΓ, ?_⟩
  have dImp' : ExtDerivation (WithParams Const) (φ :: Γ) (.imp φ .bot) :=
    ExtDerivation.mono (by intro ξ hξ; exact List.mem_cons_of_mem φ hξ) dImp
  have dφ : ExtDerivation (WithParams Const) (φ :: Γ) φ := ExtDerivation.hyp (by simp)
  exact ExtDerivation.notI (ExtDerivation.impE dImp' dφ)

private theorem forces_not_of_imp_bot {W : World Const} {φ : ClosedFormula (WithParams Const)}
    {R : World Const → World Const → Prop}
    (hRLe : ∀ {U V}, R U V → Le U V)
    (hImp : Forces W (.imp φ .bot) ↔ ∀ V : World Const, R W V → Forces V φ → Forces V .bot) :
    Forces W (.not φ) ↔ ∀ V : World Const, R W V → ¬ Forces V φ := by
  constructor
  · intro hNot V hWV hφV
    exact SupportedCanonicalMembership.bot_not_mem V
      (V.closed (ClosedTheorySet.provable_bot_of_not
        (ClosedTheorySet.provable_of_mem (hRLe hWV hNot))
        (ClosedTheorySet.provable_of_mem hφV)))
  · intro hKripke
    exact not_mem_of_imp_bot_mem (hImp.mpr fun V hWV hφV => False.elim (hKripke V hWV hφV))

/-- Semantic-frame wrapper for the supported implication successor
construction: a failed implication has a level-growing successor that forces
the antecedent and refutes the consequent. -/
theorem exists_level_successor_for_imp
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level φ)
    (hψ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level ψ)
    (hNotImp : (.imp φ ψ : ClosedFormula (WithParams Const)) ∉ W.carrier) :
    ∃ V : World Const, V.level = W.level + 1 ∧ LevelLe W V ∧ Forces V φ ∧ ¬ Forces V ψ := by
  obtain ⟨V, hLevelEq, hRaw, hφMem, hψNot⟩ :=
    SupportedPresentedIntuitionisticWorld.exists_supported_successor_for_imp W S hφ hψ hNotImp
  exact ⟨V, hLevelEq, levelLe_of_raw_subset (by omega) hRaw, hφMem, hψNot⟩

/-- Semantic-frame wrapper for the high-bound implication successor.  This is
the form used when the failed implication mentions parameters above the
current world's level. -/
theorem exists_level_successor_for_imp_at_bound
    (W : World Const) {m : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) m)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hm : W.level ≤ m) (hφMax : maxParam φ ≤ m) (hψMax : maxParam ψ ≤ m)
    (hNotImp : (.imp φ ψ : ClosedFormula (WithParams Const)) ∉ W.carrier) :
    ∃ V : World Const, V.level = m + 1 ∧ LevelLe W V ∧ Forces V φ ∧ ¬ Forces V ψ := by
  obtain ⟨V, hLevelEq, hRaw, hφMem, hψNot⟩ :=
    SupportedPresentedIntuitionisticWorld.exists_supported_successor_for_imp_at_bound
      W S hm hφMax hψMax hNotImp
  exact ⟨V, hLevelEq, levelLe_of_raw_subset (by omega) hRaw, hφMem, hψNot⟩

/-- Semantic-frame wrapper for the supported universal successor
construction: a failed universal has a level-growing successor omitting a fresh
parameter instance. -/
theorem exists_level_successor_for_all
    (W : World Const) {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hm : W.level ≤ m)
    (hφfresh : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ) φ)
    (hφfuture :
      ∀ (τ : Ty Base) (r j : Nat), m + 1 ≤ r →
        NoConstOccurrence (param τ (Nat.pair r j) : WithParams Const τ) φ)
    (hNotAll : (.all φ : ClosedFormula (WithParams Const)) ∉ W.carrier) :
    ∃ V : World Const,
      V.level = (m + 1) + 1 ∧ LevelLe W V ∧
        ¬ Forces V (instantiate (Base := Base) (.const (param σ (Nat.pair m k))) φ) := by
  obtain ⟨V, hLevelEq, hRaw, hInstNot⟩ :=
    SupportedPresentedIntuitionisticWorld.exists_supported_successor_for_all
      W S hm hφfresh hφfuture hNotAll
  exact ⟨V, hLevelEq, levelLe_of_raw_subset (by omega) hRaw, hInstNot⟩

theorem forces_atom_const (W : World Const) (c : WithParams Const propTy) :
    Forces W (.const c : ClosedFormula (WithParams Const)) ↔
      Atom W (.const c : ClosedFormula (WithParams Const)) :=
  Iff.rfl

theorem forces_atom_app (W : World Const)
    {σ : Ty Base} (f : ClosedTerm (WithParams Const) (σ ⇒ propTy))
    (t : ClosedTerm (WithParams Const) σ) :
    Forces W (.app f t : ClosedFormula (WithParams Const)) ↔
      Atom W (.app f t : ClosedFormula (WithParams Const)) :=
  Iff.rfl

theorem forces_top (W : World Const) : Forces W (.top : ClosedFormula (WithParams Const)) :=
  SupportedCanonicalMembership.top_mem W

theorem forces_bot (W : World Const) : ¬ Forces W (.bot : ClosedFormula (WithParams Const)) :=
  SupportedCanonicalMembership.bot_not_mem W

theorem forces_and {W : World Const} {φ ψ : ClosedFormula (WithParams Const)} :
    Forces W (.and φ ψ) ↔ Forces W φ ∧ Forces W ψ :=
  SupportedCanonicalMembership.and_iff (W := W)

theorem forces_or_supported {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hPair :
      ClosedTheorySet.FormulaPairAvoidsParamLayersFromAt
        (Base := Base) (Const := Const) W.level (φ, ψ)) :
    Forces W (.or φ ψ) ↔ Forces W φ ∨ Forces W ψ :=
  SupportedCanonicalMembership.or_iff (W := W) hPair

theorem forces_or_of_level_bound {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hLevel : max (maxParam φ) (maxParam ψ) ≤ W.level) :
    Forces W (.or φ ψ) ↔ Forces W φ ∨ Forces W ψ :=
  forces_or_supported
    (FormulaPairAvoidsParamLayersFromAt.mono hLevel
      (FormulaPairAvoidsParamLayersFromAt.of_maxParam (φ, ψ)))

theorem forces_or_at {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.or φ ψ)) :
    Forces W (.or φ ψ) ↔ Forces W φ ∨ Forces W ψ :=
  forces_or_of_level_bound (by simpa [SupportedAt, maxParam] using hSupport)

theorem forces_ex_supported {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hBody :
      ClosedTheorySet.BodyAvoidsParamLayersFromAt
        (Base := Base) (Const := Const) W.level (⟨σ, φ⟩ : Body Const)) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ, Forces W (instantiate (Base := Base) t φ) :=
  SupportedCanonicalMembership.ex_iff (W := W) hBody

theorem forces_ex_of_level_bound {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hLevel : maxParam φ ≤ W.level) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ, Forces W (instantiate (Base := Base) t φ) :=
  forces_ex_supported
    (BodyAvoidsParamLayersFromAt.mono hLevel
      (BodyAvoidsParamLayersFromAt.of_maxParam (⟨σ, φ⟩ : Body Const)))

theorem forces_ex_at {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const))) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ, Forces W (instantiate (Base := Base) t φ) :=
  forces_ex_of_level_bound (supported_ex_body hSupport)

private theorem forces_ex_kripke_pair {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hBody :
      ClosedTheorySet.BodyAvoidsParamLayersFromAt
        (Base := Base) (Const := Const) W.level (⟨σ, φ⟩ : Body Const)) :
    (Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        ∀ V : World Const, Le W V → Forces V (instantiate (Base := Base) t φ)) ∧
    (Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        ∀ V : World Const, LevelLe W V → Forces V (instantiate (Base := Base) t φ)) :=
  iff_pair_of_cycle
    (fun hEx => let ⟨t, ht⟩ := (forces_ex_supported hBody).mp hEx
      ⟨t, fun _ hWV => forces_mono hWV ht⟩)
    (fun ⟨t, ht⟩ => ⟨t, fun V hWV => ht V hWV.2⟩)
    (fun ⟨t, ht⟩ => (forces_ex_supported hBody).mpr ⟨t, ht W (levelLe_refl W)⟩)

theorem forces_ex_kripke_supported {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hBody :
      ClosedTheorySet.BodyAvoidsParamLayersFromAt
        (Base := Base) (Const := Const) W.level (⟨σ, φ⟩ : Body Const)) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        ∀ V : World Const, Le W V → Forces V (instantiate (Base := Base) t φ) :=
  (forces_ex_kripke_pair hBody).1

theorem forces_ex_kripke_of_level_bound {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hLevel : maxParam φ ≤ W.level) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        ∀ V : World Const, Le W V → Forces V (instantiate (Base := Base) t φ) :=
  forces_ex_kripke_supported
    (BodyAvoidsParamLayersFromAt.mono hLevel
      (BodyAvoidsParamLayersFromAt.of_maxParam (⟨σ, φ⟩ : Body Const)))

theorem forces_ex_kripke_at {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const))) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        ∀ V : World Const, Le W V → Forces V (instantiate (Base := Base) t φ) :=
  forces_ex_kripke_of_level_bound (supported_ex_body hSupport)

theorem forces_ex_level_kripke_supported {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hBody :
      ClosedTheorySet.BodyAvoidsParamLayersFromAt
        (Base := Base) (Const := Const) W.level (⟨σ, φ⟩ : Body Const)) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        ∀ V : World Const, LevelLe W V → Forces V (instantiate (Base := Base) t φ) :=
  (forces_ex_kripke_pair hBody).2

theorem forces_ex_level_kripke_of_level_bound {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hLevel : maxParam φ ≤ W.level) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        ∀ V : World Const, LevelLe W V → Forces V (instantiate (Base := Base) t φ) :=
  forces_ex_level_kripke_supported
    (BodyAvoidsParamLayersFromAt.mono hLevel
      (BodyAvoidsParamLayersFromAt.of_maxParam (⟨σ, φ⟩ : Body Const)))

theorem forces_ex_level_kripke_at {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const))) :
    Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        ∀ V : World Const, LevelLe W V → Forces V (instantiate (Base := Base) t φ) :=
  forces_ex_level_kripke_of_level_bound (supported_ex_body hSupport)

theorem forces_eq {τ : Ty Base} {W : World Const}
    {s t : ClosedTerm (WithParams Const) τ} :
    Forces W (.eq s t : ClosedFormula (WithParams Const)) ↔ EqVal W s t :=
  Iff.rfl

private theorem forces_imp_pair_supported
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level φ)
    (hψ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level ψ) :
    (Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ) ∧
    (Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ) :=
  forces_imp_pair_of_counterworld fun hNotMem =>
    let ⟨V, _, hWV, hφV, hψNot⟩ := exists_level_successor_for_imp W S hφ hψ hNotMem
    ⟨V, hWV, hφV, hψNot⟩

theorem forces_imp_supported
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level φ)
    (hψ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level ψ) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ :=
  (forces_imp_pair_supported W S hφ hψ).1

theorem forces_imp_level_supported
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level φ)
    (hψ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level ψ) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ :=
  (forces_imp_pair_supported W S hφ hψ).2

theorem forces_imp_of_level_bound
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφLevel : maxParam φ ≤ W.level) (hψLevel : maxParam ψ ≤ W.level) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ :=
  forces_imp_supported W S (avoids_of_maxParam_le hφLevel) (avoids_of_maxParam_le hψLevel)

theorem forces_imp_at
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.imp φ ψ)) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ :=
  forces_imp_of_level_bound W S (supported_imp_left hSupport) (supported_imp_right hSupport)

theorem forces_imp_level_of_level_bound
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφLevel : maxParam φ ≤ W.level) (hψLevel : maxParam ψ ≤ W.level) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ :=
  forces_imp_level_supported W S (avoids_of_maxParam_le hφLevel) (avoids_of_maxParam_le hψLevel)

theorem forces_imp_level_at
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.imp φ ψ)) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ :=
  forces_imp_level_of_level_bound W S (supported_imp_left hSupport) (supported_imp_right hSupport)

private theorem forces_imp_pair_at_bound
    (W : World Const) {m : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) m)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hm : W.level ≤ m) (hφMax : maxParam φ ≤ m) (hψMax : maxParam ψ ≤ m) :
    (Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ) ∧
    (Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ) :=
  forces_imp_pair_of_counterworld fun hNotMem =>
    let ⟨V, _, hWV, hφV, hψNot⟩ := exists_level_successor_for_imp_at_bound W S hm hφMax hψMax hNotMem
    ⟨V, hWV, hφV, hψNot⟩

theorem forces_imp_at_bound
    (W : World Const) {m : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) m)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hm : W.level ≤ m) (hφMax : maxParam φ ≤ m) (hψMax : maxParam ψ ≤ m) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ :=
  (forces_imp_pair_at_bound W S hm hφMax hψMax).1

theorem forces_imp_level_at_bound
    (W : World Const) {m : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) m)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hm : W.level ≤ m) (hφMax : maxParam φ ≤ m) (hψMax : maxParam ψ ≤ m) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ :=
  (forces_imp_pair_at_bound W S hm hφMax hψMax).2

theorem forces_imp_at_max_bound
    (W : World Const) {φ ψ : ClosedFormula (WithParams Const)}
    (S : ClosedTheorySet.RawAlternatingStageScheduler
      (Base := Base) (Const := Const) (max W.level (max (maxParam φ) (maxParam ψ)))) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ :=
  forces_imp_at_bound W S (le_max_left _ _)
    (Nat.le_trans (le_max_left _ _) (le_max_right _ _))
    (Nat.le_trans (le_max_right _ _) (le_max_right _ _))

theorem forces_imp_level_at_max_bound
    (W : World Const) {φ ψ : ClosedFormula (WithParams Const)}
    (S : ClosedTheorySet.RawAlternatingStageScheduler
      (Base := Base) (Const := Const) (max W.level (max (maxParam φ) (maxParam ψ)))) :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ :=
  forces_imp_level_at_bound W S (le_max_left _ _)
    (Nat.le_trans (le_max_left _ _) (le_max_right _ _))
    (Nat.le_trans (le_max_right _ _) (le_max_right _ _))

theorem forces_imp_provider
    (P : SchedulerProvider (Base := Base) Const)
    (W : World Const) {φ ψ : ClosedFormula (WithParams Const)} :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, Le W V → Forces V φ → Forces V ψ :=
  forces_imp_at_max_bound W (P.scheduler (max W.level (max (maxParam φ) (maxParam ψ))))

theorem forces_imp_level_provider
    (P : SchedulerProvider (Base := Base) Const)
    (W : World Const) {φ ψ : ClosedFormula (WithParams Const)} :
    Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ :=
  forces_imp_level_at_max_bound W (P.scheduler (max W.level (max (maxParam φ) (maxParam ψ))))

theorem forces_not_supported
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level φ) :
    Forces W (.not φ) ↔ ∀ V : World Const, Le W V → ¬ Forces V φ :=
  forces_not_of_imp_bot (fun h => h)
    (forces_imp_supported W S hφ fun _ _ _ _ => NoConstOccurrence.bot)

theorem forces_not_level_supported
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level φ) :
    Forces W (.not φ) ↔ ∀ V : World Const, LevelLe W V → ¬ Forces V φ :=
  forces_not_of_imp_bot (fun h => h.2)
    (forces_imp_level_supported W S hφ fun _ _ _ _ => NoConstOccurrence.bot)

theorem forces_not_of_level_bound
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ : ClosedFormula (WithParams Const)}
    (hLevel : maxParam φ ≤ W.level) :
    Forces W (.not φ) ↔ ∀ V : World Const, Le W V → ¬ Forces V φ :=
  forces_not_supported W S (avoids_of_maxParam_le hLevel)

theorem forces_not_at
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.not φ)) :
    Forces W (.not φ) ↔ ∀ V : World Const, Le W V → ¬ Forces V φ :=
  forces_not_of_level_bound W S (supported_not hSupport)

theorem forces_not_level_of_level_bound
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ : ClosedFormula (WithParams Const)}
    (hLevel : maxParam φ ≤ W.level) :
    Forces W (.not φ) ↔ ∀ V : World Const, LevelLe W V → ¬ Forces V φ :=
  forces_not_level_supported W S (avoids_of_maxParam_le hLevel)

theorem forces_not_level_at
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.not φ)) :
    Forces W (.not φ) ↔ ∀ V : World Const, LevelLe W V → ¬ Forces V φ :=
  forces_not_level_of_level_bound W S (supported_not hSupport)

theorem forces_not_at_bound
    (W : World Const) {m : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) m)
    {φ : ClosedFormula (WithParams Const)}
    (hm : W.level ≤ m) (hφMax : maxParam φ ≤ m) :
    Forces W (.not φ) ↔ ∀ V : World Const, Le W V → ¬ Forces V φ :=
  forces_not_of_imp_bot (fun h => h) (forces_imp_at_bound W S hm hφMax (by simp [maxParam]))

theorem forces_not_level_at_bound
    (W : World Const) {m : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) m)
    {φ : ClosedFormula (WithParams Const)}
    (hm : W.level ≤ m) (hφMax : maxParam φ ≤ m) :
    Forces W (.not φ) ↔ ∀ V : World Const, LevelLe W V → ¬ Forces V φ :=
  forces_not_of_imp_bot (fun h => h.2)
    (forces_imp_level_at_bound W S hm hφMax (by simp [maxParam]))

theorem forces_not_at_max_bound
    (W : World Const) {φ : ClosedFormula (WithParams Const)}
    (S : ClosedTheorySet.RawAlternatingStageScheduler
      (Base := Base) (Const := Const) (max W.level (maxParam φ))) :
    Forces W (.not φ) ↔ ∀ V : World Const, Le W V → ¬ Forces V φ :=
  forces_not_at_bound W S (le_max_left _ _) (le_max_right _ _)

theorem forces_not_level_at_max_bound
    (W : World Const) {φ : ClosedFormula (WithParams Const)}
    (S : ClosedTheorySet.RawAlternatingStageScheduler
      (Base := Base) (Const := Const) (max W.level (maxParam φ))) :
    Forces W (.not φ) ↔ ∀ V : World Const, LevelLe W V → ¬ Forces V φ :=
  forces_not_level_at_bound W S (le_max_left _ _) (le_max_right _ _)

theorem forces_not_provider
    (P : SchedulerProvider (Base := Base) Const)
    (W : World Const) {φ : ClosedFormula (WithParams Const)} :
    Forces W (.not φ) ↔ ∀ V : World Const, Le W V → ¬ Forces V φ :=
  forces_not_at_max_bound W (P.scheduler (max W.level (maxParam φ)))

theorem forces_not_level_provider
    (P : SchedulerProvider (Base := Base) Const)
    (W : World Const) {φ : ClosedFormula (WithParams Const)} :
    Forces W (.not φ) ↔ ∀ V : World Const, LevelLe W V → ¬ Forces V φ :=
  forces_not_level_at_max_bound W (P.scheduler (max W.level (maxParam φ)))

private theorem forces_all_pair_supported
    (W : World Const) {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hm : W.level ≤ m)
    (hφfresh : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ) φ)
    (hφfuture :
      ∀ (τ : Ty Base) (r j : Nat), m + 1 ≤ r →
        NoConstOccurrence (param τ (Nat.pair r j) : WithParams Const τ) φ) :
    (Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ)) ∧
    (Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ)) :=
  iff_pair_of_cycle
    (fun hAll V hWV t => SupportedCanonicalMembership.all_elim_mem (W := V) t (hWV hAll))
    (fun h V hWV t => h V hWV.2 t)
    (fun hKripke => by
      by_contra hNotAll
      obtain ⟨W', _, hWV, hOmit⟩ :=
        exists_level_successor_for_all W (m := m) (k := k) S hm hφfresh hφfuture hNotAll
      exact hOmit (hKripke W' hWV (.const (param σ (Nat.pair m k)))))

private theorem forces_all_pair_of_fresh_bound
    (W : World Const) {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hmW : W.level ≤ m) (hφMax : maxParam φ ≤ m) :
    (Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ)) ∧
    (Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ)) :=
  forces_all_pair_supported W (m := m) (k := k) S hmW
    (noConstOccurrence_param_of_ge (Nat.pair m k) φ (Nat.le_trans hφMax (Nat.left_le_pair m k)))
    (fun _ r j hmr => noConstOccurrence_param_of_ge (Nat.pair r j) φ
      (Nat.le_trans (by omega) (Nat.left_le_pair r j)))

theorem forces_all_supported
    (W : World Const) {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hm : W.level ≤ m)
    (hφfresh : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ) φ)
    (hφfuture :
      ∀ (τ : Ty Base) (r j : Nat), m + 1 ≤ r →
        NoConstOccurrence (param τ (Nat.pair r j) : WithParams Const τ) φ) :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  (forces_all_pair_supported W (m := m) (k := k) S hm hφfresh hφfuture).1

theorem forces_all_level_supported
    (W : World Const) {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hm : W.level ≤ m)
    (hφfresh : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ) φ)
    (hφfuture :
      ∀ (τ : Ty Base) (r j : Nat), m + 1 ≤ r →
        NoConstOccurrence (param τ (Nat.pair r j) : WithParams Const τ) φ) :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  (forces_all_pair_supported W (m := m) (k := k) S hm hφfresh hφfuture).2

theorem forces_all_of_fresh_bound
    (W : World Const) {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hmW : W.level ≤ m) (hφMax : maxParam φ ≤ m) :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  (forces_all_pair_of_fresh_bound W (m := m) (k := k) S hmW hφMax).1

theorem forces_all_at_max_bound
    (W : World Const) {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (S : ClosedTheorySet.RawAlternatingStageScheduler
      (Base := Base) (Const := Const) (max W.level (maxParam φ) + 1)) :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  forces_all_of_fresh_bound W (m := max W.level (maxParam φ)) (k := 0) S
    (le_max_left _ _) (le_max_right _ _)

theorem forces_all_level_of_fresh_bound
    (W : World Const) {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hmW : W.level ≤ m) (hφMax : maxParam φ ≤ m) :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  (forces_all_pair_of_fresh_bound W (m := m) (k := k) S hmW hφMax).2

theorem forces_all_level_at_max_bound
    (W : World Const) {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (S : ClosedTheorySet.RawAlternatingStageScheduler
      (Base := Base) (Const := Const) (max W.level (maxParam φ) + 1)) :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  forces_all_level_of_fresh_bound W (m := max W.level (maxParam φ)) (k := 0) S
    (le_max_left _ _) (le_max_right _ _)

theorem forces_all_at
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler
      (Base := Base) (Const := Const) (W.level + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.all φ : ClosedFormula (WithParams Const))) :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  forces_all_of_fresh_bound W (m := W.level) (k := 0) S (Nat.le_refl _)
    (supported_all_body hSupport)

theorem forces_all_level_at
    (W : World Const)
    (S : ClosedTheorySet.RawAlternatingStageScheduler
      (Base := Base) (Const := Const) (W.level + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.all φ : ClosedFormula (WithParams Const))) :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  forces_all_level_of_fresh_bound W (m := W.level) (k := 0) S (Nat.le_refl _)
    (supported_all_body hSupport)

theorem forces_all_provider
    (P : SchedulerProvider (Base := Base) Const)
    (W : World Const) {σ : Ty Base} {φ : Formula (WithParams Const) [σ]} :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  forces_all_at_max_bound W (P.scheduler (max W.level (maxParam φ) + 1))

theorem forces_all_level_provider
    (P : SchedulerProvider (Base := Base) Const)
    (W : World Const) {σ : Ty Base} {φ : Formula (WithParams Const) [σ]} :
    Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
        Forces V (instantiate (Base := Base) t φ) :=
  forces_all_level_at_max_bound W (P.scheduler (max W.level (maxParam φ) + 1))

/-- The honest level-aware canonical truth-lemma interface for supported
presented worlds.  Local disjunction and existential clauses require the
formula to be supported by the current world's level; implication, negation,
and universal clauses quantify over level-growing successors. -/
structure LevelSupportedTruthClauses
    (P : SchedulerProvider (Base := Base) Const) where
  or_clause :
    ∀ {W : World Const} {φ ψ : ClosedFormula (WithParams Const)},
      SupportedAt W (.or φ ψ) → (Forces W (.or φ ψ) ↔ Forces W φ ∨ Forces W ψ)
  ex_clause :
    ∀ {W : World Const} {σ : Ty Base} {φ : Formula (WithParams Const) [σ]},
      SupportedAt W (.ex φ : ClosedFormula (WithParams Const)) →
        (Forces W (.ex φ : ClosedFormula (WithParams Const)) ↔
          ∃ t : ClosedTerm (WithParams Const) σ,
            ∀ V : World Const, LevelLe W V → Forces V (instantiate (Base := Base) t φ))
  imp_clause :
    ∀ (W : World Const) {φ ψ : ClosedFormula (WithParams Const)},
      SupportedAt W (.imp φ ψ) →
        (Forces W (.imp φ ψ) ↔ ∀ V : World Const, LevelLe W V → Forces V φ → Forces V ψ)
  not_clause :
    ∀ (W : World Const) {φ : ClosedFormula (WithParams Const)},
      SupportedAt W (.not φ) →
        (Forces W (.not φ) ↔ ∀ V : World Const, LevelLe W V → ¬ Forces V φ)
  all_clause :
    ∀ (W : World Const) {σ : Ty Base} {φ : Formula (WithParams Const) [σ]},
      SupportedAt W (.all φ : ClosedFormula (WithParams Const)) →
        (Forces W (.all φ : ClosedFormula (WithParams Const)) ↔
          ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
            Forces V (instantiate (Base := Base) t φ))

/-- The level-aware supported truth clauses are already available from the raw
successor machinery and a scheduler provider. -/
theorem levelSupportedTruthClauses
    (P : SchedulerProvider (Base := Base) Const) :
    LevelSupportedTruthClauses (Base := Base) (Const := Const) P where
  or_clause hSupport := forces_or_at hSupport
  ex_clause hSupport := forces_ex_level_kripke_at hSupport
  imp_clause W {_ _} _ := forces_imp_level_provider P W
  not_clause W {_} _ := forces_not_level_provider P W
  all_clause W {_ _} _ := forces_all_level_provider P W

theorem eq_refl {τ : Ty Base} (W : World Const) (t : ClosedTerm (WithParams Const) τ) :
    EqVal W t t :=
  SupportedCanonicalMembership.eq_refl_mem (W := W) t

theorem eq_symm {τ : Ty Base} {W : World Const} {s t : ClosedTerm (WithParams Const) τ}
    (hst : EqVal W s t) : EqVal W t s :=
  SupportedCanonicalMembership.eq_symm_mem (W := W) hst

theorem eq_trans {τ : Ty Base} {W : World Const} {r s t : ClosedTerm (WithParams Const) τ}
    (hrs : EqVal W r s) (hst : EqVal W s t) : EqVal W r t :=
  SupportedCanonicalMembership.eq_trans_mem (W := W) hrs hst

theorem eq_app_congr {σ τ : Ty Base} {W : World Const}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    {s t : ClosedTerm (WithParams Const) σ}
    (hfg : EqVal W f g) (hst : EqVal W s t) : EqVal W (.app f s) (.app g t) :=
  SupportedCanonicalMembership.eq_app_congr_mem (W := W) hfg hst

theorem eq_funext {σ τ : Ty Base} {W : World Const}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    (hpoint : ∀ t : ClosedTerm (WithParams Const) σ, EqVal W (.app f t) (.app g t)) :
    EqVal W f g :=
  SupportedCanonicalMembership.eq_funext_mem (W := W) hpoint

theorem eq_beta {σ τ : Ty Base} (W : World Const)
    (t : ClosedTerm (WithParams Const) σ) (u : Term (WithParams Const) [σ] τ) :
    EqVal W (.app (.lam u) t) (instantiate (Base := Base) t u) :=
  SupportedCanonicalMembership.eq_beta_mem (W := W) t u

theorem eq_eta {σ τ : Ty Base} (W : World Const)
    (f : ClosedTerm (WithParams Const) (σ ⇒ τ)) :
    EqVal W
      (.lam (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f) (.var .vz)))
      f :=
  SupportedCanonicalMembership.eq_eta_mem (W := W) f

end SupportedCanonicalFrame

end KripkeHenkin

end Mettapedia.Logic.HOL
