import Mettapedia.Logic.HOL.Semantics.KripkeHenkinCanonical.Frame

/-!
# Recursive canonical forcing and truth bridges

Preorder-parametric recursive canonical forcing over supported presented worlds,
specialized to both carrier inclusion (`Le`) and level-growing inclusion
(`LevelLe`), together with the closed and open truth-bridge clauses connecting
recursive forcing back to membership forcing.

## Literature context

Parameterizing recursive Kripke forcing and the open/closed truth bridge over an
accessibility preorder `R ⊆ Le` follows the standard Beth–Kripke–Fitting
forcing construction for intuitionistic logic (Kripke 1965, *Semantical Analysis
of Intuitionistic Logic I*; Fitting 1969, *Intuitionistic Logic, Model Theory
and Forcing*; Troelstra & van Dalen 1988, *Constructivism in Mathematics*,
Vol. I, Ch. 2.5–2.6).  All monotonicity, environment-extensionality, and
connective bridge laws are proved once for an arbitrary transitive accessibility
relation `R ⊆ Le` and instantiated identically for `Le` and `LevelLe`.
-/

namespace Mettapedia.Logic.HOL

universe u v w

variable {Base : Type u} {Const : Ty Base → Type v}

open Mettapedia.Logic.HOL.WithParams

namespace KripkeHenkin

namespace SupportedCanonicalFrame

open ClosedTheorySet

private abbrev World (Const : Ty Base → Type v) :=
  ClosedTheorySet.SupportedPresentedIntuitionisticWorld Const

private abbrev singleEnv {σ : Ty Base} (t : ClosedTerm (WithParams Const) σ) :
    ClosedEnv (Base := Base) (Const := WithParams Const) [σ] :=
  ClosedEnv.extend (Base := Base) (Const := WithParams Const)
    (ClosedEnv.empty (Base := Base) (Const := WithParams Const)) t

/-! ## Preorder-parametric recursive canonical forcing -/

/-- Preorder-parametric recursive Kripke forcing over supported presented worlds.
Atomic formulas and equality are read from the world's closed carrier, while
logical connectives follow the substitutional Kripke clauses along the given
accessibility relation `R`. -/
def RelRecursiveForcesOpen (R : World Const → World Const → Prop) :
    {Γ : Ctx Base} → World Const → Formula (WithParams Const) Γ →
      ClosedEnv (WithParams Const) Γ → Prop
  | _, W, .var v, ρ => Atom W (subst ρ (.var v))
  | _, W, .const c, ρ => Atom W (subst ρ (.const c))
  | _, W, .app f t, ρ => Atom W (subst ρ (.app f t))
  | _, W, .eq s t, ρ => EqVal W (subst ρ s) (subst ρ t)
  | _, _W, .top, _ρ => True
  | _, _W, .bot, _ρ => False
  | _, W, .and φ ψ, ρ => RelRecursiveForcesOpen R W φ ρ ∧ RelRecursiveForcesOpen R W ψ ρ
  | _, W, .or φ ψ, ρ => RelRecursiveForcesOpen R W φ ρ ∨ RelRecursiveForcesOpen R W ψ ρ
  | _, W, .imp φ ψ, ρ =>
      ∀ V : World Const, R W V →
        RelRecursiveForcesOpen R V φ ρ → RelRecursiveForcesOpen R V ψ ρ
  | _, W, .not φ, ρ =>
      ∀ V : World Const, R W V → ¬ RelRecursiveForcesOpen R V φ ρ
  | _, W, .all φ, ρ =>
      ∀ V : World Const, R W V → ∀ t : ClosedTerm (WithParams Const) _,
        RelRecursiveForcesOpen R V φ (ClosedEnv.extend (Base := Base) ρ t)
  | _, W, .ex φ, ρ =>
      ∃ t : ClosedTerm (WithParams Const) _,
        ∀ V : World Const, R W V →
          RelRecursiveForcesOpen R V φ (ClosedEnv.extend (Base := Base) ρ t)
termination_by _Γ _W φ _ρ => sizeOf φ

/-- Closed-formula specialization of preorder-parametric recursive forcing. -/
def RelRecursiveForces (R : World Const → World Const → Prop)
    (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  RelRecursiveForcesOpen R W φ (ClosedEnv.empty (Base := Base) (Const := WithParams Const))

theorem relRecursiveForcesOpen_env_ext {R : World Const → World Const → Prop}
    {Γ : Ctx Base} {W : World Const}
    {ρ ρ' : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    (hρ : ∀ {τ : Ty Base} (v : Var Γ τ), ρ v = ρ' v)
    (φ : Formula (WithParams Const) Γ) :
    RelRecursiveForcesOpen R W φ ρ ↔ RelRecursiveForcesOpen R W φ ρ' := by
  have hext : ∀ {σ : Ty Base} (t : ClosedTerm (WithParams Const) σ) {τ : Ty Base}
      (v : Var (σ :: Γ) τ),
      ClosedEnv.extend (Base := Base) ρ t v = ClosedEnv.extend (Base := Base) ρ' t v := by
    intro σ t τ v
    cases v with
    | vz => rfl
    | vs v => exact hρ v
  cases φ with
  | var v => simp [RelRecursiveForcesOpen, hρ v]
  | const c => simp [RelRecursiveForcesOpen, subst]
  | app f t =>
      simp [RelRecursiveForcesOpen,
        subst_ext (Base := Base) (Const := WithParams Const) hρ (.app f t)]
  | eq s t =>
      simp [RelRecursiveForcesOpen,
        subst_ext (Base := Base) (Const := WithParams Const) hρ s,
        subst_ext (Base := Base) (Const := WithParams Const) hρ t]
  | top | bot => simp [RelRecursiveForcesOpen]
  | and φ ψ | or φ ψ =>
      simp [RelRecursiveForcesOpen,
        relRecursiveForcesOpen_env_ext (R := R) (W := W) hρ φ,
        relRecursiveForcesOpen_env_ext (R := R) (W := W) hρ ψ]
  | imp φ ψ =>
      simp only [RelRecursiveForcesOpen]
      refine forall₂_congr fun V _ => imp_congr
        (relRecursiveForcesOpen_env_ext (R := R) (W := V) hρ φ)
        (relRecursiveForcesOpen_env_ext (R := R) (W := V) hρ ψ)
  | not φ =>
      simp only [RelRecursiveForcesOpen]
      refine forall₂_congr fun V _ => not_congr
        (relRecursiveForcesOpen_env_ext (R := R) (W := V) hρ φ)
  | all φ =>
      simp only [RelRecursiveForcesOpen]
      refine forall₂_congr fun V _ => forall_congr' fun t =>
        relRecursiveForcesOpen_env_ext (R := R) (W := V) (hext t) φ
  | ex φ =>
      simp only [RelRecursiveForcesOpen]
      refine exists_congr fun t => forall₂_congr fun V _ =>
        relRecursiveForcesOpen_env_ext (R := R) (W := V) (hext t) φ
termination_by sizeOf φ

theorem relRecursiveForcesOpen_mono (R : World Const → World Const → Prop)
    (hRLe : ∀ {U V}, R U V → Le U V)
    (hRTrans : ∀ {U V Z}, R U V → R V Z → R U Z)
    {Γ : Ctx Base} {W V : World Const} (hWV : R W V)
    (φ : Formula (WithParams Const) Γ)
    (ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ) :
    RelRecursiveForcesOpen R W φ ρ → RelRecursiveForcesOpen R V φ ρ := by
  cases φ with
  | var _ | const _ | app _ _ =>
      intro h
      rw [RelRecursiveForcesOpen] at h ⊢
      exact hRLe hWV h
  | eq _ _ =>
      intro h
      rw [RelRecursiveForcesOpen] at h ⊢
      exact hRLe hWV h
  | top => intro _; simp [RelRecursiveForcesOpen]
  | bot => intro h; simp [RelRecursiveForcesOpen] at h
  | and φ ψ =>
      intro h
      rw [RelRecursiveForcesOpen] at h ⊢
      exact ⟨relRecursiveForcesOpen_mono R hRLe hRTrans hWV φ ρ h.1,
        relRecursiveForcesOpen_mono R hRLe hRTrans hWV ψ ρ h.2⟩
  | or φ ψ =>
      intro h
      rw [RelRecursiveForcesOpen] at h ⊢
      exact h.imp (relRecursiveForcesOpen_mono R hRLe hRTrans hWV φ ρ)
        (relRecursiveForcesOpen_mono R hRLe hRTrans hWV ψ ρ)
  | imp φ ψ =>
      intro h
      rw [RelRecursiveForcesOpen] at h ⊢
      exact fun U hVU hφU => h U (hRTrans hWV hVU) hφU
  | not φ =>
      intro h
      rw [RelRecursiveForcesOpen] at h ⊢
      exact fun U hVU hφU => h U (hRTrans hWV hVU) hφU
  | all φ =>
      intro h
      rw [RelRecursiveForcesOpen] at h ⊢
      exact fun U hVU t => h U (hRTrans hWV hVU) t
  | ex φ =>
      intro h
      rw [RelRecursiveForcesOpen] at h ⊢
      rcases h with ⟨t, ht⟩
      exact ⟨t, fun U hVU => ht U (hRTrans hWV hVU)⟩
termination_by sizeOf φ

/-- Preorder-parametric closed truth bridge at a world. -/
def RelClosedTruthAt (R : World Const → World Const → Prop)
    (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  RelRecursiveForces R W φ ↔ Forces W φ

/-- Preorder-parametric one-variable body truth bridge above a world. -/
def RelBodyClosedTruthBridge (R : World Const → World Const → Prop)
    (W : World Const) {σ : Ty Base} (φ : Formula (WithParams Const) [σ]) : Prop :=
  ∀ V : World Const, R W V → ∀ t : ClosedTerm (WithParams Const) σ,
    RelRecursiveForcesOpen R V φ (singleEnv t) ↔ Forces V (instantiate (Base := Base) t φ)

/-- Preorder-parametric closed truth bridge at every `R`-successor of a world. -/
def RelClosedTruthAbove (R : World Const → World Const → Prop)
    (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  ∀ V : World Const, R W V → RelClosedTruthAt R V φ

/-- Preorder-parametric open truth bridge under arbitrary closed environments. -/
def RelOpenTruthBridge (R : World Const → World Const → Prop)
    (W : World Const) {Γ : Ctx Base} (φ : Formula (WithParams Const) Γ) : Prop :=
  ∀ V : World Const, R W V → ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
    RelRecursiveForcesOpen R V φ ρ ↔ Forces V (subst ρ φ)

/-! ### Internal parametric truth-bridge combinators -/

private theorem relOpenTruthBridge_var {R : World Const → World Const → Prop}
    {W : World Const} {Γ : Ctx Base} (v : Var Γ propTy) :
    RelOpenTruthBridge R W (.var v : Formula (WithParams Const) Γ) := by
  intro V _ ρ; simp [RelRecursiveForcesOpen, Forces, Atom]

private theorem relOpenTruthBridge_const {R : World Const → World Const → Prop}
    {W : World Const} {Γ : Ctx Base} (c : WithParams Const propTy) :
    RelOpenTruthBridge R W (.const c : Formula (WithParams Const) Γ) := by
  intro V _ ρ; simp [RelRecursiveForcesOpen, Forces, Atom, subst]

private theorem relOpenTruthBridge_atom_app {R : World Const → World Const → Prop}
    {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    (f : Term (WithParams Const) Γ (σ ⇒ propTy)) (t : Term (WithParams Const) Γ σ) :
    RelOpenTruthBridge R W (.app f t) := by
  intro V _ ρ; simp [RelRecursiveForcesOpen, Forces, Atom, subst]

private theorem relOpenTruthBridge_top {R : World Const → World Const → Prop}
    {W : World Const} {Γ : Ctx Base} :
    RelOpenTruthBridge R W (.top : Formula (WithParams Const) Γ) := by
  intro V _ ρ
  exact ⟨fun _ => by simpa [subst] using forces_top V, fun _ => by simp [RelRecursiveForcesOpen]⟩

private theorem relOpenTruthBridge_bot {R : World Const → World Const → Prop}
    {W : World Const} {Γ : Ctx Base} :
    RelOpenTruthBridge R W (.bot : Formula (WithParams Const) Γ) := by
  intro V _ ρ
  exact ⟨fun h => by simp [RelRecursiveForcesOpen] at h,
    fun h => False.elim (forces_bot V (by simpa [subst] using h))⟩

private theorem relOpenTruthBridge_eq {R : World Const → World Const → Prop}
    {W : World Const} {Γ : Ctx Base} {τ : Ty Base} (s t : Term (WithParams Const) Γ τ) :
    RelOpenTruthBridge R W (.eq s t : Formula (WithParams Const) Γ) := by
  intro V _ ρ; simp [RelRecursiveForcesOpen, Forces, EqVal, subst]

private theorem relOpenTruthBridge_and {R : World Const → World Const → Prop}
    {W : World Const} {Γ : Ctx Base} {φ ψ : Formula (WithParams Const) Γ}
    (hφ : RelOpenTruthBridge R W φ) (hψ : RelOpenTruthBridge R W ψ) :
    RelOpenTruthBridge R W (.and φ ψ) := by
  intro V hWV ρ
  rw [RelRecursiveForcesOpen, subst, forces_and]
  exact and_congr (hφ V hWV ρ) (hψ V hWV ρ)

private theorem relOpenTruthBridge_or_supported {R : World Const → World Const → Prop}
    {W : World Const} {Γ : Ctx Base} {φ ψ : Formula (WithParams Const) Γ}
    (hSupport : ∀ V : World Const, R W V →
      ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
        SupportedAt V (subst ρ (.or φ ψ)))
    (hφ : RelOpenTruthBridge R W φ) (hψ : RelOpenTruthBridge R W ψ) :
    RelOpenTruthBridge R W (.or φ ψ) := by
  intro V hWV ρ
  rw [RelRecursiveForcesOpen, subst, forces_or_at (W := V) (by simpa [subst] using hSupport V hWV ρ)]
  exact or_congr (hφ V hWV ρ) (hψ V hWV ρ)

private theorem relOpenTruthBridge_imp (R : World Const → World Const → Prop)
    (hRTrans : ∀ {U V Z}, R U V → R V Z → R U Z)
    (hImpClause : ∀ (V : World Const) (α β : ClosedFormula (WithParams Const)),
      Forces V (.imp α β) ↔ ∀ U : World Const, R V U → Forces U α → Forces U β)
    {W : World Const} {Γ : Ctx Base} {φ ψ : Formula (WithParams Const) Γ}
    (hφ : RelOpenTruthBridge R W φ) (hψ : RelOpenTruthBridge R W ψ) :
    RelOpenTruthBridge R W (.imp φ ψ) := by
  intro V hWV ρ
  rw [RelRecursiveForcesOpen, subst, hImpClause]
  refine forall₂_congr fun U hVU => imp_congr
    (hφ U (hRTrans hWV hVU) ρ) (hψ U (hRTrans hWV hVU) ρ)

private theorem relOpenTruthBridge_not (R : World Const → World Const → Prop)
    (hRTrans : ∀ {U V Z}, R U V → R V Z → R U Z)
    (hNotClause : ∀ (V : World Const) (α : ClosedFormula (WithParams Const)),
      Forces V (.not α) ↔ ∀ U : World Const, R V U → ¬ Forces U α)
    {W : World Const} {Γ : Ctx Base} {φ : Formula (WithParams Const) Γ}
    (hφ : RelOpenTruthBridge R W φ) :
    RelOpenTruthBridge R W (.not φ) := by
  intro V hWV ρ
  rw [RelRecursiveForcesOpen, subst, hNotClause]
  exact forall₂_congr fun U hVU => not_congr (hφ U (hRTrans hWV hVU) ρ)

private theorem relOpenTruthBridge_all (R : World Const → World Const → Prop)
    (hRTrans : ∀ {U V Z}, R U V → R V Z → R U Z)
    (hAllClause : ∀ (V : World Const) {σ : Ty Base} (α : Formula (WithParams Const) [σ]),
      Forces V (.all α : ClosedFormula (WithParams Const)) ↔
        ∀ U : World Const, R V U → ∀ t : ClosedTerm (WithParams Const) σ,
          Forces U (instantiate (Base := Base) t α))
    {W : World Const} {Γ : Ctx Base} {σ : Ty Base} {φ : Formula (WithParams Const) (σ :: Γ)}
    (hφ : RelOpenTruthBridge R W φ) :
    RelOpenTruthBridge R W (.all φ) := by
  intro V hWV ρ
  rw [RelRecursiveForcesOpen, subst, hAllClause]
  refine forall₂_congr fun U hVU => forall_congr' fun t => ?_
  simpa [ClosedEnv.instantiate_subst_lift_extend] using
    hφ U (hRTrans hWV hVU) (ClosedEnv.extend (Base := Base) (Const := WithParams Const) ρ t)

private theorem relOpenTruthBridge_ex_supported (R : World Const → World Const → Prop)
    (hRTrans : ∀ {U V Z}, R U V → R V Z → R U Z)
    (hExClause : ∀ (V : World Const) {σ : Ty Base} (α : Formula (WithParams Const) [σ]),
      SupportedAt V (.ex α : ClosedFormula (WithParams Const)) →
        (Forces V (.ex α : ClosedFormula (WithParams Const)) ↔
          ∃ t : ClosedTerm (WithParams Const) σ,
            ∀ U : World Const, R V U → Forces U (instantiate (Base := Base) t α)))
    {W : World Const} {Γ : Ctx Base} {σ : Ty Base} {φ : Formula (WithParams Const) (σ :: Γ)}
    (hSupport : ∀ V : World Const, R W V →
      ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
        SupportedAt V (subst ρ (.ex φ : Formula (WithParams Const) Γ)))
    (hφ : RelOpenTruthBridge R W φ) :
    RelOpenTruthBridge R W (.ex φ) := by
  intro V hWV ρ
  rw [RelRecursiveForcesOpen, subst, hExClause V _ (by simpa [subst] using hSupport V hWV ρ)]
  refine exists_congr fun t => forall₂_congr fun U hVU => ?_
  simpa [ClosedEnv.instantiate_subst_lift_extend] using
    hφ U (hRTrans hWV hVU) (ClosedEnv.extend (Base := Base) (Const := WithParams Const) ρ t)

/-! ## Recursive canonical forcing (carrier inclusion `Le`) -/

/-- Recursive Kripke forcing over supported presented canonical worlds.

Atomic formulas and equality are read from the world's closed carrier, while
logical structure is interpreted by the usual substitutional Kripke clauses.
This is separate from membership forcing: the eventual canonical truth lemma is
the theorem that the two readings agree at the supported formulas needed for
completeness. -/
abbrev RecursiveForcesOpen {Γ : Ctx Base} (W : World Const)
    (φ : Formula (WithParams Const) Γ) (ρ : ClosedEnv (WithParams Const) Γ) : Prop :=
  RelRecursiveForcesOpen (Le (Base := Base) (Const := Const)) W φ ρ

/-- Closed-formula specialization of recursive canonical forcing. -/
abbrev RecursiveForces (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  RelRecursiveForces (Le (Base := Base) (Const := Const)) W φ

/-- Recursive forcing depends only on the closed terms assigned by the
environment, not on the particular function representing that assignment. -/
theorem recursiveForcesOpen_env_ext {Γ : Ctx Base} {W : World Const}
    {ρ ρ' : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    (hρ : ∀ {τ : Ty Base} (v : Var Γ τ), ρ v = ρ' v)
    (φ : Formula (WithParams Const) Γ) :
    RecursiveForcesOpen W φ ρ ↔ RecursiveForcesOpen W φ ρ' :=
  relRecursiveForcesOpen_env_ext hρ φ

/-- Closed recursive forcing is independent of the chosen empty environment. -/
theorem recursiveForcesOpen_empty_env {W : World Const}
    (ρ : ClosedEnv (Base := Base) (Const := WithParams Const) [])
    (φ : ClosedFormula (WithParams Const)) :
    RecursiveForcesOpen W φ ρ ↔ RecursiveForces W φ :=
  recursiveForcesOpen_env_ext (W := W) (ρ := ρ)
    (ρ' := ClosedEnv.empty (Base := Base) (Const := WithParams Const))
    (fun v => nomatch v) φ

/-- Recursive canonical forcing is monotone along carrier inclusion. -/
theorem recursiveForcesOpen_mono {Γ : Ctx Base} {W V : World Const} (hWV : Le W V)
    (φ : Formula (WithParams Const) Γ)
    (ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ) :
    RecursiveForcesOpen W φ ρ → RecursiveForcesOpen V φ ρ :=
  relRecursiveForcesOpen_mono (Le (Base := Base) (Const := Const)) (fun h => h) le_trans hWV φ ρ

/-- Closed recursive forcing is monotone along carrier inclusion. -/
theorem recursiveForces_mono {W V : World Const} (hWV : Le W V)
    {φ : ClosedFormula (WithParams Const)} (hφ : RecursiveForces W φ) :
    RecursiveForces V φ :=
  recursiveForcesOpen_mono hWV φ (ClosedEnv.empty (Base := Base) (Const := WithParams Const)) hφ

/-! ## Level-recursive canonical forcing (`LevelLe`) -/

/-- Recursive Kripke forcing whose accessibility relation is the level-growing
canonical preorder `LevelLe`.  Atomic formulas and equality are still read from
carrier membership, but implication, negation, universals, and existentials
range only over successors that also preserve the level invariant. -/
abbrev LevelRecursiveForcesOpen {Γ : Ctx Base} (W : World Const)
    (φ : Formula (WithParams Const) Γ) (ρ : ClosedEnv (WithParams Const) Γ) : Prop :=
  RelRecursiveForcesOpen (LevelLe (Base := Base) (Const := Const)) W φ ρ

/-- Closed-formula specialization of level-recursive canonical forcing. -/
abbrev LevelRecursiveForces (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  RelRecursiveForces (LevelLe (Base := Base) (Const := Const)) W φ

/-- Level-recursive canonical forcing is monotone along the level-growing
canonical preorder. -/
theorem levelRecursiveForcesOpen_mono {Γ : Ctx Base} {W V : World Const} (hWV : LevelLe W V)
    (φ : Formula (WithParams Const) Γ)
    (ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ) :
    LevelRecursiveForcesOpen W φ ρ → LevelRecursiveForcesOpen V φ ρ :=
  relRecursiveForcesOpen_mono (LevelLe (Base := Base) (Const := Const)) (fun h => h.2)
    levelLe_trans hWV φ ρ

/-- Closed level-recursive forcing is monotone along the level-growing
canonical preorder. -/
theorem levelRecursiveForces_mono {W V : World Const} (hWV : LevelLe W V)
    {φ : ClosedFormula (WithParams Const)} (hφ : LevelRecursiveForces W φ) :
    LevelRecursiveForces V φ :=
  levelRecursiveForcesOpen_mono hWV φ (ClosedEnv.empty (Base := Base) (Const := WithParams Const)) hφ

theorem levelRecursiveForces_atom_const {W : World Const} (c : WithParams Const propTy) :
    LevelRecursiveForces W (.const c : ClosedFormula (WithParams Const)) ↔
      Atom W (.const c : ClosedFormula (WithParams Const)) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen, ClosedEnv.subst_empty]

theorem levelRecursiveForces_atom_app {W : World Const} {σ : Ty Base}
    (f : ClosedTerm (WithParams Const) (σ ⇒ propTy)) (t : ClosedTerm (WithParams Const) σ) :
    LevelRecursiveForces W (.app f t : ClosedFormula (WithParams Const)) ↔
      Atom W (.app f t : ClosedFormula (WithParams Const)) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen, ClosedEnv.subst_empty]

theorem levelRecursiveForces_top {W : World Const} :
    LevelRecursiveForces W (.top : ClosedFormula (WithParams Const)) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem levelRecursiveForces_bot {W : World Const} :
    ¬ LevelRecursiveForces W (.bot : ClosedFormula (WithParams Const)) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem levelRecursiveForces_and {W : World Const} {φ ψ : ClosedFormula (WithParams Const)} :
    LevelRecursiveForces W (.and φ ψ) ↔
      LevelRecursiveForces W φ ∧ LevelRecursiveForces W ψ := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem levelRecursiveForces_or {W : World Const} {φ ψ : ClosedFormula (WithParams Const)} :
    LevelRecursiveForces W (.or φ ψ) ↔
      LevelRecursiveForces W φ ∨ LevelRecursiveForces W ψ := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem levelRecursiveForces_imp {W : World Const} {φ ψ : ClosedFormula (WithParams Const)} :
    LevelRecursiveForces W (.imp φ ψ) ↔
      ∀ V : World Const, LevelLe W V → LevelRecursiveForces V φ → LevelRecursiveForces V ψ := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem levelRecursiveForces_not {W : World Const} {φ : ClosedFormula (WithParams Const)} :
    LevelRecursiveForces W (.not φ) ↔
      ∀ V : World Const, LevelLe W V → ¬ LevelRecursiveForces V φ := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem levelRecursiveForces_eq {W : World Const} {τ : Ty Base}
    (s t : ClosedTerm (WithParams Const) τ) :
    LevelRecursiveForces W (.eq s t : ClosedFormula (WithParams Const)) ↔ EqVal W s t := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen, ClosedEnv.subst_empty]

theorem levelRecursiveForces_all {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} :
    LevelRecursiveForces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
        LevelRecursiveForcesOpen V φ (singleEnv t) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem levelRecursiveForces_ex {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} :
    LevelRecursiveForces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ, ∀ V : World Const, LevelLe W V →
        LevelRecursiveForcesOpen V φ (singleEnv t) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

/-- Closed truth bridge for the level-recursive canonical forcing relation. -/
abbrev LevelRecursiveClosedTruthAt (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  RelClosedTruthAt (LevelLe (Base := Base) (Const := Const)) W φ

/-- Level-recursive body truth bridge for one-variable quantifier bodies. -/
abbrev LevelRecursiveBodyClosedTruthBridge (W : World Const) {σ : Ty Base}
    (φ : Formula (WithParams Const) [σ]) : Prop :=
  RelBodyClosedTruthBridge (LevelLe (Base := Base) (Const := Const)) W φ

/-- Level-recursive closed truth above a world. -/
abbrev LevelRecursiveClosedTruthAbove (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  RelClosedTruthAbove (LevelLe (Base := Base) (Const := Const)) W φ

/-- Open truth bridge for level-recursive forcing under arbitrary closed-term
environments.  Its one-variable instance is the body bridge needed by
substitutional quantifier clauses. -/
abbrev LevelRecursiveOpenTruthBridge (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) : Prop :=
  RelOpenTruthBridge (LevelLe (Base := Base) (Const := Const)) W φ

theorem levelRecursiveBodyClosedTruthBridge_mono {W V : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hWV : LevelLe W V)
    (hφ : LevelRecursiveBodyClosedTruthBridge W φ) :
    LevelRecursiveBodyClosedTruthBridge V φ :=
  fun U hVU t => hφ U (levelLe_trans hWV hVU) t

theorem levelRecursiveClosedTruthAbove_mono {W V : World Const}
    {φ : ClosedFormula (WithParams Const)} (hWV : LevelLe W V)
    (hφ : LevelRecursiveClosedTruthAbove W φ) :
    LevelRecursiveClosedTruthAbove V φ :=
  fun U hVU => hφ U (levelLe_trans hWV hVU)

theorem levelRecursiveOpenTruthBridge_mono {W V : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hWV : LevelLe W V)
    (hφ : LevelRecursiveOpenTruthBridge W φ) :
    LevelRecursiveOpenTruthBridge V φ :=
  fun U hVU ρ => hφ U (levelLe_trans hWV hVU) ρ

theorem levelRecursiveBodyClosedTruthBridge_of_openTruthBridge {W : World Const}
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hφ : LevelRecursiveOpenTruthBridge W φ) :
    LevelRecursiveBodyClosedTruthBridge W φ :=
  fun V hWV t => by simpa [ClosedEnv.subst_extend_empty] using hφ V hWV (singleEnv t)

theorem levelRecursiveClosedTruthAt_of_openTruthBridge {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : LevelRecursiveOpenTruthBridge W φ) :
    LevelRecursiveClosedTruthAt W φ := by
  simpa [RelClosedTruthAt, RelRecursiveForces, ClosedEnv.subst_empty] using
    hφ W (levelLe_refl W) (ClosedEnv.empty (Base := Base) (Const := WithParams Const))

theorem levelRecursiveClosedTruthAbove_of_openTruthBridge {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : LevelRecursiveOpenTruthBridge W φ) :
    LevelRecursiveClosedTruthAbove W φ :=
  fun _ hWV => levelRecursiveClosedTruthAt_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_mono hWV hφ)

theorem levelRecursiveOpenTruthBridge_var {W : World Const} {Γ : Ctx Base} (v : Var Γ propTy) :
    LevelRecursiveOpenTruthBridge W (.var v : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_var v

theorem levelRecursiveOpenTruthBridge_const {W : World Const} {Γ : Ctx Base}
    (c : WithParams Const propTy) :
    LevelRecursiveOpenTruthBridge W (.const c : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_const c

theorem levelRecursiveOpenTruthBridge_atom_app {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    (f : Term (WithParams Const) Γ (σ ⇒ propTy)) (t : Term (WithParams Const) Γ σ) :
    LevelRecursiveOpenTruthBridge W (.app f t) :=
  relOpenTruthBridge_atom_app f t

theorem levelRecursiveOpenTruthBridge_top {W : World Const} {Γ : Ctx Base} :
    LevelRecursiveOpenTruthBridge W (.top : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_top

theorem levelRecursiveOpenTruthBridge_bot {W : World Const} {Γ : Ctx Base} :
    LevelRecursiveOpenTruthBridge W (.bot : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_bot

theorem levelRecursiveOpenTruthBridge_eq {W : World Const} {Γ : Ctx Base} {τ : Ty Base}
    (s t : Term (WithParams Const) Γ τ) :
    LevelRecursiveOpenTruthBridge W (.eq s t : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_eq s t

theorem levelRecursiveOpenTruthBridge_and {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : LevelRecursiveOpenTruthBridge W φ) (hψ : LevelRecursiveOpenTruthBridge W ψ) :
    LevelRecursiveOpenTruthBridge W (.and φ ψ) :=
  relOpenTruthBridge_and hφ hψ

theorem levelRecursiveOpenTruthBridge_or_supported {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hSupport : ∀ V : World Const, LevelLe W V →
      ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
        SupportedAt V (subst ρ (.or φ ψ)))
    (hφ : LevelRecursiveOpenTruthBridge W φ) (hψ : LevelRecursiveOpenTruthBridge W ψ) :
    LevelRecursiveOpenTruthBridge W (.or φ ψ) :=
  relOpenTruthBridge_or_supported hSupport hφ hψ

theorem levelRecursiveOpenTruthBridge_imp
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : LevelRecursiveOpenTruthBridge W φ) (hψ : LevelRecursiveOpenTruthBridge W ψ) :
    LevelRecursiveOpenTruthBridge W (.imp φ ψ) :=
  relOpenTruthBridge_imp (LevelLe (Base := Base) (Const := Const)) levelLe_trans
    (fun V _ _ => forces_imp_level_provider P V) hφ hψ

theorem levelRecursiveOpenTruthBridge_not
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hφ : LevelRecursiveOpenTruthBridge W φ) :
    LevelRecursiveOpenTruthBridge W (.not φ) :=
  relOpenTruthBridge_not (LevelLe (Base := Base) (Const := Const)) levelLe_trans
    (fun V _ => forces_not_level_provider P V) hφ

theorem levelRecursiveOpenTruthBridge_all
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {σ : Ty Base} {φ : Formula (WithParams Const) (σ :: Γ)}
    (hφ : LevelRecursiveOpenTruthBridge W φ) :
    LevelRecursiveOpenTruthBridge W (.all φ) :=
  relOpenTruthBridge_all (LevelLe (Base := Base) (Const := Const)) levelLe_trans
    (fun V _ _ => forces_all_level_provider P V) hφ

theorem levelRecursiveOpenTruthBridge_ex_supported {W : World Const} {Γ : Ctx Base}
    {σ : Ty Base} {φ : Formula (WithParams Const) (σ :: Γ)}
    (hSupport : ∀ V : World Const, LevelLe W V →
      ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
        SupportedAt V (subst ρ (.ex φ : Formula (WithParams Const) Γ)))
    (hφ : LevelRecursiveOpenTruthBridge W φ) :
    LevelRecursiveOpenTruthBridge W (.ex φ) :=
  relOpenTruthBridge_ex_supported (LevelLe (Base := Base) (Const := Const)) levelLe_trans
    (fun V _ _ hS => forces_ex_level_kripke_at (W := V) hS) hSupport hφ

theorem levelRecursiveClosedTruthAt_all
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hBody : LevelRecursiveBodyClosedTruthBridge W φ) :
    LevelRecursiveClosedTruthAt W (.all φ : ClosedFormula (WithParams Const)) := by
  change LevelRecursiveForces W (.all φ) ↔ Forces W (.all φ)
  rw [levelRecursiveForces_all, forces_all_level_provider P W]
  exact forall₂_congr fun V hWV => forall_congr' fun t => hBody V hWV t

theorem levelRecursiveClosedTruthAt_ex_supported {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hBody : LevelRecursiveBodyClosedTruthBridge W φ) :
    LevelRecursiveClosedTruthAt W (.ex φ : ClosedFormula (WithParams Const)) := by
  change LevelRecursiveForces W (.ex φ) ↔ Forces W (.ex φ)
  rw [levelRecursiveForces_ex, forces_ex_level_kripke_at (W := W) hSupport]
  exact exists_congr fun t => forall₂_congr fun V hWV => hBody V hWV t

theorem levelRecursiveClosedTruthAt_atom_const {W : World Const} (c : WithParams Const propTy) :
    LevelRecursiveClosedTruthAt W (.const c : ClosedFormula (WithParams Const)) :=
  (levelRecursiveForces_atom_const c).trans (forces_atom_const W c).symm

theorem levelRecursiveClosedTruthAt_atom_app {W : World Const} {σ : Ty Base}
    (f : ClosedTerm (WithParams Const) (σ ⇒ propTy)) (t : ClosedTerm (WithParams Const) σ) :
    LevelRecursiveClosedTruthAt W (.app f t : ClosedFormula (WithParams Const)) :=
  (levelRecursiveForces_atom_app f t).trans (forces_atom_app W f t).symm

theorem levelRecursiveClosedTruthAt_top {W : World Const} :
    LevelRecursiveClosedTruthAt W (.top : ClosedFormula (WithParams Const)) :=
  ⟨fun _ => forces_top W, fun _ => levelRecursiveForces_top⟩

theorem levelRecursiveClosedTruthAt_bot {W : World Const} :
    LevelRecursiveClosedTruthAt W (.bot : ClosedFormula (WithParams Const)) :=
  ⟨fun h => False.elim (levelRecursiveForces_bot h), fun h => False.elim (forces_bot W h)⟩

theorem levelRecursiveClosedTruthAt_and {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : LevelRecursiveClosedTruthAt W φ) (hψ : LevelRecursiveClosedTruthAt W ψ) :
    LevelRecursiveClosedTruthAt W (.and φ ψ) :=
  (levelRecursiveForces_and.trans (and_congr hφ hψ)).trans forces_and.symm

theorem levelRecursiveClosedTruthAt_or_supported {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.or φ ψ))
    (hφ : LevelRecursiveClosedTruthAt W φ) (hψ : LevelRecursiveClosedTruthAt W ψ) :
    LevelRecursiveClosedTruthAt W (.or φ ψ) :=
  (levelRecursiveForces_or.trans (or_congr hφ hψ)).trans (forces_or_at (W := W) hSupport).symm

theorem levelRecursiveClosedTruthAt_eq {W : World Const} {τ : Ty Base}
    (s t : ClosedTerm (WithParams Const) τ) :
    LevelRecursiveClosedTruthAt W (.eq s t : ClosedFormula (WithParams Const)) :=
  (levelRecursiveForces_eq s t).trans forces_eq.symm

theorem levelRecursiveClosedTruthAt_imp
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : LevelRecursiveClosedTruthAbove W φ) (hψ : LevelRecursiveClosedTruthAbove W ψ) :
    LevelRecursiveClosedTruthAt W (.imp φ ψ) := by
  change LevelRecursiveForces W (.imp φ ψ) ↔ Forces W (.imp φ ψ)
  rw [levelRecursiveForces_imp, forces_imp_level_provider P W]
  exact forall₂_congr fun V hWV => imp_congr (hφ V hWV) (hψ V hWV)

theorem levelRecursiveClosedTruthAt_not
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : LevelRecursiveClosedTruthAbove W φ) :
    LevelRecursiveClosedTruthAt W (.not φ) := by
  change LevelRecursiveForces W (.not φ) ↔ Forces W (.not φ)
  rw [levelRecursiveForces_not, forces_not_level_provider P W]
  exact forall₂_congr fun V hWV => not_congr (hφ V hWV)

theorem levelRecursiveClosedTruthAbove_and {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : LevelRecursiveClosedTruthAbove W φ) (hψ : LevelRecursiveClosedTruthAbove W ψ) :
    LevelRecursiveClosedTruthAbove W (.and φ ψ) :=
  fun V hWV => levelRecursiveClosedTruthAt_and (hφ V hWV) (hψ V hWV)

theorem levelRecursiveClosedTruthAbove_or_supported {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : ∀ V : World Const, LevelLe W V → SupportedAt V (.or φ ψ))
    (hφ : LevelRecursiveClosedTruthAbove W φ) (hψ : LevelRecursiveClosedTruthAbove W ψ) :
    LevelRecursiveClosedTruthAbove W (.or φ ψ) :=
  fun V hWV => levelRecursiveClosedTruthAt_or_supported (hSupport V hWV) (hφ V hWV) (hψ V hWV)

theorem levelRecursiveClosedTruthAbove_or_supportedAt {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.or φ ψ))
    (hφ : LevelRecursiveClosedTruthAbove W φ) (hψ : LevelRecursiveClosedTruthAbove W ψ) :
    LevelRecursiveClosedTruthAbove W (.or φ ψ) :=
  levelRecursiveClosedTruthAbove_or_supported (fun _ hWV => supportedAt_mono hWV hSupport) hφ hψ

theorem levelRecursiveClosedTruthAbove_imp
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : LevelRecursiveClosedTruthAbove W φ) (hψ : LevelRecursiveClosedTruthAbove W ψ) :
    LevelRecursiveClosedTruthAbove W (.imp φ ψ) :=
  fun _ hWV => levelRecursiveClosedTruthAt_imp P
    (levelRecursiveClosedTruthAbove_mono hWV hφ) (levelRecursiveClosedTruthAbove_mono hWV hψ)

theorem levelRecursiveClosedTruthAbove_not
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : LevelRecursiveClosedTruthAbove W φ) :
    LevelRecursiveClosedTruthAbove W (.not φ) :=
  fun _ hWV => levelRecursiveClosedTruthAt_not P (levelRecursiveClosedTruthAbove_mono hWV hφ)

theorem levelRecursiveClosedTruthAbove_all
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hBody : LevelRecursiveBodyClosedTruthBridge W φ) :
    LevelRecursiveClosedTruthAbove W (.all φ : ClosedFormula (WithParams Const)) :=
  fun _ hWV => levelRecursiveClosedTruthAt_all P (levelRecursiveBodyClosedTruthBridge_mono hWV hBody)

theorem levelRecursiveClosedTruthAbove_ex_supported {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : ∀ V : World Const, LevelLe W V →
      SupportedAt V (.ex φ : ClosedFormula (WithParams Const)))
    (hBody : LevelRecursiveBodyClosedTruthBridge W φ) :
    LevelRecursiveClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  fun V hWV => levelRecursiveClosedTruthAt_ex_supported (hSupport V hWV)
    (levelRecursiveBodyClosedTruthBridge_mono hWV hBody)

theorem levelRecursiveClosedTruthAbove_ex_supportedAt {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hBody : LevelRecursiveBodyClosedTruthBridge W φ) :
    LevelRecursiveClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_ex_supported (fun _ hWV => supportedAt_mono hWV hSupport) hBody

/-! ## Closed clauses for recursive forcing (`Le`) -/

theorem recursiveForces_atom_const {W : World Const} (c : WithParams Const propTy) :
    RecursiveForces W (.const c : ClosedFormula (WithParams Const)) ↔
      Atom W (.const c : ClosedFormula (WithParams Const)) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen, ClosedEnv.subst_empty]

theorem recursiveForces_atom_app {W : World Const} {σ : Ty Base}
    (f : ClosedTerm (WithParams Const) (σ ⇒ propTy)) (t : ClosedTerm (WithParams Const) σ) :
    RecursiveForces W (.app f t : ClosedFormula (WithParams Const)) ↔
      Atom W (.app f t : ClosedFormula (WithParams Const)) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen, ClosedEnv.subst_empty]

theorem recursiveForces_top {W : World Const} :
    RecursiveForces W (.top : ClosedFormula (WithParams Const)) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem recursiveForces_bot {W : World Const} :
    ¬ RecursiveForces W (.bot : ClosedFormula (WithParams Const)) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem recursiveForces_and {W : World Const} {φ ψ : ClosedFormula (WithParams Const)} :
    RecursiveForces W (.and φ ψ) ↔ RecursiveForces W φ ∧ RecursiveForces W ψ := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem recursiveForces_or {W : World Const} {φ ψ : ClosedFormula (WithParams Const)} :
    RecursiveForces W (.or φ ψ) ↔ RecursiveForces W φ ∨ RecursiveForces W ψ := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem recursiveForces_imp {W : World Const} {φ ψ : ClosedFormula (WithParams Const)} :
    RecursiveForces W (.imp φ ψ) ↔
      ∀ V : World Const, Le W V → RecursiveForces V φ → RecursiveForces V ψ := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem recursiveForces_not {W : World Const} {φ : ClosedFormula (WithParams Const)} :
    RecursiveForces W (.not φ) ↔ ∀ V : World Const, Le W V → ¬ RecursiveForces V φ := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem recursiveForces_eq {W : World Const} {σ : Ty Base}
    {s t : ClosedTerm (WithParams Const) σ} :
    RecursiveForces W (.eq s t : ClosedFormula (WithParams Const)) ↔ EqVal W s t := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen, ClosedEnv.subst_empty]

theorem recursiveForces_all_open {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} :
    RecursiveForces W (.all φ : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
        RecursiveForcesOpen V φ (singleEnv t) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

theorem recursiveForces_ex_open {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} :
    RecursiveForces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      ∃ t : ClosedTerm (WithParams Const) σ, ∀ V : World Const, Le W V →
        RecursiveForcesOpen V φ (singleEnv t) := by
  simp [RelRecursiveForces, RelRecursiveForcesOpen]

/-! ## Propositional-variable quantifier special cases -/

theorem recursiveForcesOpen_prop_var_extend_empty {W : World Const}
    (t : ClosedFormula (WithParams Const)) :
    RecursiveForcesOpen W (.var .vz : Formula (WithParams Const) [propTy]) (singleEnv t) ↔
      Forces W t := by
  simp [RelRecursiveForcesOpen, Forces, Atom, singleEnv, ClosedEnv.extend, subst]

theorem recursiveForces_instantiate_prop_var {W : World Const}
    (t : ClosedFormula (WithParams Const)) :
    RecursiveForces W
        (instantiate (Base := Base) t (.var .vz : Formula (WithParams Const) [propTy])) ↔
      RecursiveForces W t := by
  simp [instantiate, subst, Subst.single]

theorem recursiveForces_all_prop_var_membership {W : World Const} :
    RecursiveForces W (.all (.var .vz) : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedFormula (WithParams Const), Forces V t := by
  rw [recursiveForces_all_open]
  exact forall₂_congr fun V _ => forall_congr' fun t =>
    recursiveForcesOpen_prop_var_extend_empty (W := V) t

theorem recursiveForces_all_prop_var_recursive_of_truth {W : World Const}
    (hTruth : ∀ V : World Const, Le W V → ∀ t : ClosedFormula (WithParams Const),
      RecursiveForces V t ↔ Forces V t) :
    RecursiveForces W (.all (.var .vz) : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedFormula (WithParams Const),
        RecursiveForces V
          (instantiate (Base := Base) t (.var .vz : Formula (WithParams Const) [propTy])) := by
  rw [recursiveForces_all_prop_var_membership]
  exact forall₂_congr fun V hWV => forall_congr' fun t =>
    (hTruth V hWV t).symm.trans (recursiveForces_instantiate_prop_var (W := V) t).symm

/-! ## Recursive-to-membership bridge clauses -/

theorem recursiveForces_iff_forces_atom_const {W : World Const} (c : WithParams Const propTy) :
    RecursiveForces W (.const c : ClosedFormula (WithParams Const)) ↔
      Forces W (.const c : ClosedFormula (WithParams Const)) := by
  rw [recursiveForces_atom_const, forces_atom_const]

theorem recursiveForces_iff_forces_atom_app {W : World Const} {σ : Ty Base}
    (f : ClosedTerm (WithParams Const) (σ ⇒ propTy)) (t : ClosedTerm (WithParams Const) σ) :
    RecursiveForces W (.app f t : ClosedFormula (WithParams Const)) ↔
      Forces W (.app f t : ClosedFormula (WithParams Const)) := by
  rw [recursiveForces_atom_app, forces_atom_app]

theorem recursiveForces_iff_forces_top {W : World Const} :
    RecursiveForces W (.top : ClosedFormula (WithParams Const)) ↔
      Forces W (.top : ClosedFormula (WithParams Const)) :=
  ⟨fun _ => forces_top W, fun _ => recursiveForces_top⟩

theorem recursiveForces_iff_forces_bot {W : World Const} :
    RecursiveForces W (.bot : ClosedFormula (WithParams Const)) ↔
      Forces W (.bot : ClosedFormula (WithParams Const)) :=
  ⟨fun h => False.elim (recursiveForces_bot h), fun h => False.elim (forces_bot W h)⟩

theorem recursiveForces_iff_forces_eq {W : World Const} {σ : Ty Base}
    {s t : ClosedTerm (WithParams Const) σ} :
    RecursiveForces W (.eq s t : ClosedFormula (WithParams Const)) ↔
      Forces W (.eq s t : ClosedFormula (WithParams Const)) := by
  rw [recursiveForces_eq, forces_eq]

theorem recursiveForces_iff_forces_and {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : RecursiveForces W φ ↔ Forces W φ) (hψ : RecursiveForces W ψ ↔ Forces W ψ) :
    RecursiveForces W (.and φ ψ) ↔ Forces W (.and φ ψ) := by
  rw [recursiveForces_and, forces_and, hφ, hψ]

theorem recursiveForces_iff_forces_or_supported {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.or φ ψ))
    (hφ : RecursiveForces W φ ↔ Forces W φ) (hψ : RecursiveForces W ψ ↔ Forces W ψ) :
    RecursiveForces W (.or φ ψ) ↔ Forces W (.or φ ψ) := by
  rw [recursiveForces_or, forces_or_at (W := W) hSupport, hφ, hψ]

theorem recursiveForces_iff_forces_imp
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hSucc : ∀ V : World Const, Le W V →
      (RecursiveForces V φ ↔ Forces V φ) ∧ (RecursiveForces V ψ ↔ Forces V ψ)) :
    RecursiveForces W (.imp φ ψ) ↔ Forces W (.imp φ ψ) := by
  rw [recursiveForces_imp, forces_imp_provider P W]
  exact forall₂_congr fun V hWV => imp_congr (hSucc V hWV).1 (hSucc V hWV).2

theorem recursiveForces_iff_forces_not
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)}
    (hSucc : ∀ V : World Const, Le W V → (RecursiveForces V φ ↔ Forces V φ)) :
    RecursiveForces W (.not φ) ↔ Forces W (.not φ) := by
  rw [recursiveForces_not, forces_not_provider P W]
  exact forall₂_congr fun V hWV => not_congr (hSucc V hWV)

theorem recursiveForces_iff_forces_all
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hBody : ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
      RecursiveForcesOpen V φ (singleEnv t) ↔ Forces V (instantiate (Base := Base) t φ)) :
    RecursiveForces W (.all φ : ClosedFormula (WithParams Const)) ↔
      Forces W (.all φ : ClosedFormula (WithParams Const)) := by
  rw [recursiveForces_all_open, forces_all_provider P W]
  exact forall₂_congr fun V hWV => forall_congr' fun t => hBody V hWV t

theorem recursiveForces_iff_forces_ex_supported {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hBody : ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
      RecursiveForcesOpen V φ (singleEnv t) ↔ Forces V (instantiate (Base := Base) t φ)) :
    RecursiveForces W (.ex φ : ClosedFormula (WithParams Const)) ↔
      Forces W (.ex φ : ClosedFormula (WithParams Const)) := by
  rw [recursiveForces_ex_open, forces_ex_kripke_at (W := W) hSupport]
  exact exists_congr fun t => forall₂_congr fun V hWV => hBody V hWV t

/-! ## Closed recursive truth bridge interface -/

/-- Closed truth bridge between recursive canonical forcing and carrier
membership forcing at one supported presented world. -/
abbrev ClosedTruthAt (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  RelClosedTruthAt (Le (Base := Base) (Const := Const)) W φ

/-- Closed truth bridge at every carrier-extension successor of a world. -/
abbrev ClosedTruthAbove (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  RelClosedTruthAbove (Le (Base := Base) (Const := Const)) W φ

/-- Closed truth bridge at every level-growing successor of a world.  This is
the support-preserving successor interface used by disjunction and existential
truth clauses. -/
def LevelClosedTruthAbove (W : World Const) (φ : ClosedFormula (WithParams Const)) : Prop :=
  ∀ V : World Const, LevelLe W V → ClosedTruthAt V φ

/-- Body truth bridge needed by substitutional quantifier clauses: recursive
open forcing under the one-variable closed environment agrees with membership
forcing of the syntactic instance.  This is deliberately separate from a naive
substitution theorem, since proposition-valued variables are interpreted
atomically by `RecursiveForcesOpen`. -/
abbrev BodyClosedTruthBridge (W : World Const) {σ : Ty Base}
    (φ : Formula (WithParams Const) [σ]) : Prop :=
  RelBodyClosedTruthBridge (Le (Base := Base) (Const := Const)) W φ

/-- Open truth bridge for arbitrary closed-term environments.  This is the
higher-context form needed by nested quantifiers; the one-variable
`BodyClosedTruthBridge` is its empty-environment instance. -/
abbrev OpenTruthBridge (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) : Prop :=
  RelOpenTruthBridge (Le (Base := Base) (Const := Const)) W φ

theorem closedTruthAbove_mono {W V : World Const} {φ : ClosedFormula (WithParams Const)}
    (hWV : Le W V) (hφ : ClosedTruthAbove W φ) : ClosedTruthAbove V φ :=
  fun U hVU => hφ U (le_trans hWV hVU)

theorem levelClosedTruthAbove_mono {W V : World Const} {φ : ClosedFormula (WithParams Const)}
    (hWV : LevelLe W V) (hφ : LevelClosedTruthAbove W φ) : LevelClosedTruthAbove V φ :=
  fun U hVU => hφ U (levelLe_trans hWV hVU)

theorem levelClosedTruthAbove_of_closedTruthAbove {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : ClosedTruthAbove W φ) :
    LevelClosedTruthAbove W φ :=
  fun V hWV => hφ V hWV.2

theorem bodyClosedTruthBridge_mono {W V : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hWV : Le W V)
    (hφ : BodyClosedTruthBridge W φ) : BodyClosedTruthBridge V φ :=
  fun U hVU t => hφ U (le_trans hWV hVU) t

theorem openTruthBridge_mono {W V : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hWV : Le W V)
    (hφ : OpenTruthBridge W φ) : OpenTruthBridge V φ :=
  fun U hVU ρ => hφ U (le_trans hWV hVU) ρ

theorem bodyClosedTruthBridge_of_openTruthBridge {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : OpenTruthBridge W φ) :
    BodyClosedTruthBridge W φ :=
  fun V hWV t => by simpa [ClosedEnv.subst_extend_empty] using hφ V hWV (singleEnv t)

theorem closedTruthAt_of_openTruthBridge {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : OpenTruthBridge W φ) :
    ClosedTruthAt W φ := by
  simpa [RelClosedTruthAt, RelRecursiveForces, ClosedEnv.subst_empty] using
    hφ W (le_refl W) (ClosedEnv.empty (Base := Base) (Const := WithParams Const))

theorem closedTruthAbove_of_openTruthBridge {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : OpenTruthBridge W φ) :
    ClosedTruthAbove W φ :=
  fun _ hWV => closedTruthAt_of_openTruthBridge (openTruthBridge_mono hWV hφ)

theorem openTruthBridge_var {W : World Const} {Γ : Ctx Base} (v : Var Γ propTy) :
    OpenTruthBridge W (.var v : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_var v

theorem openTruthBridge_const {W : World Const} {Γ : Ctx Base} (c : WithParams Const propTy) :
    OpenTruthBridge W (.const c : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_const c

theorem openTruthBridge_atom_app {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    (f : Term (WithParams Const) Γ (σ ⇒ propTy)) (t : Term (WithParams Const) Γ σ) :
    OpenTruthBridge W (.app f t) :=
  relOpenTruthBridge_atom_app f t

theorem openTruthBridge_top {W : World Const} {Γ : Ctx Base} :
    OpenTruthBridge W (.top : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_top

theorem openTruthBridge_bot {W : World Const} {Γ : Ctx Base} :
    OpenTruthBridge W (.bot : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_bot

theorem openTruthBridge_eq {W : World Const} {Γ : Ctx Base} {τ : Ty Base}
    (s t : Term (WithParams Const) Γ τ) :
    OpenTruthBridge W (.eq s t : Formula (WithParams Const) Γ) :=
  relOpenTruthBridge_eq s t

theorem openTruthBridge_and {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : OpenTruthBridge W φ) (hψ : OpenTruthBridge W ψ) :
    OpenTruthBridge W (.and φ ψ) :=
  relOpenTruthBridge_and hφ hψ

theorem openTruthBridge_or_supported {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hSupport : ∀ V : World Const, Le W V →
      ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
        SupportedAt V (subst ρ (.or φ ψ)))
    (hφ : OpenTruthBridge W φ) (hψ : OpenTruthBridge W ψ) :
    OpenTruthBridge W (.or φ ψ) :=
  relOpenTruthBridge_or_supported hSupport hφ hψ

theorem openTruthBridge_imp
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : OpenTruthBridge W φ) (hψ : OpenTruthBridge W ψ) :
    OpenTruthBridge W (.imp φ ψ) :=
  relOpenTruthBridge_imp (Le (Base := Base) (Const := Const)) le_trans
    (fun V _ _ => forces_imp_provider P V) hφ hψ

theorem openTruthBridge_not
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hφ : OpenTruthBridge W φ) :
    OpenTruthBridge W (.not φ) :=
  relOpenTruthBridge_not (Le (Base := Base) (Const := Const)) le_trans
    (fun V _ => forces_not_provider P V) hφ

theorem openTruthBridge_all
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {σ : Ty Base} {φ : Formula (WithParams Const) (σ :: Γ)}
    (hφ : OpenTruthBridge W φ) :
    OpenTruthBridge W (.all φ) :=
  relOpenTruthBridge_all (Le (Base := Base) (Const := Const)) le_trans
    (fun V _ _ => forces_all_provider P V) hφ

theorem openTruthBridge_ex_supported {W : World Const} {Γ : Ctx Base}
    {σ : Ty Base} {φ : Formula (WithParams Const) (σ :: Γ)}
    (hSupport : ∀ V : World Const, Le W V →
      ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
        SupportedAt V (subst ρ (.ex φ : Formula (WithParams Const) Γ)))
    (hφ : OpenTruthBridge W φ) :
    OpenTruthBridge W (.ex φ) :=
  relOpenTruthBridge_ex_supported (Le (Base := Base) (Const := Const)) le_trans
    (fun V _ _ hS => forces_ex_kripke_at (W := V) hS) hSupport hφ

end SupportedCanonicalFrame

end KripkeHenkin

end Mettapedia.Logic.HOL
