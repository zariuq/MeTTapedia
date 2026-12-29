module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtKernel
public import Mettapedia.Logic.TierZero.LogicalFramework.AdmissionOrigins
public import Mettapedia.Languages.Lean.Spec.Admission

/-!
# Lean's declarations as rule generators: the table grows, adequacy holds for every environment

The rule table `extTable ext pg E eqs U safety` of Lean's logic reads the environment through its
generators: constants, unfoldings, equations, literals, projections, projection reductions,
structure eta. Admitting a declaration only adds to the table.

* **Monotonicity** (`extTable_mono`, `TypedEnvExt.extTable_mono`): a rule of the table of an
  environment is a rule, unchanged, of the table of every environment admitted after it. So a
  derivation persists (`TypedEnvExt.derivable_persists`) and checking is incremental.
* **Adequacy for every admitted environment** (`derivable_iff_typedDefEq_admitted`,
  `accepts_iff_typedDefEq_admitted`): along an admission history from the empty environment, the
  kernel accepts exactly the judgments of the specification, with no closedness hypothesis.
* **The quotient's computation** (`TypedEnvExt.quotRule_iff`, `quot_switch`): along an admission
  history from the empty environment, the rule of the quotient's computation equation is in the
  table, with or without the extensions, exactly when the quotient is initialized; the quotient's
  declaration switches it on.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean

/-! ## Monotonicity of the generators -/

section Mono

variable {E E' : Spec.Env}

theorem constRuleOf_mono (hle : E.LE E') {safety : DefinitionSafety} {c : Name} {ru : Rule}
    (h : constRuleOf safety E c = some ru) : constRuleOf safety E' c = some ru := by
  unfold constRuleOf at h ⊢
  split at h
  · next ci hc => rw [hle.lookup hc]; exact h
  · cases h

theorem deltaRuleOf_mono (hle : E.LE E') {safety : DefinitionSafety} {c : Name} {ru : Rule}
    (h : deltaRuleOf safety E c = some ru) : deltaRuleOf safety E' c = some ru := by
  unfold deltaRuleOf at h ⊢
  split at h
  · next ci hc => rw [hle.lookup hc]; exact h
  · cases h

/-- The declarations of a structure are the same in every larger environment. -/
theorem structDecls?_mono (hle : E.LE E') {tn : Name} {r : StructDecls}
    (h : structDecls? E tn = some r) : structDecls? E' tn = some r := by
  unfold structDecls? at h ⊢
  split at h
  · next hc =>
    rw [hle.lookup hc]
    split at h
    · next hc' => simp only; rw [hle.lookup hc']; exact h
    · cases h
  · cases h

theorem projRuleOf_mono (hle : E.LE E') {tn : Name} {i : ℕ} {guarded : Bool} {ru : Rule}
    (h : projRuleOf E tn i guarded = some ru) : projRuleOf E' tn i guarded = some ru := by
  unfold projRuleOf at h ⊢
  split at h
  · next r hr => rw [structDecls?_mono hle hr]; exact h
  · cases h

theorem projAtRuleOf_mono (hle : E.LE E') {tn : Name} {i : ℕ} {guarded : Bool} {Δ : List Expr}
    {l : VLevel} {ru : Rule} (h : projAtRuleOf E tn i guarded Δ l = some ru) :
    projAtRuleOf E' tn i guarded Δ l = some ru := by
  unfold projAtRuleOf at h ⊢
  split at h
  · next r hr => rw [structDecls?_mono hle hr]; exact h
  · cases h

theorem projBetaRuleOf_mono (hle : E.LE E') {tn : Name} {i : ℕ} {ru : Rule}
    (h : projBetaRuleOf E tn i = some ru) : projBetaRuleOf E' tn i = some ru := by
  unfold projBetaRuleOf at h ⊢
  split at h
  · next r hr => rw [structDecls?_mono hle hr]; exact h
  · cases h

theorem structEtaRuleOf_mono (hle : E.LE E') {tn : Name} {ru : Rule}
    (h : structEtaRuleOf E tn = some ru) : structEtaRuleOf E' tn = some ru := by
  unfold structEtaRuleOf at h ⊢
  split at h
  · next r hr => rw [structDecls?_mono hle hr]; exact h
  · cases h

theorem natPreludeB_mono (hle : E.LE E') (h : natPreludeB E = true) : natPreludeB E' = true :=
  (natPreludeB_iff E').mpr (hle.lookup ((natPreludeB_iff E).mp h))

theorem stringDeclaredB_mono (hle : E.LE E') {safety : DefinitionSafety}
    (h : stringDeclaredB safety E = true) : stringDeclaredB safety E' = true :=
  let ⟨ci, hc, ha⟩ := (stringDeclaredB_iff safety E).mp h
  (stringDeclaredB_iff safety E').mpr ⟨ci, hle.lookup hc, ha⟩

/-- **The table only grows**: when the environment grows and keeps every equation, every rule of
the table is a rule, unchanged, of the larger table. -/
theorem extTable_mono {ext : Bool} {pg : ProjGuardPolicy} {eqs eqs' : Equation → Prop}
    [DecidablePred eqs] [DecidablePred eqs'] {U : ℕ} {safety : DefinitionSafety}
    (hle : E.LE E') (heqs : ∀ df, eqs df → eqs' df) :
    ∀ name rule, extTable ext pg E eqs U safety name = some rule →
      extTable ext pg E' eqs' U safety name = some rule := by
  intro name rule h
  cases name with
  | core s => exact h
  | const c => exact constRuleOf_mono hle h
  | delta c => exact deltaRuleOf_mono hle h
  | extra df =>
    simp only [extTable] at h ⊢
    split at h
    · next hd => rw [ite_eq_left ⟨heqs df hd.1, hd.2⟩]; exact h
    · cases h
  | natLit n =>
    simp only [extTable] at h ⊢
    split at h
    · next hd => rw [ite_eq_left ⟨hd.1, natPreludeB_mono hle hd.2⟩]; exact h
    · cases h
  | strLit s =>
    simp only [extTable] at h ⊢
    split at h
    · next hd => rw [ite_eq_left ⟨hd.1, stringDeclaredB_mono hle hd.2⟩]; exact h
    · cases h
  | proj tn i guarded =>
    simp only [extTable] at h ⊢
    split at h
    · next hx => rw [ite_eq_left hx]; exact projRuleOf_mono hle h
    · cases h
  | projAt tn i guarded Δ l =>
    simp only [extTable] at h ⊢
    split at h
    · next hx => rw [ite_eq_left hx]; exact projAtRuleOf_mono hle h
    · cases h
  | projBeta tn i =>
    simp only [extTable] at h ⊢
    split at h
    · next hx => rw [ite_eq_left hx]; exact projBetaRuleOf_mono hle h
    · cases h
  | structEta tn =>
    simp only [extTable] at h ⊢
    split at h
    · next hx => rw [ite_eq_left hx]; exact structEtaRuleOf_mono hle h
    · cases h
  | level l l' => exact h
  | levelZero l => exact h
  | neverProp l => exact h

/-- **Derivations persist**: a derivation in the table of an environment is a derivation in the
table of every larger environment that keeps its equations. -/
theorem derivable_mono {ext : Bool} {pg : ProjGuardPolicy} {eqs eqs' : Equation → Prop}
    [DecidablePred eqs] [DecidablePred eqs'] {U : ℕ} {safety : DefinitionSafety}
    (hle : E.LE E') (heqs : ∀ df, eqs df → eqs' df) {fr : Frame} {hyps : List Tm} {goal : Tm}
    (d : Derivable (extPres ext pg E eqs U safety fr) hyps goal) :
    Derivable (extPres ext pg E' eqs' U safety fr) hyps goal :=
  AdmissionOrigins.derivable_env_mono (extTable_mono hle heqs) d

end Mono

/-! ## Along admission histories -/

section Admitted

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}

theorem TypedEnvExt.extTable_mono {st st' : Spec.Env × (Equation → Prop)}
    (h : TypedEnvExt ext pg policy st st') [DecidablePred st.2] [DecidablePred st'.2] {U : ℕ}
    {safety : DefinitionSafety} :
    ∀ name rule, extTable ext pg st.1 st.2 U safety name = some rule →
      extTable ext pg st'.1 st'.2 U safety name = some rule :=
  LeanExt.extTable_mono h.le (fun _ => h.eqs_mono)

/-- **Checking is incremental**: a derivation in the table of an environment remains one in the
table of every environment admitted after it. -/
theorem TypedEnvExt.derivable_persists {st st' : Spec.Env × (Equation → Prop)}
    (h : TypedEnvExt ext pg policy st st') [DecidablePred st.2] [DecidablePred st'.2] {U : ℕ}
    {safety : DefinitionSafety}
    {fr : Frame} {hyps : List Tm} {goal : Tm}
    (d : Derivable (extPres ext pg st.1 st.2 U safety fr) hyps goal) :
    Derivable (extPres ext pg st'.1 st'.2 U safety fr) hyps goal :=
  derivable_mono h.le (fun _ => h.eqs_mono) d

/-- **Adequacy for every admitted environment.** For an environment admitted from the empty one,
in any claim frame and any distinct names, the encoding of `Γ ⊢ e ≡ e' : A` is derivable from
cited terms exactly when the specification derives it. -/
theorem derivable_iff_typedDefEq_admitted {ext₀ : Bool} {E : Spec.Env} {eqs : Equation → Prop}
    (hist : TypedEnvExt ext₀ pg policy (Spec.Env.empty, fun _ => False) (E, eqs))
    [DecidablePred eqs] {U : ℕ} {safety : DefinitionSafety}
    (fr : Frame) {ns : List ℕ} {Γ : List LocalDecl} (nodup : ns.Nodup) (len : ns.length = Γ.length)
    (e e' A : Expr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg E eqs U safety fr) gs (encEqX ns Γ e e' A)) ↔
      TypedDefEq ext pg E eqs U safety Γ e e' A :=
  derivable_iff_typedDefEq hist.envClosed_of_empty fr nodup len e e' A

/-- **The kernel decides Lean's logic in every admitted environment.** -/
theorem accepts_iff_typedDefEq_admitted {ext₀ : Bool} {E : Spec.Env} {eqs : Equation → Prop}
    (hist : TypedEnvExt ext₀ pg policy (Spec.Env.empty, fun _ => False) (E, eqs))
    [DecidablePred eqs] {U : ℕ} {safety : DefinitionSafety}
    (fr : Frame) {ns : List ℕ} {Γ : List LocalDecl} (nodup : ns.Nodup) (len : ns.length = Γ.length)
    (e e' A : Expr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ProofReconstruction.checkImplicit (matcherOf (extTable ext pg E eqs U safety) fr
        (extTable_determined ext pg E eqs U safety)) gs proof root (encEqX ns Γ e e' A) = true) ↔
      TypedDefEq ext pg E eqs U safety Γ e e' A :=
  accepts_iff_typedDefEq hist.envClosed_of_empty fr nodup len e e' A

/-- **The core agreement in every admitted environment**: with the extensions off, on lean4lean's
terms, the presentation decides lean4lean's judgment in an ordered lean4lean environment that is
exactly the erasure of the admitted environment. -/
theorem derivable_core_iff_isDefEq_admitted {ext₀ : Bool} {E : Spec.Env} {eqs : Equation → Prop}
    (hist : TypedEnvExt ext₀ pg policy (Spec.Env.empty, fun _ => False) (E, eqs))
    [DecidablePred eqs] {U : ℕ} {safety : DefinitionSafety}
    {venv : VEnv} (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) (fr : Frame) {ns : List ℕ} {Γ : List VExpr}
    (nodup : ns.Nodup) (len : ns.length = Γ.length) (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres false pg E eqs U safety fr) gs (encEq ns Γ e e' A)) ↔
      venv.IsDefEq U Γ e e' A :=
  derivable_core_iff_isDefEq henv hsim hback hist.envClosed_of_empty fr nodup len e e' A

/-! ## The quotient's computation -/

/-- **The quotient's computation is in the table exactly when the quotient is initialized**,
along an admission history from the empty environment, with or without the extensions. -/
theorem TypedEnvExt.quotRule_iff {ext₀ : Bool} {E : Spec.Env} {eqs : Equation → Prop}
    (hist : TypedEnvExt ext₀ pg policy (Spec.Env.empty, fun _ => False) (E, eqs))
    [DecidablePred eqs] {U : ℕ} {safety : DefinitionSafety} :
    extTable ext pg E eqs U safety (.extra quotEqn) =
        some (eqnRule quotEqn.uvars quotEqn.lhs quotEqn.rhs quotEqn.type) ↔ E.quotInit = true :=
  extTable_quotEqn_iff.trans hist.quotEqn_iff

/-- **The quotient's declaration switches its computation on**: after `Eq` and before the
quotient, the rule is absent from the table, the declaration is admitted, and the rule is present
after it, with or without the extensions. -/
theorem quot_switch {ext₀ : Bool} {E : Spec.Env} {eqs : Equation → Prop}
    (hist : TypedEnvExt ext₀ pg policy (Spec.Env.empty, fun _ => False) (E, eqs))
    (heq : EqInstalled E) (hinit : E.quotInit = false) [DecidablePred eqs]
    [DecidablePred fun df => eqs df ∨ df = quotEqn] {U : ℕ} {safety : DefinitionSafety} :
    extTable ext pg E eqs U safety (.extra quotEqn) = none ∧
      TypedDeclStep ext₀ pg policy (E, eqs) (E.addQuot, fun df => eqs df ∨ df = quotEqn) ∧
      extTable ext pg E.addQuot (fun df => eqs df ∨ df = quotEqn) U safety (.extra quotEqn) =
        some (eqnRule quotEqn.uvars quotEqn.lhs quotEqn.rhs quotEqn.type) := by
  obtain ⟨-, step, -⟩ := TypedDeclStep.addQuot_installs (ext := ext₀) (pg := pg) (policy := policy)
    (hist.quotInv (st := (Spec.Env.empty, fun _ => False)) QuotInv.empty) heq hinit
  refine ⟨?_, step, extTable_quotEqn_iff.mpr (Or.inr rfl)⟩
  have hne : ¬ eqs quotEqn := fun h => by
    rw [hist.quotEqn_iff, hinit] at h
    cases h
  simp [extTable, hne]

end Admitted

end Mettapedia.Logic.TierZero.Adequacy.LeanExt
