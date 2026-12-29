module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtKernel

/-!
# Controls of Lean's extensions as a tier-0 presentation

Each extension has a positive control, a judgment of a Lean pattern derived in the presentation
from the specification's derivation by adequacy, and a negative one: a judgment the specification
refuses, hence underivable by adequacy, or a rule the generators do not produce.

Positive:
* `let`: `let_typed` (`let x : Type := Prop; x : Type`), `let_zeta` (it is `Prop`), `let_var` (a
  `let` variable is its value);
* literals, in the Prelude's environment: `natLit_typed` (`2 : Nat`), `natLit_unfold`
  (`2 ≡ Nat.succ 1`), `strLit_typed` (`"a" : String`);
* projections of a local pair: `proj_fst`, `proj_snd`; through the guard, a proof field past a
  field the rest does not depend on: `proj_past_free_field`; of a recursive structure with an
  index: `proj_recursive_indexed`; projection reduction: `projBeta_pair`; structure eta: `eta_pair`
  (`x ≡ P2.mk x.1 x.2`); a structure declared at literal telescopes, `T : Type` with
  `T.mk : Prop → T`: its rules are in the table (`literal_rules`) and `s : T ⊢ s.1 : Prop` is
  derivable (`proj_literal`); the same structure with its type former declared at `D := Type`: the
  projection rule asks in addition that `D` is equal to `Type`, the reduction and the eta rule are
  the same (`unfolding_rules`), and `s : T ⊢ s.1 : Prop` is derivable (`proj_unfolding`);
* the quotient, declared after `Eq`: `quot_lift` (`Quot.lift f h (Quot.mk r a) ≡ f a`, with or
  without the extensions);
* environment equations: `IotaControl.iota_true`, an iota step of `Bool.rec`;
* the kernel: `let_accepted`, the tier-0 kernel accepts a proof of the `let` typing.

Negative:
* `let`: `hyp_no_value` (a hypothesis has no value), `let_needs_ext` (the core fragment has no
  `let`);
* literals: `natLit_refused`, `strLit_refused` (without the Prelude's `Nat`, or without `String`, no
  literal is typed), and `natLit_rejected`, the kernel accepts no proof of it;
* projections, projection reduction and structure eta of an unsafe structure in a safe
  declaration: `proj_unsafe_refused`, `projBeta_unsafe_refused`, `eta_unsafe_refused`; no eta
  rule for a type with two constructors, an index or a recursive occurrence: `eta_records`;
* the dependence test reads the declared telescope: past a field the rest depends on the guarded
  rule asks the field's type to be a proposition, past one it does not depend on it asks nothing
  (`guardSteps_controls`);
* the same structure with its constructor declared at a definition, every type the literal one's
  up to unfolding: the table has none of its rules (`defHeaded_no_rules`), and no projection out of
  it is derivable (`proj_defHeaded_refused`);
* the quotient: `quot_lift_not_before` (in `Eq`'s environment before the quotient's declaration
  its computation holds at no type), `quot_rule_before` (and the table has no rule of it, while
  after the declaration it has, `quot_rule_after`);
* environment equations: `IotaControl.wrong_iota_no_rule`, an equation the environment lacks
  generates no rule.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean

namespace Controls

/-! ### Closed environments -/

theorem natEnv_closed : Spec.EnvClosed natEnv (fun _ => False) :=
  envClosed_empty.extend (ci := natAxiomInfo) trivial (fun _ h => by cases h)

theorem litEnv_closed : Spec.EnvClosed litEnv (fun _ => False) :=
  (((((((((envClosed_empty.extend (ci := natInductInfo) trivial (fun _ h => by cases h)).extend
    (ci := natZeroInfo) trivial (fun _ h => by cases h)).extend
    (ci := natSuccInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := charInfo) trivial (fun _ h => by cases h)).extend
    (ci := charOfNatInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := listInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := listNilInfo) ⟨trivial, trivial, Nat.zero_lt_one⟩ (fun _ h => by cases h)).extend
    (ci := listConsInfo) ⟨trivial, Nat.zero_lt_one, ⟨trivial, Nat.one_lt_two⟩, trivial,
      Nat.lt_succ_self 2⟩ (fun _ h => by cases h)).extend
    (ci := stringInfo) trivial (fun _ h => by cases h)).extend
    (ci := stringOfListInfo) ⟨⟨trivial, trivial⟩, trivial⟩ (fun _ h => by cases h)

theorem etaEnv_closed : Spec.EnvClosed EtaControl.env (fun _ => False) :=
  ((((envClosed_empty.extend (ci := EtaControl.rInfo) trivial (fun _ h => by cases h)).extend
    (ci := EtaControl.ixInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := EtaControl.bInfo) trivial (fun _ h => by cases h)).extend
    (ci := EtaControl.pmkInfo) ⟨trivial, trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := EtaControl.pInfo) trivial (fun _ h => by cases h)

theorem safetyEnv_closed : Spec.EnvClosed SafetyControl.env (fun _ => False) :=
  (envClosed_empty.extend (ci := SafetyControl.uInfo) trivial (fun _ h => by cases h)).extend
    (ci := SafetyControl.umkInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)

theorem literalEnv_closed (former ctor : Bool) :
    Spec.EnvClosed (ProjectionControls.Literal.env former ctor) (fun _ => False) :=
  (((envClosed_empty.extend (ci := ProjectionControls.Literal.dInfo) trivial
      (fun _ h => by cases h; trivial)).extend (ci := ProjectionControls.Literal.eInfo) trivial
      (fun _ h => by cases h; exact ⟨trivial, trivial⟩)).extend
      (ci := ProjectionControls.Literal.tInfo former) (by cases former <;> trivial)
      (fun _ h => by cases h)).extend (ci := ProjectionControls.Literal.tMkInfo ctor)
      (by cases ctor <;> simp [ProjectionControls.Literal.tMkInfo, ConstInfo.type, Expr.ClosedN])
      (fun _ h => by cases h)

theorem projEnv_closed : Spec.EnvClosed ProjControl.projEnv (fun _ => False) :=
  (((envClosed_empty.extend (ci := ProjControl.wInfo) ⟨trivial, trivial⟩
    (fun _ h => by cases h)).extend
    (ci := ProjControl.wMkInfo) ⟨trivial, ⟨trivial, Nat.zero_lt_one⟩, trivial, Nat.one_lt_two⟩
      (fun _ h => by cases h)).extend
    (ci := ProjControl.sInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := ProjControl.sMkInfo) ⟨trivial, trivial, Nat.one_lt_two, trivial, Nat.lt_succ_self 2⟩
      (fun _ h => by cases h)

variable (pg : ProjGuardPolicy) (fr : Frame)

/-! ### `let` -/

/-- `let x : Type := Prop; x`. -/
def letProp : Expr := .letE (.sort (.succ .zero)) (.sort .zero) (.bvar 0)

/-- **`let`, positive**: `let x : Type := Prop; x : Type`. -/
theorem let_typed :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg Spec.Env.empty (fun _ => False) 0 .safe fr) gs
        (encJX [] letProp letProp (.sort (.succ .zero))) :=
  (derivable_iff_typedDefEq_levels envClosed_empty fr [] _ _ _).mpr
    (.letDF rfl (.sortDF (by trivial) (by trivial) rfl) (.sortDF (by trivial) (by trivial) rfl) (.bvar .zeroL))

/-- **`let`, positive**: `let x : Type := Prop; x ≡ Prop : Type`. -/
theorem let_zeta :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg Spec.Env.empty (fun _ => False) 0 .safe fr) gs
        (encJX [] letProp (.sort .zero) (.sort (.succ .zero))) :=
  (derivable_iff_typedDefEq_levels envClosed_empty fr [] _ _ _).mpr
    (.zeta rfl (.sortDF (by trivial) (by trivial) rfl) (.bvar .zeroL))

/-- **`let`, positive**: the `let` variable is its value, `x : Type := Prop ⊢ x ≡ Prop : Type`. -/
theorem let_var :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg Spec.Env.empty (fun _ => False) 0 .safe fr) gs
        (encJX [.ldecl (.sort (.succ .zero)) (.sort .zero)] (.bvar 0) (.sort .zero)
          (.sort (.succ .zero))) :=
  (derivable_iff_typedDefEq_levels envClosed_empty fr _ _ _ _).mpr (.bvarZeta rfl .zero)

/-- **`let`, negative: a hypothesis has no value.** No value lookup of `x` is derivable in the
context `x : A`, which binds `x` as a hypothesis, as `fun (x : A) => …` does. -/
theorem hyp_no_value {ext : Bool} {E : Spec.Env} {eqs : Equation → Prop} [DecidablePred eqs]
    {U : ℕ} {safety : DefinitionSafety}
    (closed : Spec.EnvClosed E eqs) (n : ℕ) (A : Expr) (X V T : Tm) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg E eqs U safety fr) gs (vlookupT (encCtxX [n] [.cdecl A]) X V T) := by
  rintro ⟨gs, given, d⟩
  obtain ⟨i, v, t, -, -, -, look⟩ := (good_of_derivableX closed given d).2.2.1 _ _ _ _ rfl [n]
    [.cdecl A] ⟨rfl, List.nodup_singleton n, rfl⟩
  cases look with
  | succ look' => cases look'

/-- **`let`, negative: the core fragment has no `let`.** Without the extensions, no judgment
about a `let` term is derivable, in any environment that erases to lean4lean. -/
theorem let_needs_ext {E : Spec.Env} {eqs : Equation → Prop} [DecidablePred eqs]
    {safety : DefinitionSafety} {venv : VEnv}
    (hsim : EnvSim E eqs safety venv) (closed : Spec.EnvClosed E eqs) (U : ℕ) (A v b e' T : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres false pg E eqs U safety fr) gs (encJX [] (.letE A v b) e' T) := fun h => by
  obtain ⟨v₁, -, -, h₁, -⟩ :=
    ((derivable_iff_typedDefEq_levels closed fr [] _ _ _).mp h).toLean4Lean hsim (vΓ := []) rfl
  simp [toV] at h₁

/-- **The kernel, positive**: the tier-0 kernel accepts a proof of `let x : Type := Prop; x : Type`
from cited terms. -/
theorem let_accepted :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ProofReconstruction.checkImplicit (matcherOf (extTable true pg Spec.Env.empty (fun _ => False) 0 .safe) fr
        (extTable_determined true pg Spec.Env.empty (fun _ => False) 0 .safe)) gs proof root
        (encJX [] letProp letProp (.sort (.succ .zero))) = true :=
  (accepts_iff_typedDefEq (Γ := []) envClosed_empty fr (levels_nodup 0) (levels_length 0) _ _ _).mpr
    (.letDF rfl (.sortDF (by trivial) (by trivial) rfl) (.sortDF (by trivial) (by trivial) rfl) (.bvar .zeroL))

/-! ### Literals -/

/-- **Natural-number literals, positive**: `2 : Nat` in the Prelude's environment. -/
theorem natLit_typed :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg litEnv (fun _ => False) 0 .safe fr) gs
        (encJX [] (.lit (.natVal 2)) (.lit (.natVal 2)) (.const natName [])) :=
  (derivable_iff_typedDefEq_levels litEnv_closed fr [] _ _ _).mpr (LiteralControl.two_typed pg)

/-- **Natural-number literals, positive**: `2 ≡ Nat.succ 1 : Nat`. -/
theorem natLit_unfold :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg litEnv (fun _ => False) 0 .safe fr) gs
        (encJX [] (.lit (.natVal 2)) (natLitToConstructor 2) (.const natName [])) :=
  (derivable_iff_typedDefEq_levels litEnv_closed fr [] _ _ _).mpr
    (.natLitDF rfl (litEnv_prelude .safe).nat ((litEnv_prelude .safe).natLit_typed 2).1)

/-- **String literals, positive**: `"a" : String` in the Prelude's environment. -/
theorem strLit_typed :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg litEnv (fun _ => False) 0 .safe fr) gs
        (encJX [] (.lit (.strVal "a")) (.lit (.strVal "a")) (.const stringName [])) :=
  (derivable_iff_typedDefEq_levels litEnv_closed fr [] _ _ _).mpr (LiteralControl.a_typed pg)

/-- **Natural-number literals, negative**: with an axiom `Nat : Type` in place of the Prelude's
inductive type, no literal is typed. -/
theorem natLit_refused {ext : Bool} {U : ℕ}
    {safety : DefinitionSafety} (n : ℕ) (A : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg natEnv (fun _ => False) U safety fr) gs
        (encJX [] (.lit (.natVal n)) (.lit (.natVal n)) A) := fun h =>
  natLit_needs_prelude n A ((derivable_iff_typedDefEq_levels natEnv_closed fr [] _ _ _).mp h)

/-- **The kernel, negative**: with an axiom `Nat : Type` in place of the Prelude's inductive type,
the tier-0 kernel accepts no proof that a literal is typed. -/
theorem natLit_rejected {ext : Bool} {U : ℕ}
    {safety : DefinitionSafety} (n : ℕ) (A : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ProofReconstruction.checkImplicit (matcherOf (extTable ext pg natEnv (fun _ => False) U safety) fr
        (extTable_determined ext pg natEnv (fun _ => False) U safety)) gs proof root
        (encJX [] (.lit (.natVal n)) (.lit (.natVal n)) A) = true := fun h =>
  natLit_needs_prelude n A
    ((accepts_iff_typedDefEq (Γ := []) natEnv_closed fr (levels_nodup 0) (levels_length 0) _ _ _).mp h)

/-- **String literals, negative**: without a declared `String`, no string literal is typed. -/
theorem strLit_refused {ext : Bool} {U : ℕ}
    {safety : DefinitionSafety} (s : String) (A : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg natEnv (fun _ => False) U safety fr) gs
        (encJX [] (.lit (.strVal s)) (.lit (.strVal s)) A) := fun h => by
  have := (natEnv_noLit ((derivable_iff_typedDefEq_levels natEnv_closed fr [] _ _ _).mp h) rfl).1
  simp [Expr.noLit] at this

/-! ### Projections, projection reduction and structure eta -/

/-- **Projections, positive**: the first field of a local pair, `x : P2 ⊢ x.1 : Prop`. -/
theorem proj_fst :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg EtaControl.env (fun _ => False) 0 .safe fr) gs
        (encJX EtaControl.Γx (.proj EtaControl.kP 0 (.bvar 0)) (.proj EtaControl.kP 0 (.bvar 0))
          (.sort .zero)) :=
  (derivable_iff_typedDefEq_levels etaEnv_closed fr _ _ _ _).mpr (EtaControl.proj0 pg)

/-- **Projections, positive**: the second field, past the first, `x : P2 ⊢ x.2 : Prop`. -/
theorem proj_snd :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg EtaControl.env (fun _ => False) 0 .safe fr) gs
        (encJX EtaControl.Γx (.proj EtaControl.kP 1 (.bvar 0)) (.proj EtaControl.kP 1 (.bvar 0))
          (.sort .zero)) :=
  (derivable_iff_typedDefEq_levels etaEnv_closed fr _ _ _ _).mpr (EtaControl.proj1 pg)

/-- **Projections, positive, through the guard**: a proof field past a type field the rest does
not depend on. With `S.mk : (P : Prop) → Type → P → S P`, where `S P : Prop`,
`P : Prop, s : S P ⊢ s.2 : P`. The rest `P → S P` after the field `x : Type` does not mention `x`
(`stepDepends`), so the guarded rule asks nothing of `x`'s type, and the projected field is a proof
(`lean.level-zero`). -/
theorem proj_past_free_field :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg ProjControl.projEnv (fun _ => False) 0 .safe fr) gs
        (encJX [.cdecl (.app (.const ProjControl.kS []) (.bvar 0)), .cdecl (.sort .zero)]
          (.proj ProjControl.kS 1 (.bvar 0)) (.proj ProjControl.kS 1 (.bvar 0)) (.bvar 1)) :=
  (derivable_iff_typedDefEq_levels projEnv_closed fr _ _ _ _).mpr
    (ProjControl.proj_past_context_only_field pg).1

/-- **Projections, positive, of a recursive structure with an index**: with
`W.mk : (p : Prop) → W p → W p`, where `W : Prop → Type`, `q : Prop, x : W q ⊢ x.1 : Prop`. -/
theorem proj_recursive_indexed :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg ProjControl.projEnv (fun _ => False) 0 .safe fr) gs
        (encJX [.cdecl (.app (.const ProjControl.kW []) (.bvar 0)), .cdecl (.sort .zero)]
          (.proj ProjControl.kW 0 (.bvar 0)) (.proj ProjControl.kW 0 (.bvar 0)) (.sort .zero)) :=
  (derivable_iff_typedDefEq_levels projEnv_closed fr _ _ _ _).mpr
    (ProjControl.proj_recursive_indexed pg)

/-- **The dependence test reads the declared telescope**: in `S.mk : (P : Prop) → Type → P → S P`
the rest after the field `x : Type` does not mention it, so the guarded rule of `s.2` asks
nothing of `x`'s type; in `W.mk : (p : Prop) → W p → W p` the rest after the field `p` mentions
it, so the guarded rule of `x.2` asks `p`'s type to be a proposition. -/
theorem guardSteps_controls :
    (ProjControl.sMkTy = Expr.forallTel [.sort .zero, .sort (.succ .zero), .bvar 1]
        (.app (.const ProjControl.kS []) (.bvar 2)) ∧
      guardSteps 1 1 [.sort .zero, .sort (.succ .zero), .bvar 1]
        (.app (.const ProjControl.kS []) (.bvar 2)) = []) ∧
    (ProjControl.wMkTy = Expr.forallTel [.sort .zero, .app (.const ProjControl.kW []) (.bvar 0)]
        (.app (.const ProjControl.kW []) (.bvar 1)) ∧
      guardSteps 0 1 [.sort .zero, .app (.const ProjControl.kW []) (.bvar 0)]
        (.app (.const ProjControl.kW []) (.bvar 1)) = [0]) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Projections, negative**: a projection out of an unsafe structure is refused in a safe
declaration; for `s : U`, `s.i` is typed at no type. -/
theorem proj_unsafe_refused {ext : Bool} (U i : ℕ)
    (A : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg SafetyControl.env (fun _ => False) U .safe fr) gs
        (encJX [.cdecl (.const SafetyControl.kU [])] (.proj SafetyControl.kU i (.bvar 0))
          (.proj SafetyControl.kU i (.bvar 0)) A) := fun h =>
  (SafetyControl.refused_safe ext pg U (Γ := [.cdecl (.const SafetyControl.kU [])]) rfl i (.bvar 0) A
    (.sort .zero)).1 ((derivable_iff_typedDefEq_levels safetyEnv_closed fr _ _ _ _).mp h)

/-- **Projection reduction, positive**: `P Q : Prop ⊢ (P2.mk P Q).1 ≡ P : Prop`. -/
theorem projBeta_pair :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg EtaControl.env (fun _ => False) 0 .safe fr) gs
        (encJX EtaControl.Γpq (.proj EtaControl.kP 0 (.app (.app (.const EtaControl.kPmk [])
          (.bvar 1)) (.bvar 0))) (.bvar 1) (.sort .zero)) :=
  (derivable_iff_typedDefEq_levels etaEnv_closed fr _ _ _ _).mpr (EtaControl.projBeta_pair pg)

/-- **Projection reduction, negative**: reducing a projection of an unsafe structure's
constructor is refused in a safe declaration; `P : Prop ⊢ (U.mk P).1 ≡ P` is not derivable at any
type. -/
theorem projBeta_unsafe_refused {ext : Bool} (U : ℕ)
    (A : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg SafetyControl.env (fun _ => False) U .safe fr) gs
        (encJX [.cdecl (.sort .zero)]
          (.proj SafetyControl.kU 0 (.app (.const SafetyControl.kUmk []) (.bvar 0))) (.bvar 0) A) :=
  fun h => by
    have := (typePosOnly_of_typedDefEq SafetyControl.typePosOnlyEnv
      ((derivable_iff_typedDefEq_levels safetyEnv_closed fr _ _ _ _).mp h) rfl).1
    simp [Expr.typePosOnly] at this

/-- **Structure eta, positive**: pair eta, `x : P2 ⊢ x ≡ P2.mk x.1 x.2 : P2`. -/
theorem eta_pair :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg EtaControl.env (fun _ => False) 0 .safe fr) gs
        (encJX EtaControl.Γx (.bvar 0) (.app (.app (.const EtaControl.kPmk [])
          (.proj EtaControl.kP 0 (.bvar 0))) (.proj EtaControl.kP 1 (.bvar 0)))
          (.const EtaControl.kP [])) :=
  (derivable_iff_typedDefEq_levels etaEnv_closed fr _ _ _ _).mpr (EtaControl.eta_pair pg)

/-- **Structure eta, negative**: no eta rule is generated for a type with two constructors (`B`),
with an index (`Ix`) or recursive (`R`). -/
theorem eta_records :
    structEtaRuleOf EtaControl.env EtaControl.kB = none ∧
    structEtaRuleOf EtaControl.env EtaControl.kIx = none ∧
    structEtaRuleOf EtaControl.env EtaControl.kR = none := by
  have none_of : ∀ tn, (∀ r, structDecls? EtaControl.env tn = some r →
      ¬ (r.nI = 0 ∧ r.isRec = false)) → structEtaRuleOf EtaControl.env tn = none := by
    intro tn h
    unfold structEtaRuleOf
    split
    · next r hr => rw [ite_eq_right (h r hr)]
    · rfl
  refine ⟨none_of _ fun r hr => ?_, none_of _ fun r hr => ?_, none_of _ fun r hr => ?_⟩ <;>
    obtain ⟨_, _, _, _, _, htn, -⟩ := structDecls?_sound hr
  · rw [EtaControl.env_B] at htn
    simp [EtaControl.bInfo] at htn
  · rw [EtaControl.env_Ix] at htn
    rintro ⟨h0, -⟩
    simp [EtaControl.ixInfo, h0] at htn
  · rw [EtaControl.env_R] at htn
    rintro ⟨-, h1⟩
    simp [EtaControl.rInfo, h1] at htn

/-! ### Literal records -/

/-- **Literal records, positive**: with `T : Type` and `T.mk : Prop → T` declared at literal
telescopes, the table reads the projection of `T`'s field, its reduction and `T`'s eta off the
records. -/
theorem literal_rules (g : Bool) :
    projRuleOf (ProjectionControls.Literal.env true true) ProjectionControls.Literal.kT 0 g =
        some (projRule ProjectionControls.Literal.kT 0 0 0 (.succ .zero) [.sort .zero]
          (.const ProjectionControls.Literal.kT []) 0 g) ∧
      projBetaRuleOf (ProjectionControls.Literal.env true true) ProjectionControls.Literal.kT 0 =
        some (projBetaRule ProjectionControls.Literal.kT ProjectionControls.Literal.kTmk 0 0 1
          [.sort .zero] (.const ProjectionControls.Literal.kT []) 0) ∧
      structEtaRuleOf (ProjectionControls.Literal.env true true) ProjectionControls.Literal.kT =
        some (structEtaRule ProjectionControls.Literal.kT ProjectionControls.Literal.kTmk 0 0
          1) := by
  have read := structDecls?_eq (ΔC := [.sort .zero])
    (ProjectionControls.Literal.env_T true true) (ProjectionControls.Literal.env_Tmk true true) rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [projRuleOf, projBetaRuleOf, structEtaRuleOf, read, Expr.arity?, Expr.peelForall,
      StructDecls.ctorTy, Expr.LevelWF, Expr.forallTel, VLevel.WF]

/-- **Literal records, positive, derived**: `s : T ⊢ s.1 : Prop`. -/
theorem proj_literal :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg (ProjectionControls.Literal.env true true) (fun _ => False) 0 .safe
        fr) gs
        (encJX [.cdecl (.const ProjectionControls.Literal.kT [])]
          (.proj ProjectionControls.Literal.kT 0 (.bvar 0))
          (.proj ProjectionControls.Literal.kT 0 (.bvar 0)) (.sort .zero)) :=
  (derivable_iff_typedDefEq_levels (literalEnv_closed true true) fr _ _ _ _).mpr
    (ProjectionControls.Literal.proj_typed pg)

/-- **A type former declared at a definition, positive**: with `T` declared at `D := Type`, the
projection of `T`'s field is not read off a literal telescope; for `Type`, for which `D` stands, the
table has the rule with the premise that `D` is equal to `Type`. The reduction and `T`'s eta are
those of the literal declaration. -/
theorem unfolding_rules (g : Bool) :
    projRuleOf (ProjectionControls.Literal.env false true) ProjectionControls.Literal.kT 0 g = none ∧
      projAtRuleOf (ProjectionControls.Literal.env false true) ProjectionControls.Literal.kT 0 g []
          (.succ .zero) =
        some (projRule ProjectionControls.Literal.kT 0 0 0 (.succ .zero) [.sort .zero]
          (.const ProjectionControls.Literal.kT []) 0 g
          (some (.const ProjectionControls.Literal.kD [], .sort (.succ .zero)))) ∧
      projBetaRuleOf (ProjectionControls.Literal.env false true) ProjectionControls.Literal.kT 0 =
        projBetaRuleOf (ProjectionControls.Literal.env true true) ProjectionControls.Literal.kT 0 ∧
      structEtaRuleOf (ProjectionControls.Literal.env false true) ProjectionControls.Literal.kT =
        structEtaRuleOf (ProjectionControls.Literal.env true true)
          ProjectionControls.Literal.kT := by
  have read := structDecls?_eq (ΔC := [.sort .zero])
    (ProjectionControls.Literal.env_T false true) (ProjectionControls.Literal.env_Tmk false true) rfl
  have literal := literal_rules g
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [projRuleOf, read, Expr.arity?, Expr.peelForall]
  · simp [projAtRuleOf, read, Expr.arity?, Expr.peelForall, StructDecls.ctorTy, Expr.LevelWF,
      Expr.ClosedN, Expr.forallTel, VLevel.WF]
  · rw [literal.2.1]
    simp [projBetaRuleOf, read]
  · rw [literal.2.2]
    simp [structEtaRuleOf, read]

/-- **A type former declared at a definition, positive, derived**: `s : T ⊢ s.1 : Prop` for `T`
declared at `D := Type`. -/
theorem proj_unfolding :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg (ProjectionControls.Literal.env false true) (fun _ => False) 0
        .safe fr) gs
        (encJX [.cdecl (.const ProjectionControls.Literal.kT [])]
          (.proj ProjectionControls.Literal.kT 0 (.bvar 0))
          (.proj ProjectionControls.Literal.kT 0 (.bvar 0)) (.sort .zero)) :=
  (derivable_iff_typedDefEq_levels (literalEnv_closed false true) fr _ _ _ _).mpr
    (ProjectionControls.Literal.proj_typed_unfolding pg)

/-- **A constructor declared at a definition, negative**: with the constructor declared at
`E := Prop → T`, which is the literal type up to unfolding, the table has no projection, no
reduction and no eta of `T`, at any field and guard, whether `T` itself is declared literally or
not. Lean's kernel admits no such constructor. -/
theorem defHeaded_no_rules (former : Bool) :
    (∀ i g, projRuleOf (ProjectionControls.Literal.env former false)
        ProjectionControls.Literal.kT i g = none) ∧
      (∀ i g Δ l, projAtRuleOf (ProjectionControls.Literal.env former false)
        ProjectionControls.Literal.kT i g Δ l = none) ∧
      (∀ i, projBetaRuleOf (ProjectionControls.Literal.env former false)
        ProjectionControls.Literal.kT i = none) ∧
      structEtaRuleOf (ProjectionControls.Literal.env former false)
        ProjectionControls.Literal.kT = none := by
  have read : structDecls? (ProjectionControls.Literal.env former false)
      ProjectionControls.Literal.kT = none := by
    unfold structDecls?
    rw [ProjectionControls.Literal.env_T]
    simp [ProjectionControls.Literal.tInfo, ProjectionControls.Literal.env_Tmk,
      ProjectionControls.Literal.tMkInfo, Expr.peelForall]
  refine ⟨fun i g => ?_, fun i g Δ l => ?_, fun i => ?_, ?_⟩ <;>
    simp [projRuleOf, projAtRuleOf, projBetaRuleOf, structEtaRuleOf, read]

/-- **A constructor declared at a definition, negative, derived**: no projection out of `T` is
derivable at any type, in any fragment, universe count and safety. -/
theorem proj_defHeaded_refused (former : Bool) {ext : Bool} {U : ℕ} {safety : DefinitionSafety}
    (A : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg (ProjectionControls.Literal.env former false) (fun _ => False) U
        safety fr) gs
        (encJX [.cdecl (.const ProjectionControls.Literal.kT [])]
          (.proj ProjectionControls.Literal.kT 0 (.bvar 0))
          (.proj ProjectionControls.Literal.kT 0 (.bvar 0)) A) := fun h =>
  ProjectionControls.Literal.proj_refused former ext pg U safety A
    ((derivable_iff_typedDefEq_levels (literalEnv_closed former false) fr _ _ _ _).mp h)

/-- **Structure eta, negative**: eta of an unsafe structure is refused in a safe declaration;
`s : U ⊢ s ≡ U.mk s.1` is not derivable at any type. -/
theorem eta_unsafe_refused {ext : Bool} (U : ℕ)
    (A : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg SafetyControl.env (fun _ => False) U .safe fr) gs
        (encJX [.cdecl (.const SafetyControl.kU [])] (.bvar 0)
          (.app (.const SafetyControl.kUmk []) (.proj SafetyControl.kU 0 (.bvar 0))) A) :=
  fun h => by
    have := (typePosOnly_of_typedDefEq SafetyControl.typePosOnlyEnv
      ((derivable_iff_typedDefEq_levels safetyEnv_closed fr _ _ _ _).mp h) rfl).2
    simp [Expr.typePosOnly] at this

/-! ### The quotient -/

/-- **The quotient, positive**: once declared after `Eq`,
`Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a : β`, with or without the extensions. -/
theorem quot_lift {ext : Bool} [DecidablePred QuotEnv.eqs] :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg QuotEnv.env QuotEnv.eqs 2 .safe fr) gs
        (encJX quotCtx quotLiftRedex (.app (.bvar 2) (.bvar 0)) (.bvar 3)) := by
  refine (derivable_iff_typedDefEq_levels (QuotEnv.history false pg {}).envClosed_of_empty fr
    _ _ _ _).mpr ?_
  cases ext
  · exact QuotEnv.quot_beta pg
  · exact (QuotEnv.quot_beta pg).toExt

/-- **The quotient, negative**: in `Eq`'s environment, before the quotient's declaration, its
computation holds at no type, with or without the extensions. -/
theorem quot_lift_not_before {ext : Bool} [DecidablePred eqEqs] (U : ℕ) (safety : DefinitionSafety)
    (A : Expr) :
    ¬ ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres ext pg eqEnvI eqEqs U safety fr) gs
        (encJX quotCtx quotLiftRedex (.app (.bvar 2) (.bvar 0)) A) := fun h =>
  QuotEnv.quot_beta_not_before ext pg U safety A
    ((derivable_iff_typedDefEq_levels (QuotEnv.eqEnvI_history false pg {}).envClosed_of_empty fr
      _ _ _ _).mp h)

/-- **The quotient's rule, positive**: once the quotient is declared, its computation is a rule
of the table, with or without the extensions. -/
theorem quot_rule_after {ext : Bool} [DecidablePred QuotEnv.eqs] {U : ℕ} {safety : DefinitionSafety} :
    extTable ext pg QuotEnv.env QuotEnv.eqs U safety (.extra quotEqn) =
      some (eqnRule quotEqn.uvars quotEqn.lhs quotEqn.rhs quotEqn.type) :=
  extTable_quotEqn_iff.mpr (Or.inr rfl)

/-- **The quotient's rule, negative**: in `Eq`'s environment, before the quotient's declaration,
the table has no rule of its computation, with or without the extensions. -/
theorem quot_rule_before {ext : Bool} [DecidablePred eqEqs] {U : ℕ} {safety : DefinitionSafety} :
    extTable ext pg eqEnvI eqEqs U safety (.extra quotEqn) = none := by
  have hne : ¬ eqEqs quotEqn := fun h => by
    have := ((QuotEnv.eqEnvI_history false pg {}).quotEqn_iff).mp h
    rw [QuotEnv.eqEnvI_quotInit] at this
    cases this
  simp [extTable, hne]

end Controls

/-! ## Controls: an iota step as an environment equation -/

namespace IotaControl

def kBool : Name := `Bool
def kFalse : Name := `Bool.false
def kTrue : Name := `Bool.true
def kRec : Name := `Bool.rec

/-- `Bool → Sort u`, the motive's type. -/
def motiveTy : Expr := .forallE (.const kBool []) (.sort (.param 0))

/-- `Bool.rec.{u} : (motive : Bool → Sort u) → motive false → motive true → (t : Bool) →
motive t`. -/
def recTy : Expr :=
  .forallE motiveTy
    (.forallE (.app (.bvar 0) (.const kFalse []))
      (.forallE (.app (.bvar 1) (.const kTrue []))
        (.forallE (.const kBool []) (.app (.bvar 3) (.bvar 0)))))

/-- The minor premise of a constructor, `fun motive f t => f` (`k = 1`) or `… => t` (`k = 0`). -/
def minorRhs (k : ℕ) : Expr :=
  .lam motiveTy (.lam (.app (.bvar 0) (.const kFalse [])) (.lam (.app (.bvar 1) (.const kTrue []))
    (.bvar k)))

def boolInfo : ConstInfo :=
  .inductInfo kBool 0 (.sort (.succ .zero)) 0 0 0 [kBool] [kFalse, kTrue] false false false
def falseInfo : ConstInfo := .ctorInfo kFalse 0 (.const kBool []) kBool 0 0 0 false
def trueInfo : ConstInfo := .ctorInfo kTrue 0 (.const kBool []) kBool 1 0 0 false
def recInfo : ConstInfo :=
  .recInfo kRec 1 recTy [kBool] 0 0 1 2 [⟨kFalse, 0, minorRhs 1⟩, ⟨kTrue, 0, minorRhs 0⟩] false false

/-- `Bool`, its constructors and its recursor. -/
def env : Spec.Env :=
  (((Spec.Env.empty.extend boolInfo).extend falseInfo).extend trueInfo).extend recInfo

/-- The iota equation of `Bool.rec` at the constructor `c`, with the right-hand side `rhs`:
`(fun motive f t => Bool.rec.{u} motive f t c) ≡ rhs : (motive : Bool → Sort u) → motive false →
motive true → motive c`. -/
def iota (c : Name) (rhs : Expr) : Equation where
  uvars := 1
  lhs := .lam motiveTy (.lam (.app (.bvar 0) (.const kFalse [])) (.lam (.app (.bvar 1) (.const kTrue []))
    (.app (.app (.app (.app (.const kRec [.param 0]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.const c []))))
  rhs := rhs
  type := .forallE motiveTy (.forallE (.app (.bvar 0) (.const kFalse []))
    (.forallE (.app (.bvar 1) (.const kTrue [])) (.app (.bvar 2) (.const c []))))

/-- The environment's equations: the iota rules of `Bool.rec`. -/
def eqs (df : Equation) : Prop := df = iota kFalse (minorRhs 1) ∨ df = iota kTrue (minorRhs 0)

theorem env_lookup {c : Name} {ci : ConstInfo} (h : env.lookup c = some ci) :
    ci = boolInfo ∨ ci = falseInfo ∨ ci = trueInfo ∨ ci = recInfo := by
  rcases Spec.Env.lookup_extend_cases h with rfl | h
  · exact .inr (.inr (.inr rfl))
  rcases Spec.Env.lookup_extend_cases h with rfl | h
  · exact .inr (.inr (.inl rfl))
  rcases Spec.Env.lookup_extend_cases h with rfl | h
  · exact .inr (.inl rfl)
  rcases Spec.Env.lookup_extend_cases h with rfl | h
  · exact .inl rfl
  · cases h

theorem closed : Spec.EnvClosed env eqs where
  type_closed h := by
    rcases env_lookup h with rfl | rfl | rfl | rfl
    · exact trivial
    · exact trivial
    · exact trivial
    · simp [recInfo, ConstInfo.type, recTy, motiveTy, Expr.ClosedN]
  value_closed h hv := by
    rcases env_lookup h with rfl | rfl | rfl | rfl <;> cases hv
  eqn_closed h := by
    rcases h with rfl | rfl
    · simp [iota, minorRhs, motiveTy, Expr.ClosedN]
    · simp [iota, minorRhs, motiveTy, Expr.ClosedN]

variable (pg : ProjGuardPolicy) (fr : Frame)

/-- **Environment equations, positive: an iota step**, `Bool.rec motive f t true ≡ t`, as the
equation `(fun motive f t => Bool.rec motive f t true) ≡ (fun motive f t => t)` at `u := 0`. -/
theorem iota_true [DecidablePred eqs] :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (extPres true pg env eqs 0 .safe fr) gs
        (encJX [] ((iota kTrue (minorRhs 0)).lhs.instL [.zero])
          ((iota kTrue (minorRhs 0)).rhs.instL [.zero]) ((iota kTrue (minorRhs 0)).type.instL [.zero])) :=
  (derivable_iff_typedDefEq_levels closed fr [] _ _ _).mpr
    (.extra (.inr rfl) (by decide) (by decide) (by decide) (by decide)
      (fun l hl => by simp at hl; subst hl; trivial) rfl)

/-- **Environment equations, negative**: an equation the environment does not have generates no
rule; here the `Bool.true` iota rule with the `false` minor. -/
theorem wrong_iota_no_rule {ext : Bool} [DecidablePred eqs] {U : ℕ}
    {safety : DefinitionSafety} :
    extTable ext pg env eqs U safety (.extra (iota kTrue (minorRhs 1))) = none := by
  simp [extTable, eqs, iota, minorRhs, kTrue, kFalse]

end IotaControl

end Mettapedia.Logic.TierZero.Adequacy.LeanExt
