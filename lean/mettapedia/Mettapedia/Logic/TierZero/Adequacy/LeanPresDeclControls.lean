module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresDeclOwner
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresDecl
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Controls for the owner's walk

Positive controls: the owner admits, from the empty environment, in order,

* `axiom P : Prop`, `axiom p : P`,
* `theorem t : P := p`,
* `opaque o : Prop := P`,
* `def idP : Prop → Prop := fun x => x`

(`controls_history`); `Bool`, `Nat`, `And` and `Eq` (`owner_admits_bool`, `owner_admits_nat`,
`owner_admits_and`, `owner_admits_eq`); `Bool` then `structure Pt where x : Bool`
(`owner_pt_history`), after which the table holds `Pt`'s projection, its reduction and structure
eta (`pt_rules_in_table`), which `Bool` has not (`bool_no_struct_rules`); `Eq` then the
quotient, one declaration that switches the rule of its computation on (`owner_quot_declaration`);
and, with the
extensions, a block after a definition whose value is a `let`, a literal or a projection, in
environments with no lean4lean erasure, its block check sent as tier-0 claims
(`owner_let_then_bool`, `owner_lit_then_bool`, `owner_proj_then_block`).

Negative controls: the owner refuses

* a duplicate name: `axiom P : Prop` again (`dup_refused`), and `Bool` again (`bool_dup_refused`);
* a universe parameter out of scope: `axiom Q : Sort u` with no universe parameter
  (`scope_refused`);
* an ill-typed value: `def two : Nat := 2` and `opaque two : Nat := 2` where `Nat` is an axiom,
  not the Prelude's inductive type (`illTyped_refused`, `illTypedOpaque_refused`);
* the quotient before `Eq` (`quot_before_eq_refused`), and a second time (`quot_second_refused`:
  the kernel returns the environment unchanged, the empty extension here);
* the forged record of `Bool` that lists only `Bool.false`, under which structure eta proves
  `Bool.true ≡ Bool.false : Bool`: no owner history reaches it (`owner_forged_bool_refused`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner.Controls

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean
open Mettapedia.Languages.Lean.Spec.Block

variable {ext : Bool} {pg : ProjGuardPolicy} {fr : Frame}

/-- The owner admits a declaration at a state: its checks hold and its claims are accepted. -/
def Admits (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (fr : Frame) (d : LeanDecl)
    (st : Spec.Env × (Equation → Prop)) : Prop :=
  d.Checks policy st.1 st.2 ∧ (∀ c ∈ d.claims, Accepted ext pg st.1 st.2 fr c) ∧
    ∀ c ∈ d.typeClaims, Accepted ext pg (d.typesEnv st.1) st.2 fr c

theorem ownerStep_iff_admits {policy : AxiomPolicy} {st st' : Spec.Env × (Equation → Prop)} :
    OwnerStep ext pg policy fr st st' ↔ ∃ d, Admits ext pg policy fr d st ∧ st' = d.install st.1 st.2 := by
  constructor
  · rintro ⟨d, checks, acc, accT⟩; exact ⟨d, ⟨checks, acc, accT⟩, rfl⟩
  · rintro ⟨d, ⟨checks, acc, accT⟩, rfl⟩
    obtain ⟨E, eqs⟩ := st
    exact .admit d checks acc accT

/-- A constant at no universe arguments, typed by its declared type. -/
theorem constTyped {E : Spec.Env} {eqs : Equation → Prop} {c : Name} {ci : ConstInfo}
    (hl : E.lookup c = some ci) (hu : ci.uvars = 0) (hs : ci.isUnsafe = false)
    (hp : ci.isPartial = false) (hwf : ci.type.LevelWF 0) :
    TypedHasType ext pg E eqs 0 .safe [] (.const c []) (ci.type.instL []) :=
  TypedDefEq.constDF (ls := []) (ls' := []) hl
    ⟨fun h => (by rw [hs] at h; cases h), fun h => (by rw [hp] at h; cases h)⟩
    (by rw [hu]; exact hwf) (fun _ h => nomatch h) (fun _ h => nomatch h) (by rw [hu]; rfl) .nil

theorem sort0_typed {E : Spec.Env} {eqs : Equation → Prop} {U : ℕ} {s : DefinitionSafety}
    {Γ : List LocalDecl} : TypedHasType ext pg E eqs U s Γ (.sort .zero) (.sort (.succ .zero)) :=
  .sortDF trivial trivial rfl

/-! ## The states -/

def s0 : Spec.Env × (Equation → Prop) := (Spec.Env.empty, fun _ => False)
def dP : LeanDecl := .axiomD `P 0 (.sort .zero) false (.succ .zero)
def s1 : Spec.Env × (Equation → Prop) := dP.install s0.1 s0.2
def dp : LeanDecl := .axiomD `p 0 (.const `P []) false .zero
def s2 : Spec.Env × (Equation → Prop) := dp.install s1.1 s1.2
def dt : LeanDecl := .thmD `t 0 (.const `P []) (.const `p []) .zero
def s3 : Spec.Env × (Equation → Prop) := dt.install s2.1 s2.2
def dO : LeanDecl := .opaqueD `o 0 (.sort .zero) (.const `P []) false (.succ .zero)
def s4 : Spec.Env × (Equation → Prop) := dO.install s3.1 s3.2
def dId : LeanDecl :=
  .defD `idP 0 (.forallE (.sort .zero) (.sort .zero)) (.lam (.sort .zero) (.bvar 0)) .safe
    (.imax (.succ .zero) (.succ .zero))
def s5 : Spec.Env × (Equation → Prop) := dId.install s4.1 s4.2

theorem lookup_P1 : s1.1.lookup `P = some (.axiomInfo `P 0 (.sort .zero) false) :=
  Spec.Env.lookup_extend_self _ _
theorem lookup_P2 : s2.1.lookup `P = some (.axiomInfo `P 0 (.sort .zero) false) := by
  rw [show s2.1 = s1.1.extend _ from rfl, Spec.Env.lookup_extend_ne _ _ (by simp [ConstInfo.name]), lookup_P1]
theorem lookup_p2 : s2.1.lookup `p = some (.axiomInfo `p 0 (.const `P []) false) :=
  Spec.Env.lookup_extend_self _ _
theorem lookup_P3 : s3.1.lookup `P = some (.axiomInfo `P 0 (.sort .zero) false) := by
  rw [show s3.1 = s2.1.extend _ from rfl, Spec.Env.lookup_extend_ne _ _ (by simp [ConstInfo.name]), lookup_P2]

theorem fresh_extend {E : Spec.Env} {ci : ConstInfo} {n : Name} (hne : n ≠ ci.name)
    (h : E.lookup n = none) : (E.extend ci).lookup n = none := by
  rw [Spec.Env.lookup_extend_ne _ _ hne]; exact h

theorem fresh1 {n : Name} (h1 : n ≠ `P) : s1.1.lookup n = none :=
  fresh_extend (E := Spec.Env.empty) (ci := .axiomInfo `P 0 (.sort .zero) false) h1 rfl
theorem fresh2 {n : Name} (h1 : n ≠ `P) (h2 : n ≠ `p) : s2.1.lookup n = none :=
  fresh_extend (E := s1.1) (ci := .axiomInfo `p 0 (.const `P []) false) h2 (fresh1 h1)
theorem fresh3 {n : Name} (h1 : n ≠ `P) (h2 : n ≠ `p) (h3 : n ≠ `t) : s3.1.lookup n = none :=
  fresh_extend (E := s2.1) (ci := .thmInfo `t 0 (.const `P []) (.const `p [])) h3 (fresh2 h1 h2)
theorem fresh4 {n : Name} (h1 : n ≠ `P) (h2 : n ≠ `p) (h3 : n ≠ `t) (h4 : n ≠ `o) :
    s4.1.lookup n = none :=
  fresh_extend (E := s3.1) (ci := .opaqueInfo `o 0 (.sort .zero) (.const `P []) false) h4
    (fresh3 h1 h2 h3)

theorem empty_policy_axiom (nm : Name) (h : isQuotFamily nm = false) :
    axiomAllowed {} nm false :=
  ⟨h, fun h => (nomatch h), trivial⟩

theorem notQuot_P : isQuotFamily `P = false := by
  simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
theorem notQuot_p : isQuotFamily `p = false := by
  simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
theorem notQuot_t : isQuotFamily `t = false := by
  simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
theorem notQuot_o : isQuotFamily `o = false := by
  simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]
theorem notQuot_idP : isQuotFamily `idP = false := by
  simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

/-! ## Positive controls -/

/-- An environment the owner reaches from the empty one is closed. -/
theorem hist_closed {st : Spec.Env × (Equation → Prop)} (h : OwnerHistory ext pg {} fr s0 st) :
    Spec.EnvClosed st.1 st.2 :=
  ((owner_history_iff _).mp h).envClosed_of_empty

theorem h1 : OwnerHistory ext pg {} fr s0 s1 :=
  .step (.refl _) (.admit dP ⟨rfl, empty_policy_axiom _ notQuot_P, fun h => by simp at h, trivial⟩
    (fun c hc => by
    simp only [dP, LeanDecl.claims, List.mem_singleton] at hc
    subst hc
    exact (accepted_iff envClosed_empty _).mpr sort0_typed) (fun _ h => nomatch h))


theorem h2 : OwnerHistory ext pg {} fr s0 s2 :=
  .step h1 (.admit dp ⟨fresh1 (by simp), empty_policy_axiom _ notQuot_p, fun h => by simp at h,
      fun _ h => nomatch h⟩ (fun c hc => by
    simp only [dp, LeanDecl.claims, List.mem_singleton] at hc
    subst hc
    exact (accepted_iff (hist_closed (ext := ext) (pg := pg) (fr := fr) h1) _).mpr
      (constTyped lookup_P1 rfl rfl rfl trivial)) (fun _ h => nomatch h))


theorem h3 : OwnerHistory ext pg {} fr s0 s3 :=
  .step h2 (.admit dt ⟨fresh2 (by simp) (by simp), notQuot_t, fun _ h => (nomatch h),
      fun _ h => (nomatch h), rfl⟩ (fun c hc => by
    simp only [dt, LeanDecl.claims, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact (accepted_iff (hist_closed (ext := ext) (pg := pg) (fr := fr) h2) _).mpr
        (constTyped lookup_P2 rfl rfl rfl trivial)
    · exact (accepted_iff (hist_closed (ext := ext) (pg := pg) (fr := fr) h2) _).mpr
        (constTyped lookup_p2 rfl rfl rfl (fun _ h => nomatch h))) (fun _ h => nomatch h))


theorem h4 : OwnerHistory ext pg {} fr s0 s4 :=
  .step h3 (.admit dO ⟨fresh3 (by simp) (by simp) (by simp), notQuot_o, fun h => (nomatch h),
      trivial⟩ (fun c hc => by
    simp only [dO, LeanDecl.claims, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact (accepted_iff (hist_closed (ext := ext) (pg := pg) (fr := fr) h3) _).mpr sort0_typed
    · exact (accepted_iff (hist_closed (ext := ext) (pg := pg) (fr := fr) h3) _).mpr
        (constTyped lookup_P3 rfl rfl rfl trivial)) (fun _ h => nomatch h))


/-- **The positive controls**: the owner admits `axiom P : Prop`, `axiom p : P`,
`theorem t : P := p`, `opaque o : Prop := P` and `def idP : Prop → Prop := fun x => x`, in order,
from the empty environment. -/
theorem controls_history : OwnerHistory ext pg {} fr s0 s5 :=
  .step h4 (.admit dId ⟨fresh4 (by simp) (by simp) (by simp) (by simp), notQuot_idP,
      fun h => (nomatch h), fun h => (nomatch h), ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    (fun c hc => by
      simp only [dId, LeanDecl.claims, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact (accepted_iff (hist_closed (ext := ext) (pg := pg) (fr := fr) h4) _).mpr
          (.forallEDF sort0_typed sort0_typed)
      · exact (accepted_iff (hist_closed (ext := ext) (pg := pg) (fr := fr) h4) _).mpr
          (.lamDF sort0_typed (.bvar .zeroC))) (fun _ h => nomatch h))

/-- The positive controls reach an environment of the specification. -/
theorem controls_typed (fr : Frame) : TypedEnvExt ext pg {} s0 s5 :=
  (owner_history_iff (fr := fr) _).mp controls_history

/-- **`Bool` is admitted by the owner** from the empty environment. -/
theorem owner_admits_bool :
    OwnerStep ext pg {} fr s0 (Spec.boolEnv, Spec.boolEqs) :=
  (OwnerStep.iff_typedDeclStep envClosed_empty _).mpr (Spec.admit_bool ext pg {})

/-! ## Negative controls -/

/-- **A duplicate name is refused**: `axiom P : Prop` once `P` is declared. -/
theorem dup_refused : ¬ Admits ext pg {} fr (.axiomD `P 0 (.sort .zero) false (.succ .zero)) s1 :=
  fun ⟨⟨hfresh, _⟩, _⟩ => by rw [lookup_P1] at hfresh; cases hfresh

/-- **A universe parameter out of scope is refused**: `axiom Q : Sort u` with no universe
parameter. -/
theorem scope_refused :
    ¬ Admits ext pg {} fr (.axiomD `Q 0 (.sort (.param 0)) false (.succ (.param 0))) s0 :=
  fun ⟨⟨_, _, _, hscope⟩, _⟩ => by simp [Expr.LevelWF, VLevel.WF] at hscope

def natAxD : LeanDecl := .axiomD natName 0 (.sort (.succ .zero)) false (.succ (.succ .zero))
def sNat : Spec.Env × (Equation → Prop) := natAxD.install s0.1 s0.2

theorem hNat : OwnerHistory ext pg {} fr s0 sNat :=
  .step (.refl _) (.admit natAxD ⟨rfl, empty_policy_axiom _ (by
      simp [natName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]),
      fun h => by simp at h, trivial⟩
    (fun c hc => by
      simp only [natAxD, LeanDecl.claims, List.mem_singleton] at hc
      subst hc
      exact (accepted_iff envClosed_empty _).mpr (.sortDF trivial trivial (rfl))) (fun _ h => nomatch h))

/-- **An ill-typed value is refused**: `def two : Nat := 2` where `Nat` is an axiom, not the
Prelude's inductive type. -/
theorem illTyped_refused :
    ¬ Admits ext pg {} fr (.defD `two 0 (.const natName []) (.lit (.natVal 2)) .safe .zero) sNat :=
  fun ⟨_, acc, _⟩ => by
    have hc := ((owner_history_iff (ext := ext) (pg := pg) (fr := fr) _).mp hNat).envClosed_of_empty
    have h := (accepted_iff hc _).mp (acc ⟨0, .safe, [], .lit (.natVal 2), .lit (.natVal 2),
      .const natName []⟩ (by simp [LeanDecl.claims]))
    exact natLit_needs_prelude 2 _ h

/-- **An ill-typed value is refused for an opaque too**: `opaque two : Nat := 2` where `Nat` is an
axiom. -/
theorem illTypedOpaque_refused :
    ¬ Admits ext pg {} fr (.opaqueD `two 0 (.const natName []) (.lit (.natVal 2)) false .zero) sNat :=
  fun ⟨_, acc, _⟩ => by
    have hc := ((owner_history_iff (ext := ext) (pg := pg) (fr := fr) _).mp hNat).envClosed_of_empty
    have h := (accepted_iff hc _).mp (acc ⟨0, .safe, [], .lit (.natVal 2), .lit (.natVal 2),
      .const natName []⟩ (by simp [LeanDecl.claims]))
    exact natLit_needs_prelude 2 _ h

/-! ## Inductive blocks and the quotient, through the owner -/

theorem owner_admits_nat : OwnerStep ext pg {} fr s0 (Spec.natEnvI, Spec.natEqs) :=
  (OwnerStep.iff_typedDeclStep envClosed_empty _).mpr (Spec.admit_nat ext pg {})

theorem owner_admits_and : OwnerStep ext pg {} fr s0 (Spec.andEnv, Spec.andEqs) :=
  (OwnerStep.iff_typedDeclStep envClosed_empty _).mpr (Spec.admit_and ext pg {})

theorem owner_admits_eq : OwnerStep ext pg {} fr s0 (Spec.eqEnvI, Spec.eqEqs) :=
  (OwnerStep.iff_typedDeclStep envClosed_empty _).mpr (Spec.admit_eq ext pg {})

/-- **A structure after `Bool`**: the owner admits `Bool`, then `structure Pt where x : Bool`. -/
theorem owner_pt_history : OwnerHistory ext pg {} fr s0 (Spec.ptEnv, Spec.ptEqs) :=
  (owner_history_iff _).mpr (.step (.step (.refl _) (Spec.admit_bool ext pg {}))
    (Spec.admit_pt ext pg {}))

open Classical in
/-- **The structure's projections and eta appear**: once `Pt` is admitted, the table holds the
projection of its field, the projection's reduction and structure eta, read from its records. -/
theorem pt_rules_in_table {U : ℕ} {s : DefinitionSafety} (g : Bool) :
    extTable true pg Spec.ptEnv Spec.ptEqs U s (.proj `Pt 0 g) =
        some (projRule `Pt 0 0 0 (.forallE (.const `Bool []) (.const `Pt [])) 0 g) ∧
      extTable true pg Spec.ptEnv Spec.ptEqs U s (.projBeta `Pt 0) =
        some (projBetaRule `Pt `Pt.mk 0 1 0) ∧
      extTable true pg Spec.ptEnv Spec.ptEqs U s (.structEta `Pt) =
        some (structEtaRule `Pt `Pt.mk 0 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [extTable, projRuleOf, projBetaRuleOf, structEtaRuleOf, Spec.ptEnv_lookup_Pt,
      Spec.ptEnv_lookup_mk, Expr.LevelWF]

open Classical in
/-- **`Bool` has neither projections nor structure eta**: its record has two constructors. -/
theorem bool_no_struct_rules {U : ℕ} {s : DefinitionSafety} :
    extTable true pg Spec.boolEnv Spec.boolEqs U s (.structEta `Bool) = none ∧
      (∀ i g, extTable true pg Spec.boolEnv Spec.boolEqs U s (.proj `Bool i g) = none) ∧
      ∀ i, extTable true pg Spec.boolEnv Spec.boolEqs U s (.projBeta `Bool i) = none := by
  refine ⟨?_, fun i g => ?_, fun i => ?_⟩ <;>
    simp [extTable, projRuleOf, projBetaRuleOf, structEtaRuleOf, Spec.boolEnv_lookup_Bool]

open Classical in
/-- **The quotient's declaration, through the owner**: from the empty environment the owner admits
`Eq`; the rule of the quotient's computation is not in the table; the owner admits the quotient as
one declaration, and the rule is in the table, with or without the extensions. -/
theorem owner_quot_declaration {U : ℕ} {s : DefinitionSafety} {ext' : Bool} :
    OwnerHistory ext pg {} fr s0 (Spec.eqEnvI, Spec.eqEqs) ∧
      extTable ext' pg Spec.eqEnvI Spec.eqEqs U s (.extra quotEqn) = none ∧
      OwnerStep ext pg {} fr (Spec.eqEnvI, Spec.eqEqs) (Spec.QuotEnv.env, Spec.QuotEnv.eqs) ∧
      extTable ext' pg Spec.QuotEnv.env Spec.QuotEnv.eqs U s (.extra quotEqn) =
        some (eqnRule quotEqn.uvars quotEqn.lhs quotEqn.rhs quotEqn.type) := by
  have hist := Spec.QuotEnv.eqEnvI_history ext pg {}
  obtain ⟨hnot, step, -⟩ := quot_switch (ext := ext') (U := U) (safety := s) hist
    Spec.eqEnvI_installed Spec.QuotEnv.eqEnvI_quotInit
  exact ⟨(owner_history_iff _).mpr hist, hnot,
    (OwnerStep.iff_typedDeclStep hist.envClosed_of_empty _).mpr step,
    extTable_quotEqn_iff.mpr (Or.inr rfl)⟩

/-- **A duplicate block is refused**: `Bool` again, once `Bool` is declared. -/
theorem bool_dup_refused (csE csT : List Block.Claim) :
    ¬ Admits ext pg {} fr (.inductD false Spec.boolDecl csE csT) (Spec.boolEnv, Spec.boolEqs) :=
  fun ⟨⟨_, _, hfresh, _⟩, _⟩ => by
    have hmem : `Bool ∈ (blockInfos Spec.boolDecl false).map ConstInfo.name := by
      rw [Spec.twoCtor_names]; simp
    obtain ⟨ci, hci, hn⟩ := List.mem_map.mp hmem
    have h := hfresh ci hci
    rw [hn, Spec.boolEnv_lookup_Bool] at h
    cases h

/-- **The quotient is refused before `Eq`.** -/
theorem quot_before_eq_refused : ¬ Admits ext pg {} fr .quotD s0 :=
  fun ⟨⟨_, heq, _⟩, _⟩ => by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := heq
    cases h

/-- **A second quotient declaration is refused**: the step asks for the quotient uninitialized.
The kernel returns the environment unchanged; here that is the empty extension, which reaches the
same state (`Spec.QuotEnv.second_declaration`). -/
theorem quot_second_refused :
    ¬ Admits ext pg {} fr .quotD (Spec.QuotEnv.env, Spec.QuotEnv.eqs) :=
  fun ⟨⟨h, _⟩, _⟩ => by
    rw [(Spec.QuotEnv.second_declaration ext pg {}).1] at h
    cases h

/-! ## Blocks after definitions with no lean4lean erasure, and the forged `Bool` -/

/-- **`Bool` after a `let`, through the owner**: with the extensions, the owner admits
`def letType : Type := let x : Type := Prop; x`, then `Bool`, whose block check it sends as tier-0
claims in an environment that has no lean4lean erasure. -/
theorem owner_let_then_bool :
    OwnerHistory true pg {} fr s0
      ((blockInfos Spec.boolDecl false).foldl Spec.Env.extend Spec.letEnv,
        fun df => (fun _ => False) df ∨ df ∈ blockEqns Spec.boolDecl false) :=
  (owner_history_iff _).mpr (Spec.let_then_bool pg {})

/-- **`Bool` after a literal, through the owner**: with the extensions, the owner admits `Nat`,
`def zero : Nat := 0` by the literal `0`, then `Bool`, in an environment that has no lean4lean
erasure. -/
theorem owner_lit_then_bool :
    OwnerHistory true pg {} fr s0
      ((blockInfos Spec.boolDecl false).foldl Spec.Env.extend Spec.zeroEnv,
        fun df => Spec.natEqs df ∨ df ∈ blockEqns Spec.boolDecl false) :=
  (owner_history_iff _).mpr (Spec.lit_then_bool pg {})

/-- **A block after a projection, through the owner**: with the extensions, the owner admits
`Bool`, `Pt`, `def ptx : Pt → Bool := fun p => p.1`, then `inductive Two | a | b`, in an
environment that has no lean4lean erasure. -/
theorem owner_proj_then_block :
    OwnerHistory true pg {} fr s0
      ((blockInfos (Spec.twoCtorDecl `Two `Two.a `Two.b) false).foldl Spec.Env.extend Spec.ptxEnv,
        fun df => Spec.ptEqs df ∨ df ∈ blockEqns (Spec.twoCtorDecl `Two `Two.a `Two.b) false) :=
  (owner_history_iff _).mpr (Spec.proj_then_block pg {})

/-- **The forged record of `Bool` is refused by the owner**: no owner history from the empty
environment reaches it, whatever the equations. -/
theorem owner_forged_bool_refused (policy : AxiomPolicy) (eqs : Equation → Prop) :
    ¬ OwnerHistory ext pg policy fr s0 (Spec.forgedBoolEnv, eqs) :=
  fun h => Spec.forged_bool_refused eqs ((owner_history_iff _).mp h)

end Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner.Controls
