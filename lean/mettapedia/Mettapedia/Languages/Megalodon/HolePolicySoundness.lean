module

public import Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
public import Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
public import Mettapedia.Languages.Megalodon.AbyGradedCheck

/-!
# Soundness of Language-Neutral Hole-Ledger Policies and Megalodon `aby` Hole Reasons

This module formalizes the hole-policy layer above `RuleModuleHoleSoundness.KernelSystem`
(mirroring CeTTa's language-neutral `native/rule_module/rc_hole_ledger.{h,c}` and
Megalodon's host policy flags `--strict-aby` and `--forbid-holes`):

1. **Language-neutral tagged holes (`TaggedHole K Reason`, `eraseReasons`, `HolePolicy`)**:
   - Parametric over any `K : KernelSystem` and any host-supplied `Reason : Type`,
     keeping the shared hole-ledger theory completely language-neutral.
   - **Reason erasure (`reason_erasure_derives`, `tagged_discharge_acyclic_chain`,
     `tagged_fill_head_upgrade`)**: hole provenance metadata does not affect kernel
     derivability or hole discharge; filling any hole depends solely on proving its
     closed statement in the kernel, upgrading all dependents with zero rechecks.
   - **Strict empty-hole policy (`forbidAll_derives_base`)**: any theorem checked under
     a policy forbidding all holes holds directly in the base theory `T`.
2. **Megalodon host reason tags (`MgHoleReason`) & policy modes**:
   - Exact five host reason tags: `admit`, `aby`, `abyExhaustedSteps`,
     `abyExhaustedDepth`, `abyError` (plus `MgHoleReason.ofAbyOutcome` mapping
     `AbyBoundary` / `AbyIncomplete` from `AbyGradedCheck`).
   - Three explicit modes: `recordHolesPolicy` (default), `strictAbyPolicy` (`--strict-aby`),
     and `forbidHolesPolicy` (`--forbid-holes`).
   - Instantiated on `megalodonKernelSystem`: `megalodon_forbidHoles_sound`,
     `megalodon_tagged_discharge_sound`, and `strictAby_only_admit`.
3. **Positive and negative examples + axiom audit**.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.HolePolicySoundness

open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.AbyGradedCheck

/-! ## Section 1: Kernel-Agnostic Tagged Hole Policies (Language-Neutral) -/

/-- A typed hole hypothesis annotated with host-supplied provenance `reason : Reason`
(mirroring `RcHoleView.kind` in `rc_hole_ledger.h`, which carries zero language-specific logic). -/
structure TaggedHole (K : KernelSystem) (Reason : Type) where
  name : K.Name
  stmt : K.Stmt
  reason : Reason

/-- Erase host-supplied reason tags to obtain the kernel-level hole hypothesis list. -/
def eraseReasons {K : KernelSystem} {Reason : Type}
    (H : List (TaggedHole K Reason)) : List (K.Name × K.Stmt) :=
  H.map fun h => (h.name, h.stmt)

@[simp] theorem eraseReasons_nil (K : KernelSystem) (Reason : Type) :
    eraseReasons (K := K) (Reason := Reason) [] = [] := rfl

@[simp] theorem eraseReasons_cons {K : KernelSystem} {Reason : Type}
    (h : TaggedHole K Reason) (rest : List (TaggedHole K Reason)) :
    eraseReasons (h :: rest) = (h.name, h.stmt) :: eraseReasons rest := rfl

/-- A host hole-admission policy deciding which hole reasons are permitted. -/
abbrev HolePolicy (Reason : Type) := Reason → Bool

/-- Every hole in `H` is permitted by `pol`. -/
def policyAdmits {K : KernelSystem} {Reason : Type}
    (pol : HolePolicy Reason) (H : List (TaggedHole K Reason)) : Prop :=
  ∀ h ∈ H, pol h.reason = true

/-- The policy that forbids all hole introductions (`--forbid-holes`). -/
def forbidAllPolicy (Reason : Type) : HolePolicy Reason := fun _ => false

/-- The policy that permits recording any well-typed hole (default mode). -/
def recordAllPolicy (Reason : Type) : HolePolicy Reason := fun _ => true

/-- **Empty-hole characterization:** `forbidAllPolicy` admits `H` iff `H = []`. -/
theorem forbidAll_iff_nil {K : KernelSystem} {Reason : Type}
    (H : List (TaggedHole K Reason)) :
    policyAdmits (forbidAllPolicy Reason) H ↔ H = [] := by
  constructor
  · intro hadm
    cases H with
    | nil => rfl
    | cons h rest =>
      have := hadm h (List.mem_cons_self ..)
      simp [forbidAllPolicy] at this
  · rintro rfl h hmem
    cases hmem

/-- **Strict-forbid soundness (`forbidAll_derives_base`):**
Any proposition checked relative to tagged holes `H` admitted by `forbidAllPolicy`
is derivable directly in the base theory `T` with zero open holes. -/
theorem forbidAll_derives_base (K : KernelSystem) {Reason : Type} {T : K.Theory}
    {H : List (TaggedHole K Reason)} {P : K.Stmt}
    (hRel : K.Derives (RelativeDerivationSound.addHoles K T (eraseReasons H)) P)
    (hPol : policyAdmits (forbidAllPolicy Reason) H) :
    K.Derives T P := by
  have hnil : H = [] := (forbidAll_iff_nil H).mp hPol
  subst hnil
  exact hRel

/-- **Reason erasure (`reason_erasure_derives`):**
Relabeling or erasing hole provenance tags leaves the extended kernel theory and
derivability strictly invariant. -/
theorem reason_erasure_derives (K : KernelSystem) {R₁ R₂ : Type} {T : K.Theory}
    {H₁ : List (TaggedHole K R₁)} {H₂ : List (TaggedHole K R₂)} {P : K.Stmt}
    (hEq : eraseReasons H₁ = eraseReasons H₂) :
    K.Derives (RelativeDerivationSound.addHoles K T (eraseReasons H₁)) P ↔
      K.Derives (RelativeDerivationSound.addHoles K T (eraseReasons H₂)) P := by
  rw [hEq]

/-- **Tagged acyclic fill-chain discharge (`tagged_discharge_acyclic_chain`):**
Discharging all tagged holes in `H` via an `AcyclicFillChain` upgrades `P` to base-theory
derivability `K.Derives T P` with zero rechecks, regardless of each hole's `Reason` tag. -/
theorem tagged_discharge_acyclic_chain (K : KernelSystem) {Reason : Type} {T : K.Theory}
    {H : List (TaggedHole K Reason)} {P : K.Stmt}
    (hRel : K.Derives (RelativeDerivationSound.addHoles K T (eraseReasons H)) P)
    (hChain : RelativeDerivationSound.AcyclicFillChain K T (eraseReasons H)) :
    K.Derives T P :=
  RelativeDerivationSound.discharge_acyclic_chain K hRel hChain

/-- **Tagged single-hole upgrade (`tagged_fill_head_upgrade`):**
Filling the head tagged hole `h` discharges it regardless of `h.reason`, upgrading `P`
to rest only on `rest` with zero rechecks. -/
theorem tagged_fill_head_upgrade (K : KernelSystem) {Reason : Type} {T : K.Theory}
    {h : TaggedHole K Reason} {rest : List (TaggedHole K Reason)} {P : K.Stmt}
    (hRel : K.Derives (RelativeDerivationSound.addHoles K T (eraseReasons (h :: rest))) P)
    (hFill : K.Derives (RelativeDerivationSound.addHoles K T (eraseReasons rest)) h.stmt) :
    K.Derives (RelativeDerivationSound.addHoles K T (eraseReasons rest)) P :=
  RelativeDerivationSound.fill_head_upgrade K hRel hFill

/-! ## Section 2: Concrete Megalodon Host Hole Reasons & Policy Instantiation -/

/-- Megalodon's five host-supplied hole provenance tags (matching `mg_proof.c` and `mg_library.c`):
- `admit`: `"admit"` (`admit.` / `Admitted.`)
- `aby`: `"aby"` (`aby` with `--prove-aby` disabled)
- `abyExhaustedSteps`: `"aby-exhausted-steps"`
- `abyExhaustedDepth`: `"aby-exhausted-depth"`
- `abyError`: `"aby-error"` -/
inductive MgHoleReason where
  | admit
  | aby
  | abyExhaustedSteps
  | abyExhaustedDepth
  | abyError
  deriving DecidableEq, Repr

/-- Exact predicate classifying Megalodon's `aby`-family hole tags (matching `mg_library.c`). -/
def MgHoleReason.isAby : MgHoleReason → Bool
  | .admit => false
  | .aby => true
  | .abyExhaustedSteps => true
  | .abyExhaustedDepth => true
  | .abyError => true

/-- Map an `AbyBoundary` from `AbyGradedCheck` to its Megalodon hole reason tag. -/
def MgHoleReason.ofBoundary : AbyBoundary → MgHoleReason
  | .disabled => .aby

/-- Map an `AbyIncomplete` receipt from `AbyGradedCheck` to its Megalodon hole reason tag. -/
def MgHoleReason.ofIncomplete : AbyIncomplete → MgHoleReason
  | .exhaustedSteps => .abyExhaustedSteps
  | .exhaustedDepth => .abyExhaustedDepth
  | .error => .abyError

/-- Every non-established `aby` reason maps to an `aby`-family hole tag. -/
theorem ofBoundary_isAby (b : AbyBoundary) : (MgHoleReason.ofBoundary b).isAby = true := by
  cases b; rfl

theorem ofIncomplete_isAby (inc : AbyIncomplete) : (MgHoleReason.ofIncomplete inc).isAby = true := by
  cases inc <;> rfl

/-- Megalodon `--strict-aby` policy: forbids all `aby`-family holes while permitting `admit`. -/
def strictAbyPolicy : HolePolicy MgHoleReason := fun r => !r.isAby

/-- Megalodon `--forbid-holes` policy: forbids every hole reason (`admit` and all `aby` variants). -/
def forbidHolesPolicy : HolePolicy MgHoleReason := forbidAllPolicy MgHoleReason

/-- Default Megalodon hole-recording policy: permits any kernel-typed hole hypothesis. -/
def recordHolesPolicy : HolePolicy MgHoleReason := recordAllPolicy MgHoleReason

/-- **Strict-`aby` characterization (`strictAby_only_admit`):**
Under `--strict-aby`, every open hole in an accepted document has reason `.admit`
(zero `aby`, `aby-exhausted-steps`, `aby-exhausted-depth`, or `aby-error` holes). -/
theorem strictAby_only_admit {K : KernelSystem} {H : List (TaggedHole K MgHoleReason)}
    (hPol : policyAdmits strictAbyPolicy H) :
    ∀ h ∈ H, h.reason = .admit := by
  intro h hmem
  have hp := hPol h hmem
  cases hr : h.reason <;> simp [strictAbyPolicy, MgHoleReason.isAby, hr] at hp ⊢

/-- **`--forbid-holes` soundness on `MegalodonKernel.module` (`megalodon_forbidHoles_sound`):**
Any theorem accepted by `ThmCheckLazy` under `forbidHolesPolicy` is unconditionally
derivable (`MegDerives env kt P`) in the base theory `kt` with zero open holes. -/
theorem megalodon_forbidHoles_sound {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {kt : KnownTrie} (hkt : WellFormedKnowns env kt)
    {H : List (TaggedHole (megalodonKernelSystem env henv hacyc) MgHoleReason)}
    {P : Tm} {e : Pf}
    (hlazy : ThmCheckLazy env
      (RelativeDerivationSound.addHoles (megalodonKernelSystem env henv hacyc)
        ⟨kt, hkt⟩ (eraseReasons H)).1 P e)
    (hPol : policyAdmits forbidHolesPolicy H) :
    MegDerives env kt P := by
  have hnil : H = [] := (forbidAll_iff_nil H).mp hPol
  subst hnil
  exact ⟨e, thmCheckLazy_refines_thmCheck henv hkt hacyc hlazy⟩

/-- **Tagged acyclic discharge on `MegalodonKernel.module` (`megalodon_tagged_discharge_sound`):**
Any theorem checked once by `ThmCheckLazy` relative to tagged holes `H` (whether opened by
`admit`, `aby`, `aby-exhausted-steps`, `aby-exhausted-depth`, or `aby-error`) is upgraded
to `MegDerives env kt P` in the base theory `kt` by any `AcyclicFillChain`, with zero rechecks. -/
theorem megalodon_tagged_discharge_sound {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {kt : KnownTrie} (hkt : WellFormedKnowns env kt)
    {H : List (TaggedHole (megalodonKernelSystem env henv hacyc) MgHoleReason)}
    {P : Tm} {e : Pf}
    (hlazy : ThmCheckLazy env
      (RelativeDerivationSound.addHoles (megalodonKernelSystem env henv hacyc)
        ⟨kt, hkt⟩ (eraseReasons H)).1 P e)
    (hChain : RelativeDerivationSound.AcyclicFillChain (megalodonKernelSystem env henv hacyc)
      ⟨kt, hkt⟩ (eraseReasons H)) :
    MegDerives env kt P :=
  megalodon_relative_derivation_sound henv hacyc hkt hlazy hChain

/-- **Closed `--forbid-holes` soundness over reachable theories (`reachable_forbidHoles_sound`):**
With zero undischarged `WellTypedEnv`, `WellFormedKnowns`, or `RankedAcyclic` premises, any
theorem accepted by `ThmCheckLazy` under `forbidHolesPolicy` in a reachable theory is
derivable directly in the base theory `(T.te, T.kt)`. -/
theorem reachable_forbidHoles_sound {ps : Prims} {rs : Names} {T : IdxThy}
    (hprims : PrimsClosed ps) (hreach : ReachableThy ps rs T)
    {H : List (TaggedHole
      (megalodonKernelSystem T.te
        (reachableThy_invariants hprims hreach).wellTyped
        (reachableThy_invariants hprims hreach).acyclic) MgHoleReason)}
    {P : Tm} {e : Pf}
    (hlazy : ThmCheckLazy T.te
      (RelativeDerivationSound.addHoles
        (megalodonKernelSystem T.te
          (reachableThy_invariants hprims hreach).wellTyped
          (reachableThy_invariants hprims hreach).acyclic)
        ⟨T.kt, (reachableThy_invariants hprims hreach).knownsWF⟩ (eraseReasons H)).1 P e)
    (hPol : policyAdmits forbidHolesPolicy H) :
    MegDerives T.te T.kt P :=
  let hinv := reachableThy_invariants hprims hreach
  megalodon_forbidHoles_sound hinv.wellTyped hinv.acyclic hinv.knownsWF hlazy hPol

/-- **Closed tagged acyclic fill-chain discharge over reachable theories (`reachable_tagged_discharge_sound`):**
With zero undischarged `WellTypedEnv`, `WellFormedKnowns`, or `RankedAcyclic` premises, any
theorem checked once by `ThmCheckLazy` relative to tagged holes `H` in a reachable theory
upgrades to `MegDerives T.te T.kt P` under any `AcyclicFillChain`, with zero rechecks. -/
theorem reachable_tagged_discharge_sound {ps : Prims} {rs : Names} {T : IdxThy}
    (hprims : PrimsClosed ps) (hreach : ReachableThy ps rs T)
    {H : List (TaggedHole
      (megalodonKernelSystem T.te
        (reachableThy_invariants hprims hreach).wellTyped
        (reachableThy_invariants hprims hreach).acyclic) MgHoleReason)}
    {P : Tm} {e : Pf}
    (hlazy : ThmCheckLazy T.te
      (RelativeDerivationSound.addHoles
        (megalodonKernelSystem T.te
          (reachableThy_invariants hprims hreach).wellTyped
          (reachableThy_invariants hprims hreach).acyclic)
        ⟨T.kt, (reachableThy_invariants hprims hreach).knownsWF⟩ (eraseReasons H)).1 P e)
    (hChain : RelativeDerivationSound.AcyclicFillChain
      (megalodonKernelSystem T.te
        (reachableThy_invariants hprims hreach).wellTyped
        (reachableThy_invariants hprims hreach).acyclic)
      ⟨T.kt, (reachableThy_invariants hprims hreach).knownsWF⟩ (eraseReasons H)) :
    MegDerives T.te T.kt P :=
  let hinv := reachableThy_invariants hprims hreach
  megalodon_tagged_discharge_sound hinv.wellTyped hinv.acyclic hinv.knownsWF hlazy hChain

/-! ## Section 3: Positive and Negative Examples + Axiom Audit -/

namespace Examples

private def exHole : Name := .o .nil
private def exProp : Name := .i .nil

/-- Positive example 1: `strictAbyPolicy` accepts `admit` and rejects every `aby`-family reason. -/
example :
    strictAbyPolicy .admit = true ∧
    strictAbyPolicy .aby = false ∧
    strictAbyPolicy .abyExhaustedSteps = false ∧
    strictAbyPolicy .abyExhaustedDepth = false ∧
    strictAbyPolicy .abyError = false := by
  decide

/-- Positive example 2: discharging an `abyExhaustedDepth` hole upgrades a dependent
Megalodon theorem (`p → p`) to `MegDerives env .nil (p → p)` with zero rechecks. -/
example :
    let tt := ttPutFn .nil exProp (.param .prop) .z
    let env : TermEnv := { ps := .nil, tt := tt }
    let p : Tm := .named exProp
    let stmt : Tm := .imp p p
    MegDerives env .nil stmt := by
  intro tt env p stmt
  have hgetP : ttGetFn tt exProp = .param .prop := ttGetFn_ttPutFn_eq .nil exProp (.param .prop) .z
  have hp : TmInferEnv env .z .nil p .prop := .named (ttGet_iff.mpr hgetP.symm) .param
  have hstmt : TmIsPropEnv env .z .nil stmt := .imp (.imp hp hp)
  have henv : WellTypedEnv env :=
    { prims_closed := fun i a h => by cases i <;> simp [env, primsNthFn] at h
      params_closed := fun n a h => by
        by_cases hn : n = exProp
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h; exact ⟨rfl, rfl⟩
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
      defs_ok := fun n a b h => by
        by_cases hn : n = exProp
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h }
  have hacyc : RankedAcyclic env.tt := fun n rk a b h => by
    by_cases hn : n = exProp
    · subst hn; rw [ttGetRankedFn_ttPutFn_eq] at h; cases h
    · rw [ttGetRankedFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
  have hkt : WellFormedKnowns env .nil := fun _ _ h => by cases h
  let K := megalodonKernelSystem env henv hacyc
  let th : TaggedHole K MgHoleReason := ⟨exHole, ⟨stmt, ⟨rfl, hstmt⟩⟩, .abyExhaustedDepth⟩
  have hgetH : KtGet (RelativeDerivationSound.addHoles K ⟨.nil, hkt⟩ (eraseReasons [th])).1
      exHole (.known stmt) := by
    exact ktGet_ktPut_eq (ktPut_iff.mpr rfl)
  have hlazy_rel : ThmCheckLazy env
      (RelativeDerivationSound.addHoles K ⟨.nil, hkt⟩ (eraseReasons [th])).1 stmt (.known exHole) :=
    ⟨rfl, rfl, hstmt, stmt, .known hgetH, .mk (tmEq_iff.mpr rfl) .eq⟩
  have hfill_lazy : ThmCheckLazy env .nil stmt (.proofLam p (.hyp .z)) :=
    ⟨rfl, rfl, hstmt, stmt, .proofLam hp (.hyp .z), .mk (tmEq_iff.mpr rfl) .eq⟩
  have hfill_der : K.Derives ⟨.nil, hkt⟩ ⟨stmt, ⟨rfl, hstmt⟩⟩ :=
    ⟨.proofLam p (.hyp .z), thmCheckLazy_refines_thmCheck henv hkt hacyc hfill_lazy⟩
  have hchain : RelativeDerivationSound.AcyclicFillChain K ⟨.nil, hkt⟩ (eraseReasons [th]) :=
    .cons hfill_der .nil
  exact megalodon_tagged_discharge_sound henv hacyc hkt hlazy_rel hchain

/-- Negative example 1: `forbidHolesPolicy` refuses any document with even a single open hole
(whether `admit` or `abyExhaustedSteps`). -/
example (K : KernelSystem) (n : K.Name) (s : K.Stmt) (r : MgHoleReason) :
    ¬ policyAdmits forbidHolesPolicy [⟨n, s, r⟩] := by
  intro hadm
  have hnil := (forbidAll_iff_nil [⟨n, s, r⟩]).mp hadm
  cases hnil

/-- Negative example 2: `strictAbyPolicy` refuses a document containing an `abyExhaustedSteps` hole. -/
example (K : KernelSystem) (n : K.Name) (s : K.Stmt) :
    ¬ policyAdmits strictAbyPolicy [⟨n, s, .abyExhaustedSteps⟩] := by
  intro hadm
  have h := strictAby_only_admit hadm ⟨n, s, .abyExhaustedSteps⟩ (List.mem_cons_self ..)
  cases h

end Examples

/-! ## Axiom audit -/

#print axioms forbidAll_iff_nil
#print axioms forbidAll_derives_base
#print axioms reason_erasure_derives
#print axioms tagged_discharge_acyclic_chain
#print axioms tagged_fill_head_upgrade
#print axioms strictAby_only_admit
#print axioms megalodon_forbidHoles_sound
#print axioms megalodon_tagged_discharge_sound
#print axioms reachable_forbidHoles_sound
#print axioms reachable_tagged_discharge_sound

end Mettapedia.Languages.Megalodon.HolePolicySoundness
