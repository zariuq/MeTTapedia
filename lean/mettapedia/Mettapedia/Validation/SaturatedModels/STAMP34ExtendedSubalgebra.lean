module

public import Mettapedia.Logic.SaturatedModels.OrderedDirectVerifier
public import Mettapedia.Logic.SaturatedModels.STAMP210KernelSummary

/-!
# Complete 34 / 34 Lean 4 Kernel Verification of Extended-Signature Subalgebra Infinitude

Separates the cardinality of an extended-signature model from the cardinality of its
**`Σ₀`-generated subalgebra** (`OrigGeneratedCarrier inc M`):

1. **All 31 extended-ray cases without finite models**: linked directly to
   `STAMP210KernelSummary.all210_no_finite_models` and
   `OrderedReflected.origSubalgebra_infinite_of_no_finite_model`, proving that for EVERY
   extended-signature model `M` of any of these 31 problems, its `Σ₀`-generated subalgebra
   is necessarily infinite.
2. **All 3 remaining extended-ray cases (`2700_2035`, `907_1426`, `907_614`)**: each admits
   a 21-element finite countermodel (certified in `STAMP94FiniteTables`), so finite
   obstruction does NOT apply. Instead, we prove directly in Lean 4's kernel (pure `decide`,
   zero `native_decide`, zero `sorry`) BOTH full ordered-completion model recovery
   (`verifyOrderedModelDirect_sound`) AND **Σ₀-definability of the entire pumping ray**
   (`origSubalgebra_infinite_of_sigma0_ray`), proving `Infinite ↥(OrigGeneratedCarrier ...)`!
3. **Mandatory separation & negative controls**: retains `ExtendedFiniteSubalgebraControl`
   (infinite extended model with 2-element `Σ₀`-subalgebra) and verifies kernel refusal of
   false `Σ₀`-definitions (e.g. claiming `a = sF2`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Mettapedia.Validation.SaturatedModels.STAMP34ExtendedSubalgebra

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.OrderedCompletion
open Mettapedia.Logic.SaturatedModels.OrderedReflected
open Mettapedia.Logic.SaturatedModels.OrderedDirect
open Mettapedia.Languages.MeTTa.Relay.ClauseArticle
open Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel
open Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch1
open Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch2
open Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch3
open Mettapedia.Logic.SaturatedModels.STAMP210KernelSummary

/-! ## Part 1: All 31 Extended-Ray Cases via Finite Obstruction (`origSubalgebra_infinite_of_no_finite_model`) -/

def ext31Entries : List (Mettapedia.Languages.MeTTa.Relay.ClauseArticle.Alphabet × Mettapedia.Languages.MeTTa.Relay.ClauseArticle.Inputs × List FiniteObstructionKernel.FiniteStep) := [
  entry_1113_2441,
  entry_1113_2534,
  entry_118_4435,
  entry_1441_4065,
  entry_1523_2035,
  entry_1681_3862,
  entry_1701_1020,
  entry_1701_1832,
  entry_1701_3862,
  entry_1701_8,
  entry_1833_3456,
  entry_1839_1629,
  entry_1839_23,
  entry_1839_3050,
  entry_2037_3253,
  entry_2132_1426,
  entry_2338_4435,
  entry_2647_3456,
  entry_2744_1223,
  entry_2856_2644,
  entry_2856_307,
  entry_2856_3253,
  entry_2940_1223,
  entry_2940_2238,
  entry_3161_1426,
  entry_3161_411,
  entry_481_2035,
  entry_481_3050,
  entry_713_1426,
  entry_883_2238,
  entry_906_3862
]

theorem ext31_length : ext31Entries.length = 31 := rfl

/-- Every one of the 31 extended-ray cases has a kernel-verified finite obstruction in `all210`,
    and hence for EVERY purely-equational extended-signature model `M` of its decoded problem,
    the `Σ₀`-generated subalgebra `OrigGeneratedCarrier inc M` is NECESSARILY INFINITE! -/
theorem ext31_origSubalgebra_infinite :
    ∀ e ∈ ext31Entries, ∃ problem, decode e.1 e.2.1 = some problem ∧
      ∀ {σ' : LPSignature} (inc : SigInclusion (sig e.1) σ')
        (M : Type) [S' : (language σ').Structure M],
        GroundTerm (sig e.1) →
        (∀ cl ∈ problem, ∀ l ∈ cl, match l with | .pos (.inr _) | .neg (.inr _) => True | _ => False) →
        @Models (sig e.1) problem M (inc.reductStructure M) →
        Infinite ↥(@OrigGeneratedCarrier (sig e.1) σ' inc M S') := by
  intro e he
  have hmem : e ∈ all210 := by
    simp only [ext31Entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [all210, STAMP210KernelBatch1.batch1, STAMP210KernelBatch2.batch2, STAMP210KernelBatch3.batch3]
  obtain ⟨problem, hdec, hnoFin⟩ := all210_no_finite_models e hmem
  refine ⟨problem, hdec, fun inc M _ g₀ hEqOnly hmod => ?_⟩
  exact origSubalgebra_infinite_of_no_finite_model inc M g₀ problem
    (fun cl hcl l hl => by
      have h := hEqOnly cl hcl l hl
      cases l with
      | pos t => cases t <;> exact h
      | neg t => cases t <;> exact h)
    hmod (fun D _ _ s => hnoFin D s)

/-! ## Part 2: All 3 Remaining Extended-Ray Cases (`2700_2035`, `907_1426`, `907_614`) via Σ₀-Definable Pumping Ray -/

namespace Case_2700_2035

abbrev sig0 : LPSignature.{0, 0, 0, 0} := DynSig 1 1 (fun _ => 2)
abbrev arExt : Fin 3 → ℕ := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2
abbrev sigExt : LPSignature.{0, 0, 0, 0} := DynSig 4 3 arExt

def inc : SigInclusion sig0 sigExt where
  mapConst := fun _ => ⟨0, by decide⟩
  mapFunc := fun _ => ⟨0, by decide⟩
  mapFunc_arity := fun f => by fin_cases f; rfl
  mapVar := id

def precFn : SymId sigExt → ℕ
  | .inl ⟨0, _⟩ => 1
  | .inl ⟨1, _⟩ => 0
  | .inl ⟨2, _⟩ => 2
  | .inl ⟨3, _⟩ => 3
  | .inr ⟨0, _⟩ => 5
  | .inr ⟨1, _⟩ => 4
  | .inr ⟨2, _⟩ => 6

theorem precFn_inj : checkPrecInj precFn = true := by decide

def lpoSpec : LPOSpec sigExt where
  prec := precFn
  prec_inj := checkPrecInj_sound precFn_inj

def cMin : Fin 4 := ⟨1, by decide⟩
theorem cMin_ok : checkMinConstLPO lpoSpec cMin = true := by decide

def E₀ : List (Equation sig0) := [⟨Term.var 0, Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0], Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1]], Term.var 1]⟩]
def D₀ : List (GroundTerm sig0 × GroundTerm sig0) := [(GroundTerm.const ⟨0, by decide⟩, GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.const ⟨0, by decide⟩], GroundTerm.const ⟨0, by decide⟩], GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.const ⟨0, by decide⟩]])]
def E : List (Equation sigExt) := [
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.var 0], Term.var 1⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨2, by decide⟩], Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨2, by decide⟩], Term.const ⟨3, by decide⟩]⟩,
  ⟨Term.app ⟨2, by decide⟩ ![Term.var 0, Term.var 1], Term.var 1⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨0, by decide⟩], Term.const ⟨2, by decide⟩⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨1, by decide⟩]], Term.app ⟨1, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨0, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.var 0, Term.app ⟨0, by decide⟩ ![Term.var 1, Term.app ⟨1, by decide⟩ ![Term.var 1, Term.var 0]]], Term.app ⟨1, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 1, Term.var 0], Term.var 1]⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨0, by decide⟩], Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨1, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨0, by decide⟩], Term.const ⟨1, by decide⟩⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.const ⟨1, by decide⟩], Term.const ⟨3, by decide⟩⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨3, by decide⟩, Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨2, by decide⟩]], Term.app ⟨1, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.const ⟨1, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨1, by decide⟩ ![Term.var 1, Term.var 0]], Term.app ⟨1, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0]]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨1, by decide⟩], Term.const ⟨2, by decide⟩], Term.app ⟨1, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨1, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0]], Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.var 0, Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]], Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 0, Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]], Term.var 1]⟩
]

def c0 : GroundTerm sigExt := .const ⟨2, by decide⟩
def pf0 : Fin 1 := ⟨0, by decide⟩
def sibs : Fin (sigExt.functionArity (inc.mapFunc pf0)) → GroundTerm sigExt := ![c0, c0]
def pos : Fin (sigExt.functionArity (inc.mapFunc pf0)) := ⟨1, by decide⟩
def g0 : GroundTerm sig0 := GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.const ⟨0, by decide⟩], GroundTerm.const ⟨0, by decide⟩]

set_option maxHeartbeats 4000000 in
theorem direct_model_ok :
    verifyOrderedModelDirect inc natDisjointVarSplit E
      (lpoGroundGtBool lpoSpec) (lpoGtBool lpoSpec) cMin E₀ D₀ 120 = true := by decide +kernel

theorem pumping_ray_ok :
    checkPumpingRayMin E (lpoGroundGtBool lpoSpec) (lpoGtBool lpoSpec) cMin c0 (inc.mapFunc pf0) sibs pos = true := by decide

theorem sigma0_ray_def_ok :
    checkSigma0RayDef inc E (lpoGroundGtBool lpoSpec) cMin 120 c0 pf0 sibs pos g0 ![g0, g0] = true := by decide

/-- Negative control: claiming `a` itself defines `sF2` MUST be refused! -/
theorem negControl_wrong_sigma0_def_refused :
    checkSigma0RayDef inc E (lpoGroundGtBool lpoSpec) cMin 120 c0 pf0 sibs pos (.const ⟨0, by decide⟩) ![.const ⟨0, by decide⟩, .const ⟨0, by decide⟩] = false := by decide

/-- Full end-to-end Lean kernel theorem for `2700_2035`:
    `TermModel E` is ground-confluent, models the original STAMP problem `2700_2035`, AND its
    **`Σ₀`-generated subalgebra** `OrigGeneratedCarrier inc (TermModel E)` is **INFINITE**! -/
theorem infinite_origSubalgebra_model :
    let _ := termModelEqStructure {e | e ∈ E}
    let _ := inc.reductStructure (TermModel {e | e ∈ E})
    Confluent (GroundOrderedStep {e | e ∈ E} lpoSpec.toTotalGroundOrder) ∧
    Models (E₀.map (fun eq => [Lit.pos (.inr (eq.left, eq.right))]) ++
            D₀.map (fun d => [Lit.neg (.inr (d.1.toTerm, d.2.toTerm))]))
      (TermModel {e | e ∈ E}) ∧
    Infinite ↥(@OrigGeneratedCarrier sig0 sigExt inc (TermModel {e | e ∈ E}) (termModelEqStructure {e | e ∈ E})) := by
  have hmain := verifyOrderedModelDirect_sound inc Function.injective_id natDisjointVarSplit E
    lpoSpec.toReductionOrder
    (fun u v => lpoGroundGtBool_iff lpoSpec u v)
    (fun s t h γ => lpoGt_ground_subst lpoSpec (lpoGtBool_sound lpoSpec s h) γ)
    (checkMinConstLPO_sound lpoSpec cMin cMin_ok)
    E₀ D₀ 120 direct_model_ok
  have hinf := origSubalgebra_infinite_of_sigma0_ray inc
    (O := lpoSpec.toReductionOrder)
    (fun u v => lpoGroundGtBool_iff lpoSpec u v)
    (fun s t h γ => lpoGt_ground_subst lpoSpec (lpoGtBool_sound lpoSpec s h) γ)
    (checkMinConstLPO_sound lpoSpec cMin cMin_ok)
    hmain.1 pumping_ray_ok sigma0_ray_def_ok
  exact ⟨hmain.1, hmain.2.2, hinf⟩

end Case_2700_2035

namespace Case_907_1426

abbrev sig0 : LPSignature.{0, 0, 0, 0} := DynSig 1 1 (fun _ => 2)
abbrev arExt : Fin 3 → ℕ := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2
abbrev sigExt : LPSignature.{0, 0, 0, 0} := DynSig 4 3 arExt

def inc : SigInclusion sig0 sigExt where
  mapConst := fun _ => ⟨0, by decide⟩
  mapFunc := fun _ => ⟨0, by decide⟩
  mapFunc_arity := fun f => by fin_cases f; rfl
  mapVar := id

def precFn : SymId sigExt → ℕ
  | .inl ⟨0, _⟩ => 1
  | .inl ⟨1, _⟩ => 0
  | .inl ⟨2, _⟩ => 2
  | .inl ⟨3, _⟩ => 3
  | .inr ⟨0, _⟩ => 5
  | .inr ⟨1, _⟩ => 4
  | .inr ⟨2, _⟩ => 6

theorem precFn_inj : checkPrecInj precFn = true := by decide

def lpoSpec : LPOSpec sigExt where
  prec := precFn
  prec_inj := checkPrecInj_sound precFn_inj

def cMin : Fin 4 := ⟨1, by decide⟩
theorem cMin_ok : checkMinConstLPO lpoSpec cMin = true := by decide

def E₀ : List (Equation sig0) := [⟨Term.var 0, Term.app ⟨0, by decide⟩ ![Term.var 1, Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0], Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1]]]⟩]
def D₀ : List (GroundTerm sig0 × GroundTerm sig0) := [(GroundTerm.const ⟨0, by decide⟩, GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.const ⟨0, by decide⟩], GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.const ⟨0, by decide⟩]]])]
def E : List (Equation sigExt) := [
  ⟨Term.app ⟨0, by decide⟩ ![Term.var 0, Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]], Term.var 1⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.const ⟨1, by decide⟩], Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.const ⟨1, by decide⟩], Term.const ⟨3, by decide⟩]⟩,
  ⟨Term.app ⟨2, by decide⟩ ![Term.var 0, Term.var 1], Term.var 1⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨1, by decide⟩], Term.const ⟨2, by decide⟩⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨1, by decide⟩], Term.app ⟨0, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨0, by decide⟩]]⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.var 0, Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]], Term.app ⟨0, by decide⟩ ![Term.var 1, Term.app ⟨0, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.var 0]]⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨0, by decide⟩], Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨1, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨0, by decide⟩], Term.const ⟨1, by decide⟩⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨2, by decide⟩], Term.const ⟨3, by decide⟩⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨3, by decide⟩, Term.app ⟨0, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.const ⟨1, by decide⟩]], Term.app ⟨1, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨2, by decide⟩]⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0]], Term.app ⟨0, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨1, by decide⟩ ![Term.var 1, Term.var 0]]⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨0, by decide⟩], Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨0, by decide⟩], Term.const ⟨2, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0]], Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.var 0], Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.var 0], Term.var 1]⟩
]

def c0 : GroundTerm sigExt := .const ⟨2, by decide⟩
def pf0 : Fin 1 := ⟨0, by decide⟩
def sibs : Fin (sigExt.functionArity (inc.mapFunc pf0)) → GroundTerm sigExt := ![c0, c0]
def pos : Fin (sigExt.functionArity (inc.mapFunc pf0)) := ⟨1, by decide⟩
def g0 : GroundTerm sig0 := GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.const ⟨0, by decide⟩]]

set_option maxHeartbeats 4000000 in
theorem direct_model_ok :
    verifyOrderedModelDirect inc natDisjointVarSplit E
      (lpoGroundGtBool lpoSpec) (lpoGtBool lpoSpec) cMin E₀ D₀ 120 = true := by decide +kernel

theorem pumping_ray_ok :
    checkPumpingRayMin E (lpoGroundGtBool lpoSpec) (lpoGtBool lpoSpec) cMin c0 (inc.mapFunc pf0) sibs pos = true := by decide

theorem sigma0_ray_def_ok :
    checkSigma0RayDef inc E (lpoGroundGtBool lpoSpec) cMin 120 c0 pf0 sibs pos g0 ![g0, g0] = true := by decide

/-- Negative control: claiming `a` itself defines `sF2` MUST be refused! -/
theorem negControl_wrong_sigma0_def_refused :
    checkSigma0RayDef inc E (lpoGroundGtBool lpoSpec) cMin 120 c0 pf0 sibs pos (.const ⟨0, by decide⟩) ![.const ⟨0, by decide⟩, .const ⟨0, by decide⟩] = false := by decide

/-- Full end-to-end Lean kernel theorem for `907_1426`:
    `TermModel E` is ground-confluent, models the original STAMP problem `907_1426`, AND its
    **`Σ₀`-generated subalgebra** `OrigGeneratedCarrier inc (TermModel E)` is **INFINITE**! -/
theorem infinite_origSubalgebra_model :
    let _ := termModelEqStructure {e | e ∈ E}
    let _ := inc.reductStructure (TermModel {e | e ∈ E})
    Confluent (GroundOrderedStep {e | e ∈ E} lpoSpec.toTotalGroundOrder) ∧
    Models (E₀.map (fun eq => [Lit.pos (.inr (eq.left, eq.right))]) ++
            D₀.map (fun d => [Lit.neg (.inr (d.1.toTerm, d.2.toTerm))]))
      (TermModel {e | e ∈ E}) ∧
    Infinite ↥(@OrigGeneratedCarrier sig0 sigExt inc (TermModel {e | e ∈ E}) (termModelEqStructure {e | e ∈ E})) := by
  have hmain := verifyOrderedModelDirect_sound inc Function.injective_id natDisjointVarSplit E
    lpoSpec.toReductionOrder
    (fun u v => lpoGroundGtBool_iff lpoSpec u v)
    (fun s t h γ => lpoGt_ground_subst lpoSpec (lpoGtBool_sound lpoSpec s h) γ)
    (checkMinConstLPO_sound lpoSpec cMin cMin_ok)
    E₀ D₀ 120 direct_model_ok
  have hinf := origSubalgebra_infinite_of_sigma0_ray inc
    (O := lpoSpec.toReductionOrder)
    (fun u v => lpoGroundGtBool_iff lpoSpec u v)
    (fun s t h γ => lpoGt_ground_subst lpoSpec (lpoGtBool_sound lpoSpec s h) γ)
    (checkMinConstLPO_sound lpoSpec cMin cMin_ok)
    hmain.1 pumping_ray_ok sigma0_ray_def_ok
  exact ⟨hmain.1, hmain.2.2, hinf⟩

end Case_907_1426

namespace Case_907_614

abbrev sig0 : LPSignature.{0, 0, 0, 0} := DynSig 1 1 (fun _ => 2)
abbrev arExt : Fin 3 → ℕ := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2
abbrev sigExt : LPSignature.{0, 0, 0, 0} := DynSig 5 3 arExt

def inc : SigInclusion sig0 sigExt where
  mapConst := fun _ => ⟨0, by decide⟩
  mapFunc := fun _ => ⟨0, by decide⟩
  mapFunc_arity := fun f => by fin_cases f; rfl
  mapVar := id

def precFn : SymId sigExt → ℕ
  | .inl ⟨0, _⟩ => 2
  | .inl ⟨1, _⟩ => 0
  | .inl ⟨2, _⟩ => 4
  | .inl ⟨3, _⟩ => 1
  | .inl ⟨4, _⟩ => 3
  | .inr ⟨0, _⟩ => 7
  | .inr ⟨1, _⟩ => 6
  | .inr ⟨2, _⟩ => 5

theorem precFn_inj : checkPrecInj precFn = true := by decide

def lpoSpec : LPOSpec sigExt where
  prec := precFn
  prec_inj := checkPrecInj_sound precFn_inj

def cMin : Fin 5 := ⟨1, by decide⟩
theorem cMin_ok : checkMinConstLPO lpoSpec cMin = true := by decide

def E₀ : List (Equation sig0) := [⟨Term.var 0, Term.app ⟨0, by decide⟩ ![Term.var 1, Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0], Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1]]]⟩]
def D₀ : List (GroundTerm sig0 × GroundTerm sig0) := [(GroundTerm.const ⟨0, by decide⟩, GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.const ⟨0, by decide⟩], GroundTerm.const ⟨0, by decide⟩]]])]
def E : List (Equation sigExt) := [
  ⟨Term.app ⟨1, by decide⟩ ![Term.var 0, Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]], Term.app ⟨0, by decide⟩ ![Term.var 1, Term.app ⟨0, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.var 0]]⟩,
  ⟨Term.app ⟨2, by decide⟩ ![Term.var 0, Term.var 1], Term.var 1⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨1, by decide⟩], Term.const ⟨2, by decide⟩], Term.app ⟨1, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨1, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.const ⟨3, by decide⟩, Term.const ⟨0, by decide⟩], Term.const ⟨4, by decide⟩], Term.app ⟨1, by decide⟩ ![Term.const ⟨3, by decide⟩, Term.const ⟨0, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.const ⟨0, by decide⟩], Term.const ⟨3, by decide⟩], Term.app ⟨1, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.const ⟨0, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨1, by decide⟩]], Term.app ⟨1, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨0, by decide⟩]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.var 0, Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]], Term.var 1⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨0, by decide⟩], Term.const ⟨2, by decide⟩⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨3, by decide⟩], Term.const ⟨4, by decide⟩⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨0, by decide⟩], Term.const ⟨1, by decide⟩⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨2, by decide⟩], Term.const ⟨3, by decide⟩⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨2, by decide⟩], Term.app ⟨0, by decide⟩ ![Term.const ⟨3, by decide⟩, Term.app ⟨0, by decide⟩ ![Term.const ⟨2, by decide⟩, Term.const ⟨0, by decide⟩]]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.var 0], Term.var 1], Term.app ⟨1, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.var 0]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨1, by decide⟩ ![Term.var 1, Term.var 0]], Term.app ⟨1, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0]]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.app ⟨0, by decide⟩ ![Term.var 0, Term.var 1], Term.app ⟨0, by decide⟩ ![Term.var 1, Term.var 0]], Term.app ⟨1, by decide⟩ ![Term.var 0, Term.var 1]⟩,
  ⟨Term.app ⟨0, by decide⟩ ![Term.const ⟨4, by decide⟩, Term.app ⟨0, by decide⟩ ![Term.const ⟨3, by decide⟩, Term.const ⟨0, by decide⟩]], Term.app ⟨1, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨3, by decide⟩]⟩,
  ⟨Term.app ⟨1, by decide⟩ ![Term.const ⟨0, by decide⟩, Term.const ⟨0, by decide⟩], Term.app ⟨0, by decide⟩ ![Term.const ⟨1, by decide⟩, Term.const ⟨1, by decide⟩]⟩
]

def c0 : GroundTerm sigExt := .const ⟨2, by decide⟩
def pf0 : Fin 1 := ⟨0, by decide⟩
def sibs : Fin (sigExt.functionArity (inc.mapFunc pf0)) → GroundTerm sigExt := ![c0, c0]
def pos : Fin (sigExt.functionArity (inc.mapFunc pf0)) := ⟨1, by decide⟩
def g0 : GroundTerm sig0 := GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.app ⟨0, by decide⟩ ![GroundTerm.const ⟨0, by decide⟩, GroundTerm.const ⟨0, by decide⟩], GroundTerm.const ⟨0, by decide⟩]

set_option maxHeartbeats 4000000 in
theorem direct_model_ok :
    verifyOrderedModelDirect inc natDisjointVarSplit E
      (lpoGroundGtBool lpoSpec) (lpoGtBool lpoSpec) cMin E₀ D₀ 120 = true := by decide +kernel

theorem pumping_ray_ok :
    checkPumpingRayMin E (lpoGroundGtBool lpoSpec) (lpoGtBool lpoSpec) cMin c0 (inc.mapFunc pf0) sibs pos = true := by decide

theorem sigma0_ray_def_ok :
    checkSigma0RayDef inc E (lpoGroundGtBool lpoSpec) cMin 120 c0 pf0 sibs pos g0 ![g0, g0] = true := by decide

/-- Negative control: claiming `a` itself defines `sF2` MUST be refused! -/
theorem negControl_wrong_sigma0_def_refused :
    checkSigma0RayDef inc E (lpoGroundGtBool lpoSpec) cMin 120 c0 pf0 sibs pos (.const ⟨0, by decide⟩) ![.const ⟨0, by decide⟩, .const ⟨0, by decide⟩] = false := by decide

/-- Full end-to-end Lean kernel theorem for `907_614`:
    `TermModel E` is ground-confluent, models the original STAMP problem `907_614`, AND its
    **`Σ₀`-generated subalgebra** `OrigGeneratedCarrier inc (TermModel E)` is **INFINITE**! -/
theorem infinite_origSubalgebra_model :
    let _ := termModelEqStructure {e | e ∈ E}
    let _ := inc.reductStructure (TermModel {e | e ∈ E})
    Confluent (GroundOrderedStep {e | e ∈ E} lpoSpec.toTotalGroundOrder) ∧
    Models (E₀.map (fun eq => [Lit.pos (.inr (eq.left, eq.right))]) ++
            D₀.map (fun d => [Lit.neg (.inr (d.1.toTerm, d.2.toTerm))]))
      (TermModel {e | e ∈ E}) ∧
    Infinite ↥(@OrigGeneratedCarrier sig0 sigExt inc (TermModel {e | e ∈ E}) (termModelEqStructure {e | e ∈ E})) := by
  have hmain := verifyOrderedModelDirect_sound inc Function.injective_id natDisjointVarSplit E
    lpoSpec.toReductionOrder
    (fun u v => lpoGroundGtBool_iff lpoSpec u v)
    (fun s t h γ => lpoGt_ground_subst lpoSpec (lpoGtBool_sound lpoSpec s h) γ)
    (checkMinConstLPO_sound lpoSpec cMin cMin_ok)
    E₀ D₀ 120 direct_model_ok
  have hinf := origSubalgebra_infinite_of_sigma0_ray inc
    (O := lpoSpec.toReductionOrder)
    (fun u v => lpoGroundGtBool_iff lpoSpec u v)
    (fun s t h γ => lpoGt_ground_subst lpoSpec (lpoGtBool_sound lpoSpec s h) γ)
    (checkMinConstLPO_sound lpoSpec cMin cMin_ok)
    hmain.1 pumping_ray_ok sigma0_ray_def_ok
  exact ⟨hmain.1, hmain.2.2, hinf⟩

end Case_907_614

/-! ## Part 3: Separation Control Retention & Axiom Audit -/

/-- Retention of the exact separation control: an infinite extended-signature model can still
    have a 2-element `Σ₀`-generated subalgebra (proving reduct domain cardinality ≠ subalgebra cardinality!). -/
theorem separation_control_retained :
    Infinite ℕ ∧
    Finite ↥(@OrigGeneratedCarrier ExtendedFiniteSubalgebraControl.sig0
      ExtendedFiniteSubalgebraControl.sigExt ExtendedFiniteSubalgebraControl.inc0
      ℕ ExtendedFiniteSubalgebraControl.natExtStruct) :=
  ⟨ExtendedFiniteSubalgebraControl.natExt_infinite,
   ExtendedFiniteSubalgebraControl.natExt_origSubalgebra_finite⟩

#print axioms ext31_origSubalgebra_infinite
#print axioms Case_2700_2035.infinite_origSubalgebra_model
#print axioms Case_907_1426.infinite_origSubalgebra_model
#print axioms Case_907_614.infinite_origSubalgebra_model
#print axioms separation_control_retained

end Mettapedia.Validation.SaturatedModels.STAMP34ExtendedSubalgebra
