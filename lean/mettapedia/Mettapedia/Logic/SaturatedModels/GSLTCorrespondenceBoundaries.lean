module

public import Mettapedia.Logic.SaturatedModels.ProofCalculusGSLT
public import Mettapedia.Logic.SaturatedModels.OrderedCompletionReflected

/-!
# Contexts, evidence services and two Lean GSLT presentations

These results concern scoped Lean derivations. Checking a parsed external
module against its source presentation is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.GSLTBoundaries

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.OrderedCompletion
open Mettapedia.Logic.SaturatedModels.OrderedCompletion.KernelReplays
open Mettapedia.Logic.SaturatedModels.OrderedReflected
open Mettapedia.Logic.SaturatedModels.ProofCalculusGSLT
open _root_.Relation (ReflTransGen)

/-! ## Section 1: One-Hole Contexts vs Duplicated Contexts Separation -/

namespace OneHoleVsDuplicatedContext

/-- Every linear 1-hole context `c : GroundCtx σ` lifts a SINGLE ordered rewrite step `u → v`
    into a SINGLE ordered rewrite step `c[u] → c[v]`. -/
theorem oneHole_preserves_single_step {σ : LPSignature} {E : Set (Equation σ)}
    {O : TotalGroundOrder σ} (c : GroundCtx σ) {u v : GroundTerm σ}
    (h : GroundOrderedStep E O u v) :
    GroundOrderedStep E O (c.fill u) (c.fill v) :=
  h.ctx c

/-- A duplicated context `D(x) = m(x, x)` on `magmaSig`. -/
def dupM (x : GroundTerm magmaSig) : GroundTerm magmaSig := mulG x x

/-- **Sharp Separation (`dupCtx_not_single_step_control`)**:
    Under the single oriented rule `E = { b → a }` (where `b >_KBO a`),
    1. A 1-hole context `m(•, a)` transforms `m(b, a) → m(a, a)` in **EXACTLY 1 step**;
    2. The duplicated context `D(x) = m(x, x)` transforms `m(b, b) →* m(a, a)` in **2 steps**;
    3. YET `m(b, b) → m(a, a)` is **IMPOSSIBLE in 1 step** (`¬ GroundOrderedStep E O (dupM b) (dupM a)`)!
    This proves why higher-order GSLTs must distinguish linear 1-hole contexts from arbitrary
    duplicated binders (`C : Term → Term`) when exact 1-step rewriting is required! -/
def eqBA : Equation magmaSig := ⟨.const .b, .const .a⟩

theorem dupCtx_not_single_step_control :
    let E : Set (Equation magmaSig) := {eqBA}
    let O := magmaKBO.toTotalGroundOrder
    GroundOrderedStep E O (mulG (.const .b) (.const .a)) (mulG (.const .a) (.const .a)) ∧
    GroundOrderedSteps E O (dupM (.const .b)) (dupM (.const .a)) ∧
    ¬ GroundOrderedStep E O (dupM (.const .b)) (dupM (.const .a)) := by
  let E : Set (Equation magmaSig) := {eqBA}
  let O := magmaKBO.toTotalGroundOrder
  have hba : GroundOrderedStep E O (GroundTerm.const (σ := magmaSig) MagmaConst.b)
      (GroundTerm.const (σ := magmaSig) MagmaConst.a) := by
    refine GroundOrderedStep.root (E := E) (O := O) (eq := eqBA)
      (Or.inl (Set.mem_singleton eqBA)) (fun _ => GroundTerm.const (σ := magmaSig) MagmaConst.a) ?_
    show kboGroundGt magmaKBO (.const .b) (.const .a)
    unfold kboGroundGt
    exact Or.inr ⟨rfl, by decide⟩
  have h1 : GroundOrderedStep E O (mulG (.const .b) (.const .a)) (mulG (.const .a) (.const .a)) := by
    have hs := oneHole_preserves_single_step
      (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .b, .const .a] (⟨0, by decide⟩ : Fin 2) .hole) hba
    have hL : (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .b, .const .a] (⟨0, by decide⟩ : Fin 2) .hole).fill
        (GroundTerm.const (σ := magmaSig) MagmaConst.b) = mulG (.const .b) (.const .a) := by
      simp only [GroundCtx.fill, mulG]; congr 1; funext i; fin_cases i <;> rfl
    have hR : (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .b, .const .a] (⟨0, by decide⟩ : Fin 2) .hole).fill
        (GroundTerm.const (σ := magmaSig) MagmaConst.a) = mulG (.const .a) (.const .a) := by
      simp only [GroundCtx.fill, mulG]; congr 1; funext i; fin_cases i <;> rfl
    rwa [hL, hR] at hs
  have hstep1 : GroundOrderedStep E O (mulG (.const .b) (.const .b)) (mulG (.const .a) (.const .b)) := by
    have hs := oneHole_preserves_single_step
      (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .b, .const .b] (⟨0, by decide⟩ : Fin 2) .hole) hba
    have hL : (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .b, .const .b] (⟨0, by decide⟩ : Fin 2) .hole).fill
        (GroundTerm.const (σ := magmaSig) MagmaConst.b) = mulG (.const .b) (.const .b) := by
      simp only [GroundCtx.fill, mulG]; congr 1; funext i; fin_cases i <;> rfl
    have hR : (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .b, .const .b] (⟨0, by decide⟩ : Fin 2) .hole).fill
        (GroundTerm.const (σ := magmaSig) MagmaConst.a) = mulG (.const .a) (.const .b) := by
      simp only [GroundCtx.fill, mulG]; congr 1; funext i; fin_cases i <;> rfl
    rwa [hL, hR] at hs
  have hstep2 : GroundOrderedStep E O (mulG (.const .a) (.const .b)) (mulG (.const .a) (.const .a)) := by
    have hs := oneHole_preserves_single_step
      (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .a, .const .b] (⟨1, by decide⟩ : Fin 2) .hole) hba
    have hL : (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .a, .const .b] (⟨1, by decide⟩ : Fin 2) .hole).fill
        (GroundTerm.const (σ := magmaSig) MagmaConst.b) = mulG (.const .a) (.const .b) := by
      simp only [GroundCtx.fill, mulG]; congr 1; funext i; fin_cases i <;> rfl
    have hR : (GroundCtx.app (σ := magmaSig) MagmaFunc.m ![.const .a, .const .b] (⟨1, by decide⟩ : Fin 2) .hole).fill
        (GroundTerm.const (σ := magmaSig) MagmaConst.a) = mulG (.const .a) (.const .a) := by
      simp only [GroundCtx.fill, mulG]; congr 1; funext i; fin_cases i <;> rfl
    rwa [hL, hR] at hs
  refine ⟨h1, ReflTransGen.head hstep1 (ReflTransGen.single hstep2), ?_⟩
  rintro ⟨eq, heq, γ, ctx, _, hL, hR⟩
  have heq_cases : eq = eqBA ∨ eq = ⟨.const .a, .const .b⟩ := by
    rcases heq with h | h
    · simp only [Set.mem_singleton_iff] at h; exact Or.inl h
    · simp only [Set.mem_singleton_iff] at h
      have h1' : eq.left = .const .a := congrArg Equation.right h
      have h2' : eq.right = .const .b := congrArg Equation.left h
      cases eq; simp only at h1' h2'; subst h1'; subst h2'; exact Or.inr rfl
  cases ctx with
  | hole =>
      simp only [GroundCtx.fill_hole, dupM, mulG] at hL
      rcases heq_cases with rfl | rfl <;> cases hL
  | app f args pos inner =>
      cases f
      simp only [GroundCtx.fill, dupM, mulG, GroundTerm.app.injEq, heq_eq_eq, true_and] at hL hR
      fin_cases pos
      · have h1L := congrFun hL (⟨1, by decide⟩ : Fin 2)
        have h1R := congrFun hR (⟨1, by decide⟩ : Fin 2)
        have hneq : (⟨1, by decide⟩ : Fin 2) ≠ (⟨0, by decide⟩ : Fin 2) := by decide
        simp only [Function.update_of_ne hneq] at h1L h1R
        have hba_eq : GroundTerm.const (σ := magmaSig) MagmaConst.b =
            GroundTerm.const (σ := magmaSig) MagmaConst.a := h1L.trans h1R.symm
        cases hba_eq
      · have h0L := congrFun hL (⟨0, by decide⟩ : Fin 2)
        have h0R := congrFun hR (⟨0, by decide⟩ : Fin 2)
        have hneq : (⟨0, by decide⟩ : Fin 2) ≠ (⟨1, by decide⟩ : Fin 2) := by decide
        simp only [Function.update_of_ne hneq] at h0L h0R
        have hba_eq : GroundTerm.const (σ := magmaSig) MagmaConst.b =
            GroundTerm.const (σ := magmaSig) MagmaConst.a := h0L.trans h0R.symm
        cases hba_eq

end OneHoleVsDuplicatedContext

/-! ## Section 2: Compositional Evidence-Service Isolation for Ordered Completion -/

namespace EvidenceServiceComposition

/-- Explicit stated **Order Arithmetic Evidence Service** parameterized over a reduction order `O`. -/
structure OrderEvidenceService {σ : LPSignature} (O : ReductionOrder σ) where
  cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop
  check : List (Term σ × Term σ) → List (Term σ × Term σ) → OrdCert σ → Term σ → Term σ → Bool
  cls_sound : ClosureSound O cls
  check_sound : ∀ eqC gtC c s t, check eqC gtC c s t = true → cls eqC gtC s t

/-- Explicit stated **Overlap Enumeration Evidence Service** for a finite system `E`. -/
structure OverlapEvidenceService {σ : LPSignature}
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (DVS : DisjointVarSplit σ.vars) (E : List (Equation σ)) where
  enumerate : List (ExtCP σ)
  covers_all : ∀ cp ∈ extendedCriticalPairs DVS E, cp ∈ enumerate

/-- Reflected KBO arithmetic service (`checkKBOCert`) packaged compositionally. -/
def kboService {σ : LPSignature}
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : KBOSpec σ) : OrderEvidenceService spec.toReductionOrder where
  cls := KBOClosure spec
  check := checkKBOCert spec
  cls_sound := kboClosureSound spec
  check_sound := fun _ _ _ _ _ h => checkKBOCert_sound spec h

/-- Reflected LPO arithmetic service (`checkLPOCert`) packaged compositionally. -/
def lpoService {σ : LPSignature}
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) : OrderEvidenceService spec.toReductionOrder where
  cls := LPOClosure spec
  check := checkLPOCert spec
  cls_sound := lpoClosureSound spec
  check_sound := fun _ _ _ _ _ h => checkLPOCert_sound spec h

/-- Structural critical-pair enumeration service (`extendedCriticalPairsStruct`). -/
def structuralOverlapService {σ : LPSignature}
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (DVS : DisjointVarSplit σ.vars) (E : List (Equation σ)) : OverlapEvidenceService DVS E where
  enumerate := extendedCriticalPairsStruct DVS E
  covers_all cp hcp := by rwa [extendedCriticalPairsStruct_eq]

/-- **Compositional Service Soundness**: ANY sound `OrderEvidenceService` + `OverlapEvidenceService`
    whose enumerated critical pairs pass `checkGJ` composes cleanly to full ground confluence! -/
theorem evidence_services_compose_to_confluence {σ : LPSignature}
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {DVS : DisjointVarSplit σ.vars} {E : List (Equation σ)} {O : ReductionOrder σ}
    (ordSvc : OrderEvidenceService O) (ovlSvc : OverlapEvidenceService DVS E)
    (certs : List (GJCert σ))
    (hok : checkAllZip (fun cp c => checkGJ E ordSvc.check [] cp.gtC c cp.lhs cp.rhs)
      ovlSvc.enumerate certs = true) :
    Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder) := by
  refine orderedConfluent_of_extendedCPs_gj DVS E O ordSvc.cls_sound fun cp hcp => ?_
  exact checkAllZip_sound (fun _ _ h => checkGJ_sound ordSvc.check_sound h) hok cp
    (ovlSvc.covers_all cp hcp)

end EvidenceServiceComposition

/-! ## Section 3: What Remains Irreducibly Outside a Fixed Finite Ground GSLT -/

namespace IrreducibleBoundaries

/-- Tower of ground magma terms `tower 0 = a`, `tower (n+1) = m(tower n, a)`. -/
def tower : ℕ → GroundTerm magmaSig
  | 0 => .const .a
  | n + 1 => mulG (tower n) (.const .a)

private theorem tower_weight : ∀ n : ℕ, magmaKBO.groundWeight (tower n) = 2 * n + 1
  | 0 => rfl
  | n + 1 => by
      have hstep : magmaKBO.groundWeight (tower (n + 1)) =
          1 + (magmaKBO.groundWeight (tower n) + 1) := by
        simp only [tower, mulG, KBOSpec.groundWeight, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rfl
      have ih := tower_weight n
      omega

/-- **Irreducible Boundary 1 (`unbounded_kbo_outside_finite_ground_table`)**:
    NO fixed finite list `table : List (GroundTerm magmaSig × GroundTerm magmaSig)` of ground
    `directGt` axioms can decide all true ground KBO inequalities `kboGroundGt magmaKBO s t`!
    Proof: take `M = 1 + max weight in table`; then `kboGroundGt magmaKBO (tower (M + 1)) (tower M)`
    holds strictly, yet `(tower (M + 1), tower M) ∉ table`! -/
theorem unbounded_kbo_outside_finite_ground_table
    (table : List (GroundTerm magmaSig × GroundTerm magmaSig)) :
    ∃ s t : GroundTerm magmaSig, kboGroundGt magmaKBO s t ∧ (s, t) ∉ table := by
  let maxW : ℕ := table.foldl (fun acc p => max acc (magmaKBO.groundWeight p.1)) 0
  have hle : ∀ (l : List (GroundTerm magmaSig × GroundTerm magmaSig)) (init : ℕ),
      ∀ p ∈ l, magmaKBO.groundWeight p.1 ≤ l.foldl (fun acc q => max acc (magmaKBO.groundWeight q.1)) init := by
    intro l
    induction l with
    | nil => intro _ _ hp; cases hp
    | cons hd tl ih =>
        intro init p hp
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hp with rfl | htl
        · have hmono : ∀ (l' : List (GroundTerm magmaSig × GroundTerm magmaSig)) (a : ℕ),
              a ≤ l'.foldl (fun acc q => max acc (magmaKBO.groundWeight q.1)) a := by
            intro l'
            induction l' with
            | nil => intro a; exact le_rfl
            | cons x xs ihx =>
                intro a
                simp only [List.foldl_cons]
                exact le_trans (le_max_left _ _) (ihx _)
          exact le_trans (le_max_right init _) (hmono tl _)
        · exact ih (max init (magmaKBO.groundWeight hd.1)) p htl
  let N : ℕ := maxW + 1
  refine ⟨tower (N + 1), tower N, ?_, ?_⟩
  · unfold kboGroundGt
    left
    show magmaKBO.groundWeight (tower N) < magmaKBO.groundWeight (tower (N + 1))
    rw [tower_weight (N + 1), tower_weight N]
    omega
  · intro hmem
    have hbound := hle table 0 (tower (N + 1), tower N) hmem
    rw [tower_weight (N + 1)] at hbound
    dsimp only [N] at hbound
    omega

/-- No primitive unary symbol occurs in this signature. Unary terms
are still available, including both diagonals in finite_diagonal_inverse. -/
theorem fresh_unary_inverse_outside_magmaSig :
    ¬ ∃ f : magmaSig.functionSymbols, magmaSig.functionArity f = 1 := by
  rintro ⟨f, hf⟩
  cases f
  cases hf

end IrreducibleBoundaries

/-! ## Submitted proof trees in the Lean presentation -/

namespace AuthoredGSLTAgreement

open Mettapedia.GSLT.LanguageDef.InferenceChecker

/-- Acceptance yields a typed derivation with exactly the submitted tree,
not merely a proof that some derivation was found. -/
theorem stamp477_checked {p : RawProof}
    (ok : checkRaw stamp477Validated jNoFiniteModel p = true) :
    (∃ d : Derivation stamp477Validated jNoFiniteModel, d.erase = p) ∧
    (∀ (M : Type) [Finite M] (m : M → M → M) (a : M),
      (∀ x y, x = m y (m x (m y (m y y)))) →
      m (m a a) (m a (m a a)) = a) := by
  refine ⟨checkRaw_exists_derivation_with_exact_erasure ok, fun M _ m a h => ?_⟩
  exact Classical.byContradiction
    (stamp477GSLT_sound_no_finite_model (checkRaw_soundness ok) M m a h)

/-- The concrete witness checks at the intended judgment and implies
the finite equation. No external wire format is assumed here. -/
theorem stamp477_gslt_agreement :
    checkRaw stamp477Validated jNoFiniteModel stamp477Derivation.erase = true ∧
    (∀ (M : Type) [Finite M] (m : M → M → M) (a : M),
      (∀ x y, x = m y (m x (m y (m y y)))) →
      m (m a a) (m a (m a a)) = a) :=
  ⟨stamp477Derivation_checkRaw, (stamp477_checked stamp477Derivation_checkRaw).2⟩

/-- Standard KBO on `ProofCalculusGSLT.reg1Sig` (`m > a`, all weights 1). -/
def reg1KBO : KBOSpec ProofCalculusGSLT.reg1Sig where
  w0 := 1
  hw0 := Nat.zero_lt_one
  symWeight _ := 1
  prec
    | .inl .a => 0
    | .inr .m => 1
  prec_inj := by
    intro x y h
    rcases x with (cx | fx) <;> rcases y with (cy | fy)
    · cases cx; cases cy; rfl
    · cases cx; cases fy; simp at h
    · cases fx; cases cy; simp at h
    · cases fx; cases fy; rfl
  const_weight _ := le_rfl
  nullary_weight f h := by cases f; cases h
  unary_zero_max f h := by cases f; cases h

/-- Two checks on commutation at a constant: a Lean GSLT derivation of
joinability and an independently reflected infinite model. -/
theorem reg1_gslt_and_reflected_agree :
    (∀ g : GroundTerm ProofCalculusGSLT.reg1Sig,
      GroundOrderedJoin ProofCalculusGSLT.reg1EqSet reg1KBO.toTotalGroundOrder
        (ProofCalculusGSLT.reg1MulG (.const .a) g)
        (ProofCalculusGSLT.reg1MulG g (.const .a))) ∧
    (let _ := termModelEqStructure {e | e ∈ [eqCommA]}
     let _ := (idInclusion magmaSig).reductStructure (TermModel {e | e ∈ [eqCommA]})
     Infinite (TermModel {e | e ∈ [eqCommA]}) ∧
     Models [[Lit.pos (.inr (eqCommA.left, eqCommA.right))],
             [Lit.neg (.inr ((mulG (.const .a) (.const .a)).toTerm, (GroundTerm.const MagmaConst.a).toTerm))]]
       (TermModel {e | e ∈ [eqCommA]})) := by
  refine ⟨fun g => ?_, ReflectedControls.commAtA_reflected_infinite_model⟩
  refine ProofCalculusGSLT.reg1_open_axiom_gj_via_gslt reg1KBO.toTotalGroundOrder ?_ g
  intro u v huv
  show kboGroundGt reg1KBO (ProofCalculusGSLT.reg1MulG u v) (ProofCalculusGSLT.reg1MulG v u)
  have hwt : reg1KBO.groundWeight (ProofCalculusGSLT.reg1MulG v u) =
      reg1KBO.groundWeight (ProofCalculusGSLT.reg1MulG u v) := by
    simp [ProofCalculusGSLT.reg1MulG, KBOSpec.groundWeight, Fin.sum_univ_two, Nat.add_comm]
  unfold kboGroundGt
  refine Or.inr ⟨hwt, Or.inr ⟨rfl, 0, fun k hk => absurd hk (Fin.not_lt_zero k), ?_⟩⟩
  simpa using (show kboGroundGt reg1KBO u v from huv)

end AuthoredGSLTAgreement

end Mettapedia.Logic.SaturatedModels.GSLTBoundaries
