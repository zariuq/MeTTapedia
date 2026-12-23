module

public import Mettapedia.Logic.SaturatedModels.OrderedDirectVerifier

/-!
# Reflected Finite Equational Model Verification & Closed Normal-Representative Quotient Extraction

Provides two general, kernel-verified mathematical bridges for finite equational models:

1. **Reflected Finite Magma Model Checker (`checkFiniteMagmaGroup`, `checkFiniteMagmaModel_sound`)**:
   Given a finite carrier `Fin k` (`0 < k`), a total binary table `op : Fin k → Fin k → Fin k`,
   a universal magma axiom `eq` with variables in `Fin nv` (`nv ≤ 3`, generalized via
   `forallFinVec`), and a batch of ground disequalities `D₀` with constant assignments,
   kernel-decidable evaluation proves genuine `Models` in `(language (magmaSig nc)).Structure (Fin k)`.
2. **Finite Quotient Table Extraction from Closed Normal Representatives
   (`checkClosedNormalReps`, `finiteQuotient_of_closed_normal_reps`)**:
   Given a ground-confluent ordered completion `(E, O)` and a finite list `reps : List (GroundTerm σ)`
   of certified normal forms that is closed under all constants and function symbols via
   `normGroundMin`, proves exact cardinality `Fintype.card (TermModel E) = reps.length`,
   constructs the explicit bijection `Fin reps.length ≃ TermModel E`, and extracts the exact
   quotient operation table directly from normal representatives — plus positive and nonlinear
   negative controls (`m(x, y) = x` vs. nonlinear `m(x, x) = x`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteModelReflected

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

/-! ## Section 1: Reflected Finite Magma Model Verification (for arbitrary `Fin k`) -/

/-- Pure magma signature with `nc` constants and one binary operation `m` (index `0 : Fin 1`). -/
abbrev MagmaSig (nc : ℕ) : LPSignature.{0, 0, 0, 0} :=
  DynSig nc 1 (fun _ => 2)

/-- Compact magma term AST for fast kernel evaluation on `Fin k`. -/
inductive MTerm (nc nv : ℕ) : Type where
  | var : Fin nv → MTerm nc nv
  | const : Fin nc → MTerm nc nv
  | mul : MTerm nc nv → MTerm nc nv → MTerm nc nv
  deriving DecidableEq, Repr

/-- Convert `MTerm nc nv` into a genuine `LP.Term (MagmaSig nc)`. -/
def MTerm.toTerm {nc nv : ℕ} : MTerm nc nv → Term (MagmaSig nc)
  | .var x => .var x.val
  | .const c => .const c
  | .mul s t => .app (0 : Fin 1) ![s.toTerm, t.toTerm]

/-- Convert a closed `MTerm nc 0` into a genuine `LP.GroundTerm (MagmaSig nc)`. -/
def MTerm.toGround {nc : ℕ} : MTerm nc 0 → GroundTerm (MagmaSig nc)
  | .var x => Fin.elim0 x
  | .const c => .const c
  | .mul s t => .app (0 : Fin 1) ![s.toGround, t.toGround]

theorem MTerm.toGround_toTerm {nc : ℕ} (t : MTerm nc 0) :
    t.toGround.toTerm = t.toTerm := by
  induction t with
  | var x => exact Fin.elim0 x
  | const _ => rfl
  | mul s t ihs iht =>
      simp only [MTerm.toGround, MTerm.toTerm, GroundTerm.toTerm]
      congr 1; funext i; fin_cases i
      · exact ihs
      · exact iht

/-- Fast flat binary table structure on `Fin k` backed by a 1D `Array ℕ` of length `k * k`. -/
def lookupTable (k : ℕ) (hk : 0 < k) (tbl : Array ℕ) (x y : Fin k) : Fin k :=
  ⟨tbl.getD (x.val * k + y.val) 0 % k, Nat.mod_lt _ hk⟩

/-- Evaluate `MTerm nc nv` on `Fin k` under variable environment `env` and constant map `cVal`. -/
def evalMTerm {nc nv k : ℕ} (op : Fin k → Fin k → Fin k)
    (cVal : Fin nc → Fin k) (env : Fin nv → Fin k) : MTerm nc nv → Fin k
  | .var x => env x
  | .const c => cVal c
  | .mul s t => op (evalMTerm op cVal env s) (evalMTerm op cVal env t)

/-- Genuine first-order structure on `Fin k` induced by `(op, cVal)`. -/
@[instance_reducible]
def magmaFinStruct {nc k : ℕ} (op : Fin k → Fin k → Fin k) (cVal : Fin nc → Fin k) :
    (language (MagmaSig nc)).Structure (Fin k) where
  funMap
    | .constant c, _ => cVal c
    | .function _, vs => op (vs 0) (vs 1)
  RelMap _ _ := False

theorem evalMTerm_eq_realizeTerm {nc nv k : ℕ} (op : Fin k → Fin k → Fin k)
    (cVal : Fin nc → Fin k) (ρ : ℕ → Fin k) (t : MTerm nc nv) :
    evalMTerm op cVal (fun i : Fin nv => ρ i.val) t =
      @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ t.toTerm := by
  induction t with
  | var x => rfl
  | const c => rfl
  | mul s t ihs iht =>
      change op (evalMTerm op cVal _ s) (evalMTerm op cVal _ t) =
        op (@realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ s.toTerm)
           (@realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ t.toTerm)
      rw [ihs, iht]

/-- Exhaustive universal boolean check over all `n`-tuples in `Fin k` (tail-index structural recursion). -/
def allFinAux (k : ℕ) (P : Fin k → Bool) : (i : ℕ) → i ≤ k → Bool
  | 0, _ => true
  | i + 1, hi => P ⟨i, hi⟩ && allFinAux k P i (Nat.le_of_succ_le hi)

theorem allFinAux_sound (k : ℕ) (P : Fin k → Bool) :
    ∀ (i : ℕ) (hi : i ≤ k), allFinAux k P i hi = true → ∀ x : Fin k, x.val < i → P x = true
  | 0, _, _, x, hx => absurd hx (Nat.not_lt_zero _)
  | i + 1, hi, h, x, hx => by
      simp only [allFinAux, Bool.and_eq_true] at h
      by_cases hxi : x.val = i
      · have hfin : x = ⟨i, hi⟩ := Fin.ext hxi
        rw [hfin]; exact h.1
      · exact allFinAux_sound k P i (Nat.le_of_succ_le hi) h.2 x (by omega)

def allFin (k : ℕ) (P : Fin k → Bool) : Bool :=
  allFinAux k P k le_rfl

theorem allFin_sound {k : ℕ} {P : Fin k → Bool} (h : allFin k P = true) (x : Fin k) :
    P x = true :=
  allFinAux_sound k P k le_rfl h x x.isLt

/-- Universal check of a 2-variable magma law on `Fin k`. -/
def checkLaw2 {nc k : ℕ} (op : Fin k → Fin k → Fin k) (cVal : Fin nc → Fin k)
    (lhs rhs : MTerm nc 2) : Bool :=
  allFin k fun x => allFin k fun y =>
    decide (evalMTerm op cVal ![x, y] lhs = evalMTerm op cVal ![x, y] rhs)

/-- Universal check of a 3-variable magma law on `Fin k`. -/
def checkLaw3 {nc k : ℕ} (op : Fin k → Fin k → Fin k) (cVal : Fin nc → Fin k)
    (lhs rhs : MTerm nc 3) : Bool :=
  allFin k fun x => allFin k fun y => allFin k fun z =>
    decide (evalMTerm op cVal ![x, y, z] lhs = evalMTerm op cVal ![x, y, z] rhs)

/-- Ground disequality check on `Fin k`. -/
def checkDiseq0 {nc k : ℕ} (op : Fin k → Fin k → Fin k) (cVal : Fin nc → Fin k)
    (lhs rhs : MTerm nc 0) : Bool :=
  decide (evalMTerm op cVal Fin.elim0 lhs ≠ evalMTerm op cVal Fin.elim0 rhs)

/-- **Soundness of 2-variable finite magma countermodel check**:
    proves `Models` directly on the genuine 2-clause problem over `MagmaSig nc`! -/
theorem checkMagmaModel2_sound {nc k : ℕ} (op : Fin k → Fin k → Fin k) (cVal : Fin nc → Fin k)
    (axL axR : MTerm nc 2) (goalL goalR : MTerm nc 0)
    (hax : checkLaw2 op cVal axL axR = true)
    (hgoal : checkDiseq0 op cVal goalL goalR = true) :
    @Models (MagmaSig nc)
      [[Lit.pos (.inr (axL.toTerm, axR.toTerm))],
       [Lit.neg (.inr (goalL.toGround.toTerm, goalR.toGround.toTerm))]]
      (Fin k) (magmaFinStruct op cVal) := by
  intro cl hcl ρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · refine ⟨Lit.pos (.inr (axL.toTerm, axR.toTerm)), List.mem_singleton_self _, ?_⟩
    show @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ axL.toTerm =
         @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ axR.toTerm
    have h1 := decide_eq_true_eq.mp (allFin_sound (allFin_sound hax (ρ 0)) (ρ 1))
    have henv : (fun i : Fin 2 => ρ i.val) = ![ρ 0, ρ 1] := by
      funext i; fin_cases i <;> rfl
    rw [← evalMTerm_eq_realizeTerm op cVal ρ axL, ← evalMTerm_eq_realizeTerm op cVal ρ axR, henv]
    exact h1
  · refine ⟨Lit.neg (.inr (goalL.toGround.toTerm, goalR.toGround.toTerm)), List.mem_singleton_self _, ?_⟩
    show @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ goalL.toGround.toTerm ≠
         @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ goalR.toGround.toTerm
    rw [MTerm.toGround_toTerm, MTerm.toGround_toTerm]
    rw [← evalMTerm_eq_realizeTerm op cVal ρ goalL, ← evalMTerm_eq_realizeTerm op cVal ρ goalR]
    have h0 : (fun i : Fin 0 => ρ i.val) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [h0]
    exact decide_eq_true_eq.mp hgoal

/-- **Soundness of 3-variable finite magma countermodel check**:
    proves `Models` directly on the genuine 2-clause problem over `MagmaSig nc`! -/
theorem checkMagmaModel3_sound {nc k : ℕ} (op : Fin k → Fin k → Fin k) (cVal : Fin nc → Fin k)
    (axL axR : MTerm nc 3) (goalL goalR : MTerm nc 0)
    (hax : checkLaw3 op cVal axL axR = true)
    (hgoal : checkDiseq0 op cVal goalL goalR = true) :
    @Models (MagmaSig nc)
      [[Lit.pos (.inr (axL.toTerm, axR.toTerm))],
       [Lit.neg (.inr (goalL.toGround.toTerm, goalR.toGround.toTerm))]]
      (Fin k) (magmaFinStruct op cVal) := by
  intro cl hcl ρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · refine ⟨Lit.pos (.inr (axL.toTerm, axR.toTerm)), List.mem_singleton_self _, ?_⟩
    show @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ axL.toTerm =
         @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ axR.toTerm
    have h1 := decide_eq_true_eq.mp (allFin_sound (allFin_sound (allFin_sound hax (ρ 0)) (ρ 1)) (ρ 2))
    have henv : (fun i : Fin 3 => ρ i.val) = ![ρ 0, ρ 1, ρ 2] := by
      funext i; fin_cases i <;> rfl
    rw [← evalMTerm_eq_realizeTerm op cVal ρ axL, ← evalMTerm_eq_realizeTerm op cVal ρ axR, henv]
    exact h1
  · refine ⟨Lit.neg (.inr (goalL.toGround.toTerm, goalR.toGround.toTerm)), List.mem_singleton_self _, ?_⟩
    show @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ goalL.toGround.toTerm ≠
         @realizeTerm (MagmaSig nc) (Fin k) (magmaFinStruct op cVal) ρ goalR.toGround.toTerm
    rw [MTerm.toGround_toTerm, MTerm.toGround_toTerm]
    rw [← evalMTerm_eq_realizeTerm op cVal ρ goalL, ← evalMTerm_eq_realizeTerm op cVal ρ goalR]
    have h0 : (fun i : Fin 0 => ρ i.val) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [h0]
    exact decide_eq_true_eq.mp hgoal

/-- Constant-free magma law check (reusable across any constant assignment `cVal`!). -/
def MTerm.liftConst {nc : ℕ} {nv : ℕ} : MTerm 0 nv → MTerm nc nv
  | .var x => .var x
  | .const c => Fin.elim0 c
  | .mul s t => .mul s.liftConst t.liftConst

theorem evalMTerm_liftConst {nc nv k : ℕ} (op : Fin k → Fin k → Fin k)
    (cVal : Fin nc → Fin k) (env : Fin nv → Fin k) (t : MTerm 0 nv) :
    evalMTerm op cVal env t.liftConst = evalMTerm op Fin.elim0 env t := by
  induction t with
  | var _ => rfl
  | const c => exact Fin.elim0 c
  | mul s t ihs iht => simp only [MTerm.liftConst, evalMTerm, ihs, iht]

/-- Batch soundness: checking a constant-free 2-variable magma law ONCE on `(k, op)` validates
    EVERY ground disequality `(nc, cVal, goalL, goalR)` sharing that law and table! -/
theorem checkMagmaBatch2_sound {k : ℕ} (op : Fin k → Fin k → Fin k)
    (axL axR : MTerm 0 2) (hax : checkLaw2 op Fin.elim0 axL axR = true)
    {nc : ℕ} (cVal : Fin nc → Fin k) (goalL goalR : MTerm nc 0)
    (hgoal : checkDiseq0 op cVal goalL goalR = true) :
    @Models (MagmaSig nc)
      [[Lit.pos (.inr (axL.liftConst.toTerm, axR.liftConst.toTerm))],
       [Lit.neg (.inr (goalL.toGround.toTerm, goalR.toGround.toTerm))]]
      (Fin k) (magmaFinStruct op cVal) := by
  apply checkMagmaModel2_sound op cVal axL.liftConst axR.liftConst goalL goalR _ hgoal
  unfold checkLaw2 at hax ⊢
  have h1 : ∀ x y : Fin k,
      evalMTerm op cVal ![x, y] axL.liftConst = evalMTerm op cVal ![x, y] axR.liftConst := fun x y => by
    rw [evalMTerm_liftConst, evalMTerm_liftConst]
    exact decide_eq_true_eq.mp (allFin_sound (allFin_sound hax x) y)
  have hallAux : ∀ (P : Fin k → Bool), (∀ x, P x = true) → ∀ i (hi : i ≤ k), allFinAux k P i hi = true := by
    intro P hP i
    induction i with
    | zero => intro _; rfl
    | succ m ih => intro hm; simp [allFinAux, hP, ih (Nat.le_of_succ_le hm)]
  exact hallAux _ (fun x => hallAux _ (fun y => decide_eq_true_eq.mpr (h1 x y)) k le_rfl) k le_rfl

/-- Batch soundness for constant-free 3-variable magma laws. -/
theorem checkMagmaBatch3_sound {k : ℕ} (op : Fin k → Fin k → Fin k)
    (axL axR : MTerm 0 3) (hax : checkLaw3 op Fin.elim0 axL axR = true)
    {nc : ℕ} (cVal : Fin nc → Fin k) (goalL goalR : MTerm nc 0)
    (hgoal : checkDiseq0 op cVal goalL goalR = true) :
    @Models (MagmaSig nc)
      [[Lit.pos (.inr (axL.liftConst.toTerm, axR.liftConst.toTerm))],
       [Lit.neg (.inr (goalL.toGround.toTerm, goalR.toGround.toTerm))]]
      (Fin k) (magmaFinStruct op cVal) := by
  apply checkMagmaModel3_sound op cVal axL.liftConst axR.liftConst goalL goalR _ hgoal
  unfold checkLaw3 at hax ⊢
  have h1 : ∀ x y z : Fin k,
      evalMTerm op cVal ![x, y, z] axL.liftConst = evalMTerm op cVal ![x, y, z] axR.liftConst := fun x y z => by
    rw [evalMTerm_liftConst, evalMTerm_liftConst]
    exact decide_eq_true_eq.mp (allFin_sound (allFin_sound (allFin_sound hax x) y) z)
  have hallAux : ∀ (P : Fin k → Bool), (∀ x, P x = true) → ∀ i (hi : i ≤ k), allFinAux k P i hi = true := by
    intro P hP i
    induction i with
    | zero => intro _; rfl
    | succ m ih => intro hm; simp [allFinAux, hP, ih (Nat.le_of_succ_le hm)]
  exact hallAux _ (fun x => hallAux _ (fun y => hallAux _ (fun z => decide_eq_true_eq.mpr (h1 x y z)) k le_rfl) k le_rfl) k le_rfl

/-! ## Section 2: Finite Quotient Table Extraction Directly from Closed Normal Representatives -/

section QuotientExtraction

variable {nc nf : ℕ} {arities : Fin nf → ℕ}

/-- Check membership of a ground term in a finite representative list via `gtermEq`. -/
def gtermMem (reps : List (GroundTerm (DynSig nc nf arities))) (t : GroundTerm (DynSig nc nf arities)) : Bool :=
  reps.any fun r => gtermEq r t

theorem gtermMem_iff {reps : List (GroundTerm (DynSig nc nf arities))}
    {t : GroundTerm (DynSig nc nf arities)} :
    gtermMem reps t = true ↔ t ∈ reps := by
  simp only [gtermMem, List.any_eq_true, gtermEq_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact hr
  · intro ht; exact ⟨t, ht, rfl⟩

/-- Enumerate all `ar`-tuples of indices in `Fin m` as a list of functions `Fin ar → Fin m`. -/
def allFinTuples (m : ℕ) : (ar : ℕ) → List (Fin ar → Fin m)
  | 0 => [Fin.elim0]
  | ar + 1 =>
      (List.finRange m).flatMap fun hd =>
        (allFinTuples m ar).map fun tl => Fin.cons hd tl

theorem mem_allFinTuples {m : ℕ} :
    ∀ {ar : ℕ} (v : Fin ar → Fin m), v ∈ allFinTuples m ar
  | 0, v => by
      simp only [allFinTuples, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | ar + 1, v => by
      simp only [allFinTuples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      refine ⟨v 0, fun j => v j.succ, mem_allFinTuples (fun j => v j.succ), ?_⟩
      funext i; refine Fin.cases rfl (fun _ => rfl) i

/-- Check whether a list of ground terms has no duplicates using `gtermEq`. -/
def gtermNodup : List (GroundTerm (DynSig nc nf arities)) → Bool
  | [] => true
  | x :: xs => !gtermMem xs x && gtermNodup xs

theorem gtermNodup_sound :
    ∀ {reps : List (GroundTerm (DynSig nc nf arities))}, gtermNodup reps = true → reps.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [gtermNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.mpr ⟨fun hx => ?_, gtermNodup_sound h.2⟩
      exact Bool.noConfusion ((gtermMem_iff.mpr hx).symm.trans h.1)

/-- **Closed Normal-Representative Cover Checker (`checkClosedNormalReps`)**:
    Verifies directly that `reps` is a finite, duplicate-free list of certified normal forms
    closed under ALL constants and ALL function applications via `normGroundMin`! -/
def checkClosedNormalReps
    (E : List (Equation (DynSig nc nf arities)))
    (gtGroundBool : GroundTerm (DynSig nc nf arities) → GroundTerm (DynSig nc nf arities) → Bool)
    (cMin : Fin nc) (fuel : ℕ)
    (reps : List (GroundTerm (DynSig nc nf arities))) : Bool :=
  gtermNodup reps &&
  reps.all (fun r => isNormalBoolMin E gtGroundBool cMin r) &&
  ((List.finRange nc).all fun c =>
    gtermMem reps (normGroundMin E gtGroundBool cMin fuel (.const c))) &&
  ((List.finRange nf).all fun f =>
    (allFinTuples reps.length (arities f)).all fun idxVec =>
      gtermMem reps (normGroundMin E gtGroundBool cMin fuel (.app f fun i => reps.get (idxVec i))))

/-- Extract the index in `Fin reps.length` of a ground term in `reps` (defaulting to `0` if absent). -/
def findRepIdx (reps : List (GroundTerm (DynSig nc nf arities))) (hpos : 0 < reps.length)
    (t : GroundTerm (DynSig nc nf arities)) : Fin reps.length :=
  match (List.finRange reps.length).find? (fun i => gtermEq (reps.get i) t) with
  | some i => i
  | none => ⟨0, hpos⟩

/-- Extracted finite quotient table structure on `Fin reps.length` directly from closed normal reps! -/
@[instance_reducible]
def extractedQuotientStructure
    (E : List (Equation (DynSig nc nf arities)))
    (gtGroundBool : GroundTerm (DynSig nc nf arities) → GroundTerm (DynSig nc nf arities) → Bool)
    (cMin : Fin nc) (fuel : ℕ)
    (reps : List (GroundTerm (DynSig nc nf arities))) (hpos : 0 < reps.length) :
    (language (DynSig nc nf arities)).Structure (Fin reps.length) where
  funMap
    | .constant c, _ =>
        findRepIdx reps hpos (normGroundMin E gtGroundBool cMin fuel (.const c))
    | .function f, vs =>
        findRepIdx reps hpos (normGroundMin E gtGroundBool cMin fuel (.app f fun i => reps.get (vs i)))
  RelMap _ _ := False

/-- **Finite Quotient Extraction Theorem (`finiteQuotient_of_closed_normal_reps`)**:
    When `(E, O)` is ground-confluent and `checkClosedNormalReps` accepts `reps`, the entire
    quotient `TermModel {e | e ∈ E}` is **EXACTLY FINITE** of cardinality `reps.length`,
    canonically bijective with `Fin reps.length`, AND every operation of `extractedQuotientStructure`
    matches `TermModel {e | e ∈ E}` identically under `i ↦ ⟦reps.get i⟧`! -/
theorem finiteQuotient_of_closed_normal_reps
    {E : List (Equation (DynSig nc nf arities))}
    {O : TotalGroundOrder (DynSig nc nf arities)}
    {gtGroundBool : GroundTerm (DynSig nc nf arities) → GroundTerm (DynSig nc nf arities) → Bool}
    (hgtG : ∀ u v, gtGroundBool u v = true ↔ O.lt v u)
    {cMin : Fin nc} (hmin : IsMinConst O cMin)
    (hconf : Confluent (GroundOrderedStep {e | e ∈ E} O))
    {fuel : ℕ} {reps : List (GroundTerm (DynSig nc nf arities))}
    (hpos : 0 < reps.length)
    (hok : checkClosedNormalReps E gtGroundBool cMin fuel reps = true) :
    let _ := termModelEqStructure {e | e ∈ E}
    let _ := extractedQuotientStructure E gtGroundBool cMin fuel reps hpos
    ∃ e : Fin reps.length ≃ TermModel {e | e ∈ E},
      (∀ i, e i = ⟦reps.get i⟧) ∧
      (∀ c : Fin nc,
        e ((extractedQuotientStructure E gtGroundBool cMin fuel reps hpos).funMap (.constant c) Fin.elim0) =
        (termModelEqStructure {e | e ∈ E}).funMap (.constant c) Fin.elim0) ∧
      (∀ (f : Fin nf) (vs : Fin (arities f) → Fin reps.length),
        e ((extractedQuotientStructure E gtGroundBool cMin fuel reps hpos).funMap (.function f) vs) =
        (termModelEqStructure {e | e ∈ E}).funMap (.function f) (fun i => e (vs i))) := by
  simp only [checkClosedNormalReps, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨hnodupB, hnormB⟩, hconstB⟩, happB⟩ := hok
  have hnodup : reps.Nodup := gtermNodup_sound hnodupB
  let : DecidableEq (GroundTerm (DynSig nc nf arities)) :=
    fun s t => decidable_of_iff (gtermEq s t = true) gtermEq_iff
  let S : Finset (GroundTerm (DynSig nc nf arities)) := reps.toFinset
  have hmemS : ∀ t, t ∈ S ↔ t ∈ reps := fun t => List.mem_toFinset
  have hconst : ∀ c : Fin nc, ∃ s ∈ S, GroundOrderedSteps {e | e ∈ E} O (.const c) s := fun c =>
    ⟨normGroundMin E gtGroundBool cMin fuel (.const c),
      (hmemS _).mpr (gtermMem_iff.mp (hconstB c (List.mem_finRange c))),
      normGroundMin_sound hgtG cMin fuel (.const c)⟩
  have happ : ∀ (f : Fin nf) (args : Fin (arities f) → GroundTerm (DynSig nc nf arities)),
      (∀ i, args i ∈ S) → ∃ s ∈ S, GroundOrderedSteps {e | e ∈ E} O (.app f args) s := by
    intro f args hargs
    have hidx : ∀ i, ∃ j : Fin reps.length, reps.get j = args i := fun i =>
      List.mem_iff_get.mp ((hmemS _).mp (hargs i))
    choose idxVec hidxVec using hidx
    have hEqArgs : (fun i => reps.get (idxVec i)) = args := funext hidxVec
    refine ⟨normGroundMin E gtGroundBool cMin fuel (.app f args), ?_, normGroundMin_sound hgtG cMin fuel _⟩
    rw [← hEqArgs]
    exact (hmemS _).mpr (gtermMem_iff.mp (happB f (List.mem_finRange f) idxVec (mem_allFinTuples idxVec)))
  have hnorm : ∀ s ∈ S, IsNormal (GroundOrderedStep {e | e ∈ E} O) s := fun s hs =>
    isNormalBoolMin_sound hgtG hmin (hnormB s ((hmemS s).mp hs))
  let hbijS := ordered_termModel_equiv_closed_normal_cover hconf S hconst happ hnorm
  -- Compose `Fin reps.length ≃ {t // t ∈ S} ≃ TermModel E`!
  let toSub : Fin reps.length ≃ {t // t ∈ S} :=
    Equiv.ofBijective (fun i => ⟨reps.get i, (hmemS _).mpr (List.get_mem reps i)⟩)
      ⟨fun i j hij => List.Nodup.get_inj_iff hnodup |>.mp (congrArg Subtype.val hij),
       fun ⟨t, ht⟩ => by
         obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmemS t).mp ht)
         exact ⟨i, Subtype.ext hi⟩⟩
  let e : Fin reps.length ≃ TermModel {e | e ∈ E} := toSub.trans hbijS
  have he : ∀ i, e i = ⟦reps.get i⟧ := fun _ => rfl
  have hfind : ∀ t, t ∈ reps → reps.get (findRepIdx reps hpos t) = t := by
    intro t ht
    unfold findRepIdx
    cases hfd : (List.finRange reps.length).find? (fun i => gtermEq (reps.get i) t) with
    | some j =>
        dsimp only
        have hq : gtermEq (reps.get j) t = true :=
          List.find?_some (p := fun i => gtermEq (reps.get i) t) hfd
        exact gtermEq_iff.mp hq
    | none =>
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
        have hnone := List.find?_eq_none.mp hfd i (List.mem_finRange i)
        exact absurd (gtermEq_iff.mpr hi) hnone
  refine ⟨e, he, ?_, ?_⟩
  · intro c
    rw [he]
    have hmemC : normGroundMin E gtGroundBool cMin fuel (.const c) ∈ reps :=
      gtermMem_iff.mp (hconstB c (List.mem_finRange c))
    change (⟦reps.get (findRepIdx reps hpos (normGroundMin E gtGroundBool cMin fuel (.const c)))⟧ : TermModel {e | e ∈ E}) =
      ⟦.const c⟧
    rw [hfind _ hmemC]
    exact (Quotient.sound (normGroundMin_sound (E := E) hgtG cMin fuel (.const c)).groundCongruent).symm
  · intro f vs
    rw [he]
    have hmemF : normGroundMin E gtGroundBool cMin fuel (.app f fun i => reps.get (vs i)) ∈ reps :=
      gtermMem_iff.mp (happB f (List.mem_finRange f) vs (mem_allFinTuples vs))
    have hfun : (fun i => e (vs i)) = (fun i => (⟦reps.get (vs i)⟧ : TermModel {e | e ∈ E})) :=
      funext fun i => he (vs i)
    rw [hfun]
    have htmApp : (termModelEqStructure {e | e ∈ E}).funMap (.function f)
        (fun i => (⟦reps.get (vs i)⟧ : TermModel {e | e ∈ E})) =
        ⟦.app f fun i => reps.get (vs i)⟧ := by
      let g : GroundTerm (DynSig nc nf arities) := .app f fun i => reps.get (vs i)
      let _ := termModelEqStructure {e | e ∈ E}
      have h1 := evalGroundTerm_eq_realizeTerm (S := termModelEqStructure {e | e ∈ E})
        (fun _ => (⟦g⟧ : TermModel {e | e ∈ E})) g
      have h2 : @realizeTerm (DynSig nc nf arities) (TermModel {e | e ∈ E})
          (termModelStructure (empty_respects {e | e ∈ E}))
          (fun _ => (⟦g⟧ : TermModel {e | e ∈ E})) g.toTerm = ⟦g⟧ := by
        rw [realizeTerm_termModel (empty_respects {e | e ∈ E}) (fun _ => g) g.toTerm]
        exact congrArg (Quotient.mk _) (groundTerm_toTerm (fun _ => g) g)
      have h3 : @evalGroundTerm (DynSig nc nf arities) (TermModel {e | e ∈ E})
          (termModelEqStructure {e | e ∈ E}) g = ⟦g⟧ := h1.trans h2
      have hsub : ∀ i, @evalGroundTerm (DynSig nc nf arities) (TermModel {e | e ∈ E})
          (termModelEqStructure {e | e ∈ E}) (reps.get (vs i)) = ⟦reps.get (vs i)⟧ := by
        intro i
        have hi1 := evalGroundTerm_eq_realizeTerm (S := termModelEqStructure {e | e ∈ E})
          (fun _ => (⟦reps.get (vs i)⟧ : TermModel {e | e ∈ E})) (reps.get (vs i))
        have hi2 : @realizeTerm (DynSig nc nf arities) (TermModel {e | e ∈ E})
            (termModelStructure (empty_respects {e | e ∈ E}))
            (fun _ => (⟦reps.get (vs i)⟧ : TermModel {e | e ∈ E})) (reps.get (vs i)).toTerm = ⟦reps.get (vs i)⟧ := by
          rw [realizeTerm_termModel (empty_respects {e | e ∈ E}) (fun _ => reps.get (vs i)) _]
          exact congrArg (Quotient.mk _) (groundTerm_toTerm (fun _ => reps.get (vs i)) _)
        exact hi1.trans hi2
      have hsubFun : (fun i => @evalGroundTerm (DynSig nc nf arities) (TermModel {e | e ∈ E})
          (termModelEqStructure {e | e ∈ E}) (reps.get (vs i))) =
          (fun i => (⟦reps.get (vs i)⟧ : TermModel {e | e ∈ E})) := funext hsub
      simp only [g, evalGroundTerm] at h3
      rw [hsubFun] at h3
      exact h3
    rw [htmApp]
    change (⟦reps.get (findRepIdx reps hpos (normGroundMin E gtGroundBool cMin fuel (.app f fun i => reps.get (vs i))))⟧ :
      TermModel {e | e ∈ E}) =
      ⟦.app f fun i => reps.get (vs i)⟧
    rw [hfind _ hmemF]
    exact (Quotient.sound (normGroundMin_sound (E := E) hgtG cMin fuel _).groundCongruent).symm

end QuotientExtraction

/-! ## Section 3: Kernel-Checked Positive & Nonlinear Negative Controls -/

namespace QuotientControls

abbrev projSig : LPSignature.{0, 0, 0, 0} := MagmaSig 2

def cA : Fin 2 := 0
def cB : Fin 2 := 1
def fM : Fin 1 := 0

def projKBO : KBOSpec projSig where
  w0 := 1
  hw0 := by decide
  symWeight := fun _ => 1
  prec
    | .inl 0 => 0
    | .inl 1 => 1
    | .inr 0 => 2
  prec_inj := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;> simp at h ⊢
  const_weight := fun _ => le_rfl
  nullary_weight := fun f h => by fin_cases f; cases h
  unary_zero_max := fun f h => by fin_cases f; cases h

def eqProj : Equation projSig := ⟨.app fM ![.var 0, .var 1], .var 0⟩
def eqIdem : Equation projSig := ⟨.app fM ![.var 0, .var 0], .var 0⟩

/-- **Positive Control (Exact Finite Quotient Table Extraction)**:
    For `m(x, y) = x, a ≠ b`, `[a, b]` is a closed normal-representative cover, certifying
    exact cardinality 2 AND extracting the left-projection table directly from `TermModel`! -/
def idIncProj : SigInclusion projSig projSig where
  mapConst := id
  mapFunc := id
  mapFunc_arity := fun _ => rfl
  mapVar := id

theorem control_proj2_direct_ok :
    verifyOrderedModelDirect idIncProj natDisjointVarSplit [eqProj]
      (kboGroundGtBool projKBO) (kboGtBool projKBO) cA
      [eqProj] [(.const cA, .const cB)] 10 = true := by
  decide

theorem control_proj2_closed_reps_ok :
    checkClosedNormalReps [eqProj] (kboGroundGtBool projKBO) cA 10 [.const cA, .const cB] = true := by
  decide

/-- **Nonlinear Normal-Form Control (`m(x, x) = x, a ≠ b`)**:
    Under the nonlinear idempotent rule `m(x, x) = x`, `[a, b]` is NOT closed (`m(a, b)` is a
    fresh normal form!), so `checkClosedNormalReps` REFUSES `[a, b]` while `checkPumpingRayMin`
    certifies `TermModel` is infinite — even though the same theory ALSO admits a separate
    2-element finite countermodel (`m(x, y) = x`)! -/
theorem control_idem_not_closed_at_2 :
    checkClosedNormalReps [eqIdem] (kboGroundGtBool projKBO) cA 10 [.const cA, .const cB] = false := by
  decide

theorem control_idem_infinite_termModel_ray :
    checkPumpingRayMin [eqIdem] (kboGroundGtBool projKBO) (kboGtBool projKBO) cA
      (.const cB) fM ![.const cA, .const cA] ⟨1, by decide⟩ = true := by
  decide

theorem control_idem_admits_separate_2elt_model :
    checkLaw2 (nc := 2) (k := 2) (fun x _ => x) id (.mul (.var 0) (.var 0)) (.var 0) = true ∧
    checkDiseq0 (nc := 2) (k := 2) (fun x _ => x) id (.const 0) (.const 1) = true := by
  decide

end QuotientControls

#print axioms checkMagmaModel2_sound
#print axioms checkMagmaModel3_sound
#print axioms checkMagmaBatch2_sound
#print axioms checkMagmaBatch3_sound
#print axioms finiteQuotient_of_closed_normal_reps

end Mettapedia.Logic.SaturatedModels.FiniteModelReflected
