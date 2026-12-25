module

public import Mettapedia.Logic.SaturatedModels.EffectiveModelBoundaries
public import Mettapedia.Logic.SaturatedModels.OrderedCompletionReflected

/-!
# An executable candidate model for finite clause sets under a Knuth–Bendix order

Constructs the complete source-to-observer pipeline for ground equational
superposition (`SuperpositionCompleteness.lean`) directly from finite first-order
syntax `(Σ, S, KBOSpec)` with **no user-supplied enumeration, sorting, or coverage
arguments**:

1. **Computable KBO `LinearOrder`, `WellFoundedLT`, and `GroundSimplification`**
   instances backed by `kboGroundGtBool` and `gtermEq` (zero `Classical.dec`).
2. **Executable typed ground-term enumerator** (`enumTermsBounded`,
   `enumGroundTermsLe`) through the positive-weight KBO bound
   `kbo_groundSize_le_two_weight`, handling arbitrary arity vectors, nullary
   function symbols, and nonempty-domain witnesses, with exact two-way coverage
   (`mem_enumGroundTermsLe_iff`) and an explicit computable size bound
   (`enumTermsBounded_length_le`).
3. **Executable finite-source grounding** (`enumGroundClausesRaw`) covering every
   ground substitution whose oriented instance lies below `m` — including
   right-only variables, unused variables, symmetric sides, repeated literals, and
   equal-weight ties (`mem_enumGroundClausesRaw_iff`).
4. **Computable `ClauseLT` strict sorting and multiset deduplication**
   (`sortDedupClauses`) via descending-sorted literal lists, preserving literal
   multiplicities (`sortDedupClauses_strictlySorted`, `sortDedupClauses_mem_iff`).
5. **Single composed evaluator** `evalFiniteS` with unconditional exact semantics
   on arbitrary (saturated or unsaturated) finite source lists (`evalFiniteS_iff`),
   full congruence & source-clause satisfaction on consistent saturated inputs
   (`evalFiniteS_saturated_model`), a semantics-preserving predicate-to-equality
   translation (`PredToEq`), a zero-weight unary infinite-initial-segment control
   (`ZeroWeightUnaryControl`), and kernel-executed non-unit controls (`by decide`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteSourceSuperposition

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.OrderedReflected
open Mettapedia.Logic.SaturatedModels.EffectiveBoundaries
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

/-! ==========================================================================
    Section 1: Computable KBO linear order & ground simplification
    ========================================================================== -/

section ComputableKBOOrder

variable {σ : LPSignature} [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Computable `DecidableEq` on `GroundTerm σ` backed by `gtermEq`. -/
@[instance_reducible]
def instDecidableEqGroundTerm : DecidableEq (GroundTerm σ) :=
  fun s t => decidable_of_iff (gtermEq s t = true) gtermEq_iff

/-- Strict KBO less-than predicate `s < t ↔ kboGroundGt spec t s`. -/
def kboLt (spec : KBOSpec σ) (s t : GroundTerm σ) : Prop :=
  kboGroundGt spec t s

/-- Non-strict KBO less-or-equal predicate `s ≤ t ↔ s = t ∨ kboGroundGt spec t s`. -/
def kboLe (spec : KBOSpec σ) (s t : GroundTerm σ) : Prop :=
  s = t ∨ kboGroundGt spec t s

/-- Computable `DecidableRel (kboLt spec)`. -/
@[instance_reducible]
def instDecidableKboLt (spec : KBOSpec σ) : DecidableRel (kboLt spec) :=
  fun s t => decidable_of_iff (kboGroundGtBool spec t s = true) (kboGroundGtBool_iff spec t s)

/-- Computable `DecidableRel (kboLe spec)`. -/
@[instance_reducible]
def instDecidableKboLe (spec : KBOSpec σ) : DecidableRel (kboLe spec) :=
  fun s t =>
    decidable_of_iff (gtermEq s t = true ∨ kboGroundGtBool spec t s = true)
      (by simp [kboLe, gtermEq_iff, kboGroundGtBool_iff])

/-- Computable `LinearOrder (GroundTerm σ)` induced by any admissible `KBOSpec σ`. -/
@[instance_reducible]
def kboLinearOrder (spec : KBOSpec σ) : LinearOrder (GroundTerm σ) where
  le := kboLe spec
  lt := kboLt spec
  le_refl s := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (kboGroundGt_trans spec h2 h1)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · exact kboGroundGt_irrefl spec _ h
      · exact kboGroundGt_irrefl spec _ (kboGroundGt_trans spec h hba)
    · rintro ⟨rfl | h, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact h
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exact (kboGroundGt_irrefl spec _ (kboGroundGt_trans spec h1 h2)).elim
  le_total a b := by
    rcases kboGroundGt_trich spec a b with rfl | hgt | hlt
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr hgt)
    · exact Or.inl (Or.inr hlt)
  toDecidableLE := instDecidableKboLe spec
  toDecidableEq := instDecidableEqGroundTerm
  toDecidableLT := instDecidableKboLt spec

theorem kboWellFoundedLT (spec : KBOSpec σ) :
    @WellFoundedLT (GroundTerm σ) (kboLinearOrder spec).toLT :=
  ⟨(kboGroundGt_wf spec).apply⟩

theorem kboGroundSimplification (spec : KBOSpec σ) :
    @Superposition.GroundSimplification σ (kboLinearOrder spec) := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  exact
    { monotone := fun f args i a hlt => by
        have hupd : Function.update (Function.update args i a) i (args i) = args := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have hstep := kboGroundGt_app_update spec f (Function.update args i a) i
          hlt (Function.update_self i a args)
        rwa [hupd] at hstep
      subterm := fun f args i =>
        kboGroundGt_subterm spec f args i }

theorem kboLe_weight_le (spec : KBOSpec σ) {s t : GroundTerm σ}
    (h : (kboLinearOrder spec).le s t) :
    spec.groundWeight s ≤ spec.groundWeight t := by
  rcases h with rfl | hgt
  · exact le_rfl
  · exact kboGroundGt_weight_le spec hgt

end ComputableKBOOrder

/-! ==========================================================================
    Section 2: Executable typed ground-term enumeration & size bound
    ========================================================================== -/

section GroundTermEnumeration

/-- Enumerate all `k`-tuples `Fin k → α` with entries drawn from `L`. -/
def enumFinVec {α : Type*} (L : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => L.flatMap fun hd => (enumFinVec L k).map (Fin.cons hd)

theorem mem_enumFinVec_iff {α : Type*} {L : List α} :
    ∀ {k : ℕ} {v : Fin k → α}, v ∈ enumFinVec L k ↔ ∀ i : Fin k, v i ∈ L
  | 0, v => by
      simp only [enumFinVec, List.mem_singleton]
      constructor
      · intro hv i; exact Fin.elim0 i
      · intro _; funext i; exact Fin.elim0 i
  | k + 1, v => by
      simp only [enumFinVec, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨hd, hhd, tl, htl, rfl⟩ i
        refine Fin.cases hhd (fun j => ?_) i
        exact (mem_enumFinVec_iff.mp htl) j
      · intro hall
        refine ⟨v 0, hall 0, fun j => v j.succ,
          mem_enumFinVec_iff.mpr (fun j => hall j.succ), ?_⟩
        funext i
        refine Fin.cases rfl (fun _ => rfl) i

theorem enumFinVec_length {α : Type*} (L : List α) :
    ∀ k : ℕ, (enumFinVec L k).length = L.length ^ k
  | 0 => by simp [enumFinVec]
  | k + 1 => by
      simp only [enumFinVec, List.length_flatMap, List.length_map, enumFinVec_length L k]
      rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.pow_succ']

/-- Executable enumeration of ground terms of structural size `≤ n` and KBO weight `≤ W`.
    Filters by weight at every recursion level so intermediate lists remain compact. -/
def enumTermsBounded {σ : LPSignature}
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (spec : KBOSpec σ) (W : ℕ) : ℕ → List (GroundTerm σ)
  | 0 => []
  | n + 1 =>
      let prev := enumTermsBounded consts funcs spec W n
      let cs := (consts.map GroundTerm.const).filter (fun t => decide (groundWeightFast spec t ≤ W))
      let fs := funcs.flatMap fun f =>
        if spec.symWeight (.inr f) ≤ W then
          ((enumFinVec prev (σ.functionArity f)).map (.app f)).filter
            (fun t => decide (groundWeightFast spec t ≤ W))
        else []
      cs ++ fs

theorem weight_le_of_mem_enumTermsBounded {σ : LPSignature}
    {consts : List σ.constants} {funcs : List σ.functionSymbols}
    {spec : KBOSpec σ} {W n : ℕ} {t : GroundTerm σ}
    (h : t ∈ enumTermsBounded consts funcs spec W n) :
    spec.groundWeight t ≤ W := by
  cases n with
  | zero => simp [enumTermsBounded] at h
  | succ n =>
      simp only [enumTermsBounded, List.mem_append, List.mem_filter, List.mem_map,
        List.mem_flatMap, decide_eq_true_eq] at h
      rcases h with ⟨_, hw⟩ | ⟨f, _, hf⟩
      · rwa [groundWeightFast_eq] at hw
      · split at hf
        · simp only [List.mem_filter, decide_eq_true_eq] at hf
          have hf2 := hf.2
          rwa [groundWeightFast_eq] at hf2
        · simp at hf

theorem mem_enumTermsBounded_of_size_weight {σ : LPSignature}
    {consts : List σ.constants} {funcs : List σ.functionSymbols}
    (hConsts : ∀ c : σ.constants, c ∈ consts)
    (hFuncs : ∀ f : σ.functionSymbols, f ∈ funcs)
    (spec : KBOSpec σ) (W : ℕ) :
    ∀ (t : GroundTerm σ) (n : ℕ),
      groundTermSize t ≤ n → spec.groundWeight t ≤ W →
      t ∈ enumTermsBounded consts funcs spec W n
  | .const c, 0, hsz, _ => by simp [groundTermSize] at hsz
  | .const c, n + 1, _, hw => by
      simp only [enumTermsBounded, List.mem_append, List.mem_filter, List.mem_map,
        decide_eq_true_eq, groundWeightFast_eq]
      left
      exact ⟨⟨c, hConsts c, rfl⟩, hw⟩
  | .app f args, 0, hsz, _ => by simp [groundTermSize] at hsz
  | .app f args, n + 1, hsz, hw => by
      simp only [enumTermsBounded, List.mem_append, List.mem_flatMap]
      right
      have hfw : spec.symWeight (.inr f) ≤ W := by
        simp only [KBOSpec.groundWeight] at hw; omega
      refine ⟨f, hFuncs f, ?_⟩
      simp only [hfw, ↓reduceIte, List.mem_filter, List.mem_map, decide_eq_true_eq,
        groundWeightFast_eq]
      refine ⟨⟨args, mem_enumFinVec_iff.mpr (fun i => ?_), rfl⟩, hw⟩
      have harg_sz : groundTermSize (args i) ≤ n := by
        have hlt : groundTermSize (args i) < groundTermSize (.app f args) := by
          have hm := Finset.single_le_sum (f := fun k => groundTermSize (args k))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [groundTermSize]; omega
        omega
      have harg_w : spec.groundWeight (args i) ≤ W := by
        have hm := Finset.single_le_sum (f := fun k => spec.groundWeight (args k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [KBOSpec.groundWeight] at hw
        omega
      exact mem_enumTermsBounded_of_size_weight hConsts hFuncs spec W (args i) n harg_sz harg_w

/-- Explicit computable upper bound on the number of enumerated ground terms at depth `n`
    for a signature with `C` constants, `F` function symbols, and max arity `A`. -/
def termEnumBound (C F A : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => C + F * (max 1 (termEnumBound C F A n)) ^ A

theorem enumTermsBounded_length_le {σ : LPSignature}
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (spec : KBOSpec σ) (W A : ℕ)
    (hA : ∀ f ∈ funcs, σ.functionArity f ≤ A) :
    ∀ n : ℕ, (enumTermsBounded consts funcs spec W n).length ≤
      termEnumBound consts.length funcs.length A n
  | 0 => by simp [enumTermsBounded, termEnumBound]
  | n + 1 => by
      simp only [enumTermsBounded, List.length_append, termEnumBound]
      have hcs : ((consts.map GroundTerm.const).filter
          (fun t => decide (groundWeightFast spec t ≤ W))).length ≤ consts.length := by
        calc _ ≤ (consts.map GroundTerm.const).length := List.length_filter_le _ _
             _ = consts.length := List.length_map _
      have ih := enumTermsBounded_length_le consts funcs spec W A hA n
      set prev := enumTermsBounded consts funcs spec W n
      have hfs : (funcs.flatMap fun f =>
          if spec.symWeight (.inr f) ≤ W then
            ((enumFinVec prev (σ.functionArity f)).map (.app f)).filter
              (fun t => decide (groundWeightFast spec t ≤ W))
          else []).length ≤ funcs.length * (max 1 (termEnumBound consts.length funcs.length A n)) ^ A := by
        rw [List.length_flatMap]
        have hstep : ∀ (fs : List σ.functionSymbols),
            (∀ f ∈ fs, σ.functionArity f ≤ A) →
            (fs.map fun f =>
              (if spec.symWeight (.inr f) ≤ W then
                ((enumFinVec prev (σ.functionArity f)).map (.app f)).filter
                  (fun t => decide (groundWeightFast spec t ≤ W))
              else []).length).sum ≤
            fs.length * (max 1 (termEnumBound consts.length funcs.length A n)) ^ A := by
          intro fs hfsA
          induction fs with
          | nil => simp
          | cons f tl ihtl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have hfA : σ.functionArity f ≤ A := hfsA f List.mem_cons_self
              have hhead : (if spec.symWeight (.inr f) ≤ W then
                  ((enumFinVec prev (σ.functionArity f)).map (.app f)).filter
                    (fun t => decide (groundWeightFast spec t ≤ W))
                else []).length ≤ (max 1 (termEnumBound consts.length funcs.length A n)) ^ A := by
                split
                · calc _ ≤ ((enumFinVec prev (σ.functionArity f)).map (GroundTerm.app f)).length :=
                          List.length_filter_le _ _
                       _ = prev.length ^ σ.functionArity f := by
                          rw [List.length_map, enumFinVec_length]
                       _ ≤ (max 1 (termEnumBound consts.length funcs.length A n)) ^ σ.functionArity f :=
                          Nat.pow_le_pow_left (le_trans ih (le_max_right 1 _)) _
                       _ ≤ (max 1 (termEnumBound consts.length funcs.length A n)) ^ A :=
                          Nat.pow_le_pow_right (le_max_left 1 _) hfA
                · exact Nat.zero_le _
              have htail := ihtl (fun g hg => hfsA g (List.mem_cons_of_mem _ hg))
              omega
        exact hstep funcs hA
      omega

/-- Executable enumeration of the **exact initial segment** `{ t : GroundTerm σ | t ≤ m }`
    under any admissible positive-weight KBO. -/
def enumGroundTermsLe {σ : LPSignature}
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (spec : KBOSpec σ) (m : GroundTerm σ) : List (GroundTerm σ) :=
  let W := groundWeightFast spec m
  (enumTermsBounded consts funcs spec W (2 * W)).filter
    (fun t => gtermEq t m || kboGroundGtBool spec m t)

theorem mem_enumGroundTermsLe_iff {σ : LPSignature}
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {consts : List σ.constants} {funcs : List σ.functionSymbols}
    (hConsts : ∀ c : σ.constants, c ∈ consts)
    (hFuncs : ∀ f : σ.functionSymbols, f ∈ funcs)
    (spec : KBOSpec σ)
    (hNoZeroUnary : ∀ f : σ.functionSymbols, σ.functionArity f = 1 → 0 < spec.symWeight (.inr f))
    (m t : GroundTerm σ) :
    t ∈ enumGroundTermsLe consts funcs spec m ↔ (kboLinearOrder spec).le t m := by
  simp only [enumGroundTermsLe, List.mem_filter, Bool.or_eq_true, gtermEq_iff,
    kboGroundGtBool_iff, groundWeightFast_eq]
  constructor
  · intro h; exact h.2
  · intro hle
    refine ⟨?_, hle⟩
    have hw : spec.groundWeight t ≤ spec.groundWeight m := kboLe_weight_le spec hle
    have hsz : groundTermSize t ≤ 2 * spec.groundWeight m := by
      have h2 := kbo_groundSize_le_two_weight spec hNoZeroUnary t
      omega
    exact mem_enumTermsBounded_of_size_weight hConsts hFuncs spec (spec.groundWeight m) t
      (2 * spec.groundWeight m) hsz hw

end GroundTermEnumeration

/-! ==========================================================================
    Section 3: Finite first-order equational clauses & exact grounding
    ========================================================================== -/

section FiniteSourceGrounding

/-- An open first-order equational literal `lhs ≈ rhs` or `lhs ≉ rhs`. -/
structure OpenEqLit (σ : LPSignature) where
  lhs : Term σ
  negative : Bool
  rhs : Term σ

/-- A finite first-order equational clause schema (list of open literals). -/
abbrev OpenEqClause (σ : LPSignature) := List (OpenEqLit σ)

/-- Ground an open equational clause under `γ` into oriented `Superposition.Lit`s. -/
def groundOpenClause {σ : LPSignature} [LinearOrder (GroundTerm σ)]
    (γ : Grounding σ) (C : OpenEqClause σ) : List (Superposition.Lit (GroundTerm σ)) :=
  C.map fun lit => Superposition.Lit.make lit.negative (γ.groundTerm lit.lhs) (γ.groundTerm lit.rhs)

/-- The full ground clause set `Gnd(S)` generated by a finite list of open clause schemas `S`. -/
def groundingOf {σ : LPSignature} [LinearOrder (GroundTerm σ)]
    (S : List (OpenEqClause σ)) : Set (Superposition.Clause (GroundTerm σ)) :=
  { D | ∃ C ∈ S, ∃ γ : Grounding σ, D = Multiset.ofList (groundOpenClause γ C) }

/-- Deduplicated list of all variables occurring in an open clause (both sides of every literal). -/
def openClauseVars {σ : LPSignature} [DecidableEq σ.vars] (C : OpenEqClause σ) : List σ.vars :=
  (C.flatMap fun lit => termVarsList lit.lhs ++ termVarsList lit.rhs).eraseDups

theorem mem_openClauseVars_iff {σ : LPSignature} [DecidableEq σ.vars]
    {C : OpenEqClause σ} {x : σ.vars} :
    x ∈ openClauseVars C ↔ ∃ lit ∈ C, varOccurs x lit.lhs ∨ varOccurs x lit.rhs := by
  simp only [openClauseVars, List.mem_eraseDups, List.mem_flatMap, List.mem_append,
    mem_termVarsList_iff]

/-- Every occurring variable's ground image is a (possibly improper) subterm of the grounded term,
    hence bounded above by it in any `GroundSimplification` order. -/
theorem grounding_var_le_groundTerm {σ : LPSignature}
    [LinearOrder (GroundTerm σ)] [Superposition.GroundSimplification σ]
    (γ : Grounding σ) {x : σ.vars} :
    ∀ {t : Term σ}, varOccurs x t → γ x ≤ γ.groundTerm t
  | .var y, h => by
      simp only [varOccurs] at h; subst h; exact le_rfl
  | .const _, h => False.elim h
  | .app f ts, ⟨i, hi⟩ =>
      (grounding_var_le_groundTerm γ hi).trans
        (Superposition.GroundSimplification.subterm f (fun j => γ.groundTerm (ts j)) i).le

/-- **Subterm Variable Bound (including right-only variables)**:
    If every literal of `groundOpenClause γ C` has `lhs ≤ m`, then every variable occurring
    anywhere in `C` satisfies `γ x ≤ m`. -/
theorem clause_var_le_of_trunc {σ : LPSignature} [DecidableEq σ.vars]
    [LinearOrder (GroundTerm σ)] [Superposition.GroundSimplification σ]
    {C : OpenEqClause σ} {γ : Grounding σ} {m : GroundTerm σ}
    (htrunc : ∀ L ∈ groundOpenClause γ C, L.lhs ≤ m)
    {x : σ.vars} (hx : x ∈ openClauseVars C) :
    γ x ≤ m := by
  obtain ⟨lit, hlitC, hxL | hxR⟩ := mem_openClauseVars_iff.mp hx
  · have hmem : Superposition.Lit.make lit.negative (γ.groundTerm lit.lhs) (γ.groundTerm lit.rhs) ∈
        groundOpenClause γ C := List.mem_map.mpr ⟨lit, hlitC, rfl⟩
    have hle := htrunc _ hmem
    simp only [Superposition.Lit.make_lhs] at hle
    exact (grounding_var_le_groundTerm γ hxL).trans ((le_max_left _ _).trans hle)
  · have hmem : Superposition.Lit.make lit.negative (γ.groundTerm lit.lhs) (γ.groundTerm lit.rhs) ∈
        groundOpenClause γ C := List.mem_map.mpr ⟨lit, hlitC, rfl⟩
    have hle := htrunc _ hmem
    simp only [Superposition.Lit.make_lhs] at hle
    exact (grounding_var_le_groundTerm γ hxR).trans ((le_max_right _ _).trans hle)

/-- Grounding a term depends only on variables occurring in it. -/
theorem groundTerm_congr_vars {σ : LPSignature} {γ₁ γ₂ : Grounding σ} :
    ∀ {t : Term σ}, (∀ x, varOccurs x t → γ₁ x = γ₂ x) → γ₁.groundTerm t = γ₂.groundTerm t
  | .var y, h => h y rfl
  | .const _, _ => rfl
  | .app f ts, h => by
      simp only [Grounding.groundTerm]
      congr 1; funext i
      exact groundTerm_congr_vars fun x hx => h x ⟨i, hx⟩

/-- Grounding a clause depends only on variables in `openClauseVars C` (unused variables are irrelevant). -/
theorem groundOpenClause_congr {σ : LPSignature} [DecidableEq σ.vars] [LinearOrder (GroundTerm σ)]
    {C : OpenEqClause σ} {γ₁ γ₂ : Grounding σ}
    (h : ∀ x ∈ openClauseVars C, γ₁ x = γ₂ x) :
    groundOpenClause γ₁ C = groundOpenClause γ₂ C := by
  unfold groundOpenClause
  refine List.map_congr_left fun lit hlit => ?_
  have hL : γ₁.groundTerm lit.lhs = γ₂.groundTerm lit.lhs :=
    groundTerm_congr_vars fun x hx => h x (mem_openClauseVars_iff.mpr ⟨lit, hlit, Or.inl hx⟩)
  have hR : γ₁.groundTerm lit.rhs = γ₂.groundTerm lit.rhs :=
    groundTerm_congr_vars fun x hx => h x (mem_openClauseVars_iff.mpr ⟨lit, hlit, Or.inr hx⟩)
  rw [hL, hR]

/-- Enumerate all groundings on a finite variable list `vs` with values in `dom`,
    defaulting unused variables outside `vs` to a nonempty-domain witness `d₀`. -/
def enumGroundingsOn {σ : LPSignature} [DecidableEq σ.vars]
    (d₀ : GroundTerm σ) (dom : List (GroundTerm σ)) : List σ.vars → List (Grounding σ)
  | [] => [fun _ => d₀]
  | x :: xs =>
      dom.flatMap fun v =>
        (enumGroundingsOn d₀ dom xs).map fun γ =>
          fun y => if y = x then v else γ y

theorem mem_enumGroundingsOn_exists {σ : LPSignature} [DecidableEq σ.vars]
    (d₀ : GroundTerm σ) (dom : List (GroundTerm σ)) :
    ∀ (vs : List σ.vars) (γ : Grounding σ),
      (∀ x ∈ vs, γ x ∈ dom) →
      ∃ γ' ∈ enumGroundingsOn d₀ dom vs, ∀ x ∈ vs, γ' x = γ x
  | [], _, _ => ⟨fun _ => d₀, List.mem_singleton_self _, fun _ h => by simp at h⟩
  | x :: xs, γ, hall => by
      obtain ⟨γ₁, hγ₁_mem, hγ₁_eq⟩ :=
        mem_enumGroundingsOn_exists d₀ dom xs γ (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      refine ⟨fun y => if y = x then γ x else γ₁ y, ?_, ?_⟩
      · show (fun y => if y = x then γ x else γ₁ y) ∈
            dom.flatMap (fun v => (enumGroundingsOn d₀ dom xs).map (fun γ' y => if y = x then v else γ' y))
        exact List.mem_flatMap.mpr ⟨γ x, hall x List.mem_cons_self,
          List.mem_map.mpr ⟨γ₁, hγ₁_mem, rfl⟩⟩
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · rcases List.mem_cons.mp hy with rfl | hyxs
          · exact absurd rfl hyx
          · simp [hyx, hγ₁_eq y hyxs]

/-- Raw executable enumeration of all ground instances of `S` lying in `truncClauses (groundingOf S) m`. -/
def enumGroundClausesRaw {σ : LPSignature}
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (spec : KBOSpec σ) (d₀ : GroundTerm σ)
    (S : List (OpenEqClause σ)) (m : GroundTerm σ) :
    List (List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))) :=
  letI := kboLinearOrder spec
  let dom := enumGroundTermsLe consts funcs spec m
  S.flatMap fun C =>
    let vs := openClauseVars C
    ((enumGroundingsOn d₀ dom vs).map (fun γ => groundOpenClause γ C)).filter
      (fun gC => gC.all (fun L => decide (L.lhs ≤ m)))

theorem mem_enumGroundClausesRaw_iff {σ : LPSignature}
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {consts : List σ.constants} {funcs : List σ.functionSymbols}
    (hConsts : ∀ c : σ.constants, c ∈ consts)
    (hFuncs : ∀ f : σ.functionSymbols, f ∈ funcs)
    (spec : KBOSpec σ)
    (hNoZeroUnary : ∀ f : σ.functionSymbols, σ.functionArity f = 1 → 0 < spec.symWeight (.inr f))
    (d₀ : GroundTerm σ) (S : List (OpenEqClause σ)) (m : GroundTerm σ)
    (D : @Superposition.Clause (GroundTerm σ) (kboLinearOrder spec)) :
    letI := kboLinearOrder spec
    D ∈ truncClauses (groundingOf S) m ↔
      D ∈ (enumGroundClausesRaw consts funcs spec d₀ S m).map Multiset.ofList := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
  simp only [truncClauses, Set.mem_ofPred_eq, groundingOf, enumGroundClausesRaw,
    List.mem_map, List.mem_flatMap, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨C, hCS, γ, rfl⟩, hle⟩
    have hle_list : ∀ L ∈ groundOpenClause γ C, L.lhs ≤ m :=
      fun L hL => hle L (Multiset.mem_coe.mpr hL)
    have hvars : ∀ x ∈ openClauseVars C, γ x ∈ enumGroundTermsLe consts funcs spec m :=
      fun x hx => (mem_enumGroundTermsLe_iff hConsts hFuncs spec hNoZeroUnary m (γ x)).mpr
        (clause_var_le_of_trunc hle_list hx)
    obtain ⟨γ', hγ'_mem, hγ'_eq⟩ :=
      mem_enumGroundingsOn_exists d₀ (enumGroundTermsLe consts funcs spec m) (openClauseVars C) γ hvars
    have hcl_eq : groundOpenClause γ' C = groundOpenClause γ C :=
      groundOpenClause_congr hγ'_eq
    refine ⟨groundOpenClause γ' C, ⟨C, hCS, ⟨γ', hγ'_mem, rfl⟩, ?_⟩, congrArg Multiset.ofList hcl_eq⟩
    rw [hcl_eq]; exact hle_list
  · rintro ⟨gC, ⟨C, hCS, ⟨γ, _, rfl⟩, hle⟩, rfl⟩
    exact ⟨⟨C, hCS, γ, rfl⟩, fun L hL => hle L (Multiset.mem_coe.mp hL)⟩

end FiniteSourceGrounding

/-! ==========================================================================
    Section 4: Computable `ClauseLT` sorting & multiset deduplication
    ========================================================================== -/

section ClauseSorting

variable {α : Type*} [LinearOrder α]

/-- Insert an element into a descending-sorted list (preserving duplicates). -/
def insertDesc (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

/-- Sort a list in descending order (`Pairwise (· ≥ ·)`), preserving exact multiset multiplicity. -/
def sortDesc : List α → List α
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

theorem insertDesc_perm (x : α) : ∀ xs : List α, List.Perm (insertDesc x xs) (x :: xs)
  | [] => List.Perm.refl _
  | y :: ys => by
      simp only [insertDesc]
      split
      · exact List.Perm.refl _
      · exact ((insertDesc_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem sortDesc_perm : ∀ xs : List α, List.Perm (sortDesc xs) xs
  | [] => List.Perm.refl _
  | x :: xs => (insertDesc_perm x (sortDesc xs)).trans ((sortDesc_perm xs).cons x)

theorem sortDesc_multiset (xs : List α) : Multiset.ofList (sortDesc xs) = Multiset.ofList xs :=
  Quot.sound (sortDesc_perm xs)

theorem insertDesc_pairwise (x : α) :
    ∀ {xs : List α}, xs.Pairwise (· ≥ ·) → (insertDesc x xs).Pairwise (· ≥ ·)
  | [], _ => by simp [insertDesc]
  | y :: ys, h => by
      simp only [insertDesc]
      split
      · rename_i hyx
        refine List.pairwise_cons.mpr ⟨?_, h⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact hyx
        · exact le_trans ((List.pairwise_cons.mp h).1 z hzy) hyx
      · rename_i hnyx
        have hxy : x ≤ y := le_of_lt (not_le.mp hnyx)
        refine List.pairwise_cons.mpr ⟨?_, insertDesc_pairwise x (List.pairwise_cons.mp h).2⟩
        intro z hz
        have hz' : z ∈ x :: ys := (insertDesc_perm x ys).subset hz
        rcases List.mem_cons.mp hz' with rfl | hzy
        · exact hxy
        · exact (List.pairwise_cons.mp h).1 z hzy

theorem sortDesc_pairwise : ∀ xs : List α, (sortDesc xs).Pairwise (· ≥ ·)
  | [] => List.Pairwise.nil
  | x :: xs => insertDesc_pairwise x (sortDesc_pairwise xs)

/-- Lexicographic comparison on descending-sorted lists (computes Dershowitz–Manna `ClauseLT`). -/
def lexDescCmp : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      if x = y then lexDescCmp xs ys
      else if x < y then .lt
      else .gt

private theorem dm_cons_cons {a : α} {M N : Multiset α}
    (h : M.IsDershowitzMannaLT N) : (a ::ₘ M).IsDershowitzMannaLT (a ::ₘ N) := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hdom⟩ := h
  refine ⟨a ::ₘ X, Y, Z, hZ, ?_, ?_, hdom⟩
  · simp [Multiset.cons_add]
  · simp [Multiset.cons_add]

theorem lexDescCmp_spec :
    ∀ {xs ys : List α}, xs.Pairwise (· ≥ ·) → ys.Pairwise (· ≥ ·) →
      match lexDescCmp xs ys with
      | .lt => (Multiset.ofList xs).IsDershowitzMannaLT (Multiset.ofList ys)
      | .eq => Multiset.ofList xs = Multiset.ofList ys
      | .gt => (Multiset.ofList ys).IsDershowitzMannaLT (Multiset.ofList xs)
  | [], [], _, _ => rfl
  | [], y :: ys, _, _ => by
      simp only [lexDescCmp]
      exact Superposition.dm_of_all_below 0 (y ::ₘ Multiset.ofList ys)
        (Multiset.cons_ne_zero) (fun _ h => absurd h (Multiset.notMem_zero _))
  | x :: xs, [], _, _ => by
      simp only [lexDescCmp]
      exact Superposition.dm_of_all_below 0 (x ::ₘ Multiset.ofList xs)
        (Multiset.cons_ne_zero) (fun _ h => absurd h (Multiset.notMem_zero _))
  | x :: xs, y :: ys, hxs, hys => by
      by_cases hxy : x = y
      · subst hxy
        simp only [lexDescCmp, ↓reduceIte]
        have ih := lexDescCmp_spec (List.pairwise_cons.mp hxs).2 (List.pairwise_cons.mp hys).2
        cases hcmp : lexDescCmp xs ys <;> rw [hcmp] at ih
        · exact dm_cons_cons ih
        · exact congrArg (x ::ₘ ·) ih
        · exact dm_cons_cons ih
      · by_cases hlt : x < y
        · simp only [lexDescCmp, hxy, hlt, ↓reduceIte]
          refine Superposition.dm_of_all_below (x ::ₘ Multiset.ofList xs) (y ::ₘ Multiset.ofList ys)
            Multiset.cons_ne_zero fun u hu => ?_
          rcases Multiset.mem_cons.mp hu with rfl | huxs
          · exact ⟨y, Multiset.mem_cons_self y _, hlt⟩
          · exact ⟨y, Multiset.mem_cons_self y _,
              lt_of_le_of_lt ((List.pairwise_cons.mp hxs).1 u (Multiset.mem_coe.mp huxs)) hlt⟩
        · simp only [lexDescCmp, hxy, hlt, ↓reduceIte]
          have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy)
          refine Superposition.dm_of_all_below (y ::ₘ Multiset.ofList ys) (x ::ₘ Multiset.ofList xs)
            Multiset.cons_ne_zero fun u hu => ?_
          rcases Multiset.mem_cons.mp hu with rfl | huys
          · exact ⟨x, Multiset.mem_cons_self x _, hgt⟩
          · exact ⟨x, Multiset.mem_cons_self x _,
              lt_of_le_of_lt ((List.pairwise_cons.mp hys).1 u (Multiset.mem_coe.mp huys)) hgt⟩

/-- Compare two clauses under Dershowitz–Manna `ClauseLT` via descending literal sorting. -/
def clauseCmp (C D : List α) : Ordering :=
  lexDescCmp (sortDesc C) (sortDesc D)

theorem clauseCmp_spec (C D : List α) :
    match clauseCmp C D with
    | .lt => (Multiset.ofList C).IsDershowitzMannaLT (Multiset.ofList D)
    | .eq => Multiset.ofList C = Multiset.ofList D
    | .gt => (Multiset.ofList D).IsDershowitzMannaLT (Multiset.ofList C) := by
  have h := lexDescCmp_spec (sortDesc_pairwise C) (sortDesc_pairwise D)
  rw [sortDesc_multiset C, sortDesc_multiset D] at h
  exact h

/-- Insert a clause into a `ClauseLT`-strictly-increasing list, deduplicating equal multisets
    while keeping each clause's exact literal multiplicities intact. -/
def insertClauseSortedDedup (C : List α) : List (List α) → List (List α)
  | [] => [C]
  | D :: Ds =>
      match clauseCmp C D with
      | .lt => C :: D :: Ds
      | .eq => D :: Ds
      | .gt => D :: insertClauseSortedDedup C Ds

/-- Sort and multiset-deduplicate a list of clauses into strictly increasing `ClauseLT` order. -/
def sortDedupClauses : List (List α) → List (List α)
  | [] => []
  | C :: Cs => insertClauseSortedDedup C (sortDedupClauses Cs)

theorem mem_insertClauseSortedDedup_multiset (C : List α) :
    ∀ (Ds : List (List α)) (M : Multiset α),
      M ∈ (insertClauseSortedDedup C Ds).map Multiset.ofList ↔
        M = Multiset.ofList C ∨ M ∈ Ds.map Multiset.ofList
  | [], M => by simp [insertClauseSortedDedup]
  | D :: Ds, M => by
      have hspec := clauseCmp_spec C D
      simp only [insertClauseSortedDedup]
      cases hcmp : clauseCmp C D <;> rw [hcmp] at hspec
      · simp
      · simp only [List.map_cons, List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl hspec
          · exact h
      · simp only [List.map_cons, List.mem_cons, mem_insertClauseSortedDedup_multiset C Ds M]
        tauto

theorem sortDedupClauses_mem_iff (Cs : List (List α)) (M : Multiset α) :
    M ∈ (sortDedupClauses Cs).map Multiset.ofList ↔ M ∈ Cs.map Multiset.ofList := by
  induction Cs with
  | nil => simp [sortDedupClauses]
  | cons C rest ih =>
      simp only [sortDedupClauses, mem_insertClauseSortedDedup_multiset, ih, List.map_cons,
        List.mem_cons]

theorem insertClauseSortedDedup_pairwise (C : List α) :
    ∀ {Ds : List (List α)},
      Ds.Pairwise (fun A B => (Multiset.ofList A).IsDershowitzMannaLT (Multiset.ofList B)) →
      (insertClauseSortedDedup C Ds).Pairwise
        (fun A B => (Multiset.ofList A).IsDershowitzMannaLT (Multiset.ofList B))
  | [], _ => by simp [insertClauseSortedDedup]
  | D :: Ds, h => by
      have hspec := clauseCmp_spec C D
      simp only [insertClauseSortedDedup]
      cases hcmp : clauseCmp C D <;> rw [hcmp] at hspec
      · refine List.pairwise_cons.mpr ⟨?_, h⟩
        intro E hE
        rcases List.mem_cons.mp hE with rfl | hEDs
        · exact hspec
        · exact Multiset.IsDershowitzMannaLT.trans hspec ((List.pairwise_cons.mp h).1 E hEDs)
      · exact h
      · refine List.pairwise_cons.mpr ⟨?_, insertClauseSortedDedup_pairwise C (List.pairwise_cons.mp h).2⟩
        intro E hE
        have hEm : Multiset.ofList E ∈ (insertClauseSortedDedup C Ds).map Multiset.ofList :=
          List.mem_map.mpr ⟨E, hE, rfl⟩
        rcases (mem_insertClauseSortedDedup_multiset C Ds _).mp hEm with heq | hmem
        · rw [heq]; exact hspec
        · obtain ⟨E', hE'm, hE'eq⟩ := List.mem_map.mp hmem
          rw [← hE'eq]
          exact (List.pairwise_cons.mp h).1 E' hE'm

theorem sortDedupClauses_pairwise (Cs : List (List α)) :
    (sortDedupClauses Cs).Pairwise
      (fun A B => (Multiset.ofList A).IsDershowitzMannaLT (Multiset.ofList B)) := by
  induction Cs with
  | nil => exact List.Pairwise.nil
  | cons C rest ih => exact insertClauseSortedDedup_pairwise C ih

end ClauseSorting

/-! ==========================================================================
    Section 5: Single composed executable finite-s evaluator & theorems
    ========================================================================== -/

section FiniteSourceEvaluator

variable {σ : LPSignature}
  [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Construct the strictly `ClauseLT`-sorted, multiset-deduplicated finite list of all
    ground instances of `S` bounded by `m`. -/
def enumFiniteSClauses
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (spec : KBOSpec σ) (d₀ : GroundTerm σ)
    (S : List (OpenEqClause σ)) (m : GroundTerm σ) :
    List (List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))) :=
  letI := kboLinearOrder spec
  sortDedupClauses (enumGroundClausesRaw consts funcs spec d₀ S m)

/-- **The evaluator for finite clause sets (`evalFiniteS`)**:
    Given only finite signature lists `(consts, funcs)`, admissible positive-weight KBO `spec`,
    nonempty ground witness `d₀`, finite open clause list `S`, and ground query `(s, t)`,
    decides ground equality in the Bachmair–Ganzinger candidate model `candidateModel (groundingOf S)`
    with **zero** user-supplied enumeration, sorting, or coverage hypotheses. -/
def evalFiniteS
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (spec : KBOSpec σ) (d₀ : GroundTerm σ)
    (S : List (OpenEqClause σ)) (s t : GroundTerm σ) : Bool :=
  letI : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  letI : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
  letI : Superposition.GroundSimplification σ := kboGroundSimplification spec
  let cs := enumFiniteSClauses consts funcs spec d₀ S (max s t)
  evalCandidateTrunc cs (sortDedupClauses_pairwise _) s t

/-- **Unconditional Exact Semantics Theorem (`evalFiniteS_iff`)**:
    Holds for every finite source clause list `S` (saturated or unsaturated).
    On unsaturated inputs, `evalFiniteS` computes the exact Bachmair–Ganzinger candidate
    congruence `candidateModel (groundingOf S)` (which need not satisfy every clause in `S`). -/
theorem evalFiniteS_iff
    {consts : List σ.constants} {funcs : List σ.functionSymbols}
    (hConsts : ∀ c : σ.constants, c ∈ consts)
    (hFuncs : ∀ f : σ.functionSymbols, f ∈ funcs)
    (spec : KBOSpec σ)
    (hNoZeroUnary : ∀ f : σ.functionSymbols, σ.functionArity f = 1 → 0 < spec.symWeight (.inr f))
    (d₀ : GroundTerm σ) (S : List (OpenEqClause σ)) (s t : GroundTerm σ) :
    letI : LinearOrder (GroundTerm σ) := kboLinearOrder spec
    letI : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
    letI : Superposition.GroundSimplification σ := kboGroundSimplification spec
    evalFiniteS consts funcs spec d₀ S s t = true ↔
      (Superposition.candidateModel (groundingOf S)).rel s t := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
  let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
  unfold evalFiniteS
  refine evalCandidateTrunc_iff (groundingOf S) s t _ _ ?_
  intro D
  rw [mem_enumGroundClausesRaw_iff hConsts hFuncs spec hNoZeroUnary d₀ S (max s t) D]
  exact (sortDedupClauses_mem_iff _ D).symm

/-- **Main Positive Theorem from Finite Syntax (`evalFiniteS_saturated_model`)**:
    For any finite signature, admissible positive-weight KBO, nonempty ground witness `d₀`,
    and finite source clause list `S` whose grounding is saturated and consistent (`0 ∉ groundingOf S`):
    1. `evalFiniteS` decides the exact designated canonical candidate model `candidateModel (groundingOf S)`;
    2. `evalFiniteS` defines a computable ground congruence on the nonempty Herbrand universe `GroundTerm σ`;
    3. Every ground instance of every source clause in `S` holds under `evalFiniteS`. -/
theorem evalFiniteS_saturated_model
    {consts : List σ.constants} {funcs : List σ.functionSymbols}
    (hConsts : ∀ c : σ.constants, c ∈ consts)
    (hFuncs : ∀ f : σ.functionSymbols, f ∈ funcs)
    (spec : KBOSpec σ)
    (hNoZeroUnary : ∀ f : σ.functionSymbols, σ.functionArity f = 1 → 0 < spec.symWeight (.inr f))
    (d₀ : GroundTerm σ) (S : List (OpenEqClause σ))
    (hsat : letI := kboLinearOrder spec; Superposition.Saturated (groundingOf S))
    (hnoEmpty : letI := kboLinearOrder spec; (0 : Superposition.Clause (GroundTerm σ)) ∉ groundingOf S) :
    letI : LinearOrder (GroundTerm σ) := kboLinearOrder spec
    letI : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
    letI : Superposition.GroundSimplification σ := kboGroundSimplification spec
    let eval := evalFiniteS consts funcs spec d₀ S
    Nonempty (GroundTerm σ) ∧
    (∀ s t, eval s t = true ↔ (Superposition.candidateModel (groundingOf S)).rel s t) ∧
    Equivalence (fun s t => eval s t = true) ∧
    (∀ (c : Superposition.Ctx σ) {a b : GroundTerm σ},
      eval a b = true → eval (c.fill a) (c.fill b) = true) ∧
    (∀ C ∈ S, ∀ γ : Grounding σ,
      Superposition.Models (fun s t => eval s t = true) (Multiset.ofList (groundOpenClause γ C))) := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
  let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
  intro eval
  have hiff : ∀ s t, eval s t = true ↔ (Superposition.candidateModel (groundingOf S)).rel s t :=
    fun s t => evalFiniteS_iff hConsts hFuncs spec hNoZeroUnary d₀ S s t
  let hcong := Superposition.candidateModel (groundingOf S)
  refine ⟨⟨d₀⟩, hiff, ?_, ?_, ?_⟩
  · refine ⟨fun x => (hiff x x).mpr (hcong.equivalence.refl x),
      fun h => (hiff _ _).mpr (hcong.equivalence.symm ((hiff _ _).mp h)),
      fun h1 h2 => (hiff _ _).mpr (hcong.equivalence.trans ((hiff _ _).mp h1) ((hiff _ _).mp h2))⟩
  · intro c a b hab
    exact (hiff _ _).mpr (hcong.compatible c ((hiff _ _).mp hab))
  · intro C hCS γ
    have hmem : Multiset.ofList (groundOpenClause γ C) ∈ groundingOf S := ⟨C, hCS, γ, rfl⟩
    have hmod := Superposition.candidate_models hsat hnoEmpty _ hmem
    have hrel : (fun s t => eval s t = true) = Superposition.Joins (Superposition.candidate (groundingOf S)) := by
      funext s t; apply propext
      rw [hiff s t, Superposition.candidateModel_rel]
    rwa [hrel]

end FiniteSourceEvaluator

/-! ==========================================================================
    Section 5B: kernel-reducible pure-data evaluator (`evalFiniteSFast`)
    ========================================================================== -/

section KernelReducibleEvaluator

variable {σ : LPSignature}
  [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Proof-free oriented literal representation for pure kernel execution via `decide`. -/
structure FastLit (σ : LPSignature) where
  lhs : GroundTerm σ
  negative : Bool
  rhs : GroundTerm σ

/-- Pure-data KBO maximum matching `max s t`. -/
def kboMax (spec : KBOSpec σ) (s t : GroundTerm σ) : GroundTerm σ :=
  if kboGroundGtBool spec t s then t else s

/-- Pure-data child rewrite search (no proof payloads). -/
def findChildFast (rs : List (GroundTerm σ × GroundTerm σ))
    (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ)
    (stepArg : Fin (σ.functionArity f) → Option (GroundTerm σ)) :
    (k : ℕ) → k ≤ σ.functionArity f → Option (GroundTerm σ)
  | 0, _ => none
  | k + 1, hk =>
      let i : Fin (σ.functionArity f) := ⟨k, hk⟩
      match stepArg i with
      | some v' => some (.app f (Function.update args i v'))
      | none => findChildFast rs f args stepArg k (Nat.le_of_succ_le hk)

/-- Pure-data single-step rewrite matching `stepOneRules` on data. -/
def stepOneFast (rs : List (GroundTerm σ × GroundTerm σ)) :
    GroundTerm σ → Option (GroundTerm σ)
  | .const c =>
      match rs.find? (fun p => gtermEq p.1 (.const c)) with
      | none => none
      | some p => some p.2
  | .app f args =>
      match rs.find? (fun p => gtermEq p.1 (.app f args)) with
      | some p => some p.2
      | none =>
          findChildFast rs f args (fun i => stepOneFast rs (args i)) (σ.functionArity f) le_rfl

/-- Pure structurally recursive bounded-fuel normalizer (100% kernel-reducible via `decide`). -/
def nfFast (rs : List (GroundTerm σ × GroundTerm σ)) : ℕ → GroundTerm σ → GroundTerm σ
  | 0, u => u
  | fuel + 1, u =>
      match stepOneFast rs u with
      | none => u
      | some v => nfFast rs fuel v

/-- Pure-data literal operations over `FastLit σ` (zero `LinearOrder` overhead). -/
def makeFastLit (spec : KBOSpec σ) (neg : Bool) (a b : GroundTerm σ) : FastLit σ :=
  if kboGroundGtBool spec b a then ⟨b, neg, a⟩ else ⟨a, neg, b⟩

def fastLitEq (L M : FastLit σ) : Bool :=
  gtermEq L.lhs M.lhs && decide (L.negative = M.negative) && gtermEq L.rhs M.rhs

def fastLitLt (spec : KBOSpec σ) (L M : FastLit σ) : Bool :=
  kboGroundGtBool spec M.lhs L.lhs ||
  (gtermEq L.lhs M.lhs &&
    ((!L.negative && M.negative) ||
      (decide (L.negative = M.negative) && kboGroundGtBool spec M.rhs L.rhs)))

def fastLitMax (spec : KBOSpec σ) (L M : FastLit σ) : FastLit σ :=
  if fastLitLt spec L M then M else L

def eraseFastLit (L : FastLit σ) : List (FastLit σ) → List (FastLit σ)
  | [] => []
  | hd :: tl => if fastLitEq hd L then tl else hd :: eraseFastLit L tl

def strictMaxPosFastLit (spec : KBOSpec σ) (C : List (FastLit σ)) :
    Option (FastLit σ × List (FastLit σ)) :=
  match C with
  | [] => none
  | hd :: tl =>
      let m := tl.foldl (fastLitMax spec) hd
      let rest := eraseFastLit m C
      if !m.negative && kboGroundGtBool spec m.lhs m.rhs && rest.all (fun M => fastLitLt spec M m) then
        some (m, rest)
      else none

def fastLitHolds (rs : List (GroundTerm σ × GroundTerm σ)) (fuel : ℕ) (L : FastLit σ) : Bool :=
  let eq := gtermEq (nfFast rs fuel L.lhs) (nfFast rs fuel L.rhs)
  if L.negative then !eq else eq

def fastClauseHolds (rs : List (GroundTerm σ × GroundTerm σ)) (fuel : ℕ) (C : List (FastLit σ)) : Bool :=
  C.any (fastLitHolds rs fuel)

def stepRulesFast (spec : KBOSpec σ) (fuel : ℕ)
    (rs : List (GroundTerm σ × GroundTerm σ)) (C : List (FastLit σ)) :
    List (GroundTerm σ × GroundTerm σ) :=
  match strictMaxPosFastLit spec C with
  | none => rs
  | some (m, rest) =>
      if fastClauseHolds rs fuel C then rs
      else match stepOneFast rs m.lhs with
        | some _ => rs
        | none =>
            let rs' := (m.lhs, m.rhs) :: rs
            if fastClauseHolds rs' fuel rest then rs else rs'

def insertFastLitDesc (spec : KBOSpec σ) (L : FastLit σ) : List (FastLit σ) → List (FastLit σ)
  | [] => [L]
  | M :: Ms => if fastLitLt spec L M then M :: insertFastLitDesc spec L Ms else L :: M :: Ms

def sortFastLitDesc (spec : KBOSpec σ) : List (FastLit σ) → List (FastLit σ)
  | [] => []
  | L :: Ls => insertFastLitDesc spec L (sortFastLitDesc spec Ls)

def lexFastLitDescCmp (spec : KBOSpec σ) : List (FastLit σ) → List (FastLit σ) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      if fastLitEq x y then lexFastLitDescCmp spec xs ys
      else if fastLitLt spec x y then .lt
      else .gt

def fastClauseCmp (spec : KBOSpec σ) (C D : List (FastLit σ)) : Ordering :=
  lexFastLitDescCmp spec (sortFastLitDesc spec C) (sortFastLitDesc spec D)

def insertFastClause (spec : KBOSpec σ) (C : List (FastLit σ)) :
    List (List (FastLit σ)) → List (List (FastLit σ))
  | [] => [C]
  | D :: Ds =>
      match fastClauseCmp spec C D with
      | .lt => C :: D :: Ds
      | .eq => D :: Ds
      | .gt => D :: insertFastClause spec C Ds

def sortDedupFastClauses (spec : KBOSpec σ) :
    List (List (FastLit σ)) → List (List (FastLit σ))
  | [] => []
  | C :: Cs => insertFastClause spec C (sortDedupFastClauses spec Cs)

def enumGroundFastClauses (spec : KBOSpec σ)
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (d₀ : GroundTerm σ) (S : List (OpenEqClause σ)) (m : GroundTerm σ) :
    List (List (FastLit σ)) :=
  let dom := enumGroundTermsLe consts funcs spec m
  S.flatMap fun C =>
    let vs := openClauseVars C
    ((enumGroundingsOn d₀ dom vs).map (fun γ =>
        C.map fun lit => makeFastLit spec lit.negative (γ.groundTerm lit.lhs) (γ.groundTerm lit.rhs))).filter
      (fun gC => gC.all (fun L => gtermEq L.lhs m || kboGroundGtBool spec m L.lhs))

/-- **100% Pure Kernel-Reducible Finite-Source Evaluator (`evalFiniteSFast`)**:
    Zero `LinearOrder`/`Subtype`/proof overhead in the executable path; runs directly inside
    Lean 4's kernel via `by decide` (0 `native_decide`). -/
def evalFiniteSFast (spec : KBOSpec σ)
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (d₀ : GroundTerm σ) (S : List (OpenEqClause σ)) (s t : GroundTerm σ) : Bool :=
  let m := kboMax spec s t
  let dom := enumGroundTermsLe consts funcs spec m
  let fuel := dom.length
  let cs := sortDedupFastClauses spec (enumGroundFastClauses spec consts funcs d₀ S m)
  let rs := cs.foldl (stepRulesFast spec fuel) []
  gtermEq (nfFast rs fuel s) (nfFast rs fuel t)

/-- Erasure map from `Superposition.Lit` to `FastLit`. -/
def eraseLitProof (spec : KBOSpec σ)
    (L : @Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)) : FastLit σ :=
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  ⟨L.lhs, L.negative, L.rhs⟩

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem findChildFast_eq_map
    (rs : List (GroundTerm σ × GroundTerm σ))
    (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ)
    (stepArg : ∀ i : Fin (σ.functionArity f),
      Option { v : GroundTerm σ // Superposition.Rw (rulePred rs) (args i) v })
    (stepArgF : Fin (σ.functionArity f) → Option (GroundTerm σ))
    (harg : ∀ i, stepArgF i = (stepArg i).map Subtype.val) :
    ∀ (k : ℕ) (hk : k ≤ σ.functionArity f),
      findChildFast rs f args stepArgF k hk =
        (findChildArg rs f args stepArg k hk).map Subtype.val
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [findChildFast, findChildArg, harg ⟨k, hk⟩]
      cases stepArg ⟨k, hk⟩ with
      | some v => rfl
      | none => exact findChildFast_eq_map rs f args stepArg stepArgF harg k (Nat.le_of_succ_le hk)

omit [DecidableEq σ.vars] in
theorem stepOneFast_eq_map (spec : KBOSpec σ) (rs : List (GroundTerm σ × GroundTerm σ)) :
    ∀ u : GroundTerm σ,
      stepOneFast rs u = (@stepOneRules σ (kboLinearOrder spec) rs u).map Subtype.val := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  intro u
  induction u with
  | const c =>
      have hfind_eq : rs.find? (fun p => gtermEq p.1 (.const c)) =
          rs.find? (fun p => decide (p.1 = .const c)) := by
        apply congrArg (fun fn => List.find? fn rs)
        funext p
        by_cases h : gtermEq p.1 (.const c) = true
        · rw [h]; simp [gtermEq_iff.mp h]
        · have hf : gtermEq p.1 (.const c) = false := Bool.eq_false_iff.mpr h
          have hne : p.1 ≠ .const c := fun e => h (gtermEq_iff.mpr e)
          simp [hf, hne]
      unfold stepOneFast stepOneRules
      rw [hfind_eq]
      cases hfind : rs.find? (fun p => decide (p.1 = .const c)) with
      | none => rfl
      | some p =>
          have hp_mem : p ∈ rs := List.mem_of_find?_eq_some hfind
          have hp_dec := List.find?_some hfind
          have hp_eq : p.1 = .const c := of_decide_eq_true hp_dec
          simp [hp_eq, hp_mem]
  | app f args ih =>
      have hfind_eq : rs.find? (fun p => gtermEq p.1 (.app f args)) =
          rs.find? (fun p => decide (p.1 = .app f args)) := by
        apply congrArg (fun fn => List.find? fn rs)
        funext p
        by_cases h : gtermEq p.1 (.app f args) = true
        · rw [h]; simp [gtermEq_iff.mp h]
        · have hf : gtermEq p.1 (.app f args) = false := Bool.eq_false_iff.mpr h
          have hne : p.1 ≠ .app f args := fun e => h (gtermEq_iff.mpr e)
          simp [hf, hne]
      unfold stepOneFast stepOneRules
      rw [hfind_eq]
      cases hfind : rs.find? (fun p => decide (p.1 = .app f args)) with
      | some p =>
          have hp_mem : p ∈ rs := List.mem_of_find?_eq_some hfind
          have hp_dec := List.find?_some hfind
          have hp_eq : p.1 = .app f args := of_decide_eq_true hp_dec
          simp [hp_eq, hp_mem]
      | none =>
          exact findChildFast_eq_map rs f args (fun i => stepOneRules rs (args i))
            (fun i => stepOneFast rs (args i)) ih (σ.functionArity f) le_rfl

omit [DecidableEq σ.vars] in
/-- Exact bounded-fuel adequacy: any strictly descending sequence inside a finite downward-closed
    set `S` terminates in strictly fewer than `S.card` steps (`S.card ≤ fuel`). -/
theorem nfFast_eq_nfRules_of_downward_finset (spec : KBOSpec σ)
    (rs : List (GroundTerm σ × GroundTerm σ))
    (hdec : ∀ l r, rulePred rs l r → (kboLinearOrder spec).lt r l) :
    ∀ (fuel : ℕ) (S : Finset (GroundTerm σ)) (u : GroundTerm σ),
      u ∈ S → (∀ v, (kboLinearOrder spec).lt v u → v ∈ S) → S.card ≤ fuel →
      nfFast rs fuel u =
        (@nfRules σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) rs hdec u).1 := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
  let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
  intro fuel
  induction fuel with
  | zero =>
      intro S u hu _ hcard
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, hu⟩
      omega
  | succ fuel ih =>
      intro S u hu hdown hcard
      simp only [nfFast, stepOneFast_eq_map spec rs u]
      cases hstep : stepOneRules rs u with
      | none =>
          simp only [Option.map_none]
          change u = (nfRules rs hdec u).1
          conv_rhs => rw [nfRules, WellFounded.fix_eq]; dsimp only
          split
          · rfl
          · next y hxy h' => rw [hstep] at h'; cases h'
      | some pair =>
          rcases pair with ⟨v, hrv⟩
          simp only [Option.map_some]
          have hvu : v < u := hrv.lt hdec
          have hv_mem : v ∈ S.erase u :=
            Finset.mem_erase.mpr ⟨ne_of_lt hvu, hdown v hvu⟩
          have hv_down : ∀ w, w < v → w ∈ S.erase u := fun w hwv =>
            Finset.mem_erase.mpr ⟨ne_of_lt (lt_trans hwv hvu), hdown w (lt_trans hwv hvu)⟩
          have hcard' : (S.erase u).card ≤ fuel := by
            have := Finset.card_erase_of_mem hu
            omega
          have hih := ih (S.erase u) v hv_mem hv_down hcard'
          rw [hih]
          change (nfRules rs hdec v).1 = (nfRules rs hdec u).1
          conv_rhs => rw [nfRules, WellFounded.fix_eq]; dsimp only
          split
          · next h' => rw [hstep] at h'; cases h'
          · next y hxy h' =>
              have hyv : y = v := by rw [hstep] at h'; cases h'; rfl
              subst hyv; rfl

omit [DecidableEq σ.vars] in
private theorem kboMax_eq_max (spec : KBOSpec σ) (s t : GroundTerm σ) :
    kboMax spec s t = (kboLinearOrder spec).max s t := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  unfold kboMax
  by_cases h : kboGroundGtBool spec t s = true
  · have hlt : s < t := (kboGroundGtBool_iff spec t s).mp h
    simp [h, max_eq_right hlt.le]
  · have hf : kboGroundGtBool spec t s = false := Bool.eq_false_iff.mpr h
    have hnlt : ¬ s < t := fun hlt => h ((kboGroundGtBool_iff spec t s).mpr hlt)
    simp [hf, max_eq_left (not_lt.mp hnlt)]

omit [DecidableEq σ.vars] in
private theorem fastLitEq_erase_iff (spec : KBOSpec σ)
    (L M : @Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)) :
    fastLitEq (eraseLitProof spec L) (eraseLitProof spec M) = true ↔ L = M := by
  unfold fastLitEq eraseLitProof
  rw [Bool.and_eq_true, Bool.and_eq_true, gtermEq_iff, decide_eq_true_eq, gtermEq_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact Superposition.Lit.ext h1 h2 h3
  · rintro rfl; exact ⟨⟨rfl, rfl⟩, rfl⟩

omit [DecidableEq σ.vars] in
private theorem fastLitLt_erase_iff (spec : KBOSpec σ)
    (L M : @Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)) :
    fastLitLt spec (eraseLitProof spec L) (eraseLitProof spec M) = true ↔
      (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)).lt L M := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  unfold fastLitLt eraseLitProof
  rw [Superposition.Lit.lt_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    kboGroundGtBool_iff, gtermEq_iff, decide_eq_true_eq, Superposition.Lit.bool_lt_iff]
  rfl

omit [DecidableEq σ.vars] in
private theorem makeFastLit_eq_erase (spec : KBOSpec σ) (neg : Bool) (a b : GroundTerm σ) :
    makeFastLit spec neg a b =
      eraseLitProof spec (@Superposition.Lit.make (GroundTerm σ) (kboLinearOrder spec) neg a b) := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  unfold makeFastLit eraseLitProof Superposition.Lit.make
  by_cases h : kboGroundGtBool spec b a = true
  · have hlt : a < b := (kboGroundGtBool_iff spec b a).mp h
    simp [h, max_eq_right hlt.le, min_eq_left hlt.le]
  · have hf : kboGroundGtBool spec b a = false := Bool.eq_false_iff.mpr h
    have hle : b ≤ a := not_lt.mp (fun hlt => h ((kboGroundGtBool_iff spec b a).mpr hlt))
    simp [hf, max_eq_left hle, min_eq_right hle]

omit [DecidableEq σ.vars] in
private theorem eraseFastLit_map (spec : KBOSpec σ)
    (L : @Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)) :
    ∀ C : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)),
      eraseFastLit (eraseLitProof spec L) (C.map (eraseLitProof spec)) =
        (C.erase L).map (eraseLitProof spec)
  | [] => rfl
  | hd :: tl => by
      let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
      simp only [List.map_cons, eraseFastLit, List.erase_cons]
      cases h : fastLitEq (eraseLitProof spec hd) (eraseLitProof spec L)
      · have hne : hd ≠ L := fun e => by rw [(fastLitEq_erase_iff spec hd L).mpr e] at h; cases h
        simp [beq_eq_false_iff_ne.mpr hne, eraseFastLit_map spec L tl]
      · have heq : hd = L := (fastLitEq_erase_iff spec hd L).mp h
        simp [heq]

omit [DecidableEq σ.vars] in
private theorem foldl_fastLitMax_map (spec : KBOSpec σ) :
    ∀ (tl : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)))
      (hd : @Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)),
      (tl.map (eraseLitProof spec)).foldl (fastLitMax spec) (eraseLitProof spec hd) =
        eraseLitProof spec (tl.foldl (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)).max hd)
  | [], _ => rfl
  | x :: xs, hd => by
      let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
      simp only [List.map_cons, List.foldl_cons]
      have hmax : fastLitMax spec (eraseLitProof spec hd) (eraseLitProof spec x) =
          eraseLitProof spec (max hd x) := by
        unfold fastLitMax
        by_cases h : fastLitLt spec (eraseLitProof spec hd) (eraseLitProof spec x) = true
        · have hlt : hd < x := (fastLitLt_erase_iff spec hd x).mp h
          simp [h, max_eq_right hlt.le]
        · have hf : fastLitLt spec (eraseLitProof spec hd) (eraseLitProof spec x) = false :=
            Bool.eq_false_iff.mpr h
          have hle : x ≤ hd := not_lt.mp (fun hlt => h ((fastLitLt_erase_iff spec hd x).mpr hlt))
          simp [hf, max_eq_left hle]
      rw [hmax]
      exact foldl_fastLitMax_map spec xs (max hd x)

omit [DecidableEq σ.vars] in
private theorem strictMaxPosFastLit_map (spec : KBOSpec σ)
    (C : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))) :
    strictMaxPosFastLit spec (C.map (eraseLitProof spec)) =
      (@strictMaxPosLit σ (kboLinearOrder spec) C).map
        (fun p => (eraseLitProof spec p.1, p.2.map (eraseLitProof spec))) := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  cases C with
  | nil => rfl
  | cons hd tl =>
      simp only [List.map_cons, strictMaxPosFastLit, strictMaxPosLit]
      rw [foldl_fastLitMax_map spec tl hd]
      set m := tl.foldl max hd
      have her : eraseFastLit (eraseLitProof spec m)
          (eraseLitProof spec hd :: tl.map (eraseLitProof spec)) =
          ((hd :: tl).erase m).map (eraseLitProof spec) :=
        eraseFastLit_map spec m (hd :: tl)
      rw [her]
      have hgt : kboGroundGtBool spec (eraseLitProof spec m).lhs (eraseLitProof spec m).rhs =
          decide (m.rhs < m.lhs) := by
        show kboGroundGtBool spec m.lhs m.rhs = decide (m.rhs < m.lhs)
        by_cases h : kboGroundGtBool spec m.lhs m.rhs = true
        · have hlt : m.rhs < m.lhs := (kboGroundGtBool_iff spec m.lhs m.rhs).mp h
          simp [h, hlt]
        · have hf : kboGroundGtBool spec m.lhs m.rhs = false := Bool.eq_false_iff.mpr h
          have hnlt : ¬ m.rhs < m.lhs := fun hlt => h ((kboGroundGtBool_iff spec m.lhs m.rhs).mpr hlt)
          simp [hf, hnlt]
      have hall : (((hd :: tl).erase m).map (eraseLitProof spec)).all
          (fun M => fastLitLt spec M (eraseLitProof spec m)) =
          ((hd :: tl).erase m).all (fun M => decide (M < m)) := by
        rw [List.all_map]
        apply congrArg (List.all ((hd :: tl).erase m))
        funext M
        change fastLitLt spec (eraseLitProof spec M) (eraseLitProof spec m) = decide (M < m)
        by_cases h : fastLitLt spec (eraseLitProof spec M) (eraseLitProof spec m) = true
        · have hlt : M < m := (fastLitLt_erase_iff spec M m).mp h
          simp [h, hlt]
        · have hf : fastLitLt spec (eraseLitProof spec M) (eraseLitProof spec m) = false :=
            Bool.eq_false_iff.mpr h
          have hnlt : ¬ M < m := fun hlt => h ((fastLitLt_erase_iff spec M m).mpr hlt)
          simp [hf, hnlt]
      have hneg : (eraseLitProof spec m).negative = m.negative := rfl
      rw [hneg, hgt, hall]
      split <;> rfl

omit [DecidableEq σ.vars] in
private theorem insertFastLitDesc_map (spec : KBOSpec σ)
    (L : @Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)) :
    ∀ Ms : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)),
      insertFastLitDesc spec (eraseLitProof spec L) (Ms.map (eraseLitProof spec)) =
        (@insertDesc _ (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)) L Ms).map
          (eraseLitProof spec)
  | [] => rfl
  | M :: Ms => by
      let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
      simp only [List.map_cons, insertFastLitDesc, insertDesc]
      by_cases h : fastLitLt spec (eraseLitProof spec L) (eraseLitProof spec M) = true
      · have hlt : L < M := (fastLitLt_erase_iff spec L M).mp h
        have hnle : ¬ M ≤ L := not_le.mpr hlt
        simp [h, hnle, insertFastLitDesc_map spec L Ms]
      · have hf : fastLitLt spec (eraseLitProof spec L) (eraseLitProof spec M) = false :=
          Bool.eq_false_iff.mpr h
        have hle : M ≤ L := not_lt.mp (fun hlt => h ((fastLitLt_erase_iff spec L M).mpr hlt))
        simp [hf, hle]

omit [DecidableEq σ.vars] in
private theorem sortFastLitDesc_map (spec : KBOSpec σ) :
    ∀ C : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)),
      sortFastLitDesc spec (C.map (eraseLitProof spec)) =
        (@sortDesc _ (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)) C).map
          (eraseLitProof spec)
  | [] => rfl
  | L :: Ls => by
      simp only [List.map_cons, sortFastLitDesc, sortDesc, sortFastLitDesc_map spec Ls,
        insertFastLitDesc_map spec L]

omit [DecidableEq σ.vars] in
private theorem lexFastLitDescCmp_map (spec : KBOSpec σ) :
    ∀ xs ys : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)),
      lexFastLitDescCmp spec (xs.map (eraseLitProof spec)) (ys.map (eraseLitProof spec)) =
        @lexDescCmp _ (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)) xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
      simp only [List.map_cons, lexFastLitDescCmp, lexDescCmp]
      by_cases heq : fastLitEq (eraseLitProof spec x) (eraseLitProof spec y) = true
      · have hxy : x = y := (fastLitEq_erase_iff spec x y).mp heq
        rw [heq]; subst hxy
        simp [lexFastLitDescCmp_map spec xs ys]
      · have hf : fastLitEq (eraseLitProof spec x) (eraseLitProof spec y) = false :=
          Bool.eq_false_iff.mpr heq
        have hne : x ≠ y := fun e => heq ((fastLitEq_erase_iff spec x y).mpr e)
        by_cases hlt : fastLitLt spec (eraseLitProof spec x) (eraseLitProof spec y) = true
        · simp [hf, hne, hlt, (fastLitLt_erase_iff spec x y).mp hlt]
        · have hltf : fastLitLt spec (eraseLitProof spec x) (eraseLitProof spec y) = false :=
            Bool.eq_false_iff.mpr hlt
          have hnlt : ¬ x < y := fun h => hlt ((fastLitLt_erase_iff spec x y).mpr h)
          simp [hf, hne, hltf, hnlt]

omit [DecidableEq σ.vars] in
private theorem fastClauseCmp_map (spec : KBOSpec σ)
    (C D : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))) :
    fastClauseCmp spec (C.map (eraseLitProof spec)) (D.map (eraseLitProof spec)) =
      @clauseCmp _ (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)) C D := by
  simp only [fastClauseCmp, clauseCmp, sortFastLitDesc_map, lexFastLitDescCmp_map]

omit [DecidableEq σ.vars] in
private theorem insertFastClause_map (spec : KBOSpec σ)
    (C : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))) :
    ∀ Ds : List (List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))),
      insertFastClause spec (C.map (eraseLitProof spec)) (Ds.map (List.map (eraseLitProof spec))) =
        (@insertClauseSortedDedup _ (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)) C Ds).map
          (List.map (eraseLitProof spec))
  | [] => rfl
  | D :: Ds => by
      simp only [List.map_cons, insertFastClause, insertClauseSortedDedup, fastClauseCmp_map]
      cases @clauseCmp _ (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)) C D <;>
        simp [insertFastClause_map spec C Ds]

omit [DecidableEq σ.vars] in
private theorem sortDedupFastClauses_map (spec : KBOSpec σ) :
    ∀ Cs : List (List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))),
      sortDedupFastClauses spec (Cs.map (List.map (eraseLitProof spec))) =
        (@sortDedupClauses _ (@Superposition.Lit.instLinearOrder (GroundTerm σ) (kboLinearOrder spec)) Cs).map
          (List.map (eraseLitProof spec))
  | [] => rfl
  | C :: Cs => by
      simp only [List.map_cons, sortDedupFastClauses, sortDedupClauses,
        sortDedupFastClauses_map spec Cs, insertFastClause_map spec C]

private theorem enumGroundFastClauses_eq_map (spec : KBOSpec σ)
    (consts : List σ.constants) (funcs : List σ.functionSymbols)
    (d₀ : GroundTerm σ) (S : List (OpenEqClause σ)) (m : GroundTerm σ) :
    enumGroundFastClauses spec consts funcs d₀ S m =
      (enumGroundClausesRaw consts funcs spec d₀ S m).map (List.map (eraseLitProof spec)) := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  unfold enumGroundFastClauses enumGroundClausesRaw
  dsimp only
  rw [List.map_flatMap]
  congr 1; funext C
  have hmap : (fun γ : Grounding σ =>
      C.map fun lit => makeFastLit spec lit.negative (γ.groundTerm lit.lhs) (γ.groundTerm lit.rhs)) =
      (fun γ : Grounding σ => (groundOpenClause γ C).map (eraseLitProof spec)) := by
    funext γ; unfold groundOpenClause; rw [List.map_map]
    congr 1; funext lit; exact makeFastLit_eq_erase spec _ _ _
  have hcomp : ((enumGroundingsOn d₀ (enumGroundTermsLe consts funcs spec m) (openClauseVars C)).map
      (fun γ => (groundOpenClause γ C).map (eraseLitProof spec))) =
      ((enumGroundingsOn d₀ (enumGroundTermsLe consts funcs spec m) (openClauseVars C)).map
        (fun γ => groundOpenClause γ C)).map (List.map (eraseLitProof spec)) := by
    rw [List.map_map]; rfl
  rw [hmap, hcomp, List.filter_map]
  congr 1; congr 1; funext gC
  simp only [Function.comp_apply, List.all_map]
  apply congrArg (List.all gC)
  funext L
  change (gtermEq L.lhs m || kboGroundGtBool spec m L.lhs) = decide (L.lhs ≤ m)
  cases h : gtermEq L.lhs m || kboGroundGtBool spec m L.lhs
  · simp only [Bool.or_eq_false_iff] at h
    have hnle : ¬ L.lhs ≤ m := by
      rintro (heq | hgt)
      · rw [gtermEq_iff.mpr heq] at h; cases h.1
      · rw [(kboGroundGtBool_iff spec m L.lhs).mpr hgt] at h; cases h.2
    simp [hnle]
  · simp only [Bool.or_eq_true, gtermEq_iff, kboGroundGtBool_iff] at h
    have hle : L.lhs ≤ m := h
    simp [hle]

omit [DecidableEq σ.vars] in
private theorem fastClauseHolds_map (spec : KBOSpec σ)
    (rs : List (GroundTerm σ × GroundTerm σ))
    (hdec : ∀ l r, rulePred rs l r → (kboLinearOrder spec).lt r l)
    (fuel : ℕ) (S : Finset (GroundTerm σ)) (m : GroundTerm σ)
    (hS : ∀ t, (kboLinearOrder spec).le t m → t ∈ S)
    (hcard : S.card ≤ fuel)
    (C : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)))
    (hC : ∀ L ∈ C, (kboLinearOrder spec).le (@Superposition.Lit.lhs _ (kboLinearOrder spec) L) m) :
    fastClauseHolds rs fuel (C.map (eraseLitProof spec)) =
      @clauseHoldsDec σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) rs hdec C := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
  let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
  unfold fastClauseHolds clauseHoldsDec
  induction C with
  | nil => rfl
  | cons L tl ih =>
      simp only [List.map_cons, List.any_cons]
      have hL : L.lhs ≤ m := hC L List.mem_cons_self
      have h1 := nfFast_eq_nfRules_of_downward_finset spec rs hdec fuel S L.lhs
        (hS L.lhs hL) (fun v hv => hS v (hv.le.trans hL)) hcard
      have hR : L.rhs ≤ m := L.oriented.trans hL
      have h2 := nfFast_eq_nfRules_of_downward_finset spec rs hdec fuel S L.rhs
        (hS L.rhs hR) (fun v hv => hS v (hv.le.trans hR)) hcard
      have hlit : fastLitHolds rs fuel (eraseLitProof spec L) = litHoldsDec rs hdec L := by
        unfold fastLitHolds eraseLitProof litHoldsDec
        dsimp only
        rw [h1, h2]
        have heq : gtermEq (nfRules rs hdec L.lhs).1 (nfRules rs hdec L.rhs).1 =
            decide ((nfRules rs hdec L.lhs).1 = (nfRules rs hdec L.rhs).1) := by
          cases h : gtermEq (nfRules rs hdec L.lhs).1 (nfRules rs hdec L.rhs).1
          · simp [show (nfRules rs hdec L.lhs).1 ≠ (nfRules rs hdec L.rhs).1 from
              fun e => by rw [gtermEq_iff.mpr e] at h; cases h]
          · simp [gtermEq_iff.mp h]
        rw [heq]
      rw [hlit, ih (fun M hM => hC M (List.mem_cons_of_mem _ hM))]

omit [DecidableEq σ.vars] in
private theorem candidateBuildState_rs_mpr (spec : KBOSpec σ)
    {xs ys : List (List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)))}
    (h : @CandidateBuildState σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) ys =
         @CandidateBuildState σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) xs)
    (heq : ys = xs)
    (st : @CandidateBuildState σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) xs) :
    @CandidateBuildState.rs σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) ys
      (h.mpr st) =
    @CandidateBuildState.rs σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) xs st := by
  subst heq; rfl

private theorem option_rec_none_eq {α β : Type*} {e : Option α} (he : e = none)
    (fn : e = none → β) (fs : ∀ v, e = some v → β) :
    Option.rec (motive := fun t => e = t → β) fn fs e rfl = fn he := by
  subst he; rfl

private theorem option_rec_some_eq {α β : Type*} {e : Option α} {v : α} (he : e = some v)
    (fn : e = none → β) (fs : ∀ u, e = some u → β) :
    Option.rec (motive := fun t => e = t → β) fn fs e rfl = fs v he := by
  subst he; rfl

private theorem eq_rec_fun_apply {α β : Type*} {e a b : α} (hab : a = b) (he : e = b)
    (body : e = a → β) :
    (Eq.rec (motive := fun x _ => e = x → β) body hab he) = body (he.trans hab.symm) := by
  subst hab; rfl

omit [DecidableEq σ.vars] in
private theorem stepRulesFast_map_eq (spec : KBOSpec σ)
    (fuel : ℕ) (S : Finset (GroundTerm σ)) (m : GroundTerm σ)
    (hS : ∀ t, (kboLinearOrder spec).le t m → t ∈ S)
    (hcard : S.card ≤ fuel)
    (pref : List (List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))))
    (st : @CandidateBuildState σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) pref)
    (C : List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec)))
    (hC : ∀ L ∈ C, (kboLinearOrder spec).le (@Superposition.Lit.lhs _ (kboLinearOrder spec) L) m)
    (hgt : ∀ D ∈ pref, @Superposition.ClauseLT (GroundTerm σ) (kboLinearOrder spec)
      (Multiset.ofList D) (Multiset.ofList C)) :
    stepRulesFast spec fuel
        (@CandidateBuildState.rs σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) pref st)
        (C.map (eraseLitProof spec)) =
      @CandidateBuildState.rs σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) _
        (@stepCandidateState σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) pref st C hgt) := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
  let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
  have hdec : ∀ l r, rulePred st.rs l r → r < l := fun l r h =>
    Superposition.candidate_decreasing ((st.spec l r).mp h)
  unfold stepRulesFast stepCandidateState
  rw [strictMaxPosFastLit_map spec C]
  dsimp only
  rcases Option.eq_none_or_eq_some (strictMaxPosLit C) with hmax | ⟨⟨maxL, rest⟩, hmax⟩
  · conv_lhs => rw [hmax]; simp only [Option.map_none]
    split
    · rfl
    · next _ _ h' => rw [hmax] at h'; cases h'
  · conv_lhs => rw [hmax]; simp only [Option.map_some]
    generalize hLhs : (if fastClauseHolds st.rs fuel (C.map (eraseLitProof spec)) = true then st.rs
      else match stepOneFast st.rs (eraseLitProof spec maxL).lhs with
        | some _ => st.rs
        | none =>
            let rs' := ((eraseLitProof spec maxL).lhs, (eraseLitProof spec maxL).rhs) :: st.rs
            if fastClauseHolds rs' fuel (rest.map (eraseLitProof spec)) = true then st.rs else rs') = lhsVal
    split
    · next h' => rw [hmax] at h'; cases h'
    · next m' rest' h' =>
        have hpair : maxL = m' ∧ rest = rest' := by
          rw [hmax] at h'; injection h' with hp; exact Prod.mk.inj hp
        rcases hpair with ⟨rfl, rfl⟩
        subst hLhs
        have hspecM := strictMaxPosLit_some_spec hmax
        rw [fastClauseHolds_map spec st.rs hdec fuel S m hS hcard C hC]
        by_cases hch : clauseHoldsDec st.rs hdec C = false
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          change (match stepOneFast st.rs maxL.lhs with
            | some _ => st.rs
            | none =>
                let rs' := (maxL.lhs, maxL.rhs) :: st.rs
                if fastClauseHolds rs' fuel (rest.map (eraseLitProof spec)) = true then st.rs else rs') = _
          rw [stepOneFast_eq_map spec st.rs maxL.lhs]
          rcases Option.eq_none_or_eq_some (stepOneRules st.rs maxL.lhs) with hso | ⟨pair, hso⟩
          · conv_lhs => rw [hso]; simp only [Option.map_none]
            rw [option_rec_none_eq hso, eq_rec_fun_apply]
            have hdec' : ∀ l r, rulePred ((maxL.lhs, maxL.rhs) :: st.rs) l r → r < l := by
              intro l r h
              rcases List.mem_cons.mp h with heq | hm
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hspecM.2.2.2.1
              · exact hdec l r hm
            have hrest_le : ∀ L ∈ rest, L.lhs ≤ m := fun L hL =>
              hC L (List.mem_of_mem_erase (hspecM.2.1 ▸ hL))
            rw [fastClauseHolds_map spec ((maxL.lhs, maxL.rhs) :: st.rs) hdec' fuel S m hS hcard rest hrest_le]
            by_cases hhr : clauseHoldsDec ((maxL.lhs, maxL.rhs) :: st.rs) hdec' rest = false
            · simp [hhr]
            · simp [hhr]
          · conv_lhs => rw [hso]; simp only [Option.map_some]
            rw [option_rec_some_eq hso, eq_rec_fun_apply]
        · simp [hch]

omit [DecidableEq σ.vars] in
private theorem foldl_stepRulesFast_map_eq (spec : KBOSpec σ)
    (fuel : ℕ) (S : Finset (GroundTerm σ)) (m : GroundTerm σ)
    (hS : ∀ t, (kboLinearOrder spec).le t m → t ∈ S)
    (hcard : S.card ≤ fuel) :
    ∀ (pref : List (List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))))
      (st : @CandidateBuildState σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) pref)
      (rem : List (List (@Superposition.Lit (GroundTerm σ) (kboLinearOrder spec))))
      (_ : ∀ C ∈ rem, ∀ L ∈ C, (kboLinearOrder spec).le (@Superposition.Lit.lhs _ (kboLinearOrder spec) L) m)
      (hcross : ∀ D ∈ pref, ∀ C ∈ rem,
        @Superposition.ClauseLT (GroundTerm σ) (kboLinearOrder spec)
          (Multiset.ofList D) (Multiset.ofList C))
      (hsort : @StrictlySortedClauses σ (kboLinearOrder spec) rem),
      (rem.map (List.map (eraseLitProof spec))).foldl (stepRulesFast spec fuel)
        (@CandidateBuildState.rs σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) pref st) =
      @CandidateBuildState.rs σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec) _
        (@buildCandidateAux σ (kboLinearOrder spec) (kboWellFoundedLT spec) (kboGroundSimplification spec)
          pref st rem hcross hsort)
  | pref, st, [], _, _, _ => by
      let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
      let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
      let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
      simp only [List.map_nil, List.foldl_nil]
      unfold buildCandidateAux
      exact (candidateBuildState_rs_mpr spec _ (List.append_nil pref) st).symm
  | pref, st, C :: rest, hrem, hcross, hsort => by
      let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
      let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
      let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
      simp only [List.map_cons, List.foldl_cons]
      have hgt : ∀ D ∈ pref, Superposition.ClauseLT (Multiset.ofList D) (Multiset.ofList C) :=
        fun D hD => hcross D hD C List.mem_cons_self
      rw [stepRulesFast_map_eq spec fuel S m hS hcard pref st C (hrem C List.mem_cons_self) hgt]
      have hC_rest : ∀ E ∈ rest, Superposition.ClauseLT (Multiset.ofList C) (Multiset.ofList E) :=
        (List.pairwise_cons.mp hsort).1
      have hsort_rest : StrictlySortedClauses rest :=
        (List.pairwise_cons.mp hsort).2
      have hcross' : ∀ D ∈ pref ++ [C], ∀ E ∈ rest,
          Superposition.ClauseLT (Multiset.ofList D) (Multiset.ofList E) := by
        intro D hD E hE
        rcases List.mem_append.mp hD with hDp | hDC
        · exact hcross D hDp E (List.mem_cons_of_mem _ hE)
        · simp only [List.mem_singleton] at hDC; subst hDC
          exact hC_rest E hE
      have hih := foldl_stepRulesFast_map_eq spec fuel S m hS hcard
        (pref ++ [C]) (stepCandidateState pref st C hgt) rest
        (fun E hE => hrem E (List.mem_cons_of_mem _ hE)) hcross' hsort_rest
      rw [hih]
      conv_rhs => unfold buildCandidateAux
      exact (candidateBuildState_rs_mpr spec _ (by simp : pref ++ (C :: rest) = (pref ++ [C]) ++ rest) _).symm

/-- **Exact Agreement between Pure Kernel-Reducible `evalFiniteSFast` and `evalFiniteS`**:
    `evalFiniteSFast` computes the exact same Boolean answer as `evalFiniteS`, while
    having zero `LinearOrder`/proof overhead so Lean 4's kernel reduces it directly via `decide`. -/
theorem evalFiniteSFast_eq_evalFiniteS (spec : KBOSpec σ)
    {consts : List σ.constants} {funcs : List σ.functionSymbols}
    (hConsts : ∀ c : σ.constants, c ∈ consts)
    (hFuncs : ∀ f : σ.functionSymbols, f ∈ funcs)
    (hNoZeroUnary : ∀ f : σ.functionSymbols, σ.functionArity f = 1 → 0 < spec.symWeight (.inr f))
    (d₀ : GroundTerm σ) (S : List (OpenEqClause σ)) (s t : GroundTerm σ) :
    evalFiniteSFast spec consts funcs d₀ S s t =
      evalFiniteS consts funcs spec d₀ S s t := by
  let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
  let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
  let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
  set m := max s t
  set dom := enumGroundTermsLe consts funcs spec m
  set domSet : Finset (GroundTerm σ) := dom.toFinset
  have hdomSet : ∀ u, u ≤ m → u ∈ domSet := fun u hu =>
    List.mem_toFinset.mpr ((mem_enumGroundTermsLe_iff hConsts hFuncs spec hNoZeroUnary m u).mpr hu)
  have hcard : domSet.card ≤ dom.length := List.toFinset_card_le dom
  set cs := enumFiniteSClauses consts funcs spec d₀ S m
  have hcs_le : ∀ C ∈ cs, ∀ L ∈ C, L.lhs ≤ m := by
    intro C hC L hL
    have hCm : Multiset.ofList C ∈ (enumGroundClausesRaw consts funcs spec d₀ S m).map Multiset.ofList :=
      (sortDedupClauses_mem_iff _ _).mp (List.mem_map.mpr ⟨C, hC, rfl⟩)
    have htr := (mem_enumGroundClausesRaw_iff hConsts hFuncs spec hNoZeroUnary d₀ S m _).mpr hCm
    exact htr.2 L (Multiset.mem_coe.mpr hL)
  let initSt : CandidateBuildState σ [] :=
    ⟨[], fun _ _ => ⟨by simp [rulePred], by rintro ⟨_, h, _⟩; simp at h⟩⟩
  have hrs_eq : (cs.map (List.map (eraseLitProof spec))).foldl (stepRulesFast spec dom.length) [] =
      (buildCandidateRules cs (sortDedupClauses_pairwise _)).rs :=
    foldl_stepRulesFast_map_eq spec dom.length domSet m hdomSet hcard
      [] initSt cs hcs_le (fun _ h => by simp at h) (sortDedupClauses_pairwise _)
  have hcs_fast : sortDedupFastClauses spec (enumGroundFastClauses spec consts funcs d₀ S m) =
      cs.map (List.map (eraseLitProof spec)) := by
    rw [enumGroundFastClauses_eq_map spec, sortDedupFastClauses_map spec]
    rfl
  unfold evalFiniteSFast evalFiniteS evalCandidateTrunc
  dsimp only
  rw [kboMax_eq_max spec s t]
  change gtermEq
      (nfFast ((sortDedupFastClauses spec (enumGroundFastClauses spec consts funcs d₀ S m)).foldl
        (stepRulesFast spec dom.length) []) dom.length s)
      (nfFast ((sortDedupFastClauses spec (enumGroundFastClauses spec consts funcs d₀ S m)).foldl
        (stepRulesFast spec dom.length) []) dom.length t) =
    decide ((nfRules (buildCandidateRules cs (sortDedupClauses_pairwise _)).rs _ s).1 =
            (nfRules (buildCandidateRules cs (sortDedupClauses_pairwise _)).rs _ t).1)
  rw [hcs_fast, hrs_eq]
  set st := buildCandidateRules cs (sortDedupClauses_pairwise _)
  have hdec : ∀ l r, rulePred st.rs l r → r < l := fun l r h =>
    Superposition.candidate_decreasing ((st.spec l r).mp h)
  have h1 := nfFast_eq_nfRules_of_downward_finset spec st.rs hdec dom.length domSet s
    (hdomSet s (le_max_left s t)) (fun v hv => hdomSet v (hv.le.trans (le_max_left s t))) hcard
  have h2 := nfFast_eq_nfRules_of_downward_finset spec st.rs hdec dom.length domSet t
    (hdomSet t (le_max_right s t)) (fun v hv => hdomSet v (hv.le.trans (le_max_right s t))) hcard
  rw [h1, h2]
  change gtermEq (nfRules st.rs hdec s).1 (nfRules st.rs hdec t).1 =
    decide ((nfRules st.rs hdec s).1 = (nfRules st.rs hdec t).1)
  cases h : gtermEq (nfRules st.rs hdec s).1 (nfRules st.rs hdec t).1
  · exact (decide_eq_false (fun e => by rw [gtermEq_iff.mpr e] at h; cases h)).symm
  · exact (decide_eq_true (gtermEq_iff.mp h)).symm

/-- **Kernel-Executable Main Decision Theorem (`evalFiniteSFast_iff`)**:
    `evalFiniteSFast` decides `candidateModel (groundingOf S)` for every finite `S`, with
    zero user-supplied enumeration/sorting/coverage hypotheses and explicit fuel bound `dom.length`. -/
theorem evalFiniteSFast_iff (spec : KBOSpec σ)
    {consts : List σ.constants} {funcs : List σ.functionSymbols}
    (hConsts : ∀ c : σ.constants, c ∈ consts)
    (hFuncs : ∀ f : σ.functionSymbols, f ∈ funcs)
    (hNoZeroUnary : ∀ f : σ.functionSymbols, σ.functionArity f = 1 → 0 < spec.symWeight (.inr f))
    (d₀ : GroundTerm σ) (S : List (OpenEqClause σ)) (s t : GroundTerm σ) :
    let _ : LinearOrder (GroundTerm σ) := kboLinearOrder spec
    let _ : WellFoundedLT (GroundTerm σ) := kboWellFoundedLT spec
    let _ : Superposition.GroundSimplification σ := kboGroundSimplification spec
    evalFiniteSFast spec consts funcs d₀ S s t = true ↔
      (Superposition.candidateModel (groundingOf S)).rel s t := by
  rw [evalFiniteSFast_eq_evalFiniteS spec hConsts hFuncs hNoZeroUnary d₀ S s t]
  exact evalFiniteS_iff hConsts hFuncs spec hNoZeroUnary d₀ S s t

end KernelReducibleEvaluator

/-! ==========================================================================
    Section 6: Semantics-preserving predicate-to-equality translation
    ========================================================================== -/

namespace PredToEq

/-- A ground mixed literal (either equality or predicate atom). -/
inductive MixedLit (Term Pred : Type*) where
  | eq (neg : Bool) (lhs rhs : Term)
  | pred (neg : Bool) (p : Pred) (arg : Term)

/-- Truth of a mixed literal in `(E, P)` where `E` is an equality congruence and `P` a predicate map. -/
def MixedLit.holds {Term Pred : Type*} (E : Term → Term → Prop) (P : Pred → Term → Prop) :
    MixedLit Term Pred → Prop
  | .eq false l r => E l r
  | .eq true l r => ¬ E l r
  | .pred false p t => P p t
  | .pred true p t => ¬ P p t

/-- Encode mixed literals as pure equations over a fresh truth constant `tt` (`p(t) ↦ enc p t ≈ tt`). -/
def encodeLit {Term Pred EqTerm : Type*}
    (injT : Term → EqTerm) (encP : Pred → Term → EqTerm) (tt : EqTerm) :
    MixedLit Term Pred → (Bool × EqTerm × EqTerm)
  | .eq neg l r => (neg, injT l, injT r)
  | .pred neg p t => (neg, encP p t, tt)

/-- Exact model-preserving correspondence: given any equational congruence `EqRel` on `EqTerm`,
    the induced mixed interpretation `(fun a b => EqRel (injT a) (injT b), fun p t => EqRel (encP p t) tt)`
    satisfies a mixed literal iff `EqRel` satisfies its equational encoding (and preserves congruence). -/
theorem encodeLit_holds_iff {Term Pred EqTerm : Type*}
    (injT : Term → EqTerm) (encP : Pred → Term → EqTerm) (tt : EqTerm)
    (EqRel : EqTerm → EqTerm → Prop) (L : MixedLit Term Pred) :
    (let (neg, a, b) := encodeLit injT encP tt L
     if neg then ¬ EqRel a b else EqRel a b) ↔
    L.holds (fun a b => EqRel (injT a) (injT b)) (fun p t => EqRel (encP p t) tt) := by
  cases L with
  | eq neg l r => cases neg <;> simp [encodeLit, MixedLit.holds]
  | pred neg p t => cases neg <;> simp [encodeLit, MixedLit.holds]

end PredToEq

/-! ==========================================================================
    Section 7: Zero-weight unary control (infinite initial segment)
    ========================================================================== -/

namespace ZeroWeightUnaryControl

inductive ZWConst | a | b deriving DecidableEq
inductive ZWFunc | f deriving DecidableEq

abbrev zwSig : LPSignature where
  constants := ZWConst
  vars := Fin 1
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := ZWFunc
  functionArity := fun .f => 1

/-- Admissible KBO with a weight-0 unary symbol `f`: `w(f) = 0, w(a) = 1, w(b) = 2`,
    `prec(f) = 2 > prec(b) = 1 > prec(a) = 0`. -/
def zwKBO : KBOSpec zwSig where
  w0 := 1
  hw0 := by omega
  symWeight := fun
    | .inl .a => 1
    | .inl .b => 2
    | .inr .f => 0
  prec := fun
    | .inl .a => 0
    | .inl .b => 1
    | .inr .f => 2
  prec_inj := by
    intro x y h
    rcases x with (cx | fx) <;> rcases y with (cy | fy)
    · cases cx <;> cases cy <;> simp at h <;> rfl
    · cases cx <;> cases fy <;> simp at h
    · cases fx; cases cy <;> simp at h
    · cases fx; cases fy; rfl
  const_weight := fun c => by cases c <;> decide
  nullary_weight := fun fn h => by cases fn; simp at h
  unary_zero_max := fun fn _ _ s hne => by
    cases fn
    rcases s with (cs | fs)
    · cases cs <;> decide
    · cases fs; exact absurd rfl hne

def fTower : ℕ → GroundTerm zwSig
  | 0 => .const .a
  | n + 1 => .app .f (fun _ => fTower n)

theorem fTower_weight (n : ℕ) : zwKBO.groundWeight (fTower n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [fTower, KBOSpec.groundWeight, zwKBO, zwSig, Fin.sum_univ_one, zero_add]
      exact ih

theorem fTower_injective : Function.Injective fTower := by
  intro m n h
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ n => simp [fTower] at h
  | succ m ih =>
      cases n with
      | zero => simp [fTower] at h
      | succ n =>
          simp only [fTower] at h
          have harg := congrFun (eq_of_heq (GroundTerm.app.inj h).2) ⟨0, by decide⟩
          exact congrArg Nat.succ (ih harg)

/-- **Sharpness Control for `hNoZeroUnary`**:
    With a weight-0 unary symbol `f`, the admissible KBO initial segment `{ t | t < b }`
    contains every `f^n(a)` (weight `1 < 2 = w(b)`) and is **infinite**. -/
theorem zeroWeightUnary_infinite_initial_segment :
    Set.Infinite { t : GroundTerm zwSig | (kboLinearOrder zwKBO).lt t (.const .b) } := by
  refine (Set.infinite_range_of_injective fTower_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  change kboGroundGt zwKBO (.const .b) (fTower n)
  unfold kboGroundGt
  left
  rw [fTower_weight n]
  change 1 < 2
  omega

end ZeroWeightUnaryControl

/-! ==========================================================================
    Section 8: Kernel-executed non-unit controls (`by decide`)
    ========================================================================== -/

namespace LiveKernelControls

inductive ExampleConst | a | b | c | d deriving DecidableEq
inductive ExampleFunc | f deriving DecidableEq

abbrev exampleSig : LPSignature where
  constants := ExampleConst
  vars := Fin 2
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := ExampleFunc
  functionArity := fun .f => 1

/-- Strictly positive unit-weight KBO: `d > c > b > a`, `f > d`, all weights `1`. -/
def exampleKBO : KBOSpec exampleSig where
  w0 := 1
  hw0 := by omega
  symWeight := fun _ => 1
  prec := fun
    | .inl .a => 0
    | .inl .b => 1
    | .inl .c => 2
    | .inl .d => 3
    | .inr .f => 4
  prec_inj := by
    intro x y h
    rcases x with (cx | fx) <;> rcases y with (cy | fy)
    · cases cx <;> cases cy <;> simp at h <;> rfl
    · cases cx <;> cases fy <;> simp at h
    · cases fx; cases cy <;> simp at h
    · cases fx; cases fy; rfl
  const_weight := fun _ => le_rfl
  nullary_weight := fun fn h => by cases fn; simp at h
  unary_zero_max := fun fn _ h0 => by cases fn; simp at h0

def exampleConsts : List ExampleConst := [.a, .b, .c, .d]
def exampleFuncs : List ExampleFunc := [.f]

/-- A real non-unit disjunctive equational clause set exercising:
    - symmetric sides (`a ≈ b` written as `b ≈ a`),
    - repeated literal (`d ≈ c ∨ d ≈ c` — multiplicity preserved),
    - negative disequality (`b ≉ a` forces the disjunctive sibling `d ≈ c` to fire),
    - open clause with variable (`f(x) ≈ x ∨ b ≈ a`, so `f(a) ≈ a` fires while `b ≈ a` stays false). -/
def nonUnitClauses : List (OpenEqClause exampleSig) :=
  [ [⟨.const .a, true, .const .b⟩],                                      -- a ≉ b (i.e. b ≉ a)
    [⟨.const .a, false, .const .b⟩, ⟨.const .c, false, .const .d⟩],       -- a ≈ b ∨ c ≈ d (fires d → c)
    [⟨.const .d, false, .const .c⟩, ⟨.const .d, false, .const .c⟩],       -- repeated literal control
    [⟨.app .f (fun _ => .var 0), false, .var 0⟩, ⟨.const .b, false, .const .a⟩] ]  -- f(x) ≈ x ∨ b ≈ a

theorem ctrl_nonUnit_d_eq_c :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) nonUnitClauses (.const .d) (.const .c) = true := by
  decide

theorem ctrl_nonUnit_a_ne_b :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) nonUnitClauses (.const .a) (.const .b) = false := by
  decide

theorem ctrl_nonUnit_fa_eq_a :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) nonUnitClauses
      (.app .f (fun _ => .const .a)) (.const .a) = true := by
  decide

theorem ctrl_nonUnit_fd_eq_c :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) nonUnitClauses
      (.app .f (fun _ => .const .d)) (.const .c) = true := by
  decide

/-- Positive control for repeated literal: `d ≈ c ∨ d ≈ c` alone has no strictly maximal
    literal, so it must not produce `d → c` (deduplicating literals inside a clause would
    falsely turn it into unit `d ≈ c` and break this control). -/
def repeatedLitOnly : List (OpenEqClause exampleSig) :=
  [ [⟨.const .d, false, .const .c⟩, ⟨.const .d, false, .const .c⟩] ]

theorem ctrl_repeated_lit_not_collapsed :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) repeatedLitOnly (.const .d) (.const .c) = false := by
  decide

/-- Right-only variable control: `a ≈ y ∨ d ≈ c` where `y` occurs only on the right side;
    grounding `y := b` makes `a ≈ b` false and fires `d → c`. -/
def rightOnlyVarClauses : List (OpenEqClause exampleSig) :=
  [ [⟨.const .a, true, .const .b⟩],
    [⟨.const .a, false, .var 0⟩, ⟨.const .c, false, .const .d⟩] ]

theorem ctrl_rightOnlyVar_fires_d_eq_c :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) rightOnlyVarClauses (.const .d) (.const .c) = true := by
  decide

/-- **Unsaturated Input Control (Saturation as a Separate Promise)**:
    On the satisfiable but *unsaturated* clause set `{d ≈ b, d ≈ c}`, `c ≈ b` is an
    ordinary semantic consequence (`d = b ∧ d = c → c = b`), yet `candidateModel` (and
    hence `evalFiniteSFast` unconditionally via `evalFiniteSFast_iff`) returns `false`
    on `c ≈ b` because `d → b` fires first and blocks `d ≈ c` from producing a rule. -/
def unsaturatedClauses : List (OpenEqClause exampleSig) :=
  [ [⟨.const .d, false, .const .b⟩],
    [⟨.const .d, false, .const .c⟩] ]

theorem ctrl_unsaturated_candidate_false :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) unsaturatedClauses (.const .c) (.const .b) = false := by
  decide

/-- **Semantic Distinctions Control**:
    The satisfiable theory `T_split = { c ≈ a ∨ c ≈ b, a ≉ b }` has:
    1. Two distinct legitimate equational models `M₁` (with `c = a`) and `M₂` (with `c = b`);
    2. `c ≈ a` and `c ≈ b` are each *individually possible* (`∃ M ⊨ T, M ⊨ q`);
    3. Neither `c ≈ a` nor `c ≈ b` is an *ordinary consequence* (`∀ M ⊨ T, M ⊨ q`);
    4. `{c ≈ a, c ≈ b}` are *jointly incompatible* (`¬ ∃ M ⊨ T, M ⊨ c ≈ a ∧ M ⊨ c ≈ b`);
    5. Under `exampleKBO` (`c > b > a`), the designated canonical model `evalFiniteSFast` selects
       `c ≈ b = true` and `c ≈ a = false` (since `c ≈ b` is the strictly maximal literal of
       `c ≈ a ∨ c ≈ b`, producing `c → b`). -/
def splitTheory : List (OpenEqClause exampleSig) :=
  [ [⟨.const .a, true, .const .b⟩],
    [⟨.const .c, false, .const .a⟩, ⟨.const .c, false, .const .b⟩] ]

theorem ctrl_splitTheory_designated_c_eq_b :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) splitTheory (.const .c) (.const .b) = true := by
  decide

theorem ctrl_splitTheory_designated_c_ne_a :
    evalFiniteSFast exampleKBO exampleConsts exampleFuncs (.const .a) splitTheory (.const .c) (.const .a) = false := by
  decide

/-- Semantic interpretation of `GroundTerm exampleSig` into `Bool`:
    `interp1` sets `a, c ↦ false`, `b, d ↦ true`, `f ↦ id`;
    `interp2` sets `a ↦ false`, `b, c, d ↦ true`, `f ↦ id`. -/
def interpSplit1 : GroundTerm exampleSig → Bool
  | .const .a | .const .c => false
  | .const .b | .const .d => true
  | .app .f args => interpSplit1 (args ⟨0, by decide⟩)

def interpSplit2 : GroundTerm exampleSig → Bool
  | .const .a => false
  | .const .b | .const .c | .const .d => true
  | .app .f args => interpSplit2 (args ⟨0, by decide⟩)

/-- Helper: an equational interpretation `I : GroundTerm exampleSig → D` satisfies an `OpenEqClause`. -/
def satisfiesOpenClause {D : Type*} (I : GroundTerm exampleSig → D) (C : OpenEqClause exampleSig) : Prop :=
  ∀ γ : Grounding exampleSig,
    ∃ lit ∈ C,
      if lit.negative then I (γ.groundTerm lit.lhs) ≠ I (γ.groundTerm lit.rhs)
      else I (γ.groundTerm lit.lhs) = I (γ.groundTerm lit.rhs)

theorem splitTheory_two_legitimate_answers_and_joint_incompatibility :
    (∀ C ∈ splitTheory, satisfiesOpenClause interpSplit1 C) ∧
    (∀ C ∈ splitTheory, satisfiesOpenClause interpSplit2 C) ∧
    (interpSplit1 (.const .c) = interpSplit1 (.const .a) ∧
     interpSplit1 (.const .c) ≠ interpSplit1 (.const .b)) ∧
    (interpSplit2 (.const .c) = interpSplit2 (.const .b) ∧
     interpSplit2 (.const .c) ≠ interpSplit2 (.const .a)) ∧
    (∀ {D : Type*} (I : GroundTerm exampleSig → D),
      (∀ C ∈ splitTheory, satisfiesOpenClause I C) →
      ¬ (I (.const .c) = I (.const .a) ∧ I (.const .c) = I (.const .b))) := by
  refine ⟨?_, ?_, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ?_⟩
  · intro C hC γ
    simp only [splitTheory, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨⟨.const .a, true, .const .b⟩, List.mem_cons_self, by simp [Grounding.groundTerm, interpSplit1]⟩
    · exact ⟨⟨.const .c, false, .const .a⟩, List.mem_cons_self, rfl⟩
  · intro C hC γ
    simp only [splitTheory, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨⟨.const .a, true, .const .b⟩, List.mem_cons_self, by simp [Grounding.groundTerm, interpSplit2]⟩
    · exact ⟨⟨.const .c, false, .const .b⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · intro D I hI ⟨hca, hcb⟩
    have hne := hI [⟨.const .a, true, .const .b⟩] List.mem_cons_self (fun _ => .const .a)
    rcases hne with ⟨lit, hmem, hsat⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact hsat (hca.symm.trans hcb)

end LiveKernelControls

#print axioms evalFiniteS_iff
#print axioms evalFiniteS_saturated_model
#print axioms evalFiniteSFast_eq_evalFiniteS
#print axioms evalFiniteSFast_iff
#print axioms mem_enumGroundTermsLe_iff
#print axioms enumTermsBounded_length_le
#print axioms mem_enumGroundClausesRaw_iff
#print axioms ZeroWeightUnaryControl.zeroWeightUnary_infinite_initial_segment
#print axioms LiveKernelControls.ctrl_nonUnit_d_eq_c
#print axioms LiveKernelControls.ctrl_nonUnit_fd_eq_c
#print axioms LiveKernelControls.ctrl_repeated_lit_not_collapsed
#print axioms LiveKernelControls.ctrl_rightOnlyVar_fires_d_eq_c
#print axioms LiveKernelControls.ctrl_unsaturated_candidate_false
#print axioms LiveKernelControls.ctrl_splitTheory_designated_c_eq_b
#print axioms LiveKernelControls.splitTheory_two_legitimate_answers_and_joint_incompatibility

end Mettapedia.Logic.SaturatedModels.FiniteSourceSuperposition
