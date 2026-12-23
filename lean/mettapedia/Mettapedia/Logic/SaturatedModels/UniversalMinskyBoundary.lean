module

public import Mettapedia.Logic.SaturatedModels.EffectiveModelBoundaries
public import Mettapedia.Logic.SaturatedModels.FiniteSourceSuperposition
public import Mathlib.Computability.RE
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringDegree

/-!
# Finite Source Schemas, Concrete KBO/LPO Bridge, and Universal Exact Computability Degrees

Establishes the three core boundary bridges linking finite first-order clause syntax,
genuine concrete KBO/LPO orders from `TermOrders.lean`, and exact recursion-theoretic
degrees from Mathlib's `Nat.Partrec.Code`, `REPred`, `ManyOneReducible`, and `TuringEquivalent`:

1. **Literal Finite First-Order Minsky Source Schemas (Part 1)**:
   - Explicit finite list `minskySourceClauses M withHalts` (length `≤ 2 * M.numStates + 1`)
     over the finite signature `minskySig M.numStates`.
   - Exact grounding equality: `groundingOfMinskySource M withHalts = { C | MinskyGndClause M withHalts C }`.
   - Unsorted / alien-term non-interference (`alien_clock_not_in_candidate`, `alien_state_not_in_candidate`),
     empty-program control (`numStates = 0`), and unconditional ordered-resolution saturation.
2. **Concrete `TermOrders.KBOSpec` and `TermOrders.LPOSpec` Bridge (Part 2)**:
   - `minskyKBO n : KBOSpec (minskyAtomSig n)`: unit-weight positive KBO orienting every
     transition clause — explicitly exercising the **counter-increment equal-weight tie**
     broken lexicographically by `s(t) >_KBO t` — with finite initial segments inherited
     directly from `FiniteSourceSuperposition.enumGroundTermsLe`.
   - `no_posWeight_kbo_orients_projHalts`: NO positive-weight KBO can orient `projHalts`.
   - `minskyZeroWeightKBO n`: admissible KBO with weight-0 unary `s` (`w(s) = 0, w(halts) = 3`)
     that DOES orient `projHalts`, paired with its explicit infinite initial segment.
   - `minskyLPO n : LPOSpec (minskyAtomSig n)`: genuine standard `lpoGroundGt` orienting
     BOTH every transition step AND `projHalts`, agreeing identically with `OrdResCandidate`,
     with explicit infinite predecessor witness directly under `lpoGroundGt`.
3. **One Fixed Finite LPO-Saturated Universal Input & Exact Degrees (Part 3)**:
   - `univSourceClauses (withHalts : Bool)`: 30 step clauses or 31 Horn clauses with projection over
     a fixed finite signature encoding Mathlib's `Nat.Partrec.Code.evaln` directly.
   - Unconditionally strictly head-maximal Horn and saturated under genuine concrete `univLPO`.
   - Exact step-only decidability (`ComputablePred` for ALL ground atoms, including alien terms).
   - Exact $\Sigma^0_1$-completeness (`REPred` + many-one hardness `≤₀` for ALL `REPred` predicates)
     of BOTH the step-only one-existential query AND the full positive atomic diagram.
   - Exact separation of positive vs. complete signed diagram: `¬ REPred SignedDiag` (via Post's
     Theorem) AND `SignedDiag_char ≡ᵀ PosDiag_char ≡ᵀ Halting_char` (Turing-equivalent to `0'`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.UniversalMinskyBoundary

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.EffectiveBoundaries
open Mettapedia.Logic.SaturatedModels.FiniteSourceSuperposition
open scoped Computability

/-! ==========================================================================
    SHARED GENERAL HELPER: LPO DOMINANCE AND LINEAR ORDER FROM LPOSpec
    ========================================================================== -/

section LPOHelpers

/-- Structural predicate: symbol `sym` occurs somewhere inside ground term `t`. -/
def groundUsesSym {σ : LPSignature} (sym : SymId σ) : GroundTerm σ → Prop
  | .const c => sym = .inl c
  | .app f args => sym = .inr f ∨ ∃ i, groundUsesSym sym (args i)

/-- **Universal LPO Dominance Lemma**:
    If `f` has strictly higher LPO precedence than every symbol occurring in `t`,
    then `lpoGroundGt spec (.app f ss) t` holds unconditionally! -/
theorem lpoGroundGt_of_prec_dominates {σ : LPSignature} (spec : LPOSpec σ)
    (f : σ.functionSymbols) (ss : Fin (σ.functionArity f) → GroundTerm σ) :
    ∀ t : GroundTerm σ,
      (∀ sym, groundUsesSym sym t → spec.prec sym < spec.prec (.inr f)) →
      lpoGroundGt spec (.app f ss) t
  | .const d, hdom => by
      unfold lpoGroundGt
      exact Or.inr (hdom (.inl d) rfl)
  | .app g ts, hdom => by
      unfold lpoGroundGt
      right; left
      refine ⟨hdom (.inr g) (Or.inl rfl), fun j => ?_⟩
      exact lpoGroundGt_of_prec_dominates spec f ss (ts j)
        fun sym hsym => hdom sym (Or.inr ⟨j, hsym⟩)

/-- `LinearOrder` on `GroundTerm σ` induced by any `LPOSpec σ`. -/
@[instance_reducible]
noncomputable def lpoLinearOrder {σ : LPSignature} (spec : LPOSpec σ) :
    LinearOrder (GroundTerm σ) where
  lt s t := lpoGroundGt spec t s
  le s t := s = t ∨ lpoGroundGt spec t s
  le_refl s := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (lpoGroundGt_trans spec hbc hab)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · exact lpoGroundGt_irrefl spec b h
      · exact lpoGroundGt_irrefl spec a (lpoGroundGt_trans spec hba h)
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact absurd (lpoGroundGt_trans spec hab hba) (lpoGroundGt_irrefl spec b)
  le_total a b := by
    rcases lpoGroundGt_trich spec a b with rfl | hab | hba
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr hab)
    · exact Or.inl (Or.inr hba)
  toDecidableLE := Classical.decRel _

/-- `WellFoundedLT` on `GroundTerm σ` induced by any `LPOSpec σ`. -/
theorem lpoWellFoundedLT {σ : LPSignature} (spec : LPOSpec σ) :
    @WellFoundedLT (GroundTerm σ) (lpoLinearOrder spec).toLT :=
  ⟨(lpoGroundGt_wf spec).apply⟩

end LPOHelpers

/-! ==========================================================================
    PART 1 (TRACK B1): LITERAL FINITE FIRST-ORDER MINSKY SOURCE SCHEMAS
    ========================================================================== -/

section MinskyFirstOrderSource

/-- Open term over the Minsky signature with variables in `Fin 4`:
    `0 = t` (clock), `1 = q` (state), `2 = x` (counter 1), `3 = y` (counter 2). -/
inductive OpenMinskyTerm (n : ℕ) where
  | var (v : Fin 4) : OpenMinskyTerm n
  | z : OpenMinskyTerm n
  | st (q : Fin n) : OpenMinskyTerm n
  | s (t : OpenMinskyTerm n) : OpenMinskyTerm n
  deriving DecidableEq

/-- Grounding of an `OpenMinskyTerm n` under `γ : Fin 4 → MinskyTerm n`. -/
def OpenMinskyTerm.ground {n : ℕ} (γ : Fin 4 → MinskyTerm n) : OpenMinskyTerm n → MinskyTerm n
  | .var v => γ v
  | .z => .z
  | .st q => .st q
  | .s t => .s (t.ground γ)

/-- Open atomic formula over the Minsky signature (`reaches/4`, `halts/3`). -/
inductive OpenMinskyAtom (n : ℕ) where
  | reaches (t q x y : OpenMinskyTerm n) : OpenMinskyAtom n
  | halts (q x y : OpenMinskyTerm n) : OpenMinskyAtom n
  deriving DecidableEq

/-- Grounding of an `OpenMinskyAtom n`. -/
def OpenMinskyAtom.ground {n : ℕ} (γ : Fin 4 → MinskyTerm n) : OpenMinskyAtom n → MinskyAtom n
  | .reaches t q x y => .reaches (t.ground γ) (q.ground γ) (x.ground γ) (y.ground γ)
  | .halts q x y => .halts (q.ground γ) (x.ground γ) (y.ground γ)

/-- Open first-order literal and clause over the Minsky signature. -/
structure OpenMinskyLit (n : ℕ) where
  atom : OpenMinskyAtom n
  neg : Bool
  deriving DecidableEq

abbrev OpenMinskyClause (n : ℕ) := List (OpenMinskyLit n)

def groundMinskyClause {n : ℕ} (γ : Fin 4 → MinskyTerm n) (C : OpenMinskyClause n) :
    ResClause (MinskyAtom n) :=
  C.map fun L => ⟨L.atom.ground γ, L.neg⟩

/-- Variable shorthands `t = 0, q = 1, x = 2, y = 3`. -/
abbrev mvT {n : ℕ} : OpenMinskyTerm n := .var 0
abbrev mvQ {n : ℕ} : OpenMinskyTerm n := .var 1
abbrev mvX {n : ℕ} : OpenMinskyTerm n := .var 2
abbrev mvY {n : ℕ} : OpenMinskyTerm n := .var 3

/-- The literal finite list of open clauses emitted for a single instruction at state `q`. -/
def instSourceClauses {n : ℕ} (q : Fin n) : MinskyInst n → List (OpenMinskyClause n)
  | .halt =>
      [ [⟨.reaches .z (.st q) mvX mvY, false⟩] ]
  | .inc1 q' =>
      [ [⟨.reaches (.s mvT) (.st q) mvX mvY, false⟩,
         ⟨.reaches mvT (.st q') (.s mvX) mvY, true⟩] ]
  | .inc2 q' =>
      [ [⟨.reaches (.s mvT) (.st q) mvX mvY, false⟩,
         ⟨.reaches mvT (.st q') mvX (.s mvY), true⟩] ]
  | .dec1 q' qz =>
      [ [⟨.reaches (.s mvT) (.st q) (.s mvX) mvY, false⟩,
         ⟨.reaches mvT (.st q') mvX mvY, true⟩],
        [⟨.reaches (.s mvT) (.st q) .z mvY, false⟩,
         ⟨.reaches mvT (.st qz) .z mvY, true⟩] ]
  | .dec2 q' qz =>
      [ [⟨.reaches (.s mvT) (.st q) mvX (.s mvY), false⟩,
         ⟨.reaches mvT (.st q') mvX mvY, true⟩],
        [⟨.reaches (.s mvT) (.st q) mvX .z, false⟩,
         ⟨.reaches mvT (.st qz) mvX .z, true⟩] ]

/-- The literal finite first-order clause list `minskySourceClauses M withHalts` for a finite
    2-counter Minsky machine `M`. -/
def minskySourceClauses (M : MinskyMachine) (withHalts : Bool) :
    List (OpenMinskyClause M.numStates) :=
  let stepClauses := (List.finRange M.numStates).flatMap fun q => instSourceClauses q (M.prog q)
  if withHalts then
    stepClauses ++ [ [⟨.halts mvQ mvX mvY, false⟩, ⟨.reaches mvT mvQ mvX mvY, true⟩] ]
  else
    stepClauses

/-- Explicit finite clause-count bound: at most `2 * numStates + 1` literal FO schemas. -/
theorem minskySourceClauses_length_le (M : MinskyMachine) (withHalts : Bool) :
    (minskySourceClauses M withHalts).length ≤ 2 * M.numStates + 1 := by
  have hinst : ∀ q : Fin M.numStates, (instSourceClauses q (M.prog q)).length ≤ 2 := by
    intro q; cases M.prog q <;> simp [instSourceClauses]
  have hsum : ∀ (qs : List (Fin M.numStates)),
      (qs.flatMap fun q => instSourceClauses q (M.prog q)).length ≤ 2 * qs.length := by
    intro qs
    induction qs with
    | nil => simp
    | cons q tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hinst q
        omega
  have hstep := hsum (List.finRange M.numStates)
  rw [List.length_finRange] at hstep
  unfold minskySourceClauses
  cases withHalts
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte, List.length_append, List.length_singleton]; omega

/-- Set of all unsorted groundings (variables range over ALL `MinskyTerm M.numStates`,
    including alien/malformed terms such as `st q` in clock positions or `s(z)` in state positions). -/
def groundingOfMinskySource (M : MinskyMachine) (withHalts : Bool) :
    Set (ResClause (MinskyAtom M.numStates)) :=
  { C | ∃ schema ∈ minskySourceClauses M withHalts,
        ∃ γ : Fin 4 → MinskyTerm M.numStates, groundMinskyClause γ schema = C }

/-- **Exact Grounding Equality Theorem (Track B1)**:
    The full unsorted grounding of the literal finite FO clause list `minskySourceClauses M withHalts`
    is **EXACTLY** the formal inductive clause family `{ C | MinskyGndClause M withHalts C }`! -/
theorem groundingOfMinskySource_eq (M : MinskyMachine) (withHalts : Bool) :
    groundingOfMinskySource M withHalts = { C | MinskyGndClause M withHalts C } := by
  ext C
  constructor
  · rintro ⟨schema, hmem, γ, rfl⟩
    unfold minskySourceClauses at hmem
    have hcases : (∃ q : Fin M.numStates, schema ∈ instSourceClauses q (M.prog q)) ∨
        (withHalts = true ∧ schema = [⟨.halts mvQ mvX mvY, false⟩, ⟨.reaches mvT mvQ mvX mvY, true⟩]) := by
      cases hw : withHalts with
      | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and] at hmem
          exact Or.inl hmem
      | true =>
          simp only [hw, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨rfl, h2⟩
    rcases hcases with ⟨q, hq⟩ | ⟨hw, rfl⟩
    · cases hp : M.prog q with
      | halt =>
          rw [hp] at hq
          simp only [instSourceClauses, List.mem_singleton] at hq
          subst hq
          exact MinskyGndClause.haltBase q (γ 2) (γ 3) hp
      | inc1 q' =>
          rw [hp] at hq
          simp only [instSourceClauses, List.mem_singleton] at hq
          subst hq
          exact MinskyGndClause.inc1 q q' (γ 0) (γ 2) (γ 3) hp
      | inc2 q' =>
          rw [hp] at hq
          simp only [instSourceClauses, List.mem_singleton] at hq
          subst hq
          exact MinskyGndClause.inc2 q q' (γ 0) (γ 2) (γ 3) hp
      | dec1 q' qz =>
          rw [hp] at hq
          simp only [instSourceClauses, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact MinskyGndClause.dec1_pos q q' qz (γ 0) (γ 2) (γ 3) hp
          · exact MinskyGndClause.dec1_zero q q' qz (γ 0) (γ 3) hp
      | dec2 q' qz =>
          rw [hp] at hq
          simp only [instSourceClauses, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact MinskyGndClause.dec2_pos q q' qz (γ 0) (γ 2) (γ 3) hp
          · exact MinskyGndClause.dec2_zero q q' qz (γ 0) (γ 2) hp
    · exact MinskyGndClause.projHalts (γ 0) (γ 1) (γ 2) (γ 3) hw
  · intro hC
    have mem_step : ∀ (q : Fin M.numStates) (schema : OpenMinskyClause M.numStates),
        schema ∈ instSourceClauses q (M.prog q) → schema ∈ minskySourceClauses M withHalts := by
      intro q schema hsc
      unfold minskySourceClauses
      have h1 : schema ∈ (List.finRange M.numStates).flatMap fun q => instSourceClauses q (M.prog q) :=
        List.mem_flatMap.mpr ⟨q, List.mem_finRange q, hsc⟩
      cases withHalts
      · exact h1
      · exact List.mem_append_left _ h1
    cases hC with
    | haltBase q x y hp =>
        refine ⟨[⟨.reaches .z (.st q) mvX mvY, false⟩],
          mem_step q _ (by simp [instSourceClauses, hp]),
          ![.z, .z, x, y], rfl⟩
    | inc1 q q' t x y hp =>
        refine ⟨[⟨.reaches (.s mvT) (.st q) mvX mvY, false⟩,
                 ⟨.reaches mvT (.st q') (.s mvX) mvY, true⟩],
          mem_step q _ (by simp [instSourceClauses, hp]),
          ![t, .z, x, y], rfl⟩
    | inc2 q q' t x y hp =>
        refine ⟨[⟨.reaches (.s mvT) (.st q) mvX mvY, false⟩,
                 ⟨.reaches mvT (.st q') mvX (.s mvY), true⟩],
          mem_step q _ (by simp [instSourceClauses, hp]),
          ![t, .z, x, y], rfl⟩
    | dec1_pos q q' qz t x y hp =>
        refine ⟨[⟨.reaches (.s mvT) (.st q) (.s mvX) mvY, false⟩,
                 ⟨.reaches mvT (.st q') mvX mvY, true⟩],
          mem_step q _ (by simp [instSourceClauses, hp]),
          ![t, .z, x, y], rfl⟩
    | dec1_zero q q' qz t y hp =>
        refine ⟨[⟨.reaches (.s mvT) (.st q) .z mvY, false⟩,
                 ⟨.reaches mvT (.st qz) .z mvY, true⟩],
          mem_step q _ (by simp [instSourceClauses, hp]),
          ![t, .z, .z, y], rfl⟩
    | dec2_pos q q' qz t x y hp =>
        refine ⟨[⟨.reaches (.s mvT) (.st q) mvX (.s mvY), false⟩,
                 ⟨.reaches mvT (.st q') mvX mvY, true⟩],
          mem_step q _ (by simp [instSourceClauses, hp]),
          ![t, .z, x, y], rfl⟩
    | dec2_zero q q' qz t x hp =>
        refine ⟨[⟨.reaches (.s mvT) (.st q) mvX .z, false⟩,
                 ⟨.reaches mvT (.st qz) mvX .z, true⟩],
          mem_step q _ (by simp [instSourceClauses, hp]),
          ![t, .z, x, .z], rfl⟩
    | projHalts t q x y hw =>
        refine ⟨[⟨.halts mvQ mvX mvY, false⟩, ⟨.reaches mvT mvQ mvX mvY, true⟩],
          by simp [minskySourceClauses, hw],
          ![t, q, x, y], rfl⟩

/-- **Empty Program Control**: for `M.numStates = 0`, `minskySourceClauses M false = []`
    and its candidate model is empty (saturated vacuously). -/
def emptyMinskyMachine : MinskyMachine where
  numStates := 0
  prog := Fin.elim0

theorem emptyMinskyMachine_clauses_nil :
    minskySourceClauses emptyMinskyMachine false = [] := rfl

theorem emptyMinskyMachine_candidate_empty :
    OrdResCandidate (groundingOfMinskySource emptyMinskyMachine false) = ∅ := by
  rw [groundingOfMinskySource_eq]
  ext A
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hA
  rw [mem_ordResCandidate_horn_iff (minskyClauses_strictlyHeadMaximalHorn emptyMinskyMachine false)] at hA
  obtain ⟨C, hC, _, _⟩ := hA
  cases hC with
  | haltBase q => exact Fin.elim0 q
  | inc1 q => exact Fin.elim0 q
  | inc2 q => exact Fin.elim0 q
  | dec1_pos q => exact Fin.elim0 q
  | dec1_zero q => exact Fin.elim0 q
  | dec2_pos q => exact Fin.elim0 q
  | dec2_zero q => exact Fin.elim0 q
  | projHalts _ _ _ _ h => cases h

/-- **Alien-Term Non-Interference (State Position)**:
    Even though variables range unsorted over ALL `MinskyTerm M.numStates`,
    no malformed state (`q ≠ .st q0`, e.g. `q = z` or `q = s(z)`) can EVER enter
    `OrdResCandidate` in either `reaches` or `halts`! -/
theorem alien_state_not_in_candidate_reaches (M : MinskyMachine) (withHalts : Bool)
    (t q x y : MinskyTerm M.numStates) (halien : ∀ q0 : Fin M.numStates, q ≠ .st q0) :
    MinskyAtom.reaches t q x y ∉ OrdResCandidate (groundingOfMinskySource M withHalts) := by
  rw [groundingOfMinskySource_eq]
  intro hmem
  rw [mem_ordResCandidate_horn_iff (minskyClauses_strictlyHeadMaximalHorn M withHalts)] at hmem
  obtain ⟨C, hC, hmax, _⟩ := hmem
  have hm := hmax.1
  cases hC with
  | haltBase q0 _ _ _ =>
      simp only [List.mem_singleton, ResLit.mk.injEq, MinskyAtom.reaches.injEq] at hm
      exact halien q0 hm.1.2.1
  | inc1 q0 _ _ _ _ _ | inc2 q0 _ _ _ _ _ | dec1_pos q0 _ _ _ _ _ _
  | dec1_zero q0 _ _ _ _ _ | dec2_pos q0 _ _ _ _ _ _ | dec2_zero q0 _ _ _ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, ResLit.mk.injEq, MinskyAtom.reaches.injEq] at hm
      rcases hm with ⟨⟨_, hq, _, _⟩, _⟩ | ⟨_, hff⟩
      · exact halien q0 hq
      · cases hff
  | projHalts _ _ _ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, ResLit.mk.injEq] at hm
      rcases hm with ⟨h1, _⟩ | ⟨_, hff⟩
      · cases h1
      · cases hff

theorem alien_state_not_in_candidate_halts (M : MinskyMachine) (withHalts : Bool)
    (q x y : MinskyTerm M.numStates) (halien : ∀ q0 : Fin M.numStates, q ≠ .st q0) :
    MinskyAtom.halts q x y ∉ OrdResCandidate (groundingOfMinskySource M withHalts) := by
  rw [groundingOfMinskySource_eq]
  intro hmem
  rw [mem_ordResCandidate_horn_iff (minskyClauses_strictlyHeadMaximalHorn M withHalts)] at hmem
  obtain ⟨C, hC, hmax, hbody⟩ := hmem
  have hm := hmax.1
  cases hC with
  | projHalts t q0 x0 y0 _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, ResLit.mk.injEq] at hm
      rcases hm with ⟨h1, _⟩ | ⟨_, hff⟩
      · obtain ⟨rfl, rfl, rfl⟩ := MinskyAtom.halts.inj h1
        have hr := hbody ⟨.reaches t q x y, true⟩
          (List.mem_cons_of_mem _ List.mem_cons_self) (by intro h; cases h)
        rw [← groundingOfMinskySource_eq] at hr
        exact alien_state_not_in_candidate_reaches M withHalts t q x y halien hr
      · cases hff
  | haltBase _ _ _ _ => simp at hm
  | inc1 _ _ _ _ _ _ | inc2 _ _ _ _ _ _ | dec1_pos _ _ _ _ _ _ _
  | dec1_zero _ _ _ _ _ _ | dec2_pos _ _ _ _ _ _ _ | dec2_zero _ _ _ _ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, ResLit.mk.injEq] at hm
      rcases hm with ⟨h1, _⟩ | ⟨_, hff⟩
      · cases h1
      · cases hff

/-- **Alien-Term Non-Interference (Clock Position)**:
    No malformed clock (`t` not of the form `s^k(z)`, e.g. `t = st q` or `s(st q)`) can EVER
    enter `OrdResCandidate` in `reaches(t, q, x, y)`! -/
theorem alien_clock_not_in_candidate (M : MinskyMachine) (withHalts : Bool)
    (t q x y : MinskyTerm M.numStates) (halien : ∀ k : ℕ, t ≠ .numeral k) :
    MinskyAtom.reaches t q x y ∉ OrdResCandidate (groundingOfMinskySource M withHalts) := by
  rw [groundingOfMinskySource_eq]
  intro hmem
  have hclock : ∀ (t : MinskyTerm M.numStates) (q x y : MinskyTerm M.numStates),
      MinskyAtom.reaches t q x y ∈ OrdResCandidate { C | MinskyGndClause M withHalts C } →
      ∃ k, t = .numeral k := by
    intro t0
    induction t0 with
    | z => intro _ _ _ _; exact ⟨0, rfl⟩
    | st q0 =>
        intro q x y hm
        rw [mem_ordResCandidate_horn_iff (minskyClauses_strictlyHeadMaximalHorn M withHalts)] at hm
        obtain ⟨C, hC, hmax, _⟩ := hm
        cases hC <;> (have h := hmax.1; simp at h)
    | s t' ih =>
        intro q x y hm
        rw [mem_ordResCandidate_horn_iff (minskyClauses_strictlyHeadMaximalHorn M withHalts)] at hm
        obtain ⟨C, hC, hmax, hbody⟩ := hm
        have getB : ∀ {A B : MinskyAtom M.numStates},
            C = [⟨A, false⟩, ⟨B, true⟩] →
            A = .reaches (.s t') q x y ∧
            B ∈ OrdResCandidate { C | MinskyGndClause M withHalts C } := by
          intro A B hCeq; subst hCeq
          have h := hmax.1
          simp only [List.mem_cons, List.not_mem_nil, or_false, ResLit.mk.injEq] at h
          rcases h with ⟨heq, _⟩ | ⟨_, hff⟩
          · exact ⟨heq.symm, hbody ⟨B, true⟩ (List.mem_cons_of_mem _ List.mem_cons_self) (by intro e; cases e)⟩
          · cases hff
        cases hC with
        | haltBase _ _ _ _ | projHalts _ _ _ _ _ => have h := hmax.1; simp at h
        | inc1 _ _ _ _ _ _ | inc2 _ _ _ _ _ _ | dec1_pos _ _ _ _ _ _ _
        | dec1_zero _ _ _ _ _ _ | dec2_pos _ _ _ _ _ _ _ | dec2_zero _ _ _ _ _ _ =>
            obtain ⟨hA, hB⟩ := getB rfl
            obtain ⟨ht, _, _, _⟩ := MinskyAtom.reaches.inj hA
            cases MinskyTerm.s.inj ht
            obtain ⟨k, rfl⟩ := ih _ _ _ hB
            exact ⟨k + 1, rfl⟩
  obtain ⟨k, rfl⟩ := hclock t q x y hmem
  exact halien k rfl

/-- Unconditional saturation of the literal finite FO clause set's grounding. -/
theorem minskySourceClauses_ordResSaturated (M : MinskyMachine) (withHalts : Bool) :
    OrdResSaturated (groundingOfMinskySource M withHalts) := by
  rw [groundingOfMinskySource_eq]
  exact minskyClauses_ordResSaturated M withHalts

end MinskyFirstOrderSource

/-! ==========================================================================
    PART 2 (TRACK B2): CONCRETE `TermOrders.KBOSpec` AND `TermOrders.LPOSpec`
    ========================================================================== -/

section ConcreteKBOAndLPO

inductive MinskyConst (n : ℕ) where
  | z : MinskyConst n
  | st (q : Fin n) : MinskyConst n
  deriving DecidableEq

inductive MinskyFunc where
  | s : MinskyFunc
  | reaches : MinskyFunc
  | halts : MinskyFunc
  deriving DecidableEq

/-- Concrete `LPSignature` embedding both `MinskyTerm n` and `MinskyAtom n` as genuine
    `GroundTerm (minskyAtomSig n)` so `TermOrders.kboGroundGt` and `TermOrders.lpoGroundGt`
    apply literally with zero surrogate key. -/
abbrev minskyAtomSig (n : ℕ) : LPSignature where
  constants := MinskyConst n
  vars := Fin 4
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := MinskyFunc
  functionArity
    | .s => 1
    | .reaches => 4
    | .halts => 3

/-- Embed `MinskyTerm n` into `GroundTerm (minskyAtomSig n)`. -/
def encodeMinskyTerm {n : ℕ} : MinskyTerm n → GroundTerm (minskyAtomSig n)
  | .z => .const .z
  | .st q => .const (.st q)
  | .s t => .app .s (fun _ => encodeMinskyTerm t)

theorem encodeMinskyTerm_injective {n : ℕ} :
    Function.Injective (encodeMinskyTerm (n := n)) := by
  intro a b h
  induction a generalizing b with
  | z => cases b <;> simp [encodeMinskyTerm] at h ⊢
  | st q => cases b <;> simp [encodeMinskyTerm] at h ⊢; exact h
  | s t ih =>
      cases b with
      | z | st _ => simp [encodeMinskyTerm] at h
      | s t' =>
          simp only [encodeMinskyTerm] at h
          have harg := congrFun (eq_of_heq (GroundTerm.app.inj h).2) ⟨0, by decide⟩
          exact congrArg MinskyTerm.s (ih harg)

/-- Embed `MinskyAtom n` into `GroundTerm (minskyAtomSig n)`. -/
def encodeMinskyAtom {n : ℕ} : MinskyAtom n → GroundTerm (minskyAtomSig n)
  | .reaches t q x y =>
      .app .reaches ![encodeMinskyTerm t, encodeMinskyTerm q, encodeMinskyTerm x, encodeMinskyTerm y]
  | .halts q x y =>
      .app .halts ![encodeMinskyTerm q, encodeMinskyTerm x, encodeMinskyTerm y]

theorem encodeMinskyAtom_injective {n : ℕ} :
    Function.Injective (encodeMinskyAtom (n := n)) := by
  intro a b h
  cases a with
  | reaches t q x y =>
      cases b with
      | halts _ _ _ => simp [encodeMinskyAtom] at h
      | reaches t' q' x' y' =>
          simp only [encodeMinskyAtom] at h
          have hargs := eq_of_heq (GroundTerm.app.inj h).2
          have h0 := encodeMinskyTerm_injective (congrFun hargs 0)
          have h1 := encodeMinskyTerm_injective (congrFun hargs 1)
          have h2 := encodeMinskyTerm_injective (congrFun hargs 2)
          have h3 := encodeMinskyTerm_injective (congrFun hargs 3)
          subst h0; subst h1; subst h2; subst h3; rfl
  | halts q x y =>
      cases b with
      | reaches _ _ _ _ => simp [encodeMinskyAtom] at h
      | halts q' x' y' =>
          simp only [encodeMinskyAtom] at h
          have hargs := eq_of_heq (GroundTerm.app.inj h).2
          have h0 := encodeMinskyTerm_injective (congrFun hargs 0)
          have h1 := encodeMinskyTerm_injective (congrFun hargs 1)
          have h2 := encodeMinskyTerm_injective (congrFun hargs 2)
          subst h0; subst h1; subst h2; rfl

/-- Shared strict injective precedence: `z < st 0 < ... < st (n-1) < s < reaches < halts`. -/
def minskyPrec (n : ℕ) : SymId (minskyAtomSig n) → ℕ
  | .inl .z => 0
  | .inl (.st q) => q.val + 1
  | .inr .s => n + 1
  | .inr .reaches => n + 2
  | .inr .halts => n + 3

theorem minskyPrec_injective (n : ℕ) : Function.Injective (minskyPrec n) := by
  intro x y h
  rcases x with (cx | fx) <;> rcases y with (cy | fy)
  · cases cx with
    | z =>
        cases cy with
        | z => rfl
        | st q => simp [minskyPrec] at h
    | st q1 =>
        cases cy with
        | z => simp [minskyPrec] at h
        | st q2 =>
            simp only [minskyPrec, Nat.add_right_cancel_iff] at h
            exact congrArg (Sum.inl ∘ MinskyConst.st) (Fin.ext h)
  · cases cx <;> cases fy <;> simp [minskyPrec] at h <;> omega
  · cases fx <;> cases cy <;> simp [minskyPrec] at h <;> omega
  · cases fx <;> cases fy <;> simp [minskyPrec] at h <;> rfl

/-! ### 2A. Concrete Positive-Weight KBO (`minskyKBO`) — Exact Agreement with `WeightedSteps` -/

/-- Genuine concrete positive-weight `KBOSpec` on `minskyAtomSig n` (every symbol has weight 1). -/
def minskyKBO (n : ℕ) : KBOSpec (minskyAtomSig n) where
  w0 := 1
  hw0 := by omega
  symWeight := fun _ => 1
  prec := minskyPrec n
  prec_inj := minskyPrec_injective n
  const_weight := fun _ => le_rfl
  nullary_weight := fun f hf => by cases f <;> simp at hf
  unary_zero_max := fun f _ h0 => by cases f <;> simp at h0

theorem minskyKBO_termWeight_eq {n : ℕ} (t : MinskyTerm n) :
    (minskyKBO n).groundWeight (encodeMinskyTerm t) = WeightedSteps.weight t := by
  induction t with
  | z | st _ => rfl
  | s t ih =>
      simp only [encodeMinskyTerm, KBOSpec.groundWeight, Fin.sum_univ_one, WeightedSteps.weight, ih]
      simp only [minskyKBO]
      omega

theorem minskyKBO_atomWeight_eq {n : ℕ} (a : MinskyAtom n) :
    (minskyKBO n).groundWeight (encodeMinskyAtom a) = WeightedSteps.size a := by
  cases a with
  | reaches t q x y =>
      simp only [encodeMinskyAtom, KBOSpec.groundWeight, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        minskyKBO_termWeight_eq, WeightedSteps.size]
      simp only [minskyKBO]
      omega
  | halts q x y =>
      simp only [encodeMinskyAtom, KBOSpec.groundWeight, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        minskyKBO_termWeight_eq, WeightedSteps.size]
      simp only [minskyKBO]
      omega

/-- Concrete KBO strictly orients `s(t) >_KBO t` by weight. -/
theorem minskyKBO_s_gt {n : ℕ} (t : MinskyTerm n) :
    kboGroundGt (minskyKBO n) (encodeMinskyTerm (.s t)) (encodeMinskyTerm t) := by
  have hlt : (minskyKBO n).groundWeight (encodeMinskyTerm t) <
      (minskyKBO n).groundWeight (encodeMinskyTerm (.s t)) := by
    rw [minskyKBO_termWeight_eq, minskyKBO_termWeight_eq]
    simp [WeightedSteps.weight]
  cases t with
  | z => unfold encodeMinskyTerm kboGroundGt; exact Or.inl hlt
  | st q => unfold encodeMinskyTerm kboGroundGt; exact Or.inl hlt
  | s t' => unfold encodeMinskyTerm kboGroundGt; exact Or.inl hlt

/-- **Concrete KBO Step Orientation (Including the Counter-Increment Equal-Weight Tie!)**:
    Under genuine `TermOrders.kboGroundGt (minskyKBO n)`, every Minsky transition clause
    strictly orients its positive head above its negative body — on decrements by strict weight
    drop, and on increments (equal total weight!) by the first-argument lexicographic tie-break
    `s(t) >_KBO t`! -/
theorem minskyKBO_step_gt {n : ℕ} (t : MinskyTerm n) (q r : Fin n) (x y u v : MinskyTerm n)
    (hbound : WeightedSteps.weight u + WeightedSteps.weight v ≤
              WeightedSteps.weight x + WeightedSteps.weight y + 1) :
    kboGroundGt (minskyKBO n)
      (encodeMinskyAtom (.reaches (.s t) (.st q) x y))
      (encodeMinskyAtom (.reaches t (.st r) u v)) := by
  have hw1 := minskyKBO_atomWeight_eq (.reaches (.s t) (.st q) x y)
  have hw2 := minskyKBO_atomWeight_eq (.reaches t (.st r) u v)
  simp only [WeightedSteps.size, WeightedSteps.weight] at hw1 hw2
  unfold encodeMinskyAtom kboGroundGt
  rw [show (minskyKBO n).groundWeight (.app .reaches ![encodeMinskyTerm (.s t), encodeMinskyTerm (.st q),
      encodeMinskyTerm x, encodeMinskyTerm y]) = 1 + (WeightedSteps.weight t + 1) + 1 +
      WeightedSteps.weight x + WeightedSteps.weight y from hw1,
      show (minskyKBO n).groundWeight (.app .reaches ![encodeMinskyTerm t, encodeMinskyTerm (.st r),
      encodeMinskyTerm u, encodeMinskyTerm v]) = 1 + WeightedSteps.weight t + 1 +
      WeightedSteps.weight u + WeightedSteps.weight v from hw2]
  rcases Nat.lt_or_eq_of_le hbound with hlt | heq
  · left; omega
  · right
    refine ⟨by omega, Or.inr ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k), ?_⟩⟩⟩
    exact minskyKBO_s_gt t

/-- Explicit counter-increment tie test under concrete `minskyKBO`:
    `reaches(s(t), st q, x, y)` and `reaches(t, st q', s(x), y)` have EQUAL KBO weight,
    and `kboGroundGt (minskyKBO n)` strictly breaks the tie! -/
theorem minskyKBO_counter_increment_tie {n : ℕ} (t : MinskyTerm n) (q q' : Fin n)
    (x y : MinskyTerm n) :
    (minskyKBO n).groundWeight (encodeMinskyAtom (.reaches (.s t) (.st q) x y)) =
      (minskyKBO n).groundWeight (encodeMinskyAtom (.reaches t (.st q') (.s x) y)) ∧
    kboGroundGt (minskyKBO n)
      (encodeMinskyAtom (.reaches (.s t) (.st q) x y))
      (encodeMinskyAtom (.reaches t (.st q') (.s x) y)) := by
  refine ⟨?_, minskyKBO_step_gt t q q' x y (.s x) y (by simp [WeightedSteps.weight]; omega)⟩
  simp only [minskyKBO_atomWeight_eq, WeightedSteps.size, WeightedSteps.weight]
  omega

/-- **Exact Finite Initial Segment under Concrete `minskyKBO` (Connecting Track B2 to Track A!)**:
    Because `minskyKBO n` satisfies `hNoZeroUnary`, Track A's `enumGroundTermsLe` lists
    every ground term `≤_KBO encodeMinskyAtom a` in a finite executable list! -/
theorem minskyKBO_finite_initial_segment (n : ℕ) (a : MinskyAtom n) :
    let consts : List (MinskyConst n) := .z :: (List.finRange n).map MinskyConst.st
    let funcs : List MinskyFunc := [.s, .reaches, .halts]
    ∀ b : MinskyAtom n,
      encodeMinskyAtom b ∈ enumGroundTermsLe consts funcs (minskyKBO n) (encodeMinskyAtom a) ↔
        (kboLinearOrder (minskyKBO n)).le (encodeMinskyAtom b) (encodeMinskyAtom a) := by
  intro consts funcs b
  exact mem_enumGroundTermsLe_iff
    (consts := consts) (funcs := funcs)
    (hConsts := fun c => by cases c <;> simp [consts])
    (hFuncs := fun f => by cases f <;> simp [funcs])
    (minskyKBO n)
    (hNoZeroUnary := fun f _ => by cases f <;> simp [minskyKBO])
    (encodeMinskyAtom a) (encodeMinskyAtom b)

/-- **Positive-Weight KBO Cannot Orient `projHalts`**:
    For ANY admissible `spec : KBOSpec (minskyAtomSig n)` with positive weight on `s`,
    there is a clock `k` whose `reaches(s^k(z), st q, z, z)` has strictly greater KBO weight
    than `halts(st q, z, z)`, so `halts >_KBO reaches` fails! -/
theorem no_posWeight_kbo_orients_projHalts {n : ℕ} (spec : KBOSpec (minskyAtomSig n))
    (hsPos : 0 < spec.symWeight (.inr .s)) (q : Fin n) :
    ∃ k : ℕ, kboGroundGt spec
      (encodeMinskyAtom (.reaches (.numeral k) (.st q) .z .z))
      (encodeMinskyAtom (.halts (.st q) .z .z)) := by
  have hnum_w : ∀ k : ℕ,
      spec.groundWeight (encodeMinskyTerm (.numeral k : MinskyTerm n)) =
        k * spec.symWeight (.inr .s) + spec.symWeight (.inl .z) := by
    intro k
    induction k with
    | zero => simp [MinskyTerm.numeral, encodeMinskyTerm, KBOSpec.groundWeight]
    | succ k ih =>
        simp only [MinskyTerm.numeral, encodeMinskyTerm, KBOSpec.groundWeight,
          Fin.sum_univ_one, ih]
        ring
  refine ⟨spec.symWeight (.inr .halts) + 1, ?_⟩
  unfold encodeMinskyAtom kboGroundGt
  left
  simp only [KBOSpec.groundWeight, minskyAtomSig,
    Fin.sum_univ_four, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hnum_w]
  have hwz : 0 < spec.symWeight (.inl .z) := lt_of_lt_of_le spec.hw0 (spec.const_weight .z)
  have hmul : spec.symWeight (.inr .halts) + 1 ≤
      (spec.symWeight (.inr .halts) + 1) * spec.symWeight (.inr .s) :=
    Nat.le_mul_of_pos_right _ hsPos
  omega

/-! ### 2B. Zero-Weight Unary KBO Control (`minskyZeroWeightKBO`) -/

/-- Precedence for the zero-weight unary KBO control:
    `s` MUST be strictly maximal (`unary_zero_max`), so `z < st q < reaches < halts < s`. -/
def minskyZWPrec (n : ℕ) : SymId (minskyAtomSig n) → ℕ
  | .inl .z => 0
  | .inl (.st q) => q.val + 1
  | .inr .reaches => n + 1
  | .inr .halts => n + 2
  | .inr .s => n + 3

theorem minskyZWPrec_injective (n : ℕ) : Function.Injective (minskyZWPrec n) := by
  intro x y h
  rcases x with (cx | fx) <;> rcases y with (cy | fy)
  · cases cx with
    | z => cases cy with | z => rfl | st q => simp [minskyZWPrec] at h
    | st q1 =>
        cases cy with
        | z => simp [minskyZWPrec] at h
        | st q2 =>
            simp only [minskyZWPrec, Nat.add_right_cancel_iff] at h
            exact congrArg (Sum.inl ∘ MinskyConst.st) (Fin.ext h)
  · cases cx <;> cases fy <;> simp [minskyZWPrec] at h <;> omega
  · cases fx <;> cases cy <;> simp [minskyZWPrec] at h <;> omega
  · cases fx <;> cases fy <;> simp [minskyZWPrec] at h <;> rfl

/-- Admissible KBO WITH a weight-0 unary symbol `s`:
    `w(s) = 0`, `w(z) = w(st q) = w(reaches) = 1`, `w(halts) = 3`. -/
def minskyZeroWeightKBO (n : ℕ) : KBOSpec (minskyAtomSig n) where
  w0 := 1
  hw0 := by omega
  symWeight
    | .inl _ => 1
    | .inr .s => 0
    | .inr .reaches => 1
    | .inr .halts => 3
  prec := minskyZWPrec n
  prec_inj := minskyZWPrec_injective n
  const_weight := fun _ => le_rfl
  nullary_weight := fun f hf => by cases f <;> simp at hf
  unary_zero_max := fun f _ h0 sym hne => by
    cases f with
    | reaches => simp at h0
    | halts => simp at h0
    | s =>
        rcases sym with (cs | fs)
        · cases cs <;> simp [minskyZWPrec]; omega
        · cases fs with
          | s => exact absurd rfl hne
          | reaches | halts => simp [minskyZWPrec]

theorem minskyZeroWeightKBO_termWeight_eq_one {n : ℕ} (t : MinskyTerm n) :
    (minskyZeroWeightKBO n).groundWeight (encodeMinskyTerm t) = 1 := by
  induction t with
  | z | st _ => rfl
  | s t ih =>
      simp only [encodeMinskyTerm, KBOSpec.groundWeight, minskyZeroWeightKBO,
        minskyAtomSig, Fin.sum_univ_one, zero_add]
      exact ih

/-- **Zero-Weight Unary KBO Control (Track B2)**:
    Setting `w(s) = 0` lets KBO orient `halts(q, x, y) >_KBO reaches(t, q, x, y)` for ALL
    ground `t, q, x, y` (weight `6 > 5`), **at the exact cost of destroying finite initial segments**! -/
theorem minskyZeroWeightKBO_orients_projHalts {n : ℕ} (t q x y : MinskyTerm n) :
    kboGroundGt (minskyZeroWeightKBO n)
      (encodeMinskyAtom (.halts q x y))
      (encodeMinskyAtom (.reaches t q x y)) := by
  unfold encodeMinskyAtom kboGroundGt
  left
  simp only [KBOSpec.groundWeight, minskyAtomSig, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    minskyZeroWeightKBO_termWeight_eq_one]
  simp only [minskyZeroWeightKBO]
  omega

theorem minskyZeroWeightKBO_infinite_initial_segment :
    Set.Infinite { a : MinskyAtom 1 |
      kboGroundGt (minskyZeroWeightKBO 1)
        (encodeMinskyAtom (.halts (.st 0) .z .z))
        (encodeMinskyAtom a) } := by
  let f : ℕ → MinskyAtom 1 := fun k => .reaches (.numeral k) (.st 0) .z .z
  have hinj : Function.Injective f := fun _ _ h =>
    MinskyTerm.numeral_injective (MinskyAtom.reaches.inj h).1
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact minskyZeroWeightKBO_orients_projHalts (.numeral k) (.st 0) .z .z

/-! ### 2C. Concrete Standard LPO (`minskyLPO`) — Exact Orientation of Steps AND `projHalts` -/

/-- Genuine concrete `LPOSpec` on `minskyAtomSig n` with precedence
    `z < st 0 < ... < st (n-1) < s < reaches < halts`. -/
def minskyLPO (n : ℕ) : LPOSpec (minskyAtomSig n) where
  prec := minskyPrec n
  prec_inj := minskyPrec_injective n

theorem encodeMinskyTerm_uses_lt_reaches {n : ℕ} (t : MinskyTerm n) :
    ∀ sym, groundUsesSym sym (encodeMinskyTerm t) →
      (minskyLPO n).prec sym < (minskyLPO n).prec (.inr .reaches) := by
  induction t with
  | z =>
      intro sym h; cases h; simp [minskyLPO, minskyPrec]
  | st q =>
      intro sym h; cases h; simp [minskyLPO, minskyPrec]
  | s t ih =>
      intro sym h
      rcases h with rfl | ⟨i, hi⟩
      · simp [minskyLPO, minskyPrec]
      · exact ih sym hi

theorem encodeMinskyTerm_uses_lt_halts {n : ℕ} (t : MinskyTerm n) :
    ∀ sym, groundUsesSym sym (encodeMinskyTerm t) →
      (minskyLPO n).prec sym < (minskyLPO n).prec (.inr .halts) := fun sym h =>
  lt_trans (encodeMinskyTerm_uses_lt_reaches t sym h) (by simp [minskyLPO, minskyPrec])

/-- Under genuine concrete `TermOrders.lpoGroundGt (minskyLPO n)`, EVERY transition clause
    strictly orients `reaches(s t, q, x, y) >_LPO reaches(t, q', u, v)` for ALL terms `u, v`! -/
theorem minskyLPO_step_gt {n : ℕ} (t q q' x y u v : MinskyTerm n) :
    lpoGroundGt (minskyLPO n)
      (encodeMinskyAtom (.reaches (.s t) q x y))
      (encodeMinskyAtom (.reaches t q' u v)) := by
  unfold encodeMinskyAtom
  unfold lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k), ?_⟩, ?_⟩
  · exact lpoGroundGt_subterm (minskyLPO n) .s (fun _ => encodeMinskyTerm t) ⟨0, Nat.zero_lt_one⟩
  · intro j
    fin_cases j
    · exact lpoGroundGt_of_prec_dominates (minskyLPO n) .reaches _ _ (encodeMinskyTerm_uses_lt_reaches t)
    · exact lpoGroundGt_of_prec_dominates (minskyLPO n) .reaches _ _ (encodeMinskyTerm_uses_lt_reaches q')
    · exact lpoGroundGt_of_prec_dominates (minskyLPO n) .reaches _ _ (encodeMinskyTerm_uses_lt_reaches u)
    · exact lpoGroundGt_of_prec_dominates (minskyLPO n) .reaches _ _ (encodeMinskyTerm_uses_lt_reaches v)

/-- Under genuine concrete `TermOrders.lpoGroundGt (minskyLPO n)`, `projHalts` is ALSO
    strictly oriented: `halts(q, x, y) >_LPO reaches(t, q, x, y)` for ALL ground `t, q, x, y`! -/
theorem minskyLPO_projHalts_gt {n : ℕ} (t q x y : MinskyTerm n) :
    lpoGroundGt (minskyLPO n)
      (encodeMinskyAtom (.halts q x y))
      (encodeMinskyAtom (.reaches t q x y)) := by
  unfold encodeMinskyAtom
  unfold lpoGroundGt
  right; left
  refine ⟨by simp [minskyLPO, minskyPrec], fun j => ?_⟩
  fin_cases j
  · exact lpoGroundGt_of_prec_dominates (minskyLPO n) .halts _ _ (encodeMinskyTerm_uses_lt_halts t)
  · exact lpoGroundGt_of_prec_dominates (minskyLPO n) .halts _ _ (encodeMinskyTerm_uses_lt_halts q)
  · exact lpoGroundGt_of_prec_dominates (minskyLPO n) .halts _ _ (encodeMinskyTerm_uses_lt_halts x)
  · exact lpoGroundGt_of_prec_dominates (minskyLPO n) .halts _ _ (encodeMinskyTerm_uses_lt_halts y)

/-- Induced `LinearOrder` and `WellFoundedLT` on `MinskyAtom n` pulled back from literal `minskyLPO n`. -/
@[instance_reducible]
noncomputable def minskyAtomLPOOrder (n : ℕ) : LinearOrder (MinskyAtom n) :=
  @LinearOrder.lift' (MinskyAtom n) (GroundTerm (minskyAtomSig n))
    (lpoLinearOrder (minskyLPO n)) encodeMinskyAtom encodeMinskyAtom_injective

theorem minskyAtomLPO_wf (n : ℕ) :
    @WellFoundedLT (MinskyAtom n) (minskyAtomLPOOrder n).toLT :=
  ⟨(InvImage.wf encodeMinskyAtom (lpoGroundGt_wf (minskyLPO n))).apply⟩

/-- **Unconditional Saturation under Concrete `TermOrders.lpoGroundGt`**:
    `groundingOfMinskySource M withHalts` is strictly head-maximal Horn and saturated under
    the literal concrete LPO order `minskyAtomLPOOrder`, AND produces the **EXACT SAME**
    canonical Bachmair–Ganzinger candidate model (by leastness)! -/
theorem minskySource_lpo_strictlyHeadMaximalHorn (M : MinskyMachine) (withHalts : Bool) :
    @StrictlyHeadMaximalHorn (MinskyAtom M.numStates) (minskyAtomLPOOrder M.numStates)
      (groundingOfMinskySource M withHalts) := by
  let _ : LinearOrder (MinskyAtom M.numStates) := minskyAtomLPOOrder M.numStates
  rw [groundingOfMinskySource_eq]
  intro C hC
  cases hC with
  | haltBase q x y _ =>
      refine ⟨by simp, .reaches .z (.st q) x y, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; exact absurd (List.mem_singleton.mp hL) hne
      · intro L hL hne; exact absurd (List.mem_singleton.mp hL) hne
  | inc1 q q' t x y _ =>
      have hlt : MinskyAtom.reaches t (.st q') (.s x) y < MinskyAtom.reaches (.s t) (.st q) x y :=
        minskyLPO_step_gt t (.st q) (.st q') x y (.s x) y
      refine ⟨by simp, _, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']; exact hlt
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']
  | inc2 q q' t x y _ =>
      have hlt : MinskyAtom.reaches t (.st q') x (.s y) < MinskyAtom.reaches (.s t) (.st q) x y :=
        minskyLPO_step_gt t (.st q) (.st q') x y x (.s y)
      refine ⟨by simp, _, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']; exact hlt
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']
  | dec1_pos q q' qz t x y _ =>
      have hlt : MinskyAtom.reaches t (.st q') x y < MinskyAtom.reaches (.s t) (.st q) (.s x) y :=
        minskyLPO_step_gt t (.st q) (.st q') (.s x) y x y
      refine ⟨by simp, _, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']; exact hlt
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']
  | dec1_zero q q' qz t y _ =>
      have hlt : MinskyAtom.reaches t (.st qz) .z y < MinskyAtom.reaches (.s t) (.st q) .z y :=
        minskyLPO_step_gt t (.st q) (.st qz) .z y .z y
      refine ⟨by simp, _, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']; exact hlt
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']
  | dec2_pos q q' qz t x y _ =>
      have hlt : MinskyAtom.reaches t (.st q') x y < MinskyAtom.reaches (.s t) (.st q) x (.s y) :=
        minskyLPO_step_gt t (.st q) (.st q') x (.s y) x y
      refine ⟨by simp, _, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']; exact hlt
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']
  | dec2_zero q q' qz t x _ =>
      have hlt : MinskyAtom.reaches t (.st qz) x .z < MinskyAtom.reaches (.s t) (.st q) x .z :=
        minskyLPO_step_gt t (.st q) (.st qz) x .z x .z
      refine ⟨by simp, _, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']; exact hlt
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']
  | projHalts t q x y _ =>
      have hlt : MinskyAtom.reaches t q x y < MinskyAtom.halts q x y :=
        minskyLPO_projHalts_gt t q x y
      refine ⟨by simp, _, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']; exact hlt
      · intro L hL hne; rcases List.mem_cons.mp hL with rfl | hL'
        · exact absurd rfl hne
        · rw [List.mem_singleton.mp hL']

theorem minskySource_lpo_saturated_and_same_candidate (M : MinskyMachine) (withHalts : Bool) :
    @OrdResSaturated (MinskyAtom M.numStates) (minskyAtomLPOOrder M.numStates) inferInstance
      (groundingOfMinskySource M withHalts) ∧
    @OrdResCandidate (MinskyAtom M.numStates) (minskyAtomLPOOrder M.numStates)
      (minskyAtomLPO_wf M.numStates) (groundingOfMinskySource M withHalts) =
      OrdResCandidate (groundingOfMinskySource M withHalts) := by
  have hhornLPO := minskySource_lpo_strictlyHeadMaximalHorn M withHalts
  have hsatLPO := @ordResSaturated_of_strictlyHeadMaximalHorn (MinskyAtom M.numStates)
    (minskyAtomLPOOrder M.numStates) inferInstance _ hhornLPO
  have h1 := @ordResCandidate_models_and_least (MinskyAtom M.numStates)
    (minskyAtomLPOOrder M.numStates) (minskyAtomLPO_wf M.numStates) _ hhornLPO
  have hhornOld : StrictlyHeadMaximalHorn (groundingOfMinskySource M withHalts) := by
    rw [groundingOfMinskySource_eq]; exact minskyClauses_strictlyHeadMaximalHorn M withHalts
  have h2 := ordResCandidate_models_and_least hhornOld
  exact ⟨hsatLPO, Set.Subset.antisymm (h1.2 _ h2.1) (h2.2 _ h1.1)⟩

/-- **Concrete LPO Infinite-Predecessor Witness**:
    Directly under `TermOrders.lpoGroundGt (minskyLPO 1)`, the initial segment below
    `reaches(s(z), st 0, z, z)` is infinite (contains `reaches(z, st 0, s^k(z), z)` for all `k`). -/
theorem minskyLPO_infinite_initial_segment :
    Set.Infinite { a : MinskyAtom 1 |
      lpoGroundGt (minskyLPO 1)
        (encodeMinskyAtom (.reaches (.s .z) (.st 0) .z .z))
        (encodeMinskyAtom a) } := by
  let f : ℕ → MinskyAtom 1 := fun k => .reaches .z (.st 0) (.numeral k) .z
  have hinj : Function.Injective f := fun _ _ h =>
    MinskyTerm.numeral_injective (MinskyAtom.reaches.inj h).2.2.1
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact minskyLPO_step_gt .z (.st 0) (.st 0) .z .z (.numeral k) .z

end ConcreteKBOAndLPO

/-! ==========================================================================
    PART 3 (TRACK B3): ONE FIXED FINITE LPO-SATURATED UNIVERSAL INPUT
    EXACT COMPUTABILITY DEGREES (REDUCTION + UPPER BOUND + SIGNED DIAGRAM)
    ========================================================================== -/

section UniversalFixedFiniteSaturation

/-- Ground terms of the fixed finite universal evaluator signature:
    `z, s` for numerals `ℕ`, plus the 8 constructors of Mathlib's `Nat.Partrec.Code`. -/
inductive UnivTerm where
  | z : UnivTerm
  | czero : UnivTerm
  | csucc : UnivTerm
  | cleft : UnivTerm
  | cright : UnivTerm
  | s (t : UnivTerm) : UnivTerm
  | crfind (c : UnivTerm) : UnivTerm
  | cpair (c₁ c₂ : UnivTerm) : UnivTerm
  | ccomp (c₁ c₂ : UnivTerm) : UnivTerm
  | cprec (c₁ c₂ : UnivTerm) : UnivTerm
  deriving DecidableEq

/-- Numeral embedding `ℕ → UnivTerm`. -/
def UnivTerm.num : ℕ → UnivTerm
  | 0 => .z
  | n + 1 => .s (UnivTerm.num n)

theorem UnivTerm.num_injective : Function.Injective UnivTerm.num := by
  intro a b h
  induction a generalizing b with
  | zero => cases b with | zero => rfl | succ _ => cases h
  | succ a ih => cases b with | zero => cases h | succ b => exact congrArg Nat.succ (ih (UnivTerm.s.inj h))

/-- Structural embedding `Nat.Partrec.Code → UnivTerm`. -/
def UnivTerm.ofCode : Nat.Partrec.Code → UnivTerm
  | .zero => .czero
  | .succ => .csucc
  | .left => .cleft
  | .right => .cright
  | .pair cf cg => .cpair (ofCode cf) (ofCode cg)
  | .comp cf cg => .ccomp (ofCode cf) (ofCode cg)
  | .prec cf cg => .cprec (ofCode cf) (ofCode cg)
  | .rfind' cf => .crfind (ofCode cf)

theorem UnivTerm.ofCode_injective : Function.Injective UnivTerm.ofCode := by
  intro a b h
  induction a generalizing b with
  | zero => cases b <;> simp [ofCode] at h ⊢
  | succ => cases b <;> simp [ofCode] at h ⊢
  | left => cases b <;> simp [ofCode] at h ⊢
  | right => cases b <;> simp [ofCode] at h ⊢
  | pair f g ihf ihg =>
      cases b <;> simp [ofCode] at h
      exact congrArg₂ Nat.Partrec.Code.pair (ihf h.1) (ihg h.2)
  | comp f g ihf ihg =>
      cases b <;> simp [ofCode] at h
      exact congrArg₂ Nat.Partrec.Code.comp (ihf h.1) (ihg h.2)
  | prec f g ihf ihg =>
      cases b <;> simp [ofCode] at h
      exact congrArg₂ Nat.Partrec.Code.prec (ihf h.1) (ihg h.2)
  | rfind' f ihf =>
      cases b <;> simp [ofCode] at h
      exact congrArg Nat.Partrec.Code.rfind' (ihf h)

/-- Partial decoders from `UnivTerm` to `ℕ` and `Nat.Partrec.Code` (used to decide ALL ground
    atoms cleanly, including alien terms!). -/
def UnivTerm.toNat? : UnivTerm → Option ℕ
  | .z => some 0
  | .s t => (toNat? t).map Nat.succ
  | _ => none

theorem UnivTerm.toNat?_num (n : ℕ) : (UnivTerm.num n).toNat? = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [UnivTerm.num, UnivTerm.toNat?, ih]

theorem UnivTerm.toNat?_eq_some_iff {t : UnivTerm} {n : ℕ} :
    t.toNat? = some n ↔ t = .num n := by
  constructor
  · induction t generalizing n with
    | z => simp [toNat?]; rintro rfl; rfl
    | s t ih =>
        simp only [toNat?, Option.map_eq_some_iff]
        rintro ⟨k, hk, rfl⟩
        exact congrArg UnivTerm.s (ih hk)
    | czero | csucc | cleft | cright | crfind _ | cpair _ _ | ccomp _ _ | cprec _ _ =>
        simp [toNat?]
  · rintro rfl; exact toNat?_num n

def UnivTerm.toCode? : UnivTerm → Option Nat.Partrec.Code
  | .czero => some .zero
  | .csucc => some .succ
  | .cleft => some .left
  | .cright => some .right
  | .crfind c => (toCode? c).map .rfind'
  | .cpair c₁ c₂ => (toCode? c₁).bind fun f => (toCode? c₂).map fun g => .pair f g
  | .ccomp c₁ c₂ => (toCode? c₁).bind fun f => (toCode? c₂).map fun g => .comp f g
  | .cprec c₁ c₂ => (toCode? c₁).bind fun f => (toCode? c₂).map fun g => .prec f g
  | _ => none

theorem UnivTerm.toCode?_ofCode (c : Nat.Partrec.Code) : (UnivTerm.ofCode c).toCode? = some c := by
  induction c with
  | zero | succ | left | right => rfl
  | rfind' f ih => simp [ofCode, toCode?, ih]
  | pair f g ihf ihg | comp f g ihf ihg | prec f g ihf ihg => simp [ofCode, toCode?, ihf, ihg]

theorem UnivTerm.toCode?_eq_some_iff {t : UnivTerm} {c : Nat.Partrec.Code} :
    t.toCode? = some c ↔ t = .ofCode c := by
  constructor
  · induction t generalizing c with
    | z | s _ => simp [toCode?]
    | czero => simp [toCode?]; rintro rfl; rfl
    | csucc => simp [toCode?]; rintro rfl; rfl
    | cleft => simp [toCode?]; rintro rfl; rfl
    | cright => simp [toCode?]; rintro rfl; rfl
    | crfind u ih =>
        simp only [toCode?, Option.map_eq_some_iff]
        rintro ⟨f, hf, rfl⟩; exact congrArg UnivTerm.crfind (ih hf)
    | cpair u v ihu ihv =>
        simp only [toCode?, Option.bind_eq_some_iff, Option.map_eq_some_iff]
        rintro ⟨f, hf, g, hg, rfl⟩; exact congrArg₂ UnivTerm.cpair (ihu hf) (ihv hg)
    | ccomp u v ihu ihv =>
        simp only [toCode?, Option.bind_eq_some_iff, Option.map_eq_some_iff]
        rintro ⟨f, hf, g, hg, rfl⟩; exact congrArg₂ UnivTerm.ccomp (ihu hf) (ihv hg)
    | cprec u v ihu ihv =>
        simp only [toCode?, Option.bind_eq_some_iff, Option.map_eq_some_iff]
        rintro ⟨f, hf, g, hg, rfl⟩; exact congrArg₂ UnivTerm.cprec (ihu hf) (ihv hg)
  · rintro rfl; exact toCode?_ofCode c

/-- Bijective Gödel numbering `UnivTerm ≃ ℕ` (gives `Primcodable UnivTerm` in one line!). -/
def encodeUnivTerm : UnivTerm → ℕ
  | .z => 0
  | .czero => 1
  | .csucc => 2
  | .cleft => 3
  | .cright => 4
  | .s t => 5 * encodeUnivTerm t + 5
  | .crfind c => 5 * encodeUnivTerm c + 6
  | .cpair c₁ c₂ => 5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 7
  | .ccomp c₁ c₂ => 5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 8
  | .cprec c₁ c₂ => 5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 9

def ofNatUnivTerm : ℕ → UnivTerm
  | 0 => .z
  | 1 => .czero
  | 2 => .csucc
  | 3 => .cleft
  | 4 => .cright
  | n + 5 =>
    have hq : n / 5 < n + 5 := by omega
    have h1 : (n / 5).unpair.1 < n + 5 := lt_of_le_of_lt (Nat.unpair_left_le _) hq
    have h2 : (n / 5).unpair.2 < n + 5 := lt_of_le_of_lt (Nat.unpair_right_le _) hq
    match n % 5 with
    | 0 => .s (ofNatUnivTerm (n / 5))
    | 1 => .crfind (ofNatUnivTerm (n / 5))
    | 2 => .cpair (ofNatUnivTerm (n / 5).unpair.1) (ofNatUnivTerm (n / 5).unpair.2)
    | 3 => .ccomp (ofNatUnivTerm (n / 5).unpair.1) (ofNatUnivTerm (n / 5).unpair.2)
    | _ => .cprec (ofNatUnivTerm (n / 5).unpair.1) (ofNatUnivTerm (n / 5).unpair.2)
termination_by n => n

theorem encode_ofNatUnivTerm (n : ℕ) : encodeUnivTerm (ofNatUnivTerm n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => simp [ofNatUnivTerm, encodeUnivTerm]
    | m + 5 =>
      have hq : m / 5 < m + 5 := by omega
      have h1 : (m / 5).unpair.1 < m + 5 := lt_of_le_of_lt (Nat.unpair_left_le _) hq
      have h2 : (m / 5).unpair.2 < m + 5 := lt_of_le_of_lt (Nat.unpair_right_le _) hq
      have hmod : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      unfold ofNatUnivTerm
      rcases hmod with h | h | h | h | h <;>
        simp only [h, encodeUnivTerm, ih _ hq, ih _ h1, ih _ h2, Nat.pair_unpair] <;> omega

theorem ofNat_encodeUnivTerm (t : UnivTerm) : ofNatUnivTerm (encodeUnivTerm t) = t := by
  induction t with
  | z | czero | csucc | cleft | cright => simp [encodeUnivTerm, ofNatUnivTerm]
  | s t ih =>
      have h : encodeUnivTerm (.s t) = 5 * encodeUnivTerm t + 5 := rfl
      rw [h]; unfold ofNatUnivTerm
      have hdiv : (5 * encodeUnivTerm t) / 5 = encodeUnivTerm t := by omega
      have hmod : (5 * encodeUnivTerm t) % 5 = 0 := by omega
      simp [hdiv, hmod, ih]
  | crfind c ih =>
      have h : encodeUnivTerm (.crfind c) = (5 * encodeUnivTerm c + 1) + 5 := by
        simp [encodeUnivTerm]
      rw [h]; unfold ofNatUnivTerm
      have hdiv : (5 * encodeUnivTerm c + 1) / 5 = encodeUnivTerm c := by omega
      have hmod : (5 * encodeUnivTerm c + 1) % 5 = 1 := by omega
      simp [hdiv, hmod, ih]
  | cpair c₁ c₂ ih1 ih2 =>
      have h : encodeUnivTerm (.cpair c₁ c₂) =
          (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 2) + 5 := by
        simp [encodeUnivTerm]
      rw [h]; unfold ofNatUnivTerm
      have hdiv : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 2) / 5 =
          Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) := by omega
      have hmod : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 2) % 5 = 2 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ih1, ih2]
  | ccomp c₁ c₂ ih1 ih2 =>
      have h : encodeUnivTerm (.ccomp c₁ c₂) =
          (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 3) + 5 := by
        simp [encodeUnivTerm]
      rw [h]; unfold ofNatUnivTerm
      have hdiv : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 3) / 5 =
          Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) := by omega
      have hmod : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 3) % 5 = 3 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ih1, ih2]
  | cprec c₁ c₂ ih1 ih2 =>
      have h : encodeUnivTerm (.cprec c₁ c₂) =
          (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 4) + 5 := by
        simp [encodeUnivTerm]
      rw [h]; unfold ofNatUnivTerm
      have hdiv : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 4) / 5 =
          Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) := by omega
      have hmod : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 4) % 5 = 4 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ih1, ih2]

instance : Encodable UnivTerm where
  encode := encodeUnivTerm
  decode n := some (ofNatUnivTerm n)
  encodek t := congrArg some (ofNat_encodeUnivTerm t)

instance : Denumerable UnivTerm where
  decode_inv n := ⟨ofNatUnivTerm n, rfl, encode_ofNatUnivTerm n⟩

instance : Primcodable UnivTerm where
  prim := by
    have heq : (fun n => Encodable.encode (Encodable.decode (α := UnivTerm) n)) = Nat.succ := by
      funext n
      change Encodable.encode (some (ofNatUnivTerm n)) = n + 1
      simp [Encodable.encode, encode_ofNatUnivTerm]
    rw [heq]
    exact Nat.Primrec.succ

/-- Ground atoms of the fixed finite universal evaluator signature (9 predicate symbols). -/
inductive UnivAtom where
  | nat (x : UnivTerm) : UnivAtom
  | isCode (c : UnivTerm) : UnivAtom
  | le (x y : UnivTerm) : UnivAtom
  | lt (x y : UnivTerm) : UnivAtom
  | add (x y w : UnivTerm) : UnivAtom
  | mul (x y w : UnivTerm) : UnivAtom
  | pairRel (a b p : UnivTerm) : UnivAtom
  | evalAt (t c n v : UnivTerm) : UnivAtom
  | haltsCode (c n : UnivTerm) : UnivAtom
  deriving DecidableEq

/-- Bijective Gödel numbering `UnivAtom ≃ ℕ` (tag mod 9, payload div 9). -/
def encodeUnivAtom : UnivAtom → ℕ
  | .nat x => 9 * encodeUnivTerm x
  | .isCode c => 9 * encodeUnivTerm c + 1
  | .le x y => 9 * Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) + 2
  | .lt x y => 9 * Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) + 3
  | .add x y w => 9 * Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) + 4
  | .mul x y w => 9 * Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) + 5
  | .pairRel a b p => 9 * Nat.pair (encodeUnivTerm a) (Nat.pair (encodeUnivTerm b) (encodeUnivTerm p)) + 6
  | .evalAt t c n v =>
      9 * Nat.pair (Nat.pair (encodeUnivTerm t) (encodeUnivTerm c))
                   (Nat.pair (encodeUnivTerm n) (encodeUnivTerm v)) + 7
  | .haltsCode c n => 9 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 8

def ofNatUnivAtom (k : ℕ) : UnivAtom :=
  let q := k / 9
  match k % 9 with
  | 0 => .nat (ofNatUnivTerm q)
  | 1 => .isCode (ofNatUnivTerm q)
  | 2 => .le (ofNatUnivTerm q.unpair.1) (ofNatUnivTerm q.unpair.2)
  | 3 => .lt (ofNatUnivTerm q.unpair.1) (ofNatUnivTerm q.unpair.2)
  | 4 => .add (ofNatUnivTerm q.unpair.1) (ofNatUnivTerm q.unpair.2.unpair.1) (ofNatUnivTerm q.unpair.2.unpair.2)
  | 5 => .mul (ofNatUnivTerm q.unpair.1) (ofNatUnivTerm q.unpair.2.unpair.1) (ofNatUnivTerm q.unpair.2.unpair.2)
  | 6 => .pairRel (ofNatUnivTerm q.unpair.1) (ofNatUnivTerm q.unpair.2.unpair.1) (ofNatUnivTerm q.unpair.2.unpair.2)
  | 7 => .evalAt (ofNatUnivTerm q.unpair.1.unpair.1) (ofNatUnivTerm q.unpair.1.unpair.2)
                 (ofNatUnivTerm q.unpair.2.unpair.1) (ofNatUnivTerm q.unpair.2.unpair.2)
  | _ => .haltsCode (ofNatUnivTerm q.unpair.1) (ofNatUnivTerm q.unpair.2)

theorem encode_ofNatUnivAtom (k : ℕ) : encodeUnivAtom (ofNatUnivAtom k) = k := by
  have hmod : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨
              k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
  unfold ofNatUnivAtom
  rcases hmod with h | h | h | h | h | h | h | h | h <;>
    simp only [h, encodeUnivAtom, encode_ofNatUnivTerm, Nat.pair_unpair] <;> omega

theorem ofNat_encodeUnivAtom (a : UnivAtom) : ofNatUnivAtom (encodeUnivAtom a) = a := by
  cases a with
  | nat x =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * encodeUnivTerm x) / 9 = encodeUnivTerm x := by omega
      have hmod : (9 * encodeUnivTerm x) % 9 = 0 := by omega
      simp [hdiv, hmod, ofNat_encodeUnivTerm]
  | isCode c =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * encodeUnivTerm c + 1) / 9 = encodeUnivTerm c := by omega
      have hmod : (9 * encodeUnivTerm c + 1) % 9 = 1 := by omega
      simp [hdiv, hmod, ofNat_encodeUnivTerm]
  | le x y =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) + 2) / 9 =
          Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) := by omega
      have hmod : (9 * Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) + 2) % 9 = 2 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ofNat_encodeUnivTerm]
  | lt x y =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) + 3) / 9 =
          Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) := by omega
      have hmod : (9 * Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) + 3) % 9 = 3 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ofNat_encodeUnivTerm]
  | add x y w =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) + 4) / 9 =
          Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) := by omega
      have hmod : (9 * Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) + 4) % 9 = 4 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ofNat_encodeUnivTerm]
  | mul x y w =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) + 5) / 9 =
          Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) := by omega
      have hmod : (9 * Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) + 5) % 9 = 5 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ofNat_encodeUnivTerm]
  | pairRel a b p =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * Nat.pair (encodeUnivTerm a) (Nat.pair (encodeUnivTerm b) (encodeUnivTerm p)) + 6) / 9 =
          Nat.pair (encodeUnivTerm a) (Nat.pair (encodeUnivTerm b) (encodeUnivTerm p)) := by omega
      have hmod : (9 * Nat.pair (encodeUnivTerm a) (Nat.pair (encodeUnivTerm b) (encodeUnivTerm p)) + 6) % 9 = 6 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ofNat_encodeUnivTerm]
  | evalAt t c n v =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * Nat.pair (Nat.pair (encodeUnivTerm t) (encodeUnivTerm c))
          (Nat.pair (encodeUnivTerm n) (encodeUnivTerm v)) + 7) / 9 =
          Nat.pair (Nat.pair (encodeUnivTerm t) (encodeUnivTerm c))
            (Nat.pair (encodeUnivTerm n) (encodeUnivTerm v)) := by omega
      have hmod : (9 * Nat.pair (Nat.pair (encodeUnivTerm t) (encodeUnivTerm c))
          (Nat.pair (encodeUnivTerm n) (encodeUnivTerm v)) + 7) % 9 = 7 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ofNat_encodeUnivTerm]
  | haltsCode c n =>
      unfold encodeUnivAtom ofNatUnivAtom
      have hdiv : (9 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 8) / 9 =
          Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) := by omega
      have hmod : (9 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 8) % 9 = 8 := by omega
      simp [hdiv, hmod, Nat.unpair_pair, ofNat_encodeUnivTerm]

instance : Encodable UnivAtom where
  encode := encodeUnivAtom
  decode k := some (ofNatUnivAtom k)
  encodek a := congrArg some (ofNat_encodeUnivAtom a)

instance : Denumerable UnivAtom where
  decode_inv k := ⟨ofNatUnivAtom k, rfl, encode_ofNatUnivAtom k⟩

instance : Primcodable UnivAtom where
  prim := by
    have heq : (fun n => Encodable.encode (Encodable.decode (α := UnivAtom) n)) = Nat.succ := by
      funext n
      change Encodable.encode (some (ofNatUnivAtom n)) = n + 1
      simp [Encodable.encode, encode_ofNatUnivAtom]
    rw [heq]
    exact Nat.Primrec.succ

/-! ### 3A. Concrete `TermOrders.LPOSpec` on the Universal Signature -/

inductive UnivConst where
  | z | czero | csucc | cleft | cright
  deriving DecidableEq

inductive UnivFunc where
  | s | crfind | cpair | ccomp | cprec
  | nat | isCode | le | lt | add | mul | pairRel | evalAt | haltsCode
  deriving DecidableEq

abbrev univAtomSig : LPSignature where
  constants := UnivConst
  vars := Fin 11
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := UnivFunc
  functionArity
    | .s => 1
    | .crfind => 1
    | .cpair => 2
    | .ccomp => 2
    | .cprec => 2
    | .nat => 1
    | .isCode => 1
    | .le => 2
    | .lt => 2
    | .add => 3
    | .mul => 3
    | .pairRel => 3
    | .evalAt => 4
    | .haltsCode => 2

def encodeUnivTermG : UnivTerm → GroundTerm univAtomSig
  | .z => .const .z
  | .czero => .const .czero
  | .csucc => .const .csucc
  | .cleft => .const .cleft
  | .cright => .const .cright
  | .s t => .app .s ![encodeUnivTermG t]
  | .crfind c => .app .crfind ![encodeUnivTermG c]
  | .cpair c₁ c₂ => .app .cpair ![encodeUnivTermG c₁, encodeUnivTermG c₂]
  | .ccomp c₁ c₂ => .app .ccomp ![encodeUnivTermG c₁, encodeUnivTermG c₂]
  | .cprec c₁ c₂ => .app .cprec ![encodeUnivTermG c₁, encodeUnivTermG c₂]

theorem encodeUnivTermG_injective : Function.Injective encodeUnivTermG := by
  intro a b h
  induction a generalizing b with
  | z | czero | csucc | cleft | cright =>
      cases b <;> simp [encodeUnivTermG] at h ⊢
  | s t ih =>
      cases b <;> simp [encodeUnivTermG] at h
      exact congrArg UnivTerm.s (ih h)
  | crfind c ih =>
      cases b <;> simp [encodeUnivTermG] at h
      exact congrArg UnivTerm.crfind (ih h)
  | cpair c₁ c₂ ih1 ih2 =>
      cases b <;> simp [encodeUnivTermG] at h
      exact congrArg₂ UnivTerm.cpair (ih1 h.1) (ih2 h.2)
  | ccomp c₁ c₂ ih1 ih2 =>
      cases b <;> simp [encodeUnivTermG] at h
      exact congrArg₂ UnivTerm.ccomp (ih1 h.1) (ih2 h.2)
  | cprec c₁ c₂ ih1 ih2 =>
      cases b <;> simp [encodeUnivTermG] at h
      exact congrArg₂ UnivTerm.cprec (ih1 h.1) (ih2 h.2)

def encodeUnivAtomG : UnivAtom → GroundTerm univAtomSig
  | .nat x => .app .nat ![encodeUnivTermG x]
  | .isCode c => .app .isCode ![encodeUnivTermG c]
  | .le x y => .app .le ![encodeUnivTermG x, encodeUnivTermG y]
  | .lt x y => .app .lt ![encodeUnivTermG x, encodeUnivTermG y]
  | .add x y w => .app .add ![encodeUnivTermG x, encodeUnivTermG y, encodeUnivTermG w]
  | .mul x y w => .app .mul ![encodeUnivTermG x, encodeUnivTermG y, encodeUnivTermG w]
  | .pairRel a b p => .app .pairRel ![encodeUnivTermG a, encodeUnivTermG b, encodeUnivTermG p]
  | .evalAt t c n v =>
      .app .evalAt ![encodeUnivTermG t, encodeUnivTermG c, encodeUnivTermG n, encodeUnivTermG v]
  | .haltsCode c n => .app .haltsCode ![encodeUnivTermG c, encodeUnivTermG n]

theorem encodeUnivAtomG_injective : Function.Injective encodeUnivAtomG := by
  intro a b h
  cases a <;> cases b <;> simp [encodeUnivAtomG] at h
  · exact congrArg UnivAtom.nat (encodeUnivTermG_injective h)
  · exact congrArg UnivAtom.isCode (encodeUnivTermG_injective h)
  · exact congrArg₂ UnivAtom.le (encodeUnivTermG_injective h.1) (encodeUnivTermG_injective h.2)
  · exact congrArg₂ UnivAtom.lt (encodeUnivTermG_injective h.1) (encodeUnivTermG_injective h.2)
  · rw [encodeUnivTermG_injective h.1, encodeUnivTermG_injective h.2.1, encodeUnivTermG_injective h.2.2]
  · rw [encodeUnivTermG_injective h.1, encodeUnivTermG_injective h.2.1, encodeUnivTermG_injective h.2.2]
  · rw [encodeUnivTermG_injective h.1, encodeUnivTermG_injective h.2.1, encodeUnivTermG_injective h.2.2]
  · have h0 := encodeUnivTermG_injective h.1
    have h1 := encodeUnivTermG_injective h.2.1
    have h2 := encodeUnivTermG_injective h.2.2.1
    have h3 := encodeUnivTermG_injective h.2.2.2
    subst h0; subst h1; subst h2; subst h3; rfl
  · exact congrArg₂ UnivAtom.haltsCode (encodeUnivTermG_injective h.1) (encodeUnivTermG_injective h.2)

/-- Concrete injective LPO precedence:
    term symbols `0..9` < `nat (10)` < `isCode (11)` < `le (12)` < `lt (13)` < `add (14)`
    < `mul (15)` < `pairRel (16)` < `evalAt (17)` < `haltsCode (18)`. -/
def univLPOPrec : SymId univAtomSig → ℕ
  | .inl .z => 0
  | .inl .czero => 1
  | .inl .csucc => 2
  | .inl .cleft => 3
  | .inl .cright => 4
  | .inr .s => 5
  | .inr .crfind => 6
  | .inr .cpair => 7
  | .inr .ccomp => 8
  | .inr .cprec => 9
  | .inr .nat => 10
  | .inr .isCode => 11
  | .inr .le => 12
  | .inr .lt => 13
  | .inr .add => 14
  | .inr .mul => 15
  | .inr .pairRel => 16
  | .inr .evalAt => 17
  | .inr .haltsCode => 18

def univLPO : LPOSpec univAtomSig where
  prec := univLPOPrec
  prec_inj := by
    intro x y h
    rcases x with (cx | fx) <;> rcases y with (cy | fy)
    · cases cx <;> cases cy <;> simp [univLPOPrec] at h <;> rfl
    · cases cx <;> cases fy <;> simp [univLPOPrec] at h
    · cases fx <;> cases cy <;> simp [univLPOPrec] at h
    · cases fx <;> cases fy <;> simp [univLPOPrec] at h <;> rfl

theorem univTermG_prec_lt_ten (t : UnivTerm) :
    ∀ sym, groundUsesSym sym (encodeUnivTermG t) → univLPO.prec sym < 10 := by
  induction t with
  | z | czero | csucc | cleft | cright =>
      intro sym h; cases h; decide
  | s t ih =>
      intro sym h
      rcases h with rfl | ⟨i, hi⟩
      · decide
      · fin_cases i; exact ih sym hi
  | crfind c ih =>
      intro sym h
      rcases h with rfl | ⟨i, hi⟩
      · decide
      · fin_cases i; exact ih sym hi
  | cpair c₁ c₂ ih1 ih2 | ccomp c₁ c₂ ih1 ih2 | cprec c₁ c₂ ih1 ih2 =>
      intro sym h
      rcases h with rfl | ⟨i, hi⟩
      · decide
      · fin_cases i
        · exact ih1 sym hi
        · exact ih2 sym hi

theorem univAtom_gt_term {f : UnivFunc} (hf : 10 ≤ univLPO.prec (.inr f))
    (ss : Fin (univAtomSig.functionArity f) → GroundTerm univAtomSig) (t : UnivTerm) :
    lpoGroundGt univLPO (.app f ss) (encodeUnivTermG t) :=
  lpoGroundGt_of_prec_dominates univLPO f ss (encodeUnivTermG t) fun sym h =>
    lt_of_lt_of_le (univTermG_prec_lt_ten t sym h) hf

theorem univAtom_gt_lowerPred {f g : UnivFunc} (hf : 10 ≤ univLPO.prec (.inr f))
    (hfg : univLPO.prec (.inr g) < univLPO.prec (.inr f))
    (ss : Fin (univAtomSig.functionArity f) → GroundTerm univAtomSig)
    (ts : Fin (univAtomSig.functionArity g) → UnivTerm) :
    lpoGroundGt univLPO (.app f ss) (.app g (fun i => encodeUnivTermG (ts i))) := by
  unfold lpoGroundGt
  right; left
  exact ⟨hfg, fun j => univAtom_gt_term hf ss (ts j)⟩

/-- `LinearOrder` and `WellFoundedLT` on `UnivAtom` induced by literal `TermOrders.lpoGroundGt univLPO`. -/
@[instance_reducible]
noncomputable def univAtomLPOOrder : LinearOrder UnivAtom :=
  @LinearOrder.lift' UnivAtom (GroundTerm univAtomSig) (lpoLinearOrder univLPO)
    encodeUnivAtomG encodeUnivAtomG_injective

theorem univAtomLPO_wf : @WellFoundedLT UnivAtom univAtomLPOOrder.toLT :=
  ⟨(InvImage.wf encodeUnivAtomG (lpoGroundGt_wf univLPO)).apply⟩

/-! ### 3B. The Fixed Finite 23-Clause Universal FO Theory (`univSourceClauses`) -/

inductive OpenUnivTerm where
  | var (v : Fin 11)
  | z | czero | csucc | cleft | cright
  | s (t : OpenUnivTerm)
  | crfind (c : OpenUnivTerm)
  | cpair (c₁ c₂ : OpenUnivTerm)
  | ccomp (c₁ c₂ : OpenUnivTerm)
  | cprec (c₁ c₂ : OpenUnivTerm)
  deriving DecidableEq

def OpenUnivTerm.ground (γ : Fin 11 → UnivTerm) : OpenUnivTerm → UnivTerm
  | .var v => γ v
  | .z => .z
  | .czero => .czero
  | .csucc => .csucc
  | .cleft => .cleft
  | .cright => .cright
  | .s t => .s (t.ground γ)
  | .crfind c => .crfind (c.ground γ)
  | .cpair c₁ c₂ => .cpair (c₁.ground γ) (c₂.ground γ)
  | .ccomp c₁ c₂ => .ccomp (c₁.ground γ) (c₂.ground γ)
  | .cprec c₁ c₂ => .cprec (c₁.ground γ) (c₂.ground γ)

inductive OpenUnivAtom where
  | nat (x : OpenUnivTerm)
  | isCode (c : OpenUnivTerm)
  | le (x y : OpenUnivTerm)
  | lt (x y : OpenUnivTerm)
  | add (x y w : OpenUnivTerm)
  | mul (x y w : OpenUnivTerm)
  | pairRel (a b p : OpenUnivTerm)
  | evalAt (t c n v : OpenUnivTerm)
  | haltsCode (c n : OpenUnivTerm)
  deriving DecidableEq

def OpenUnivAtom.ground (γ : Fin 11 → UnivTerm) : OpenUnivAtom → UnivAtom
  | .nat x => .nat (x.ground γ)
  | .isCode c => .isCode (c.ground γ)
  | .le x y => .le (x.ground γ) (y.ground γ)
  | .lt x y => .lt (x.ground γ) (y.ground γ)
  | .add x y w => .add (x.ground γ) (y.ground γ) (w.ground γ)
  | .mul x y w => .mul (x.ground γ) (y.ground γ) (w.ground γ)
  | .pairRel a b p => .pairRel (a.ground γ) (b.ground γ) (p.ground γ)
  | .evalAt t c n v => .evalAt (t.ground γ) (c.ground γ) (n.ground γ) (v.ground γ)
  | .haltsCode c n => .haltsCode (c.ground γ) (n.ground γ)

structure OpenUnivLit where
  atom : OpenUnivAtom
  neg : Bool
  deriving DecidableEq

abbrev OpenUnivClause := List OpenUnivLit

/-- Deduplicated grounding of an open clause (removing any duplicate negative literals created
    when a grounding merges distinct body variables; preserves exact clause semantics and head). -/
def groundUnivClause (γ : Fin 11 → UnivTerm) (C : OpenUnivClause) : ResClause UnivAtom :=
  (C.map fun L => (⟨L.atom.ground γ, L.neg⟩ : ResLit UnivAtom)).dedup

abbrev uv (k : Fin 11) : OpenUnivTerm := .var k
abbrev posL (a : OpenUnivAtom) : OpenUnivLit := ⟨a, false⟩
abbrev negL (a : OpenUnivAtom) : OpenUnivLit := ⟨a, true⟩

/-- **The ONE Fixed Finite First-Order Clause Set (`univSourceClauses`)**:
    30 Horn clauses for `withHalts = false` (decidable ground diagram, $\Sigma^0_1$-complete
    one-existential query), and 31 Horn clauses for `withHalts = true` ($\Sigma^0_1$-complete
    positive atomic diagram, $\Delta^0_2$ / $0'$-equivalent non-c.e. signed diagram). -/
def univSourceClauses (withHalts : Bool) : List OpenUnivClause :=
  let stepClauses : List OpenUnivClause := [
    -- 1-2. nat(x)
    [posL (.nat .z)],
    [posL (.nat (.s (uv 0))), negL (.nat (uv 0))],
    -- 3-10. isCode(c)
    [posL (.isCode .czero)],
    [posL (.isCode .csucc)],
    [posL (.isCode .cleft)],
    [posL (.isCode .cright)],
    [posL (.isCode (.crfind (uv 0))), negL (.isCode (uv 0))],
    [posL (.isCode (.cpair (uv 0) (uv 1))), negL (.isCode (uv 0)), negL (.isCode (uv 1))],
    [posL (.isCode (.ccomp (uv 0) (uv 1))), negL (.isCode (uv 0)), negL (.isCode (uv 1))],
    [posL (.isCode (.cprec (uv 0) (uv 1))), negL (.isCode (uv 0)), negL (.isCode (uv 1))],
    -- 11-12. le(x, y)
    [posL (.le .z (uv 1)), negL (.nat (uv 1))],
    [posL (.le (.s (uv 0)) (.s (uv 1))), negL (.le (uv 0) (uv 1))],
    -- 13-14. lt(x, y)
    [posL (.lt .z (.s (uv 1))), negL (.nat (uv 1))],
    [posL (.lt (.s (uv 0)) (.s (uv 1))), negL (.lt (uv 0) (uv 1))],
    -- 15-16. add(x, y, z)
    [posL (.add .z (uv 1) (uv 1)), negL (.nat (uv 1))],
    [posL (.add (.s (uv 0)) (uv 1) (.s (uv 2))), negL (.add (uv 0) (uv 1) (uv 2))],
    -- 17-18. mul(x, y, z)
    [posL (.mul .z (uv 1) .z), negL (.nat (uv 1))],
    [posL (.mul (.s (uv 0)) (uv 1) (uv 2)), negL (.mul (uv 0) (uv 1) (uv 3)), negL (.add (uv 3) (uv 1) (uv 2))],
    -- 19-20. pairRel(a, b, p) : Nat.pair a b = if a < b then b*b + a else a*a + a + b
    [posL (.pairRel (uv 0) (uv 1) (uv 2)),
     negL (.lt (uv 0) (uv 1)), negL (.mul (uv 1) (uv 1) (uv 3)), negL (.add (uv 3) (uv 0) (uv 2))],
    [posL (.pairRel (uv 0) (uv 1) (uv 2)),
     negL (.le (uv 1) (uv 0)), negL (.mul (uv 0) (uv 0) (uv 3)),
     negL (.add (uv 3) (uv 0) (uv 4)), negL (.add (uv 4) (uv 1) (uv 2))],
    -- 21-24. evalAt base constructors: zero, succ, left, right
    [posL (.evalAt (.s (uv 0)) .czero (uv 1) .z), negL (.le (uv 1) (uv 0))],
    [posL (.evalAt (.s (uv 0)) .csucc (uv 1) (.s (uv 1))), negL (.le (uv 1) (uv 0))],
    [posL (.evalAt (.s (uv 0)) .cleft (uv 1) (uv 2)),
     negL (.le (uv 1) (uv 0)), negL (.pairRel (uv 2) (uv 3) (uv 1))],
    [posL (.evalAt (.s (uv 0)) .cright (uv 1) (uv 3)),
     negL (.le (uv 1) (uv 0)), negL (.pairRel (uv 2) (uv 3) (uv 1))],
    -- 25. evalAt pair(cf, cg)
    [posL (.evalAt (.s (uv 0)) (.cpair (uv 1) (uv 2)) (uv 3) (uv 4)),
     negL (.le (uv 3) (uv 0)),
     negL (.evalAt (.s (uv 0)) (uv 1) (uv 3) (uv 5)),
     negL (.evalAt (.s (uv 0)) (uv 2) (uv 3) (uv 6)),
     negL (.pairRel (uv 5) (uv 6) (uv 4))],
    -- 26. evalAt comp(cf, cg)
    [posL (.evalAt (.s (uv 0)) (.ccomp (uv 1) (uv 2)) (uv 3) (uv 4)),
     negL (.le (uv 3) (uv 0)),
     negL (.evalAt (.s (uv 0)) (uv 2) (uv 3) (uv 5)),
     negL (.evalAt (.s (uv 0)) (uv 1) (uv 5) (uv 4))],
    -- 27. evalAt prec(cf, cg) base (n = 0; guard cg with isCode so alien cg cannot enter!)
    [posL (.evalAt (.s (uv 0)) (.cprec (uv 1) (uv 2)) (uv 3) (uv 4)),
     negL (.le (uv 3) (uv 0)),
     negL (.isCode (uv 2)),
     negL (.pairRel (uv 5) .z (uv 3)),
     negL (.evalAt (.s (uv 0)) (uv 1) (uv 5) (uv 4))],
    -- 28. evalAt prec(cf, cg) step (n = y + 1)
    [posL (.evalAt (.s (uv 0)) (.cprec (uv 1) (uv 2)) (uv 3) (uv 4)),
     negL (.le (uv 3) (uv 0)),
     negL (.pairRel (uv 5) (.s (uv 6)) (uv 3)),
     negL (.pairRel (uv 5) (uv 6) (uv 7)),
     negL (.evalAt (uv 0) (.cprec (uv 1) (uv 2)) (uv 7) (uv 8)),
     negL (.pairRel (uv 6) (uv 8) (uv 9)),
     negL (.pairRel (uv 5) (uv 9) (uv 10)),
     negL (.evalAt (.s (uv 0)) (uv 2) (uv 10) (uv 4))],
    -- 29. evalAt rfind'(cf) hit (cf(a, m) = 0)
    [posL (.evalAt (.s (uv 0)) (.crfind (uv 1)) (uv 2) (uv 4)),
     negL (.le (uv 2) (uv 0)),
     negL (.pairRel (uv 3) (uv 4) (uv 2)),
     negL (.evalAt (.s (uv 0)) (uv 1) (uv 2) .z)],
    -- 30. evalAt rfind'(cf) miss (cf(a, m) = s x)
    [posL (.evalAt (.s (uv 0)) (.crfind (uv 1)) (uv 2) (uv 5)),
     negL (.le (uv 2) (uv 0)),
     negL (.pairRel (uv 3) (uv 4) (uv 2)),
     negL (.evalAt (.s (uv 0)) (uv 1) (uv 2) (.s (uv 6))),
     negL (.pairRel (uv 3) (.s (uv 4)) (uv 7)),
     negL (.evalAt (uv 0) (.crfind (uv 1)) (uv 7) (uv 5))]
  ]
  if withHalts then
    stepClauses ++ [ [posL (.haltsCode (uv 1) (uv 2)), negL (.evalAt (uv 0) (uv 1) (uv 2) (uv 3))] ]
  else
    stepClauses

theorem univSourceClauses_length_false : (univSourceClauses false).length = 30 := rfl
theorem univSourceClauses_length_true : (univSourceClauses true).length = 31 := rfl

/-- Full unsorted grounding set of `univSourceClauses withHalts`. -/
def univGndClauses (withHalts : Bool) : Set (ResClause UnivAtom) :=
  { C | ∃ schema ∈ univSourceClauses withHalts, ∃ γ : Fin 11 → UnivTerm, groundUnivClause γ schema = C }

/-- Helper: building a strictly head-maximal Horn clause from `head :: negBody` after `dedup`. -/
private theorem horn_eraseDups_ok {A : UnivAtom} {body : List UnivAtom}
    (hlt : ∀ B ∈ body, lpoGroundGt univLPO (encodeUnivAtomG A) (encodeUnivAtomG B)) :
    let _ : LinearOrder UnivAtom := univAtomLPOOrder
    let C : ResClause UnivAtom := ((⟨A, false⟩ : ResLit UnivAtom) :: body.map (⟨·, true⟩)).dedup
    C.Nodup ∧ HasStrictMaxPos C A ∧ (∀ L ∈ C, L ≠ ⟨A, false⟩ → L.neg = true) := by
  let _ : LinearOrder UnivAtom := univAtomLPOOrder
  refine ⟨List.nodup_dedup _, ⟨?_, ?_⟩, ?_⟩
  · exact List.mem_dedup.mpr List.mem_cons_self
  · intro L hL hne
    have hmem := List.mem_dedup.mp hL
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact absurd rfl hne
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp htl
      exact hlt B hB
  · intro L hL hne
    have hmem := List.mem_dedup.mp hL
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact absurd rfl hne
    · obtain ⟨B, _, rfl⟩ := List.mem_map.mp htl
      rfl

/-- Concrete LPO inequalities for each recursive predicate step. -/
private theorem univLPO_nat_step (x : UnivTerm) :
    lpoGroundGt univLPO (encodeUnivAtomG (.nat (.s x))) (encodeUnivAtomG (.nat x)) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k),
    lpoGroundGt_subterm univLPO .s ![encodeUnivTermG x] ⟨0, by decide⟩⟩, ?_⟩
  intro j; fin_cases j
  exact univAtom_gt_term (by decide) _ x

private theorem univLPO_le_step (x y : UnivTerm) :
    lpoGroundGt univLPO (encodeUnivAtomG (.le (.s x) (.s y))) (encodeUnivAtomG (.le x y)) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k),
    lpoGroundGt_subterm univLPO .s ![encodeUnivTermG x] ⟨0, by decide⟩⟩, ?_⟩
  intro j; fin_cases j
  · exact univAtom_gt_term (by decide) _ x
  · exact univAtom_gt_term (by decide) _ y

private theorem univLPO_lt_step (x y : UnivTerm) :
    lpoGroundGt univLPO (encodeUnivAtomG (.lt (.s x) (.s y))) (encodeUnivAtomG (.lt x y)) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k),
    lpoGroundGt_subterm univLPO .s ![encodeUnivTermG x] ⟨0, by decide⟩⟩, ?_⟩
  intro j; fin_cases j
  · exact univAtom_gt_term (by decide) _ x
  · exact univAtom_gt_term (by decide) _ y

private theorem univLPO_add_step (x y w : UnivTerm) :
    lpoGroundGt univLPO (encodeUnivAtomG (.add (.s x) y (.s w))) (encodeUnivAtomG (.add x y w)) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k),
    lpoGroundGt_subterm univLPO .s ![encodeUnivTermG x] ⟨0, by decide⟩⟩, ?_⟩
  intro j; fin_cases j
  · exact univAtom_gt_term (by decide) _ x
  · exact univAtom_gt_term (by decide) _ y
  · exact univAtom_gt_term (by decide) _ w

private theorem univLPO_mul_step (x y w q : UnivTerm) :
    lpoGroundGt univLPO (encodeUnivAtomG (.mul (.s x) y w)) (encodeUnivAtomG (.mul x y q)) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k),
    lpoGroundGt_subterm univLPO .s ![encodeUnivTermG x] ⟨0, by decide⟩⟩, ?_⟩
  intro j; fin_cases j
  · exact univAtom_gt_term (by decide) _ x
  · exact univAtom_gt_term (by decide) _ y
  · exact univAtom_gt_term (by decide) _ q

private theorem univLPO_evalAt_clock (t c n v c' n' v' : UnivTerm) :
    lpoGroundGt univLPO (encodeUnivAtomG (.evalAt (.s t) c n v)) (encodeUnivAtomG (.evalAt t c' n' v')) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k),
    lpoGroundGt_subterm univLPO .s ![encodeUnivTermG t] ⟨0, by decide⟩⟩, ?_⟩
  intro j; fin_cases j
  · exact univAtom_gt_term (by decide) _ t
  · exact univAtom_gt_term (by decide) _ c'
  · exact univAtom_gt_term (by decide) _ n'
  · exact univAtom_gt_term (by decide) _ v'

private theorem univLPO_evalAt_code (t c c' n v n' v' : UnivTerm)
    (hc : lpoGroundGt univLPO (encodeUnivTermG c) (encodeUnivTermG c')) :
    lpoGroundGt univLPO (encodeUnivAtomG (.evalAt t c n v)) (encodeUnivAtomG (.evalAt t c' n' v')) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨1, fun k hk => ?_, hc⟩, ?_⟩
  · have hk0 : k = 0 := by
      rcases k with ⟨kv, hkv⟩
      have hlt : kv < 1 := hk
      exact Fin.ext (show kv = 0 by omega)
    subst hk0; rfl
  · intro j; fin_cases j
    · exact univAtom_gt_term (by decide) _ t
    · exact univAtom_gt_term (by decide) _ c'
    · exact univAtom_gt_term (by decide) _ n'
    · exact univAtom_gt_term (by decide) _ v'

private theorem univLPO_isCode_sub (c c' : UnivTerm)
    (hc : lpoGroundGt univLPO (encodeUnivTermG c) (encodeUnivTermG c')) :
    lpoGroundGt univLPO (encodeUnivAtomG (.isCode c)) (encodeUnivAtomG (.isCode c')) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k), hc⟩, ?_⟩
  intro j; fin_cases j
  exact univAtom_gt_term (by decide) _ c'

/-- Predicate-head precedence of a `UnivAtom` (strictly `≥ 10`, above all term constructors `0..9`). -/
def univAtomPrec : UnivAtom → ℕ
  | .nat _ => 10
  | .isCode _ => 11
  | .le _ _ => 12
  | .lt _ _ => 13
  | .add _ _ _ => 14
  | .mul _ _ _ => 15
  | .pairRel _ _ _ => 16
  | .evalAt _ _ _ _ => 17
  | .haltsCode _ _ => 18

/-- Universal one-shot LPO lemma between any two `UnivAtom`s of strictly different predicate precedence. -/
private theorem univLPO_of_pred_lt {A B : UnivAtom} (h : univAtomPrec B < univAtomPrec A) :
    lpoGroundGt univLPO (encodeUnivAtomG A) (encodeUnivAtomG B) := by
  cases A <;> cases B <;> simp only [univAtomPrec] at h <;> (try omega) <;>
    (unfold encodeUnivAtomG lpoGroundGt; right; left;
     refine ⟨by decide, fun j => ?_⟩; fin_cases j <;> exact univAtom_gt_term (by decide) _ _)

/-- **Unconditional LPO Saturation of the Fixed Universal Finite FO Theory**:
    ALL 30 (or 31) schemas of `univSourceClauses withHalts` produce strictly head-maximal
    Horn ground clauses under literal `TermOrders.lpoGroundGt univLPO`, so the grounding is
    unconditionally saturated under ordered resolution! -/
theorem univGndClauses_strictlyHeadMaximalHorn (withHalts : Bool) :
    @StrictlyHeadMaximalHorn UnivAtom univAtomLPOOrder (univGndClauses withHalts) := by
  let _ : LinearOrder UnivAtom := univAtomLPOOrder
  rintro C ⟨schema, hmem, γ, rfl⟩
  have hcases : schema ∈ univSourceClauses false ∨
      (withHalts = true ∧ schema = [posL (.haltsCode (uv 1) (uv 2)), negL (.evalAt (uv 0) (uv 1) (uv 2) (uv 3))]) := by
    cases hw : withHalts with
    | false => rw [hw] at hmem; exact Or.inl hmem
    | true =>
        rw [hw] at hmem
        unfold univSourceClauses at hmem
        simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨rfl, h2⟩
  rcases hcases with hstep | ⟨_, rfl⟩
  · unfold univSourceClauses at hstep
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hstep
    rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := horn_eraseDups_ok (A := .nat .z) (body := []) (fun _ hb => by cases hb)
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .nat (.s (γ 0))) (body := [.nat (γ 0)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_nat_step (γ 0))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .isCode .czero) (body := []) (fun _ hb => by cases hb)
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .isCode .csucc) (body := []) (fun _ hb => by cases hb)
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .isCode .cleft) (body := []) (fun _ hb => by cases hb)
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .isCode .cright) (body := []) (fun _ hb => by cases hb)
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .isCode (.crfind (γ 0))) (body := [.isCode (γ 0)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB
        exact univLPO_isCode_sub _ _
          (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .crfind ![encodeUnivTermG (γ 0)] ⟨0, by decide⟩))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .isCode (.cpair (γ 0) (γ 1))) (body := [.isCode (γ 0), .isCode (γ 1)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact univLPO_isCode_sub _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .cpair ![encodeUnivTermG (γ 0), encodeUnivTermG (γ 1)] ⟨0, by decide⟩)
        · exact univLPO_isCode_sub _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .cpair ![encodeUnivTermG (γ 0), encodeUnivTermG (γ 1)] ⟨1, by decide⟩))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .isCode (.ccomp (γ 0) (γ 1))) (body := [.isCode (γ 0), .isCode (γ 1)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact univLPO_isCode_sub _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .ccomp ![encodeUnivTermG (γ 0), encodeUnivTermG (γ 1)] ⟨0, by decide⟩)
        · exact univLPO_isCode_sub _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .ccomp ![encodeUnivTermG (γ 0), encodeUnivTermG (γ 1)] ⟨1, by decide⟩))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .isCode (.cprec (γ 0) (γ 1))) (body := [.isCode (γ 0), .isCode (γ 1)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact univLPO_isCode_sub _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .cprec ![encodeUnivTermG (γ 0), encodeUnivTermG (γ 1)] ⟨0, by decide⟩)
        · exact univLPO_isCode_sub _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .cprec ![encodeUnivTermG (γ 0), encodeUnivTermG (γ 1)] ⟨1, by decide⟩))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .le .z (γ 1)) (body := [.nat (γ 1)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .le (.s (γ 0)) (.s (γ 1))) (body := [.le (γ 0) (γ 1)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_le_step (γ 0) (γ 1))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .lt .z (.s (γ 1))) (body := [.nat (γ 1)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .lt (.s (γ 0)) (.s (γ 1))) (body := [.lt (γ 0) (γ 1)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_lt_step (γ 0) (γ 1))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .add .z (γ 1) (γ 1)) (body := [.nat (γ 1)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .add (.s (γ 0)) (γ 1) (.s (γ 2))) (body := [.add (γ 0) (γ 1) (γ 2)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_add_step (γ 0) (γ 1) (γ 2))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .mul .z (γ 1) .z) (body := [.nat (γ 1)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .mul (.s (γ 0)) (γ 1) (γ 2))
        (body := [.mul (γ 0) (γ 1) (γ 3), .add (γ 3) (γ 1) (γ 2)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact univLPO_mul_step (γ 0) (γ 1) (γ 2) (γ 3)
        · exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .pairRel (γ 0) (γ 1) (γ 2))
        (body := [.lt (γ 0) (γ 1), .mul (γ 1) (γ 1) (γ 3), .add (γ 3) (γ 0) (γ 2)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl <;> exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .pairRel (γ 0) (γ 1) (γ 2))
        (body := [.le (γ 1) (γ 0), .mul (γ 0) (γ 0) (γ 3), .add (γ 3) (γ 0) (γ 4), .add (γ 4) (γ 1) (γ 2)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl <;> exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) .czero (γ 1) .z) (body := [.le (γ 1) (γ 0)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) .csucc (γ 1) (.s (γ 1))) (body := [.le (γ 1) (γ 0)]) (by
        intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) .cleft (γ 1) (γ 2))
        (body := [.le (γ 1) (γ 0), .pairRel (γ 2) (γ 3) (γ 1)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl <;> exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) .cright (γ 1) (γ 3))
        (body := [.le (γ 1) (γ 0), .pairRel (γ 2) (γ 3) (γ 1)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl <;> exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) (.cpair (γ 1) (γ 2)) (γ 3) (γ 4))
        (body := [.le (γ 3) (γ 0), .evalAt (.s (γ 0)) (γ 1) (γ 3) (γ 5),
                  .evalAt (.s (γ 0)) (γ 2) (γ 3) (γ 6), .pairRel (γ 5) (γ 6) (γ 4)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_evalAt_code _ _ _ _ _ _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .cpair ![encodeUnivTermG (γ 1), encodeUnivTermG (γ 2)] ⟨0, by decide⟩)
        · exact univLPO_evalAt_code _ _ _ _ _ _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .cpair ![encodeUnivTermG (γ 1), encodeUnivTermG (γ 2)] ⟨1, by decide⟩)
        · exact univLPO_of_pred_lt (by simp [univAtomPrec]))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) (.ccomp (γ 1) (γ 2)) (γ 3) (γ 4))
        (body := [.le (γ 3) (γ 0), .evalAt (.s (γ 0)) (γ 2) (γ 3) (γ 5),
                  .evalAt (.s (γ 0)) (γ 1) (γ 5) (γ 4)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_evalAt_code _ _ _ _ _ _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .ccomp ![encodeUnivTermG (γ 1), encodeUnivTermG (γ 2)] ⟨1, by decide⟩)
        · exact univLPO_evalAt_code _ _ _ _ _ _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .ccomp ![encodeUnivTermG (γ 1), encodeUnivTermG (γ 2)] ⟨0, by decide⟩))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) (.cprec (γ 1) (γ 2)) (γ 3) (γ 4))
        (body := [.le (γ 3) (γ 0), .isCode (γ 2), .pairRel (γ 5) .z (γ 3), .evalAt (.s (γ 0)) (γ 1) (γ 5) (γ 4)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_evalAt_code _ _ _ _ _ _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .cprec ![encodeUnivTermG (γ 1), encodeUnivTermG (γ 2)] ⟨0, by decide⟩))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) (.cprec (γ 1) (γ 2)) (γ 3) (γ 4))
        (body := [.le (γ 3) (γ 0), .pairRel (γ 5) (.s (γ 6)) (γ 3), .pairRel (γ 5) (γ 6) (γ 7),
                  .evalAt (γ 0) (.cprec (γ 1) (γ 2)) (γ 7) (γ 8), .pairRel (γ 6) (γ 8) (γ 9),
                  .pairRel (γ 5) (γ 9) (γ 10), .evalAt (.s (γ 0)) (γ 2) (γ 10) (γ 4)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_evalAt_clock _ _ _ _ _ _ _
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_evalAt_code _ _ _ _ _ _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .cprec ![encodeUnivTermG (γ 1), encodeUnivTermG (γ 2)] ⟨1, by decide⟩))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) (.crfind (γ 1)) (γ 2) (γ 4))
        (body := [.le (γ 2) (γ 0), .pairRel (γ 3) (γ 4) (γ 2), .evalAt (.s (γ 0)) (γ 1) (γ 2) .z]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_evalAt_code _ _ _ _ _ _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .crfind ![encodeUnivTermG (γ 1)] ⟨0, by decide⟩))
      exact ⟨h.1, _, h.2⟩
    · have h := horn_eraseDups_ok (A := .evalAt (.s (γ 0)) (.crfind (γ 1)) (γ 2) (γ 5))
        (body := [.le (γ 2) (γ 0), .pairRel (γ 3) (γ 4) (γ 2),
                  .evalAt (.s (γ 0)) (γ 1) (γ 2) (.s (γ 6)),
                  .pairRel (γ 3) (.s (γ 4)) (γ 7),
                  .evalAt (γ 0) (.crfind (γ 1)) (γ 7) (γ 5)]) (by
        intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_evalAt_code _ _ _ _ _ _ _
            (by simpa [encodeUnivTermG] using lpoGroundGt_subterm univLPO .crfind ![encodeUnivTermG (γ 1)] ⟨0, by decide⟩)
        · exact univLPO_of_pred_lt (by simp [univAtomPrec])
        · exact univLPO_evalAt_clock _ _ _ _ _ _ _)
      exact ⟨h.1, _, h.2⟩
  · have h := horn_eraseDups_ok (A := .haltsCode (γ 1) (γ 2))
      (body := [.evalAt (γ 0) (γ 1) (γ 2) (γ 3)]) (by
      intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact univLPO_of_pred_lt (by simp [univAtomPrec]))
    exact ⟨h.1, _, h.2⟩

theorem univGndClauses_ordResSaturated (withHalts : Bool) :
    @OrdResSaturated UnivAtom univAtomLPOOrder inferInstance (univGndClauses withHalts) :=
  @ordResSaturated_of_strictlyHeadMaximalHorn UnivAtom univAtomLPOOrder inferInstance _
    (univGndClauses_strictlyHeadMaximalHorn withHalts)

/-- Canonical Bachmair–Ganzinger candidate model of the fixed universal finite LPO saturation. -/
noncomputable def univCandidate (withHalts : Bool) : Set UnivAtom :=
  @OrdResCandidate UnivAtom univAtomLPOOrder univAtomLPO_wf (univGndClauses withHalts)

/-! ### 3C. Exact Semantic Characterization (Matching `Nat.Partrec.Code.evaln` on the Nose!) -/

/-- Exact intended Herbrand interpretation `univIntended withHalts`:
    matches EVERY arithmetic/code/evaln predicate on well-formed terms and rejects ALL alien terms! -/
def univIntended (withHalts : Bool) : Set UnivAtom :=
  { A | match A with
    | .nat x => ∃ n, x = .num n
    | .isCode c => ∃ code, c = .ofCode code
    | .le x y => ∃ a b, x = .num a ∧ y = .num b ∧ a ≤ b
    | .lt x y => ∃ a b, x = .num a ∧ y = .num b ∧ a < b
    | .add x y w => ∃ a b, x = .num a ∧ y = .num b ∧ w = .num (a + b)
    | .mul x y w => ∃ a b, x = .num a ∧ y = .num b ∧ w = .num (a * b)
    | .pairRel a b p => ∃ x y, a = .num x ∧ b = .num y ∧ p = .num (Nat.pair x y)
    | .evalAt t c n v =>
        ∃ k code x y, t = .num k ∧ c = .ofCode code ∧ n = .num x ∧ v = .num y ∧
          y ∈ Nat.Partrec.Code.evaln k code x
    | .haltsCode c n =>
        withHalts = true ∧ ∃ code x, c = .ofCode code ∧ n = .num x ∧ (code.eval x).Dom }

/-- Soundness direction (`univCandidate ⊆ univIntended`): `univIntended` satisfies every clause. -/
private theorem univIntended_models (withHalts : Bool) :
    ∀ C ∈ univGndClauses withHalts, ResClause.holds (univIntended withHalts) C := by
  rintro C ⟨schema, hmem, γ, rfl⟩
  suffices hraw : ∃ L ∈ schema, (⟨L.atom.ground γ, L.neg⟩ : ResLit UnivAtom).holds (univIntended withHalts) by
    obtain ⟨L, hL, hholds⟩ := hraw
    exact ⟨⟨L.atom.ground γ, L.neg⟩, List.mem_dedup.mpr (List.mem_map.mpr ⟨L, hL, rfl⟩), hholds⟩
  have by_body : ∀ (head : OpenUnivAtom) (body : List OpenUnivAtom),
      ((∀ B ∈ body, B.ground γ ∈ univIntended withHalts) → head.ground γ ∈ univIntended withHalts) →
      ∃ L ∈ (posL head :: body.map negL),
        (⟨L.atom.ground γ, L.neg⟩ : ResLit UnivAtom).holds (univIntended withHalts) := by
    intro head body himp
    by_cases hall : ∀ B ∈ body, B.ground γ ∈ univIntended withHalts
    · exact ⟨posL head, List.mem_cons_self, himp hall⟩
    · push Not at hall
      obtain ⟨B, hB, hnot⟩ := hall
      exact ⟨negL B, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨B, hB, rfl⟩), hnot⟩
  have hcases : schema ∈ univSourceClauses false ∨
      (withHalts = true ∧ schema = [posL (.haltsCode (uv 1) (uv 2)), negL (.evalAt (uv 0) (uv 1) (uv 2) (uv 3))]) := by
    cases hw : withHalts with
    | false => rw [hw] at hmem; exact Or.inl hmem
    | true =>
        rw [hw] at hmem
        unfold univSourceClauses at hmem
        simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨rfl, h2⟩
  rcases hcases with hstep | ⟨hw, rfl⟩
  · unfold univSourceClauses at hstep
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hstep
    rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨posL (.nat .z), List.mem_cons_self, ⟨0, rfl⟩⟩
    · refine by_body (.nat (.s (uv 0))) [.nat (uv 0)] fun h => ?_
      obtain ⟨n, hn⟩ := h _ List.mem_cons_self
      exact ⟨n + 1, congrArg UnivTerm.s hn⟩
    · exact ⟨posL (.isCode .czero), List.mem_cons_self, ⟨.zero, rfl⟩⟩
    · exact ⟨posL (.isCode .csucc), List.mem_cons_self, ⟨.succ, rfl⟩⟩
    · exact ⟨posL (.isCode .cleft), List.mem_cons_self, ⟨.left, rfl⟩⟩
    · exact ⟨posL (.isCode .cright), List.mem_cons_self, ⟨.right, rfl⟩⟩
    · refine by_body (.isCode (.crfind (uv 0))) [.isCode (uv 0)] fun h => ?_
      obtain ⟨f, hf⟩ := h _ List.mem_cons_self
      exact ⟨.rfind' f, congrArg UnivTerm.crfind hf⟩
    · refine by_body (.isCode (.cpair (uv 0) (uv 1))) [.isCode (uv 0), .isCode (uv 1)] fun h => ?_
      obtain ⟨f, hf⟩ := h _ List.mem_cons_self
      obtain ⟨g, hg⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨.pair f g, congrArg₂ UnivTerm.cpair hf hg⟩
    · refine by_body (.isCode (.ccomp (uv 0) (uv 1))) [.isCode (uv 0), .isCode (uv 1)] fun h => ?_
      obtain ⟨f, hf⟩ := h _ List.mem_cons_self
      obtain ⟨g, hg⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨.comp f g, congrArg₂ UnivTerm.ccomp hf hg⟩
    · refine by_body (.isCode (.cprec (uv 0) (uv 1))) [.isCode (uv 0), .isCode (uv 1)] fun h => ?_
      obtain ⟨f, hf⟩ := h _ List.mem_cons_self
      obtain ⟨g, hg⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨.prec f g, congrArg₂ UnivTerm.cprec hf hg⟩
    · refine by_body (.le .z (uv 1)) [.nat (uv 1)] fun h => ?_
      obtain ⟨b, hb⟩ := h _ List.mem_cons_self
      exact ⟨0, b, rfl, hb, Nat.zero_le b⟩
    · refine by_body (.le (.s (uv 0)) (.s (uv 1))) [.le (uv 0) (uv 1)] fun h => ?_
      obtain ⟨a, b, ha, hb, hab⟩ := h _ List.mem_cons_self
      exact ⟨a + 1, b + 1, congrArg UnivTerm.s ha, congrArg UnivTerm.s hb, Nat.succ_le_succ hab⟩
    · refine by_body (.lt .z (.s (uv 1))) [.nat (uv 1)] fun h => ?_
      obtain ⟨b, hb⟩ := h _ List.mem_cons_self
      exact ⟨0, b + 1, rfl, congrArg UnivTerm.s hb, Nat.zero_lt_succ b⟩
    · refine by_body (.lt (.s (uv 0)) (.s (uv 1))) [.lt (uv 0) (uv 1)] fun h => ?_
      obtain ⟨a, b, ha, hb, hab⟩ := h _ List.mem_cons_self
      exact ⟨a + 1, b + 1, congrArg UnivTerm.s ha, congrArg UnivTerm.s hb, Nat.succ_lt_succ hab⟩
    · refine by_body (.add .z (uv 1) (uv 1)) [.nat (uv 1)] fun h => ?_
      obtain ⟨b, hb⟩ := h _ List.mem_cons_self
      exact ⟨0, b, rfl, hb, by simpa using hb⟩
    · refine by_body (.add (.s (uv 0)) (uv 1) (.s (uv 2))) [.add (uv 0) (uv 1) (uv 2)] fun h => ?_
      obtain ⟨a, b, ha, hb, hc⟩ := h _ List.mem_cons_self
      exact ⟨a + 1, b, congrArg UnivTerm.s ha, hb, by
        simpa [OpenUnivTerm.ground, UnivTerm.num, Nat.succ_add] using congrArg UnivTerm.s hc⟩
    · refine by_body (.mul .z (uv 1) .z) [.nat (uv 1)] fun h => ?_
      obtain ⟨b, hb⟩ := h _ List.mem_cons_self
      exact ⟨0, b, rfl, hb, by simp [OpenUnivTerm.ground, UnivTerm.num]⟩
    · refine by_body (.mul (.s (uv 0)) (uv 1) (uv 2)) [.mul (uv 0) (uv 1) (uv 3), .add (uv 3) (uv 1) (uv 2)] fun h => ?_
      obtain ⟨a, b, ha, hb, hq⟩ := h _ List.mem_cons_self
      obtain ⟨q', b', hq', hb', hz⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hqb : q' = a * b := UnivTerm.num_injective (hq'.symm.trans hq); subst q'
      have hbb : b' = b := UnivTerm.num_injective (hb'.symm.trans hb); subst b'
      exact ⟨a + 1, b, congrArg UnivTerm.s ha, hb, by simpa [Nat.succ_mul] using hz⟩
    · refine by_body (.pairRel (uv 0) (uv 1) (uv 2))
        [.lt (uv 0) (uv 1), .mul (uv 1) (uv 1) (uv 3), .add (uv 3) (uv 0) (uv 2)] fun h => ?_
      obtain ⟨a, b, ha, hb, hlt⟩ := h _ List.mem_cons_self
      obtain ⟨b1, b2, hb1, hb2, hsq⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨sq', a', hsq', ha', hp⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have : b1 = b := UnivTerm.num_injective (hb1.symm.trans hb); subst b1
      have : b2 = b := UnivTerm.num_injective (hb2.symm.trans hb); subst b2
      have : sq' = b * b := UnivTerm.num_injective (hsq'.symm.trans hsq); subst sq'
      have : a' = a := UnivTerm.num_injective (ha'.symm.trans ha); subst a'
      exact ⟨a, b, ha, hb, by simp [Nat.pair, hlt, hp]⟩
    · refine by_body (.pairRel (uv 0) (uv 1) (uv 2))
        [.le (uv 1) (uv 0), .mul (uv 0) (uv 0) (uv 3), .add (uv 3) (uv 0) (uv 4), .add (uv 4) (uv 1) (uv 2)] fun h => ?_
      obtain ⟨b, a, hb, ha, hle⟩ := h _ List.mem_cons_self
      obtain ⟨a1, a2, ha1, ha2, hsq⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨sq', a3, hsq', ha3, hs1⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨s1', b1, hs1', hb1, hp⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have : a1 = a := UnivTerm.num_injective (ha1.symm.trans ha); subst a1
      have : a2 = a := UnivTerm.num_injective (ha2.symm.trans ha); subst a2
      have : sq' = a * a := UnivTerm.num_injective (hsq'.symm.trans hsq); subst sq'
      have : a3 = a := UnivTerm.num_injective (ha3.symm.trans ha); subst a3
      have : s1' = a * a + a := UnivTerm.num_injective (hs1'.symm.trans hs1); subst s1'
      have : b1 = b := UnivTerm.num_injective (hb1.symm.trans hb); subst b1
      have hnotlt : ¬ a < b := Nat.not_lt.mpr hle
      exact ⟨a, b, ha, hb, by simp [Nat.pair, hnotlt, hp]⟩
    · refine by_body (.evalAt (.s (uv 0)) .czero (uv 1) .z) [.le (uv 1) (uv 0)] fun h => ?_
      obtain ⟨x, k, hx, hk, hle⟩ := h _ List.mem_cons_self
      refine ⟨k + 1, .zero, x, 0, congrArg UnivTerm.s hk, rfl, hx, rfl, ?_⟩
      simp [Nat.Partrec.Code.evaln, hle]
    · refine by_body (.evalAt (.s (uv 0)) .csucc (uv 1) (.s (uv 1))) [.le (uv 1) (uv 0)] fun h => ?_
      obtain ⟨x, k, hx, hk, hle⟩ := h _ List.mem_cons_self
      refine ⟨k + 1, .succ, x, x + 1, congrArg UnivTerm.s hk, rfl, hx, congrArg UnivTerm.s hx, ?_⟩
      simp [Nat.Partrec.Code.evaln, hle]
    · refine by_body (.evalAt (.s (uv 0)) .cleft (uv 1) (uv 2))
        [.le (uv 1) (uv 0), .pairRel (uv 2) (uv 3) (uv 1)] fun h => ?_
      obtain ⟨n, k, hn, hk, hle⟩ := h _ List.mem_cons_self
      obtain ⟨a, b, ha, _, hp⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have : n = Nat.pair a b := UnivTerm.num_injective (hn.symm.trans hp); subst n
      refine ⟨k + 1, .left, Nat.pair a b, a, congrArg UnivTerm.s hk, rfl, hn, ha, ?_⟩
      simp [Nat.Partrec.Code.evaln, hle, Nat.unpair_pair]
    · refine by_body (.evalAt (.s (uv 0)) .cright (uv 1) (uv 3))
        [.le (uv 1) (uv 0), .pairRel (uv 2) (uv 3) (uv 1)] fun h => ?_
      obtain ⟨n, k, hn, hk, hle⟩ := h _ List.mem_cons_self
      obtain ⟨a, b, _, hb, hp⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have : n = Nat.pair a b := UnivTerm.num_injective (hn.symm.trans hp); subst n
      refine ⟨k + 1, .right, Nat.pair a b, b, congrArg UnivTerm.s hk, rfl, hn, hb, ?_⟩
      simp [Nat.Partrec.Code.evaln, hle, Nat.unpair_pair]
    · refine by_body (.evalAt (.s (uv 0)) (.cpair (uv 1) (uv 2)) (uv 3) (uv 4))
        [.le (uv 3) (uv 0), .evalAt (.s (uv 0)) (uv 1) (uv 3) (uv 5),
         .evalAt (.s (uv 0)) (uv 2) (uv 3) (uv 6), .pairRel (uv 5) (uv 6) (uv 4)] fun h => ?_
      obtain ⟨n, k, hn, hk, hle⟩ := h _ List.mem_cons_self
      obtain ⟨k1, cf, n1, v1, hk1, hcf, hn1, hv1, hev1⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨k2, cg, n2, v2, hk2, hcg, hn2, hv2, hev2⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨v1', v2', hv1', hv2', hp⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have : k1 = k + 1 := UnivTerm.num_injective (hk1.symm.trans (congrArg UnivTerm.s hk)); subst k1
      have : k2 = k + 1 := UnivTerm.num_injective (hk2.symm.trans (congrArg UnivTerm.s hk)); subst k2
      have : n1 = n := UnivTerm.num_injective (hn1.symm.trans hn); subst n1
      have : n2 = n := UnivTerm.num_injective (hn2.symm.trans hn); subst n2
      have : v1' = v1 := UnivTerm.num_injective (hv1'.symm.trans hv1); subst v1'
      have : v2' = v2 := UnivTerm.num_injective (hv2'.symm.trans hv2); subst v2'
      refine ⟨k + 1, .pair cf cg, n, Nat.pair v1 v2, congrArg UnivTerm.s hk,
        congrArg₂ UnivTerm.cpair hcf hcg, hn, hp, ?_⟩
      simp only [Nat.Partrec.Code.evaln, Option.mem_def] at hev1 hev2 ⊢
      simp [hle, hev1, hev2]
    · refine by_body (.evalAt (.s (uv 0)) (.ccomp (uv 1) (uv 2)) (uv 3) (uv 4))
        [.le (uv 3) (uv 0), .evalAt (.s (uv 0)) (uv 2) (uv 3) (uv 5),
         .evalAt (.s (uv 0)) (uv 1) (uv 5) (uv 4)] fun h => ?_
      obtain ⟨n, k, hn, hk, hle⟩ := h _ List.mem_cons_self
      obtain ⟨k2, cg, n2, m, hk2, hcg, hn2, hm, hev2⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨k1, cf, m1, v, hk1, hcf, hm1, hv, hev1⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have : k1 = k + 1 := UnivTerm.num_injective (hk1.symm.trans (congrArg UnivTerm.s hk)); subst k1
      have : k2 = k + 1 := UnivTerm.num_injective (hk2.symm.trans (congrArg UnivTerm.s hk)); subst k2
      have : n2 = n := UnivTerm.num_injective (hn2.symm.trans hn); subst n2
      have : m1 = m := UnivTerm.num_injective (hm1.symm.trans hm); subst m1
      refine ⟨k + 1, .comp cf cg, n, v, congrArg UnivTerm.s hk,
        congrArg₂ UnivTerm.ccomp hcf hcg, hn, hv, ?_⟩
      simp only [Nat.Partrec.Code.evaln, Option.mem_def] at hev1 hev2 ⊢
      simp [hle, hev2, hev1]
    · -- 27. prec base (now guarded by isCode cg!)
      refine by_body (.evalAt (.s (uv 0)) (.cprec (uv 1) (uv 2)) (uv 3) (uv 4))
        [.le (uv 3) (uv 0), .isCode (uv 2), .pairRel (uv 5) .z (uv 3), .evalAt (.s (uv 0)) (uv 1) (uv 5) (uv 4)] fun h => ?_
      obtain ⟨p, k, hp, hk, hle⟩ := h _ List.mem_cons_self
      obtain ⟨cg, hcg⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨a, z0, ha, hz0, hp2⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨k1, cf, a1, v, hk1, hcf, ha1, hv, hev1⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have : z0 = 0 := UnivTerm.num_injective hz0.symm; subst z0
      have : p = Nat.pair a 0 := UnivTerm.num_injective (hp.symm.trans hp2); subst p
      have : k1 = k + 1 := UnivTerm.num_injective (hk1.symm.trans (congrArg UnivTerm.s hk)); subst k1
      have : a1 = a := UnivTerm.num_injective (ha1.symm.trans ha); subst a1
      refine ⟨k + 1, .prec cf cg, Nat.pair a 0, v, congrArg UnivTerm.s hk,
        congrArg₂ UnivTerm.cprec hcf hcg, hp, hv, ?_⟩
      simp only [Nat.Partrec.Code.evaln, Option.mem_def] at hev1 ⊢
      simp [hle, Nat.unpaired, Nat.unpair_pair, hev1]
    · -- 28. prec step
      refine by_body (.evalAt (.s (uv 0)) (.cprec (uv 1) (uv 2)) (uv 3) (uv 4))
        [.le (uv 3) (uv 0), .pairRel (uv 5) (.s (uv 6)) (uv 3), .pairRel (uv 5) (uv 6) (uv 7),
         .evalAt (uv 0) (.cprec (uv 1) (uv 2)) (uv 7) (uv 8), .pairRel (uv 6) (uv 8) (uv 9),
         .pairRel (uv 5) (uv 9) (uv 10), .evalAt (.s (uv 0)) (uv 2) (uv 10) (uv 4)] fun h => ?_
      obtain ⟨p, k, hp, hk, hle⟩ := h _ List.mem_cons_self
      obtain ⟨a, sy, ha, hsy, hp2⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨a1, y, ha1, hy, hp1⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨k0, cprec0, p1', i, hk0, hcprec0, hp1', hi, hev_rec⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      obtain ⟨y1, i1, hy1, hi1, hp2'⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      obtain ⟨a2, p2'', ha2, hp2'', hp3⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      obtain ⟨k1, cg, p3', v, hk1, hcg, hp3', hv, hev_g⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      have : a1 = a := UnivTerm.num_injective (ha1.symm.trans ha); subst a1
      have : sy = y + 1 := UnivTerm.num_injective (hsy.symm.trans (congrArg UnivTerm.s hy)); subst sy
      have : p = Nat.pair a (y + 1) := UnivTerm.num_injective (hp.symm.trans hp2); subst p
      have : k0 = k := UnivTerm.num_injective (hk0.symm.trans hk); subst k0
      have : p1' = Nat.pair a y := UnivTerm.num_injective (hp1'.symm.trans hp1); subst p1'
      have : y1 = y := UnivTerm.num_injective (hy1.symm.trans hy); subst y1
      have : i1 = i := UnivTerm.num_injective (hi1.symm.trans hi); subst i1
      have : a2 = a := UnivTerm.num_injective (ha2.symm.trans ha); subst a2
      have : p2'' = Nat.pair y i := UnivTerm.num_injective (hp2''.symm.trans hp2'); subst p2''
      have : k1 = k + 1 := UnivTerm.num_injective (hk1.symm.trans (congrArg UnivTerm.s hk)); subst k1
      have : p3' = Nat.pair a (Nat.pair y i) := UnivTerm.num_injective (hp3'.symm.trans hp3); subst p3'
      cases cprec0 with
      | prec cf0 cg0 =>
          have hpairC := UnivTerm.cprec.inj hcprec0
          have hcg_eq : cg = cg0 := UnivTerm.ofCode_injective (hcg.symm.trans hpairC.2)
          subst cg
          refine ⟨k + 1, .prec cf0 cg0, Nat.pair a (y + 1), v, congrArg UnivTerm.s hk,
            hcprec0, hp, hv, ?_⟩
          simp only [Nat.Partrec.Code.evaln, Option.mem_def] at hev_rec hev_g ⊢
          simp [hle, Nat.unpaired, Nat.unpair_pair, hev_rec, hev_g]
      | zero | succ | left | right | pair _ _ | comp _ _ | rfind' _ =>
          simp [OpenUnivTerm.ground, UnivTerm.ofCode] at hcprec0
    · -- 29. rfind' hit
      refine by_body (.evalAt (.s (uv 0)) (.crfind (uv 1)) (uv 2) (uv 4))
        [.le (uv 2) (uv 0), .pairRel (uv 3) (uv 4) (uv 2), .evalAt (.s (uv 0)) (uv 1) (uv 2) .z] fun h => ?_
      obtain ⟨p, k, hp, hk, hle⟩ := h _ List.mem_cons_self
      obtain ⟨a, m, ha, hm, hp2⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨k1, cf, p1, z0, hk1, hcf, hp1, hz0, hev1⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have : p = Nat.pair a m := UnivTerm.num_injective (hp.symm.trans hp2); subst p
      have : k1 = k + 1 := UnivTerm.num_injective (hk1.symm.trans (congrArg UnivTerm.s hk)); subst k1
      have : p1 = Nat.pair a m := UnivTerm.num_injective (hp1.symm.trans hp); subst p1
      have : z0 = 0 := UnivTerm.num_injective hz0.symm; subst z0
      refine ⟨k + 1, .rfind' cf, Nat.pair a m, m, congrArg UnivTerm.s hk,
        congrArg UnivTerm.crfind hcf, hp, hm, ?_⟩
      simp only [Nat.Partrec.Code.evaln, Option.mem_def] at hev1 ⊢
      simp [hle, Nat.unpaired, Nat.unpair_pair, hev1]
    · -- 30. rfind' miss
      refine by_body (.evalAt (.s (uv 0)) (.crfind (uv 1)) (uv 2) (uv 5))
        [.le (uv 2) (uv 0), .pairRel (uv 3) (uv 4) (uv 2),
         .evalAt (.s (uv 0)) (uv 1) (uv 2) (.s (uv 6)),
         .pairRel (uv 3) (.s (uv 4)) (uv 7),
         .evalAt (uv 0) (.crfind (uv 1)) (uv 7) (uv 5)] fun h => ?_
      obtain ⟨p, k, hp, hk, hle⟩ := h _ List.mem_cons_self
      obtain ⟨a, m, ha, hm, hp2⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨k1, cf, p1, sx, hk1, hcf, hp1, hsx, hev1⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨a1, sm, ha1, hsm, hp'⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      obtain ⟨k0, crf, p'1, r, hk0, hcrf, hp'1, hr, hev2⟩ :=
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have : p = Nat.pair a m := UnivTerm.num_injective (hp.symm.trans hp2); subst p
      have : k1 = k + 1 := UnivTerm.num_injective (hk1.symm.trans (congrArg UnivTerm.s hk)); subst k1
      have : p1 = Nat.pair a m := UnivTerm.num_injective (hp1.symm.trans hp); subst p1
      have : a1 = a := UnivTerm.num_injective (ha1.symm.trans ha); subst a1
      have : sm = m + 1 := UnivTerm.num_injective (hsm.symm.trans (congrArg UnivTerm.s hm)); subst sm
      have : k0 = k := UnivTerm.num_injective (hk0.symm.trans hk); subst k0
      have : p'1 = Nat.pair a (m + 1) := UnivTerm.num_injective (hp'1.symm.trans hp'); subst p'1
      have hsx_pos : sx ≠ 0 := by
        intro h0; subst h0; cases hsx
      cases crf with
      | rfind' cf0 =>
          have hcf_eq : cf = cf0 := UnivTerm.ofCode_injective (hcf.symm.trans (UnivTerm.crfind.inj hcrf))
          subst cf
          refine ⟨k + 1, .rfind' cf0, Nat.pair a m, r, congrArg UnivTerm.s hk,
            hcrf, hp, hr, ?_⟩
          simp only [Nat.Partrec.Code.evaln, Option.mem_def] at hev1 hev2 ⊢
          simp [hle, Nat.unpaired, Nat.unpair_pair, hev1, hsx_pos, hev2]
      | zero | succ | left | right | pair _ _ | comp _ _ | prec _ _ =>
          simp [OpenUnivTerm.ground, UnivTerm.ofCode] at hcrf
  · -- 31. haltsCode
    refine by_body (.haltsCode (uv 1) (uv 2)) [.evalAt (uv 0) (uv 1) (uv 2) (uv 3)] fun h => ?_
    obtain ⟨k, code, x, y, _, hc, hx, _, hev⟩ := h _ List.mem_cons_self
    exact ⟨hw, code, x, hc, hx, Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hev⟩⟩

/-- Helper to derive an atom inside `univCandidate withHalts` from any clause in `univSourceClauses`! -/
private theorem univCandidate_step {withHalts : Bool}
    (head : OpenUnivAtom) (body : List OpenUnivAtom)
    (hmem : posL head :: body.map negL ∈ univSourceClauses withHalts)
    (γ : Fin 11 → UnivTerm)
    (hbody : ∀ B ∈ body, B.ground γ ∈ univCandidate withHalts) :
    head.ground γ ∈ univCandidate withHalts := by
  have hmod := (@ordResCandidate_models_and_least UnivAtom univAtomLPOOrder univAtomLPO_wf _
    (univGndClauses_strictlyHeadMaximalHorn withHalts)).1
  have hC : groundUnivClause γ (posL head :: body.map negL) ∈ univGndClauses withHalts :=
    ⟨posL head :: body.map negL, hmem, γ, rfl⟩
  obtain ⟨L, hL, hholds⟩ := hmod _ hC
  have hLraw := List.mem_dedup.mp hL
  simp only [List.map_cons, List.map_map, List.mem_cons, List.mem_map] at hLraw
  rcases hLraw with rfl | ⟨B, hB, rfl⟩
  · exact hholds
  · exact absurd (hbody B hB) hholds

/-- Completeness direction (`univIntended ⊆ univCandidate`): every true intended atom is derived! -/
private theorem univIntended_subset_univCandidate (withHalts : Bool) :
    univIntended withHalts ⊆ univCandidate withHalts := by
  have step_mem : ∀ s, s ∈ univSourceClauses false → s ∈ univSourceClauses withHalts := by
    intro s hs
    cases withHalts
    · exact hs
    · exact List.mem_append_left _ hs
  have evaln_guard : ∀ {k n : ℕ} {o : Option ℕ} {v : ℕ},
      v ∈ (do guard (n ≤ k); o) → n ≤ k ∧ v ∈ o := by
    intro k n o v h
    simp only [Option.mem_def, bind, Option.bind_eq_some_iff, guard, pure] at h
    rcases h with ⟨u, hu, ho⟩
    by_cases hle : n ≤ k
    · exact ⟨hle, ho⟩
    · simp [hle] at hu
  have hnat : ∀ n, UnivAtom.nat (.num n) ∈ univCandidate withHalts := by
    intro n
    induction n with
    | zero =>
        exact univCandidate_step (.nat .z) [] (step_mem _ (by simp [univSourceClauses])) (fun _ => .z)
          (fun _ h => by cases h)
    | succ n ih =>
        exact univCandidate_step (.nat (.s (uv 0))) [.nat (uv 0)]
          (step_mem _ (by simp [univSourceClauses])) (fun _ => .num n)
          (fun B hB => by simp at hB; subst hB; exact ih)
  have hisCode : ∀ c : Nat.Partrec.Code, UnivAtom.isCode (.ofCode c) ∈ univCandidate withHalts := by
    intro c
    induction c with
    | zero =>
        exact univCandidate_step (.isCode .czero) [] (step_mem _ (by simp [univSourceClauses])) (fun _ => .z)
          (fun _ h => by cases h)
    | succ =>
        exact univCandidate_step (.isCode .csucc) [] (step_mem _ (by simp [univSourceClauses])) (fun _ => .z)
          (fun _ h => by cases h)
    | left =>
        exact univCandidate_step (.isCode .cleft) [] (step_mem _ (by simp [univSourceClauses])) (fun _ => .z)
          (fun _ h => by cases h)
    | right =>
        exact univCandidate_step (.isCode .cright) [] (step_mem _ (by simp [univSourceClauses])) (fun _ => .z)
          (fun _ h => by cases h)
    | rfind' f ih =>
        exact univCandidate_step (.isCode (.crfind (uv 0))) [.isCode (uv 0)]
          (step_mem _ (by simp [univSourceClauses])) (fun _ => .ofCode f)
          (fun B hB => by simp at hB; subst hB; exact ih)
    | pair f g ihf ihg =>
        exact univCandidate_step (.isCode (.cpair (uv 0) (uv 1))) [.isCode (uv 0), .isCode (uv 1)]
          (step_mem _ (by simp [univSourceClauses]))
          (fun i => if i = 0 then .ofCode f else .ofCode g) (fun B hB => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl <;> simp [OpenUnivAtom.ground, OpenUnivTerm.ground, ihf, ihg])
    | comp f g ihf ihg =>
        exact univCandidate_step (.isCode (.ccomp (uv 0) (uv 1))) [.isCode (uv 0), .isCode (uv 1)]
          (step_mem _ (by simp [univSourceClauses]))
          (fun i => if i = 0 then .ofCode f else .ofCode g) (fun B hB => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl <;> simp [OpenUnivAtom.ground, OpenUnivTerm.ground, ihf, ihg])
    | prec f g ihf ihg =>
        exact univCandidate_step (.isCode (.cprec (uv 0) (uv 1))) [.isCode (uv 0), .isCode (uv 1)]
          (step_mem _ (by simp [univSourceClauses]))
          (fun i => if i = 0 then .ofCode f else .ofCode g) (fun B hB => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl <;> simp [OpenUnivAtom.ground, OpenUnivTerm.ground, ihf, ihg])
  have hle : ∀ a b, a ≤ b → UnivAtom.le (.num a) (.num b) ∈ univCandidate withHalts := by
    intro a
    induction a with
    | zero =>
        intro b _
        exact univCandidate_step (.le .z (uv 1)) [.nat (uv 1)]
          (step_mem _ (by simp [univSourceClauses])) (fun _ => .num b)
          (fun B hB => by simp at hB; subst hB; exact hnat b)
    | succ a ih =>
        intro b hab
        cases b with
        | zero => omega
        | succ b =>
            exact univCandidate_step (.le (.s (uv 0)) (.s (uv 1))) [.le (uv 0) (uv 1)]
              (step_mem _ (by simp [univSourceClauses]))
              (fun i => if i = 0 then .num a else .num b) (fun B hB => by
                simp at hB; subst hB; exact ih b (Nat.le_of_succ_le_succ hab))
  have hlt : ∀ a b, a < b → UnivAtom.lt (.num a) (.num b) ∈ univCandidate withHalts := by
    intro a
    induction a with
    | zero =>
        intro b hab
        cases b with
        | zero => omega
        | succ b =>
            exact univCandidate_step (.lt .z (.s (uv 1))) [.nat (uv 1)]
              (step_mem _ (by simp [univSourceClauses])) (fun _ => .num b)
              (fun B hB => by simp at hB; subst hB; exact hnat b)
    | succ a ih =>
        intro b hab
        cases b with
        | zero => omega
        | succ b =>
            exact univCandidate_step (.lt (.s (uv 0)) (.s (uv 1))) [.lt (uv 0) (uv 1)]
              (step_mem _ (by simp [univSourceClauses]))
              (fun i => if i = 0 then .num a else .num b) (fun B hB => by
                simp at hB; subst hB; exact ih b (Nat.lt_of_succ_lt_succ hab))
  have hadd : ∀ a b, UnivAtom.add (.num a) (.num b) (.num (a + b)) ∈ univCandidate withHalts := by
    intro a
    induction a with
    | zero =>
        intro b
        simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, UnivTerm.num] using
          univCandidate_step (.add .z (uv 1) (uv 1)) [.nat (uv 1)]
            (step_mem _ (by simp [univSourceClauses])) (fun _ => .num b)
            (fun B hB => by simp at hB; subst hB; exact hnat b)
    | succ a ih =>
        intro b
        have hstep := univCandidate_step (.add (.s (uv 0)) (uv 1) (.s (uv 2))) [.add (uv 0) (uv 1) (uv 2)]
          (step_mem _ (by simp [univSourceClauses]))
          (fun i => if i = 0 then .num a else if i = 1 then .num b else .num (a + b))
          (fun B hB => by simp at hB; subst hB; exact ih b)
        simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, UnivTerm.num, Nat.succ_add] using hstep
  have hmul : ∀ a b, UnivAtom.mul (.num a) (.num b) (.num (a * b)) ∈ univCandidate withHalts := by
    intro a
    induction a with
    | zero =>
        intro b
        simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, UnivTerm.num] using
          univCandidate_step (.mul .z (uv 1) .z) [.nat (uv 1)]
            (step_mem _ (by simp [univSourceClauses])) (fun _ => .num b)
            (fun B hB => by simp at hB; subst hB; exact hnat b)
    | succ a ih =>
        intro b
        have hstep := univCandidate_step (.mul (.s (uv 0)) (uv 1) (uv 2))
          [.mul (uv 0) (uv 1) (uv 3), .add (uv 3) (uv 1) (uv 2)]
          (step_mem _ (by simp [univSourceClauses]))
          (fun i => match i.val with
            | 0 => .num a | 1 => .num b | 2 => .num (a * b + b) | _ => .num (a * b))
          (fun B hB => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl
            · exact ih b
            · exact hadd (a * b) b)
        simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, UnivTerm.num, Nat.succ_mul] using hstep
  have hpair : ∀ a b, UnivAtom.pairRel (.num a) (.num b) (.num (Nat.pair a b)) ∈ univCandidate withHalts := by
    intro a b
    by_cases hab : a < b
    · have hstep := univCandidate_step (.pairRel (uv 0) (uv 1) (uv 2))
        [.lt (uv 0) (uv 1), .mul (uv 1) (uv 1) (uv 3), .add (uv 3) (uv 0) (uv 2)]
        (step_mem _ (by simp [univSourceClauses]))
        (fun i => match i.val with
          | 0 => .num a | 1 => .num b | 2 => .num (b * b + a) | _ => .num (b * b))
        (fun B hB => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with rfl | rfl | rfl
          · exact hlt a b hab
          · exact hmul b b
          · exact hadd (b * b) a)
      simpa [Nat.pair, hab, OpenUnivAtom.ground, OpenUnivTerm.ground] using hstep
    · have hba : b ≤ a := Nat.not_lt.mp hab
      have hstep := univCandidate_step (.pairRel (uv 0) (uv 1) (uv 2))
        [.le (uv 1) (uv 0), .mul (uv 0) (uv 0) (uv 3), .add (uv 3) (uv 0) (uv 4), .add (uv 4) (uv 1) (uv 2)]
        (step_mem _ (by simp [univSourceClauses]))
        (fun i => match i.val with
          | 0 => .num a | 1 => .num b | 2 => .num (a * a + a + b)
          | 3 => .num (a * a) | _ => .num (a * a + a))
        (fun B hB => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with rfl | rfl | rfl | rfl
          · exact hle b a hba
          · exact hmul a a
          · exact hadd (a * a) a
          · exact hadd (a * a + a) b)
      simpa [Nat.pair, hab, OpenUnivAtom.ground, OpenUnivTerm.ground] using hstep
  have heval : ∀ (k : ℕ) (c : Nat.Partrec.Code) (n v : ℕ),
      v ∈ Nat.Partrec.Code.evaln k c n →
      UnivAtom.evalAt (.num k) (.ofCode c) (.num n) (.num v) ∈ univCandidate withHalts := by
    intro k
    induction k with
    | zero => intro c n v h; simp [Nat.Partrec.Code.evaln] at h
    | succ k ihk =>
        intro c
        induction c with
        | zero =>
            intro n v h
            rw [Nat.Partrec.Code.evaln] at h
            obtain ⟨hle_nk, hv⟩ := evaln_guard (k := k) (n := n) h
            simp only [Option.mem_def, pure, Option.some.injEq] at hv
            subst hv
            exact univCandidate_step (.evalAt (.s (uv 0)) .czero (uv 1) .z) [.le (uv 1) (uv 0)]
              (step_mem _ (by simp [univSourceClauses]))
              (fun i => if i = 0 then .num k else .num n)
              (fun B hB => by simp at hB; subst hB; exact hle n k hle_nk)
        | succ =>
            intro n v h
            rw [Nat.Partrec.Code.evaln] at h
            obtain ⟨hle_nk, hv⟩ := evaln_guard (k := k) (n := n) h
            simp only [Option.mem_def, pure, Option.some.injEq] at hv
            subst hv
            exact univCandidate_step (.evalAt (.s (uv 0)) .csucc (uv 1) (.s (uv 1))) [.le (uv 1) (uv 0)]
              (step_mem _ (by simp [univSourceClauses]))
              (fun i => if i = 0 then .num k else .num n)
              (fun B hB => by simp at hB; subst hB; exact hle n k hle_nk)
        | left =>
            intro n v h
            rw [Nat.Partrec.Code.evaln] at h
            obtain ⟨hle_nk, hv⟩ := evaln_guard (k := k) (n := n) h
            simp only [Option.mem_def, pure, Option.some.injEq] at hv
            subst hv
            have hp : Nat.pair n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
            exact univCandidate_step (.evalAt (.s (uv 0)) .cleft (uv 1) (uv 2))
              [.le (uv 1) (uv 0), .pairRel (uv 2) (uv 3) (uv 1)]
              (step_mem _ (by simp [univSourceClauses]))
              (fun i => match i.val with
                | 0 => .num k | 1 => .num n | 2 => .num n.unpair.1 | _ => .num n.unpair.2)
              (fun B hB => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl
                · exact hle n k hle_nk
                · simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, hp] using hpair n.unpair.1 n.unpair.2)
        | right =>
            intro n v h
            rw [Nat.Partrec.Code.evaln] at h
            obtain ⟨hle_nk, hv⟩ := evaln_guard (k := k) (n := n) h
            simp only [Option.mem_def, pure, Option.some.injEq] at hv
            subst hv
            have hp : Nat.pair n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
            exact univCandidate_step (.evalAt (.s (uv 0)) .cright (uv 1) (uv 3))
              [.le (uv 1) (uv 0), .pairRel (uv 2) (uv 3) (uv 1)]
              (step_mem _ (by simp [univSourceClauses]))
              (fun i => match i.val with
                | 0 => .num k | 1 => .num n | 2 => .num n.unpair.1 | _ => .num n.unpair.2)
              (fun B hB => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl
                · exact hle n k hle_nk
                · simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, hp] using hpair n.unpair.1 n.unpair.2)
        | pair cf cg ihf ihg =>
            intro n v h
            rw [Nat.Partrec.Code.evaln] at h
            obtain ⟨hle_nk, hv⟩ := evaln_guard (k := k) (n := n) h
            simp only [Option.mem_def, Seq.seq, Functor.map,
              Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
            obtain ⟨_, ⟨v1, hv1, rfl⟩, v2, hv2, rfl⟩ := hv
            exact univCandidate_step (.evalAt (.s (uv 0)) (.cpair (uv 1) (uv 2)) (uv 3) (uv 4))
              [.le (uv 3) (uv 0), .evalAt (.s (uv 0)) (uv 1) (uv 3) (uv 5),
               .evalAt (.s (uv 0)) (uv 2) (uv 3) (uv 6), .pairRel (uv 5) (uv 6) (uv 4)]
              (step_mem _ (by simp [univSourceClauses]))
              (fun i => match i.val with
                | 0 => .num k | 1 => .ofCode cf | 2 => .ofCode cg | 3 => .num n
                | 4 => .num (Nat.pair v1 v2) | 5 => .num v1 | _ => .num v2)
              (fun B hB => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl | rfl | rfl
                · exact hle n k hle_nk
                · exact ihf n v1 hv1
                · exact ihg n v2 hv2
                · exact hpair v1 v2)
        | comp cf cg ihf ihg =>
            intro n v h
            rw [Nat.Partrec.Code.evaln] at h
            obtain ⟨hle_nk, hv⟩ := evaln_guard (k := k) (n := n) h
            simp only [Option.mem_def, bind, Option.bind_eq_some_iff] at hv
            obtain ⟨m, hm, hv⟩ := hv
            exact univCandidate_step (.evalAt (.s (uv 0)) (.ccomp (uv 1) (uv 2)) (uv 3) (uv 4))
              [.le (uv 3) (uv 0), .evalAt (.s (uv 0)) (uv 2) (uv 3) (uv 5),
               .evalAt (.s (uv 0)) (uv 1) (uv 5) (uv 4)]
              (step_mem _ (by simp [univSourceClauses]))
              (fun i => match i.val with
                | 0 => .num k | 1 => .ofCode cf | 2 => .ofCode cg | 3 => .num n
                | 4 => .num v | _ => .num m)
              (fun B hB => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl | rfl
                · exact hle n k hle_nk
                · exact ihg n m hm
                · exact ihf m v hv)
        | prec cf cg ihf ihg =>
            intro n v h
            rw [Nat.Partrec.Code.evaln] at h
            obtain ⟨hle_nk, hbody⟩ := evaln_guard (k := k) (n := n) h
            simp only [Nat.unpaired] at hbody
            have hpair_n : Nat.pair n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
            cases hu2 : n.unpair.2 with
            | zero =>
                rw [hu2] at hbody hpair_n
                exact univCandidate_step (.evalAt (.s (uv 0)) (.cprec (uv 1) (uv 2)) (uv 3) (uv 4))
                  [.le (uv 3) (uv 0), .isCode (uv 2), .pairRel (uv 5) .z (uv 3),
                   .evalAt (.s (uv 0)) (uv 1) (uv 5) (uv 4)]
                  (step_mem _ (by simp [univSourceClauses]))
                  (fun i => match i.val with
                    | 0 => .num k | 1 => .ofCode cf | 2 => .ofCode cg | 3 => .num n
                    | 4 => .num v | _ => .num n.unpair.1)
                  (fun B hB => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                    rcases hB with rfl | rfl | rfl | rfl
                    · exact hle n k hle_nk
                    · exact hisCode cg
                    · simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, UnivTerm.num, hpair_n] using
                        hpair n.unpair.1 0
                    · exact ihf n.unpair.1 v hbody)
            | succ y =>
                rw [hu2] at hbody hpair_n
                simp only [Option.mem_def, bind, Option.bind_eq_some_iff] at hbody
                obtain ⟨i, hi, hv⟩ := hbody
                exact univCandidate_step (.evalAt (.s (uv 0)) (.cprec (uv 1) (uv 2)) (uv 3) (uv 4))
                  [.le (uv 3) (uv 0), .pairRel (uv 5) (.s (uv 6)) (uv 3), .pairRel (uv 5) (uv 6) (uv 7),
                   .evalAt (uv 0) (.cprec (uv 1) (uv 2)) (uv 7) (uv 8), .pairRel (uv 6) (uv 8) (uv 9),
                   .pairRel (uv 5) (uv 9) (uv 10), .evalAt (.s (uv 0)) (uv 2) (uv 10) (uv 4)]
                  (step_mem _ (by simp [univSourceClauses]))
                  (fun idx => match idx.val with
                    | 0 => .num k | 1 => .ofCode cf | 2 => .ofCode cg | 3 => .num n
                    | 4 => .num v | 5 => .num n.unpair.1 | 6 => .num y
                    | 7 => .num (Nat.pair n.unpair.1 y) | 8 => .num i
                    | 9 => .num (Nat.pair y i) | _ => .num (Nat.pair n.unpair.1 (Nat.pair y i)))
                  (fun B hB => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact hle n k hle_nk
                    · simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, UnivTerm.num, hpair_n] using
                        hpair n.unpair.1 (y + 1)
                    · exact hpair n.unpair.1 y
                    · exact ihk (.prec cf cg) (Nat.pair n.unpair.1 y) i hi
                    · exact hpair y i
                    · exact hpair n.unpair.1 (Nat.pair y i)
                    · exact ihg (Nat.pair n.unpair.1 (Nat.pair y i)) v hv)
        | rfind' cf ihf =>
            intro n v h
            rw [Nat.Partrec.Code.evaln] at h
            obtain ⟨hle_nk, hbody⟩ := evaln_guard (k := k) (n := n) h
            simp only [Option.mem_def, Nat.unpaired, bind, Option.bind_eq_some_iff] at hbody
            obtain ⟨x, hx, hcond⟩ := hbody
            have hpair_n : Nat.pair n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
            cases x with
            | zero =>
                simp only [↓reduceIte, pure, Option.some.injEq] at hcond
                subst hcond
                exact univCandidate_step (.evalAt (.s (uv 0)) (.crfind (uv 1)) (uv 2) (uv 4))
                  [.le (uv 2) (uv 0), .pairRel (uv 3) (uv 4) (uv 2), .evalAt (.s (uv 0)) (uv 1) (uv 2) .z]
                  (step_mem _ (by simp [univSourceClauses]))
                  (fun idx => match idx.val with
                    | 0 => .num k | 1 => .ofCode cf | 2 => .num n
                    | 3 => .num n.unpair.1 | _ => .num n.unpair.2)
                  (fun B hB => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                    rcases hB with rfl | rfl | rfl
                    · exact hle n k hle_nk
                    · simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, hpair_n] using
                        hpair n.unpair.1 n.unpair.2
                    · simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, UnivTerm.num, hpair_n] using
                        ihf (Nat.pair n.unpair.1 n.unpair.2) 0 hx)
            | succ x' =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcond
                exact univCandidate_step (.evalAt (.s (uv 0)) (.crfind (uv 1)) (uv 2) (uv 5))
                  [.le (uv 2) (uv 0), .pairRel (uv 3) (uv 4) (uv 2),
                   .evalAt (.s (uv 0)) (uv 1) (uv 2) (.s (uv 6)),
                   .pairRel (uv 3) (.s (uv 4)) (uv 7),
                   .evalAt (uv 0) (.crfind (uv 1)) (uv 7) (uv 5)]
                  (step_mem _ (by simp [univSourceClauses]))
                  (fun idx => match idx.val with
                    | 0 => .num k | 1 => .ofCode cf | 2 => .num n
                    | 3 => .num n.unpair.1 | 4 => .num n.unpair.2 | 5 => .num v
                    | 6 => .num x' | _ => .num (Nat.pair n.unpair.1 (n.unpair.2 + 1)))
                  (fun B hB => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                    rcases hB with rfl | rfl | rfl | rfl | rfl
                    · exact hle n k hle_nk
                    · simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, hpair_n] using
                        hpair n.unpair.1 n.unpair.2
                    · simpa [OpenUnivAtom.ground, OpenUnivTerm.ground, UnivTerm.num, hpair_n] using
                        ihf (Nat.pair n.unpair.1 n.unpair.2) (x' + 1) hx
                    · exact hpair n.unpair.1 (n.unpair.2 + 1)
                    · exact ihk (.rfind' cf) (Nat.pair n.unpair.1 (n.unpair.2 + 1)) v hcond)
  intro A hA
  cases A with
  | nat x => obtain ⟨n, rfl⟩ := hA; exact hnat n
  | isCode c => obtain ⟨code, rfl⟩ := hA; exact hisCode code
  | le x y => obtain ⟨a, b, rfl, rfl, hab⟩ := hA; exact hle a b hab
  | lt x y => obtain ⟨a, b, rfl, rfl, hab⟩ := hA; exact hlt a b hab
  | add x y w => obtain ⟨a, b, rfl, rfl, rfl⟩ := hA; exact hadd a b
  | mul x y w => obtain ⟨a, b, rfl, rfl, rfl⟩ := hA; exact hmul a b
  | pairRel a b p => obtain ⟨x, y, rfl, rfl, rfl⟩ := hA; exact hpair x y
  | evalAt t c n v =>
      obtain ⟨k, code, x, y, rfl, rfl, rfl, rfl, hev⟩ := hA
      exact heval k code x y hev
  | haltsCode c n =>
      obtain ⟨hw, code, x, rfl, rfl, hdom⟩ := hA
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      have hmemH : posL (.haltsCode (uv 1) (uv 2)) :: [OpenUnivAtom.evalAt (uv 0) (uv 1) (uv 2) (uv 3)].map negL ∈
          univSourceClauses withHalts := by simp [univSourceClauses, hw]
      exact univCandidate_step (.haltsCode (uv 1) (uv 2)) [.evalAt (uv 0) (uv 1) (uv 2) (uv 3)]
        hmemH
        (fun idx => match idx.val with
          | 0 => .num k | 1 => .ofCode code | 2 => .num x | _ => .num y)
        (fun B hB => by simp at hB; subst hB; exact heval k code x y hk)

/-- **Exact Candidate-Model Identity (`univCandidate_eq_univIntended`)**:
    For our ONE fixed finite LPO-saturated 30/31-clause theory, the Bachmair–Ganzinger
    canonical candidate model equals `univIntended withHalts` on **EVERY** ground atom
    (well-formed AND alien)! -/
theorem univCandidate_eq_univIntended (withHalts : Bool) :
    univCandidate withHalts = univIntended withHalts := by
  have hleast := (@ordResCandidate_models_and_least UnivAtom univAtomLPOOrder univAtomLPO_wf _
    (univGndClauses_strictlyHeadMaximalHorn withHalts)).2
  exact Set.Subset.antisymm (hleast _ (univIntended_models withHalts)) (univIntended_subset_univCandidate withHalts)

/-! ### 3D. Exact Computability & Degree Theorems (Step-Only vs. Existential vs. Positive vs. Signed) -/

/-- Exact total Boolean decider for every ground atom of the step-only theory `univCandidate false`. -/
def decideUnivStepAtom : UnivAtom → Bool
  | .nat x => x.toNat?.isSome
  | .isCode c => c.toCode?.isSome
  | .le x y => match x.toNat?, y.toNat? with | some a, some b => decide (a ≤ b) | _, _ => false
  | .lt x y => match x.toNat?, y.toNat? with | some a, some b => decide (a < b) | _, _ => false
  | .add x y w => match x.toNat?, y.toNat?, w.toNat? with | some a, some b, some c => decide (c = a + b) | _, _, _ => false
  | .mul x y w => match x.toNat?, y.toNat?, w.toNat? with | some a, some b, some c => decide (c = a * b) | _, _, _ => false
  | .pairRel a b p => match a.toNat?, b.toNat?, p.toNat? with | some x, some y, some w => decide (w = Nat.pair x y) | _, _, _ => false
  | .evalAt t c n v =>
      match t.toNat?, c.toCode?, n.toNat?, v.toNat? with
      | some k, some code, some x, some y => decide (Nat.Partrec.Code.evaln k code x = some y)
      | _, _, _, _ => false
  | .haltsCode _ _ => false

theorem decideUnivStepAtom_iff (A : UnivAtom) :
    decideUnivStepAtom A = true ↔ A ∈ univCandidate false := by
  rw [univCandidate_eq_univIntended]
  cases A with
  | nat x =>
      change x.toNat?.isSome = true ↔ ∃ n, x = .num n
      simp only [Option.isSome_iff_exists, UnivTerm.toNat?_eq_some_iff]
  | isCode c =>
      change c.toCode?.isSome = true ↔ ∃ code, c = .ofCode code
      simp only [Option.isSome_iff_exists, UnivTerm.toCode?_eq_some_iff]
  | le x y =>
      change (match x.toNat?, y.toNat? with | some a, some b => decide (a ≤ b) | _, _ => false) = true ↔
        ∃ a b, x = .num a ∧ y = .num b ∧ a ≤ b
      cases hx : x.toNat? <;> cases hy : y.toNat?
      · simp; intro a ha; rw [ha, UnivTerm.toNat?_num] at hx; cases hx
      · simp; intro a ha; rw [ha, UnivTerm.toNat?_num] at hx; cases hx
      · simp; intro a _ b hb; rw [hb, UnivTerm.toNat?_num] at hy; cases hy
      · rename_i a b
        have hxa := UnivTerm.toNat?_eq_some_iff.mp hx
        have hyb := UnivTerm.toNat?_eq_some_iff.mp hy
        subst hxa; subst hyb
        simp only [decide_eq_true_eq]
        constructor
        · intro h; exact ⟨a, b, rfl, rfl, h⟩
        · rintro ⟨a', b', ha', hb', h⟩
          rw [UnivTerm.num_injective ha', UnivTerm.num_injective hb']; exact h
  | lt x y =>
      change (match x.toNat?, y.toNat? with | some a, some b => decide (a < b) | _, _ => false) = true ↔
        ∃ a b, x = .num a ∧ y = .num b ∧ a < b
      cases hx : x.toNat? <;> cases hy : y.toNat?
      · simp; intro a ha; rw [ha, UnivTerm.toNat?_num] at hx; cases hx
      · simp; intro a ha; rw [ha, UnivTerm.toNat?_num] at hx; cases hx
      · simp; intro a _ b hb; rw [hb, UnivTerm.toNat?_num] at hy; cases hy
      · rename_i a b
        have hxa := UnivTerm.toNat?_eq_some_iff.mp hx
        have hyb := UnivTerm.toNat?_eq_some_iff.mp hy
        subst hxa; subst hyb
        simp only [decide_eq_true_eq]
        constructor
        · intro h; exact ⟨a, b, rfl, rfl, h⟩
        · rintro ⟨a', b', ha', hb', h⟩
          rw [UnivTerm.num_injective ha', UnivTerm.num_injective hb']; exact h
  | add x y w =>
      change (match x.toNat?, y.toNat?, w.toNat? with | some a, some b, some c => decide (c = a + b) | _, _, _ => false) = true ↔
        ∃ a b, x = .num a ∧ y = .num b ∧ w = .num (a + b)
      cases hx : x.toNat? with
      | none => simp; intro a ha; rw [ha, UnivTerm.toNat?_num] at hx; cases hx
      | some a =>
          cases hy : y.toNat? with
          | none => simp; intro _ _ b hb; rw [hb, UnivTerm.toNat?_num] at hy; cases hy
          | some b =>
              cases hz : w.toNat? with
              | none => simp; intro _ _ _ _ hw; rw [hw, UnivTerm.toNat?_num] at hz; cases hz
              | some c =>
                  have hxa := UnivTerm.toNat?_eq_some_iff.mp hx
                  have hyb := UnivTerm.toNat?_eq_some_iff.mp hy
                  have hwc := UnivTerm.toNat?_eq_some_iff.mp hz
                  subst hxa; subst hyb; subst hwc
                  simp only [decide_eq_true_eq]
                  constructor
                  · rintro rfl; exact ⟨a, b, rfl, rfl, rfl⟩
                  · rintro ⟨a', b', ha', hb', hc'⟩
                    rw [UnivTerm.num_injective ha', UnivTerm.num_injective hb']
                    exact UnivTerm.num_injective hc'
  | mul x y w =>
      change (match x.toNat?, y.toNat?, w.toNat? with | some a, some b, some c => decide (c = a * b) | _, _, _ => false) = true ↔
        ∃ a b, x = .num a ∧ y = .num b ∧ w = .num (a * b)
      cases hx : x.toNat? with
      | none => simp; intro a ha; rw [ha, UnivTerm.toNat?_num] at hx; cases hx
      | some a =>
          cases hy : y.toNat? with
          | none => simp; intro _ _ b hb; rw [hb, UnivTerm.toNat?_num] at hy; cases hy
          | some b =>
              cases hz : w.toNat? with
              | none => simp; intro _ _ _ _ hw; rw [hw, UnivTerm.toNat?_num] at hz; cases hz
              | some c =>
                  have hxa := UnivTerm.toNat?_eq_some_iff.mp hx
                  have hyb := UnivTerm.toNat?_eq_some_iff.mp hy
                  have hwc := UnivTerm.toNat?_eq_some_iff.mp hz
                  subst hxa; subst hyb; subst hwc
                  simp only [decide_eq_true_eq]
                  constructor
                  · rintro rfl; exact ⟨a, b, rfl, rfl, rfl⟩
                  · rintro ⟨a', b', ha', hb', hc'⟩
                    rw [UnivTerm.num_injective ha', UnivTerm.num_injective hb']
                    exact UnivTerm.num_injective hc'
  | pairRel a b p =>
      change (match a.toNat?, b.toNat?, p.toNat? with | some x, some y, some w => decide (w = Nat.pair x y) | _, _, _ => false) = true ↔
        ∃ x y, a = .num x ∧ b = .num y ∧ p = .num (Nat.pair x y)
      cases hx : a.toNat? with
      | none => simp; intro x hx'; rw [hx', UnivTerm.toNat?_num] at hx; cases hx
      | some x =>
          cases hy : b.toNat? with
          | none => simp; intro _ _ y hy'; rw [hy', UnivTerm.toNat?_num] at hy; cases hy
          | some y =>
              cases hz : p.toNat? with
              | none => simp; intro _ _ _ _ hz'; rw [hz', UnivTerm.toNat?_num] at hz; cases hz
              | some w =>
                  have hax := UnivTerm.toNat?_eq_some_iff.mp hx
                  have hby := UnivTerm.toNat?_eq_some_iff.mp hy
                  have hpw := UnivTerm.toNat?_eq_some_iff.mp hz
                  subst hax; subst hby; subst hpw
                  simp only [decide_eq_true_eq]
                  constructor
                  · rintro rfl; exact ⟨x, y, rfl, rfl, rfl⟩
                  · rintro ⟨x', y', hx', hy', hz'⟩
                    rw [UnivTerm.num_injective hx', UnivTerm.num_injective hy']
                    exact UnivTerm.num_injective hz'
  | evalAt t c n v =>
      change (match t.toNat?, c.toCode?, n.toNat?, v.toNat? with
        | some k, some code, some x, some y => decide (Nat.Partrec.Code.evaln k code x = some y)
        | _, _, _, _ => false) = true ↔
        ∃ k code x y, t = .num k ∧ c = .ofCode code ∧ n = .num x ∧ v = .num y ∧
          y ∈ Nat.Partrec.Code.evaln k code x
      cases ht : t.toNat? with
      | none => simp; intro k hk; rw [hk, UnivTerm.toNat?_num] at ht; cases ht
      | some k =>
          cases hc : c.toCode? with
          | none => simp; intro _ _ code hc'; rw [hc', UnivTerm.toCode?_ofCode] at hc; cases hc
          | some code =>
              cases hn : n.toNat? with
              | none => simp; intro _ _ _ _ x hn'; rw [hn', UnivTerm.toNat?_num] at hn; cases hn
              | some x =>
                  cases hv : v.toNat? with
                  | none => simp; intro _ _ _ _ _ _ y hv'; rw [hv', UnivTerm.toNat?_num] at hv; cases hv
                  | some y =>
                      have htk := UnivTerm.toNat?_eq_some_iff.mp ht
                      have hcc := UnivTerm.toCode?_eq_some_iff.mp hc
                      have hnx := UnivTerm.toNat?_eq_some_iff.mp hn
                      have hvy := UnivTerm.toNat?_eq_some_iff.mp hv
                      subst htk; subst hcc; subst hnx; subst hvy
                      simp only [decide_eq_true_eq, Option.mem_def]
                      constructor
                      · intro h; exact ⟨k, code, x, y, rfl, rfl, rfl, rfl, h⟩
                      · rintro ⟨k', code', x', y', hk', hc', hx', hy', h⟩
                        rw [UnivTerm.num_injective hk', UnivTerm.ofCode_injective hc',
                            UnivTerm.num_injective hx', UnivTerm.num_injective hy']
                        exact h
  | haltsCode c n =>
      simp [decideUnivStepAtom, univIntended]

/-- Computability of `UnivTerm.num` (computable numeral embedding). -/
theorem computable_univTerm_num : Computable UnivTerm.num := by
  have heq : (fun n => Encodable.encode (UnivTerm.num n)) =
      fun n => Nat.rec (motive := fun _ => ℕ) 0 (fun _ acc => 5 * acc + 5) n := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
        change encodeUnivTerm (.s (.num n)) = 5 * Nat.rec (motive := fun _ => ℕ) 0 (fun _ acc => 5 * acc + 5) n + 5
        simp [encodeUnivTerm, ← ih, Encodable.encode]
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 5 * acc + 5) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.snd) (Primrec.const 5)
  have hprim : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun _ acc => 5 * acc + 5) n) :=
    Primrec.nat_rec₁ 0 hstep
  exact (Primrec.encode_iff.mp (heq ▸ hprim)).to_comp

/-- **Computable `toNat?` and `toCode?` via strong recursion on Gödel codes**:
    Both decoders strictly decrease `encodeUnivTerm` on recursive calls (`q = (n-5)/5 < n`)! -/
private def toNatCodeNat : ℕ → Option ℕ
  | 0 => some 0
  | 1 | 2 | 3 | 4 => none
  | m + 5 =>
      if m % 5 = 0 then (toNatCodeNat (m / 5)).map Nat.succ else none
termination_by n => n

private theorem toNatCodeNat_eq (t : UnivTerm) :
    toNatCodeNat (encodeUnivTerm t) = t.toNat? := by
  induction t with
  | z | czero | csucc | cleft | cright => simp [encodeUnivTerm, toNatCodeNat, UnivTerm.toNat?]
  | s t ih =>
      have h : encodeUnivTerm (.s t) = 5 * encodeUnivTerm t + 5 := rfl
      rw [h]; unfold toNatCodeNat
      have hmod : (5 * encodeUnivTerm t) % 5 = 0 := by omega
      have hdiv : (5 * encodeUnivTerm t) / 5 = encodeUnivTerm t := by omega
      simp [hmod, hdiv, ih, UnivTerm.toNat?]
  | crfind c _ =>
      have h : encodeUnivTerm (.crfind c) = (5 * encodeUnivTerm c + 1) + 5 := by dsimp [encodeUnivTerm]
      rw [h]; unfold toNatCodeNat
      simp [UnivTerm.toNat?]
  | cpair c₁ c₂ _ _ =>
      have h : encodeUnivTerm (.cpair c₁ c₂) = (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 2) + 5 := by
        dsimp [encodeUnivTerm]
      rw [h]; unfold toNatCodeNat
      simp [UnivTerm.toNat?]
  | ccomp c₁ c₂ _ _ =>
      have h : encodeUnivTerm (.ccomp c₁ c₂) = (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 3) + 5 := by
        dsimp [encodeUnivTerm]
      rw [h]; unfold toNatCodeNat
      simp [UnivTerm.toNat?]
  | cprec c₁ c₂ _ _ =>
      have h : encodeUnivTerm (.cprec c₁ c₂) = (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 4) + 5 := by
        dsimp [encodeUnivTerm]
      rw [h]; unfold toNatCodeNat
      simp [UnivTerm.toNat?]

/-- Helper: primitive recursive strong course-of-values recursion on `ℕ` using
    a list-of-values accumulator `[f 0, ..., f (n - 1)]`! -/
theorem primrec_strong_rec {α : Type*} [Primcodable α]
    (step : ℕ → List α → α) (hstep : Primrec₂ step)
    (f : ℕ → α)
    (hf : ∀ n, f n = step n ((List.range n).map f)) :
    Primrec f := by
  let tbl : ℕ → List α := fun n => (List.range n).map f
  have htbl_step : ∀ n, tbl (n + 1) = tbl n ++ [step n (tbl n)] := by
    intro n
    simp only [tbl, List.range_succ, List.map_append, List.map_singleton, hf n]
  have htbl_prim : Primrec tbl := by
    have heq : tbl = Nat.rec (motive := fun _ => List α) [] (fun k acc => acc ++ [step k acc]) := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih => simp [htbl_step, ih]
    rw [heq]
    refine Primrec.nat_rec₁ [] ?_
    exact Primrec.list_append.comp Primrec.snd
      (Primrec.list_cons.comp (hstep.comp Primrec.fst Primrec.snd) (Primrec.const []))
  have hf_eq : f = fun n => step n (tbl n) := funext hf
  rw [hf_eq]
  exact hstep.comp Primrec.id htbl_prim

/-- `UnivTerm.toNat?` is primitive recursive! -/
theorem primrec_toNat : Primrec UnivTerm.toNat? := by
  have hnat_prim : Primrec toNatCodeNat := by
    let step : ℕ → List (Option ℕ) → Option ℕ := fun n acc =>
      match n with
      | 0 => some 0
      | 1 | 2 | 3 | 4 => none
      | m + 5 => if m % 5 = 0 then (acc[m / 5]?.join).map Nat.succ else none
    have hstep : Primrec₂ step := by
      have h0 : PrimrecPred (fun p : ℕ × List (Option ℕ) => p.1 = 0) :=
        Primrec.eq.comp Primrec.fst (Primrec.const 0)
      have hge5 : PrimrecPred (fun p : ℕ × List (Option ℕ) => 5 ≤ p.1) :=
        Primrec.nat_le.comp (Primrec.const 5) Primrec.fst
      have hmod0 : PrimrecPred (fun p : ℕ × List (Option ℕ) => (p.1 - 5) % 5 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 5)) (Primrec.const 5))
          (Primrec.const 0)
      have hget : Primrec (fun p : ℕ × List (Option ℕ) =>
          (p.2[(p.1 - 5) / 5]?.join).map Nat.succ) := by
        have hidx : Primrec (fun p : ℕ × List (Option ℕ) => (p.1 - 5) / 5) :=
          Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 5)) (Primrec.const 5)
        have hlk : Primrec (fun p : ℕ × List (Option ℕ) => p.2[(p.1 - 5) / 5]?) :=
          Primrec.list_getElem?.comp Primrec.snd hidx
        have hjoin : Primrec (fun o : Option (Option ℕ) => o.join) :=
          Primrec.of_eq (Primrec.option_casesOn Primrec.id (Primrec.const none) Primrec₂.right)
            fun o => by cases o <;> rfl
        have hmap : Primrec (fun o : Option ℕ => o.map Nat.succ) :=
          Primrec.of_eq (Primrec.option_casesOn Primrec.id (Primrec.const none)
            (Primrec₂.curry.mpr (Primrec.option_some.comp (Primrec.succ.comp Primrec.snd))))
            fun o => by cases o <;> rfl
        exact hmap.comp (hjoin.comp hlk)
      have heq : (fun p : ℕ × List (Option ℕ) => step p.1 p.2) =
          fun p => if p.1 = 0 then some 0
                   else if 5 ≤ p.1 then
                     if (p.1 - 5) % 5 = 0 then (p.2[(p.1 - 5) / 5]?.join).map Nat.succ else none
                   else none := by
        funext ⟨n, acc⟩
        match n with
        | 0 | 1 | 2 | 3 | 4 => simp [step]
        | m + 5 => simp [step]
      show Primrec (fun p : ℕ × List (Option ℕ) => step p.1 p.2)
      rw [heq]
      exact Primrec.ite h0 (Primrec.const (some 0))
        (Primrec.ite hge5 (Primrec.ite hmod0 hget (Primrec.const none)) (Primrec.const none))
    refine primrec_strong_rec step hstep toNatCodeNat fun n => ?_
    match n with
    | 0 | 1 | 2 | 3 | 4 => simp [step, toNatCodeNat]
    | m + 5 =>
        have hq : m / 5 < m + 5 := by omega
        simp only [step, toNatCodeNat, List.getElem?_map, List.getElem?_range hq, Option.map_some, Option.join_some]
  have heq : UnivTerm.toNat? = fun t => toNatCodeNat (Encodable.encode t) := funext fun t => (toNatCodeNat_eq t).symm
  rw [heq]
  exact hnat_prim.comp Primrec.encode

/-- `UnivTerm.toCode?` is primitive recursive (same strong-recursion table on `encodeUnivTerm`)! -/
private def toCodeNat : ℕ → Option Nat.Partrec.Code
  | 0 => none
  | 1 => some .zero
  | 2 => some .succ
  | 3 => some .left
  | 4 => some .right
  | m + 5 =>
      match m % 5 with
      | 1 => (toCodeNat (m / 5)).map .rfind'
      | 2 => (toCodeNat (m / 5).unpair.1).bind fun f => (toCodeNat (m / 5).unpair.2).map fun g => .pair f g
      | 3 => (toCodeNat (m / 5).unpair.1).bind fun f => (toCodeNat (m / 5).unpair.2).map fun g => .comp f g
      | 4 => (toCodeNat (m / 5).unpair.1).bind fun f => (toCodeNat (m / 5).unpair.2).map fun g => .prec f g
      | _ => none
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals
    have h1 := Nat.unpair_left_le (m / 5)
    have h2 := Nat.unpair_right_le (m / 5)
    omega

private theorem toCodeNat_eq (t : UnivTerm) :
    toCodeNat (encodeUnivTerm t) = t.toCode? := by
  induction t with
  | z | czero | csucc | cleft | cright => simp [encodeUnivTerm, toCodeNat, UnivTerm.toCode?]
  | s t _ =>
      have h : encodeUnivTerm (.s t) = 5 * encodeUnivTerm t + 5 := rfl
      rw [h]; unfold toCodeNat
      have hmod : (5 * encodeUnivTerm t) % 5 = 0 := by omega
      simp [hmod, UnivTerm.toCode?]
  | crfind c ih =>
      have h : encodeUnivTerm (.crfind c) = (5 * encodeUnivTerm c + 1) + 5 := by dsimp [encodeUnivTerm]
      rw [h]; unfold toCodeNat
      have hmod : (5 * encodeUnivTerm c + 1) % 5 = 1 := by omega
      have hdiv : (5 * encodeUnivTerm c + 1) / 5 = encodeUnivTerm c := by omega
      simp [hmod, hdiv, ih, UnivTerm.toCode?]
  | cpair c₁ c₂ ih1 ih2 =>
      have h : encodeUnivTerm (.cpair c₁ c₂) = (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 2) + 5 := by
        dsimp [encodeUnivTerm]
      rw [h]; unfold toCodeNat
      have hmod : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 2) % 5 = 2 := by omega
      have hdiv : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 2) / 5 =
          Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) := by omega
      simp [hmod, hdiv, Nat.unpair_pair, ih1, ih2, UnivTerm.toCode?]
  | ccomp c₁ c₂ ih1 ih2 =>
      have h : encodeUnivTerm (.ccomp c₁ c₂) = (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 3) + 5 := by
        dsimp [encodeUnivTerm]
      rw [h]; unfold toCodeNat
      have hmod : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 3) % 5 = 3 := by omega
      have hdiv : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 3) / 5 =
          Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) := by omega
      simp [hmod, hdiv, Nat.unpair_pair, ih1, ih2, UnivTerm.toCode?]
  | cprec c₁ c₂ ih1 ih2 =>
      have h : encodeUnivTerm (.cprec c₁ c₂) = (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 4) + 5 := by
        dsimp [encodeUnivTerm]
      rw [h]; unfold toCodeNat
      have hmod : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 4) % 5 = 4 := by omega
      have hdiv : (5 * Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) + 4) / 5 =
          Nat.pair (encodeUnivTerm c₁) (encodeUnivTerm c₂) := by omega
      simp [hmod, hdiv, Nat.unpair_pair, ih1, ih2, UnivTerm.toCode?]

theorem primrec_toCode : Primrec UnivTerm.toCode? := by
  have hcode_prim : Primrec toCodeNat := by
    let getOpt : List (Option Nat.Partrec.Code) → ℕ → Option Nat.Partrec.Code :=
      fun acc idx => acc[idx]?.join
    have hjoinC : Primrec (fun o : Option (Option Nat.Partrec.Code) => o.join) :=
      Primrec.of_eq (Primrec.option_casesOn Primrec.id (Primrec.const none) Primrec₂.right)
        fun o => by cases o <;> rfl
    have hgetOpt : Primrec₂ getOpt := hjoinC.comp Primrec.list_getElem?
    let mkBin : (Nat.Partrec.Code → Nat.Partrec.Code → Nat.Partrec.Code) →
        Option Nat.Partrec.Code → Option Nat.Partrec.Code → Option Nat.Partrec.Code :=
      fun ctor o1 o2 => o1.bind fun f => o2.map fun g => ctor f g
    have hmkBin : ∀ (ctor : Nat.Partrec.Code → Nat.Partrec.Code → Nat.Partrec.Code),
        Primrec₂ ctor → Primrec₂ (mkBin ctor) := by
      intro ctor hctor
      refine Primrec.of_eq
        (Primrec.option_casesOn Primrec.fst (Primrec.const none)
          (Primrec₂.curry.mpr (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const none)
            (Primrec₂.curry.mpr (Primrec.option_some.comp
              (hctor.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))) ?_
      rintro ⟨o1, o2⟩; cases o1 <;> cases o2 <;> rfl
    let step : ℕ → List (Option Nat.Partrec.Code) → Option Nat.Partrec.Code := fun n acc =>
      if n = 1 then some .zero
      else if n = 2 then some .succ
      else if n = 3 then some .left
      else if n = 4 then some .right
      else if 5 ≤ n then
        let m := n - 5
        let q := m / 5
        if m % 5 = 1 then (getOpt acc q).map Nat.Partrec.Code.rfind'
        else if m % 5 = 2 then mkBin .pair (getOpt acc q.unpair.1) (getOpt acc q.unpair.2)
        else if m % 5 = 3 then mkBin .comp (getOpt acc q.unpair.1) (getOpt acc q.unpair.2)
        else if m % 5 = 4 then mkBin .prec (getOpt acc q.unpair.1) (getOpt acc q.unpair.2)
        else none
      else none
    have hstep : Primrec₂ step := by
      have hm : Primrec (fun p : ℕ × List (Option Nat.Partrec.Code) => p.1 - 5) :=
        Primrec.nat_sub.comp Primrec.fst (Primrec.const 5)
      have hq : Primrec (fun p : ℕ × List (Option Nat.Partrec.Code) => (p.1 - 5) / 5) :=
        Primrec.nat_div.comp hm (Primrec.const 5)
      have hq1 : Primrec (fun p : ℕ × List (Option Nat.Partrec.Code) => ((p.1 - 5) / 5).unpair.1) :=
        Primrec.fst.comp (Primrec.unpair.comp hq)
      have hq2 : Primrec (fun p : ℕ × List (Option Nat.Partrec.Code) => ((p.1 - 5) / 5).unpair.2) :=
        Primrec.snd.comp (Primrec.unpair.comp hq)
      have hgq := hgetOpt.comp Primrec.snd hq
      have hg1 := hgetOpt.comp Primrec.snd hq1
      have hg2 := hgetOpt.comp Primrec.snd hq2
      have hmapRf : Primrec (fun o : Option Nat.Partrec.Code => o.map Nat.Partrec.Code.rfind') :=
        Primrec.of_eq (Primrec.option_casesOn Primrec.id (Primrec.const none)
          (Primrec₂.curry.mpr (Primrec.option_some.comp (Nat.Partrec.Code.primrec_rfind'.comp Primrec.snd))))
          fun o => by cases o <;> rfl
      have hrf : Primrec (fun p : ℕ × List (Option Nat.Partrec.Code) => (getOpt p.2 ((p.1 - 5) / 5)).map Nat.Partrec.Code.rfind') :=
        hmapRf.comp hgq
      have hp2 := (hmkBin .pair Nat.Partrec.Code.primrec₂_pair).comp hg1 hg2
      have hc3 := (hmkBin .comp Nat.Partrec.Code.primrec₂_comp).comp hg1 hg2
      have hpr4 := (hmkBin .prec Nat.Partrec.Code.primrec₂_prec).comp hg1 hg2
      have hmod : Primrec (fun p : ℕ × List (Option Nat.Partrec.Code) => (p.1 - 5) % 5) :=
        Primrec.nat_mod.comp hm (Primrec.const 5)
      show Primrec (fun p : ℕ × List (Option Nat.Partrec.Code) => step p.1 p.2)
      exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1)) (Primrec.const (some Nat.Partrec.Code.zero))
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 2)) (Primrec.const (some Nat.Partrec.Code.succ))
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 3)) (Primrec.const (some Nat.Partrec.Code.left))
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 4)) (Primrec.const (some Nat.Partrec.Code.right))
        (Primrec.ite (Primrec.nat_le.comp (Primrec.const 5) Primrec.fst)
          (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1)) hrf
          (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 2)) hp2
          (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 3)) hc3
          (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 4)) hpr4 (Primrec.const none)))))
          (Primrec.const none)))))
    refine primrec_strong_rec step hstep toCodeNat fun n => ?_
    match n with
    | 0 | 1 | 2 | 3 | 4 => simp [step, toCodeNat]
    | m + 5 =>
        have hq : m / 5 < m + 5 := by omega
        have h1 : (m / 5).unpair.1 < m + 5 := lt_of_le_of_lt (Nat.unpair_left_le _) hq
        have h2 : (m / 5).unpair.2 < m + 5 := lt_of_le_of_lt (Nat.unpair_right_le _) hq
        have hmod : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
        rcases hmod with hm | hm | hm | hm | hm <;>
          simp [step, toCodeNat, getOpt, mkBin, hm, hq, h1, h2]
  have heq : UnivTerm.toCode? = fun t => toCodeNat (Encodable.encode t) := funext fun t => (toCodeNat_eq t).symm
  rw [heq]
  exact hcode_prim.comp Primrec.encode

/-- `UnivTerm.ofCode` is primitive recursive (strong recursion on `Nat.Partrec.Code.encodeCode`)! -/
theorem primrec_ofCode : Primrec UnivTerm.ofCode := by
  let fNat : ℕ → ℕ := fun n => encodeUnivTerm (UnivTerm.ofCode (Nat.Partrec.Code.ofNatCode n))
  have hfNat : Primrec fNat := by
    let step : ℕ → List ℕ → ℕ := fun n acc =>
      if n = 0 then 1
      else if n = 1 then 2
      else if n = 2 then 3
      else if n = 3 then 4
      else
        let m := n - 4
        let q := (m / 2) / 2
        let b1 := m % 2
        let b2 := (m / 2) % 2
        if b1 = 0 then
          if b2 = 0 then 5 * Nat.pair (acc.getD q.unpair.1 0) (acc.getD q.unpair.2 0) + 7
          else 5 * Nat.pair (acc.getD q.unpair.1 0) (acc.getD q.unpair.2 0) + 8
        else
          if b2 = 0 then 5 * Nat.pair (acc.getD q.unpair.1 0) (acc.getD q.unpair.2 0) + 9
          else 5 * (acc.getD q 0) + 6
    have hgetD : Primrec₂ (fun (acc : List ℕ) (i : ℕ) => acc.getD i 0) := by
      have hopt : Primrec (fun o : Option ℕ => o.getD 0) :=
        Primrec.of_eq (Primrec.option_casesOn Primrec.id (Primrec.const 0) Primrec₂.right)
          fun o => by cases o <;> rfl
      refine Primrec.of_eq (hopt.comp Primrec.list_getElem?) ?_
      rintro ⟨l, i⟩; simp [List.getD_eq_getElem?_getD]
    have hstep : Primrec₂ step := by
      have hm : Primrec (fun p : ℕ × List ℕ => p.1 - 4) := Primrec.nat_sub.comp Primrec.fst (Primrec.const 4)
      have hm2 : Primrec (fun p : ℕ × List ℕ => (p.1 - 4) / 2) := Primrec.nat_div.comp hm (Primrec.const 2)
      have hq : Primrec (fun p : ℕ × List ℕ => ((p.1 - 4) / 2) / 2) := Primrec.nat_div.comp hm2 (Primrec.const 2)
      have hq1 : Primrec (fun p : ℕ × List ℕ => (((p.1 - 4) / 2) / 2).unpair.1) := Primrec.fst.comp (Primrec.unpair.comp hq)
      have hq2 : Primrec (fun p : ℕ × List ℕ => (((p.1 - 4) / 2) / 2).unpair.2) := Primrec.snd.comp (Primrec.unpair.comp hq)
      have hpair := Primrec₂.natPair.comp (hgetD.comp Primrec.snd hq1) (hgetD.comp Primrec.snd hq2)
      have h5p := Primrec.nat_mul.comp (Primrec.const 5) hpair
      have h5q := Primrec.nat_mul.comp (Primrec.const 5) (hgetD.comp Primrec.snd hq)
      have hb1 : PrimrecPred (fun p : ℕ × List ℕ => (p.1 - 4) % 2 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp hm (Primrec.const 2)) (Primrec.const 0)
      have hb2 : PrimrecPred (fun p : ℕ × List ℕ => ((p.1 - 4) / 2) % 2 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp hm2 (Primrec.const 2)) (Primrec.const 0)
      show Primrec (fun p : ℕ × List ℕ => step p.1 p.2)
      exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 1)
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1)) (Primrec.const 2)
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 2)) (Primrec.const 3)
        (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 3)) (Primrec.const 4)
        (Primrec.ite hb1
          (Primrec.ite hb2 (Primrec.nat_add.comp h5p (Primrec.const 7)) (Primrec.nat_add.comp h5p (Primrec.const 8)))
          (Primrec.ite hb2 (Primrec.nat_add.comp h5p (Primrec.const 9)) (Primrec.nat_add.comp h5q (Primrec.const 6)))))))
    have hbodd_iff : ∀ k : ℕ, k.bodd = false ↔ k % 2 = 0 := by
      intro k
      have hbit := Nat.bit_bodd_div2 k
      cases h : k.bodd <;> simp [h, Nat.bit_val] at hbit ⊢ <;> omega
    refine primrec_strong_rec step hstep fNat fun n => ?_
    match n with
    | 0 | 1 | 2 | 3 => simp [fNat, step, Nat.Partrec.Code.ofNatCode, UnivTerm.ofCode, encodeUnivTerm]
    | m + 4 =>
        have hq : m / 2 / 2 < m + 4 := by omega
        have h1 : (m / 2 / 2).unpair.1 < m + 4 := lt_of_le_of_lt (Nat.unpair_left_le _) hq
        have h2 : (m / 2 / 2).unpair.2 < m + 4 := lt_of_le_of_lt (Nat.unpair_right_le _) hq
        have hdiv2 : m.div2 = m / 2 := Nat.div2_val m
        have hdiv22 : m.div2.div2 = m / 2 / 2 := by rw [Nat.div2_val, Nat.div2_val]
        have hb1_iff : m.bodd = false ↔ m % 2 = 0 := hbodd_iff m
        have hb2_iff : m.div2.bodd = false ↔ (m / 2) % 2 = 0 := by rw [hdiv2]; exact hbodd_iff (m / 2)
        dsimp only [fNat, step]
        simp only [Nat.Partrec.Code.ofNatCode.eq_5, hdiv22]
        cases hmb1 : m.bodd <;> cases hmb2 : m.div2.bodd
        · have e1 : m % 2 = 0 := hb1_iff.mp hmb1
          have e2 : (m / 2) % 2 = 0 := hb2_iff.mp hmb2
          simp [e1, e2, UnivTerm.ofCode, encodeUnivTerm, List.getD_eq_getElem?_getD, h1, h2]
        · have e1 : m % 2 = 0 := hb1_iff.mp hmb1
          have e2 : (m / 2) % 2 ≠ 0 := fun h => by rw [hb2_iff.mpr h] at hmb2; cases hmb2
          simp [e1, e2, UnivTerm.ofCode, encodeUnivTerm, List.getD_eq_getElem?_getD, h1, h2]
        · have e1 : m % 2 ≠ 0 := fun h => by rw [hb1_iff.mpr h] at hmb1; cases hmb1
          have e2 : (m / 2) % 2 = 0 := hb2_iff.mp hmb2
          simp [e1, e2, UnivTerm.ofCode, encodeUnivTerm, List.getD_eq_getElem?_getD, h1, h2]
        · have e1 : m % 2 ≠ 0 := fun h => by rw [hb1_iff.mpr h] at hmb1; cases hmb1
          have e2 : (m / 2) % 2 ≠ 0 := fun h => by rw [hb2_iff.mpr h] at hmb2; cases hmb2
          simp [e1, e2, UnivTerm.ofCode, encodeUnivTerm, List.getD_eq_getElem?_getD, hq]
  refine Primrec.encode_iff.mp ?_
  have heq : (fun c : Nat.Partrec.Code => Encodable.encode (UnivTerm.ofCode c)) =
      fun c => fNat (Encodable.encode c) := by
    funext c
    have hinv : Nat.Partrec.Code.ofNatCode (Encodable.encode c) = c := by
      rw [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode]
    change encodeUnivTerm (UnivTerm.ofCode c) =
      encodeUnivTerm (UnivTerm.ofCode (Nat.Partrec.Code.ofNatCode (Encodable.encode c)))
    rw [hinv]
  rw [heq]
  exact hfNat.comp Primrec.encode

private theorem div9_mod9 (m r : ℕ) (hr : r < 9) :
    (9 * m + r) / 9 = m ∧ (9 * m + r) % 9 = r :=
  ⟨by omega, by omega⟩

/-- Primitive recursiveness of the exact total step-atom decider `decideUnivStepAtom`. -/
theorem primrec_decideUnivStepAtom : Primrec decideUnivStepAtom := by
  let dNat : ℕ → Bool := fun k =>
    let q := k / 9
    let tag := k % 9
    let u1 := ofNatUnivTerm q
    let p1 := ofNatUnivTerm q.unpair.1
    let p2 := ofNatUnivTerm q.unpair.2
    let p21 := ofNatUnivTerm q.unpair.2.unpair.1
    let p22 := ofNatUnivTerm q.unpair.2.unpair.2
    let q11 := ofNatUnivTerm q.unpair.1.unpair.1
    let q12 := ofNatUnivTerm q.unpair.1.unpair.2
    if tag = 0 then u1.toNat?.isSome
    else if tag = 1 then u1.toCode?.isSome
    else if tag = 2 then
      match p1.toNat?, p2.toNat? with | some a, some b => decide (a ≤ b) | _, _ => false
    else if tag = 3 then
      match p1.toNat?, p2.toNat? with | some a, some b => decide (a < b) | _, _ => false
    else if tag = 4 then
      match p1.toNat?, p21.toNat?, p22.toNat? with | some a, some b, some c => decide (c = a + b) | _, _, _ => false
    else if tag = 5 then
      match p1.toNat?, p21.toNat?, p22.toNat? with | some a, some b, some c => decide (c = a * b) | _, _, _ => false
    else if tag = 6 then
      match p1.toNat?, p21.toNat?, p22.toNat? with | some a, some b, some c => decide (c = Nat.pair a b) | _, _, _ => false
    else if tag = 7 then
      match q11.toNat?, q12.toCode?, p21.toNat?, p22.toNat? with
      | some t, some code, some x, some y => decide (Nat.Partrec.Code.evaln t code x = some y)
      | _, _, _, _ => false
    else false
  have hofNat : Primrec ofNatUnivTerm := Primrec.ofNat UnivTerm
  have hq : Primrec (fun k : ℕ => k / 9) := Primrec.nat_div.comp Primrec.id (Primrec.const 9)
  have htag : Primrec (fun k : ℕ => k % 9) := Primrec.nat_mod.comp Primrec.id (Primrec.const 9)
  have hu1 : Primrec (fun k : ℕ => ofNatUnivTerm (k / 9)) := hofNat.comp hq
  have hp1 : Primrec (fun k : ℕ => ofNatUnivTerm (k / 9).unpair.1) := hofNat.comp (Primrec.fst.comp (Primrec.unpair.comp hq))
  have hp2 : Primrec (fun k : ℕ => ofNatUnivTerm (k / 9).unpair.2) := hofNat.comp (Primrec.snd.comp (Primrec.unpair.comp hq))
  have hp21 : Primrec (fun k : ℕ => ofNatUnivTerm (k / 9).unpair.2.unpair.1) :=
    hofNat.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hq))))
  have hp22 : Primrec (fun k : ℕ => ofNatUnivTerm (k / 9).unpair.2.unpair.2) :=
    hofNat.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hq))))
  have hq11 : Primrec (fun k : ℕ => ofNatUnivTerm (k / 9).unpair.1.unpair.1) :=
    hofNat.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hq))))
  have hq12 : Primrec (fun k : ℕ => ofNatUnivTerm (k / 9).unpair.1.unpair.2) :=
    hofNat.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hq))))
  have opt2Bool : ∀ (P : ℕ → ℕ → Bool), Primrec₂ P →
      Primrec₂ (fun o1 o2 : Option ℕ => match o1, o2 with | some a, some b => P a b | _, _ => false) := by
    intro P hP
    refine Primrec.of_eq
      (Primrec.option_casesOn Primrec.fst (Primrec.const false)
        (Primrec₂.curry.mpr (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const false)
          (Primrec₂.curry.mpr (hP.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))) ?_
    rintro ⟨o1, o2⟩; cases o1 <;> cases o2 <;> rfl
  have opt3Bool : ∀ (P : ℕ × ℕ → ℕ → Bool), Primrec₂ P →
      Primrec (fun t : (Option ℕ × Option ℕ) × Option ℕ =>
        match t.1.1, t.1.2, t.2 with | some a, some b, some c => P (a, b) c | _, _, _ => false) := by
    intro P hP
    refine Primrec.of_eq
      (Primrec.option_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const false)
        (Primrec₂.curry.mpr (Primrec.option_casesOn (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const false)
          (Primrec₂.curry.mpr (Primrec.option_casesOn (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const false)
            (Primrec₂.curry.mpr (hP.comp
              (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
              Primrec.snd))))))) ?_
    rintro ⟨⟨o1, o2⟩, o3⟩; cases o1 <;> cases o2 <;> cases o3 <;> rfl
  have h0 : Primrec (fun k => (ofNatUnivTerm (k / 9)).toNat?.isSome) :=
    Primrec.option_isSome.comp (primrec_toNat.comp hu1)
  have h1 : Primrec (fun k => (ofNatUnivTerm (k / 9)).toCode?.isSome) :=
    Primrec.option_isSome.comp (primrec_toCode.comp hu1)
  have h2 : Primrec (fun k => match (ofNatUnivTerm (k / 9).unpair.1).toNat?, (ofNatUnivTerm (k / 9).unpair.2).toNat? with
      | some a, some b => decide (a ≤ b) | _, _ => false) :=
    (opt2Bool (fun a b => decide (a ≤ b)) (PrimrecPred.decide Primrec.nat_le)).comp
      (primrec_toNat.comp hp1) (primrec_toNat.comp hp2)
  have h3 : Primrec (fun k => match (ofNatUnivTerm (k / 9).unpair.1).toNat?, (ofNatUnivTerm (k / 9).unpair.2).toNat? with
      | some a, some b => decide (a < b) | _, _ => false) :=
    (opt2Bool (fun a b => decide (a < b)) (PrimrecPred.decide Primrec.nat_lt)).comp
      (primrec_toNat.comp hp1) (primrec_toNat.comp hp2)
  have h4 : Primrec (fun k => match (ofNatUnivTerm (k / 9).unpair.1).toNat?,
      (ofNatUnivTerm (k / 9).unpair.2.unpair.1).toNat?, (ofNatUnivTerm (k / 9).unpair.2.unpair.2).toNat? with
      | some a, some b, some c => decide (c = a + b) | _, _, _ => false) :=
    (opt3Bool (fun ab c => decide (c = ab.1 + ab.2))
      (PrimrecPred.decide (Primrec.eq.comp Primrec.snd (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))))).comp
      (Primrec.pair (Primrec.pair (primrec_toNat.comp hp1) (primrec_toNat.comp hp21)) (primrec_toNat.comp hp22))
  have h5 : Primrec (fun k => match (ofNatUnivTerm (k / 9).unpair.1).toNat?,
      (ofNatUnivTerm (k / 9).unpair.2.unpair.1).toNat?, (ofNatUnivTerm (k / 9).unpair.2.unpair.2).toNat? with
      | some a, some b, some c => decide (c = a * b) | _, _, _ => false) :=
    (opt3Bool (fun ab c => decide (c = ab.1 * ab.2))
      (PrimrecPred.decide (Primrec.eq.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))))).comp
      (Primrec.pair (Primrec.pair (primrec_toNat.comp hp1) (primrec_toNat.comp hp21)) (primrec_toNat.comp hp22))
  have h6 : Primrec (fun k => match (ofNatUnivTerm (k / 9).unpair.1).toNat?,
      (ofNatUnivTerm (k / 9).unpair.2.unpair.1).toNat?, (ofNatUnivTerm (k / 9).unpair.2.unpair.2).toNat? with
      | some a, some b, some c => decide (c = Nat.pair a b) | _, _, _ => false) :=
    (opt3Bool (fun ab c => decide (c = Nat.pair ab.1 ab.2))
      (PrimrecPred.decide (Primrec.eq.comp Primrec.snd (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))))).comp
      (Primrec.pair (Primrec.pair (primrec_toNat.comp hp1) (primrec_toNat.comp hp21)) (primrec_toNat.comp hp22))
  have h7 : Primrec (fun k => match (ofNatUnivTerm (k / 9).unpair.1.unpair.1).toNat?,
      (ofNatUnivTerm (k / 9).unpair.1.unpair.2).toCode?,
      (ofNatUnivTerm (k / 9).unpair.2.unpair.1).toNat?,
      (ofNatUnivTerm (k / 9).unpair.2.unpair.2).toNat? with
      | some t, some code, some x, some y => decide (Nat.Partrec.Code.evaln t code x = some y)
      | _, _, _, _ => false) := by
    have hev : Primrec (fun q : ((Option ℕ × Option Nat.Partrec.Code) × Option ℕ) × Option ℕ =>
        match q.1.1.1, q.1.1.2, q.1.2, q.2 with
        | some t, some code, some x, some y => decide (Nat.Partrec.Code.evaln t code x = some y)
        | _, _, _, _ => false) := by
      refine Primrec.of_eq
        (Primrec.option_casesOn (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const false)
          (Primrec₂.curry.mpr (Primrec.option_casesOn (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const false)
            (Primrec₂.curry.mpr (Primrec.option_casesOn (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const false)
              (Primrec₂.curry.mpr (Primrec.option_casesOn (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const false)
                (Primrec₂.curry.mpr (PrimrecPred.decide (Primrec.eq.comp
                  (Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair
                    (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
                      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                    (Primrec.snd.comp Primrec.fst)))
                  (Primrec.option_some.comp Primrec.snd))))))))))) ?_
      rintro ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩; cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> rfl
    exact hev.comp (Primrec.pair (Primrec.pair (Primrec.pair (primrec_toNat.comp hq11) (primrec_toCode.comp hq12))
      (primrec_toNat.comp hp21)) (primrec_toNat.comp hp22))
  have hdNat : Primrec dNat :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) h0
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) h1
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) h2
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) h3
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) h4
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) h5
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) h6
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 7)) h7 (Primrec.const false))))))))
  have heq : decideUnivStepAtom = fun A => dNat (Encodable.encode A) := by
    funext A
    cases A with
    | nat x =>
        dsimp only [dNat, decideUnivStepAtom]
        have hd : (9 * encodeUnivTerm x) / 9 = encodeUnivTerm x := by omega
        have hm : (9 * encodeUnivTerm x) % 9 = 0 := by omega
        change _ = (if (9 * encodeUnivTerm x) % 9 = 0 then (ofNatUnivTerm ((9 * encodeUnivTerm x) / 9)).toNat?.isSome else _)
        rw [hm, hd, ofNat_encodeUnivTerm]; rfl
    | isCode c =>
        have hdm := div9_mod9 (encodeUnivTerm c) 1 (by decide)
        change c.toCode?.isSome = dNat (9 * encodeUnivTerm c + 1)
        dsimp only [dNat]; rw [hdm.2, hdm.1, ofNat_encodeUnivTerm]; rfl
    | le x y =>
        have hdm := div9_mod9 (Nat.pair (encodeUnivTerm x) (encodeUnivTerm y)) 2 (by decide)
        change decideUnivStepAtom (.le x y) = dNat (9 * Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) + 2)
        dsimp only [dNat, decideUnivStepAtom]; rw [hdm.2, hdm.1, Nat.unpair_pair, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm]; rfl
    | lt x y =>
        have hdm := div9_mod9 (Nat.pair (encodeUnivTerm x) (encodeUnivTerm y)) 3 (by decide)
        change decideUnivStepAtom (.lt x y) = dNat (9 * Nat.pair (encodeUnivTerm x) (encodeUnivTerm y) + 3)
        dsimp only [dNat, decideUnivStepAtom]; rw [hdm.2, hdm.1, Nat.unpair_pair, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm]; rfl
    | add x y w =>
        have hdm := div9_mod9 (Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w))) 4 (by decide)
        change decideUnivStepAtom (.add x y w) = dNat (9 * Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) + 4)
        dsimp only [dNat, decideUnivStepAtom]
        rw [hdm.2, hdm.1, Nat.unpair_pair, Nat.unpair_pair, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm]; rfl
    | mul x y w =>
        have hdm := div9_mod9 (Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w))) 5 (by decide)
        change decideUnivStepAtom (.mul x y w) = dNat (9 * Nat.pair (encodeUnivTerm x) (Nat.pair (encodeUnivTerm y) (encodeUnivTerm w)) + 5)
        dsimp only [dNat, decideUnivStepAtom]
        rw [hdm.2, hdm.1, Nat.unpair_pair, Nat.unpair_pair, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm]; rfl
    | pairRel a b p =>
        have hdm := div9_mod9 (Nat.pair (encodeUnivTerm a) (Nat.pair (encodeUnivTerm b) (encodeUnivTerm p))) 6 (by decide)
        change decideUnivStepAtom (.pairRel a b p) = dNat (9 * Nat.pair (encodeUnivTerm a) (Nat.pair (encodeUnivTerm b) (encodeUnivTerm p)) + 6)
        dsimp only [dNat, decideUnivStepAtom]
        rw [hdm.2, hdm.1, Nat.unpair_pair, Nat.unpair_pair, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm]; rfl
    | evalAt t c n v =>
        have hdm := div9_mod9 (Nat.pair (Nat.pair (encodeUnivTerm t) (encodeUnivTerm c)) (Nat.pair (encodeUnivTerm n) (encodeUnivTerm v))) 7 (by decide)
        change decideUnivStepAtom (.evalAt t c n v) = dNat (9 * Nat.pair (Nat.pair (encodeUnivTerm t) (encodeUnivTerm c)) (Nat.pair (encodeUnivTerm n) (encodeUnivTerm v)) + 7)
        dsimp only [dNat, decideUnivStepAtom]
        rw [hdm.2, hdm.1, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair,
            ofNat_encodeUnivTerm, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm]; rfl
    | haltsCode c n =>
        have hdm := div9_mod9 (Nat.pair (encodeUnivTerm c) (encodeUnivTerm n)) 8 (by decide)
        change false = dNat (9 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 8)
        dsimp only [dNat]; rw [hdm.2]; rfl
  rw [heq]
  exact hdNat.comp Primrec.encode

/-- **Theorem B3.1 (Step-Only Ground Atomic Diagram is Computable / Decidable!)**:
    For the step-only finite LPO saturation `univSourceClauses false` (30 clauses),
    membership `A ∈ univCandidate false` is `ComputablePred` across ALL ground atoms
    (including alien terms!). -/
theorem univStep_ground_diagram_computable :
    ComputablePred (fun A : UnivAtom => A ∈ univCandidate false) := by
  have hdec_pred : ComputablePred (fun A => decideUnivStepAtom A = true) :=
    Computable.computablePred (by simpa [decide_eq_true_eq] using primrec_decideUnivStepAtom.to_comp)
  exact ComputablePred.of_eq hdec_pred fun A => decideUnivStepAtom_iff A

/-- **Two-witness version of the step query**:
    Over the step-only finite saturation `univSourceClauses false` (whose ground atomic diagram
    is decidable!), the existential block
    `Q_exists(c, n) := ∃ t v, evalAt(t, c, n, v) ∈ univCandidate false`
    is **both `REPred` (upper bound) AND many-one hard for EVERY `REPred` on `ℕ` (lower bound)**! -/
def univStepExists (p : UnivTerm × UnivTerm) : Prop :=
  ∃ t v : UnivTerm, UnivAtom.evalAt t p.1 p.2 v ∈ univCandidate false

theorem univStepExists_iff_dom (c : Nat.Partrec.Code) (n : ℕ) :
    univStepExists (.ofCode c, .num n) ↔ (c.eval n).Dom := by
  unfold univStepExists
  simp only [univCandidate_eq_univIntended, univIntended]
  constructor
  · rintro ⟨t, v, k, code, x, y, _, hc, hx, _, hev⟩
    rw [UnivTerm.ofCode_injective hc, UnivTerm.num_injective hx]
    exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hev⟩
  · intro hdom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    exact ⟨.num k, .num y, k, c, n, y, rfl, rfl, rfl, rfl, hk⟩

theorem univStepExists_re : REPred univStepExists := by
  have heq : ∀ p : UnivTerm × UnivTerm,
      univStepExists p ↔ ∃ code x, p.1 = .ofCode code ∧ p.2 = .num x ∧ (code.eval x).Dom := by
    intro ⟨c, n⟩
    unfold univStepExists
    simp only [univCandidate_eq_univIntended, univIntended]
    constructor
    · rintro ⟨t, v, k, code, x, y, _, hc, hx, _, hev⟩
      exact ⟨code, x, hc, hx, Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hev⟩⟩
    · rintro ⟨code, x, rfl, rfl, hdom⟩
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      exact ⟨.num k, .num y, k, code, x, y, rfl, rfl, rfl, rfl, hk⟩
  let f : UnivTerm × UnivTerm →. ℕ := fun p =>
    (p.1.toCode? : Part Nat.Partrec.Code).bind fun code =>
    (p.2.toNat? : Part ℕ).bind fun x => code.eval x
  have hf : Partrec f := by
    refine Partrec.bind (Computable.ofOption (primrec_toCode.to_comp.comp Computable.fst)) ?_
    refine Partrec.bind (Computable.ofOption (primrec_toNat.to_comp.comp (Computable.snd.comp Computable.fst))) ?_
    exact Nat.Partrec.Code.eval_part.comp (Computable.snd.comp Computable.fst) Computable.snd
  refine REPred.of_eq hf.dom_re fun ⟨c, n⟩ => ?_
  rw [heq]
  simp only [f]
  cases hc : c.toCode? with
  | none =>
      simp only [Part.coe_none, Part.bind_none, Part.not_none_dom, false_iff]
      rintro ⟨code, _, rfl, _⟩; rw [UnivTerm.toCode?_ofCode] at hc; cases hc
  | some code =>
      cases hn : n.toNat? with
      | none =>
          simp only [Part.coe_some, Part.coe_none, Part.bind_some, Part.bind_none, Part.not_none_dom, false_iff]
          rintro ⟨_, x, _, rfl, _⟩; rw [UnivTerm.toNat?_num] at hn; cases hn
      | some x =>
          have h1 := UnivTerm.toCode?_eq_some_iff.mp hc; subst h1
          have h2 := UnivTerm.toNat?_eq_some_iff.mp hn; subst h2
          simp only [Part.coe_some, Part.bind_some]
          constructor
          · intro hd; exact ⟨code, x, rfl, rfl, hd⟩
          · rintro ⟨code', x', hc', hx', hd⟩
            rw [UnivTerm.ofCode_injective hc', UnivTerm.num_injective hx']; exact hd

private theorem zero_output_program {P : ℕ → Prop} (hP : REPred P) :
    ∃ c : Nat.Partrec.Code, c.eval = fun n => Part.assert (P n) fun _ => Part.some 0 := by
  have hpart : Partrec (fun n : ℕ => Part.assert (P n) fun _ => Part.some ()) := hP
  have hpartN : Nat.Partrec (fun n : ℕ => Part.assert (P n) fun _ => Part.some 0) :=
    Partrec.nat_iff.mp (Partrec.of_eq (Partrec.map hpart (Computable.const 0).to₂) fun n => by
      ext y; simp [eq_comm])
  exact Nat.Partrec.Code.exists_code.mp hpartN

private theorem rePred_exists_code {P : ℕ → Prop} (hP : REPred P) :
    ∃ c : Nat.Partrec.Code, ∀ n, (c.eval n).Dom ↔ P n := by
  obtain ⟨c, hc⟩ := zero_output_program hP
  refine ⟨c, fun n => ?_⟩
  have hEq : (c.eval n).Dom ↔ (Part.assert (P n) fun _ => Part.some 0).Dom :=
    Iff.of_eq (congrArg Part.Dom (congrFun hc n))
  exact hEq.trans ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- A single quantified term suffices: ask whether this program ever
returns zero. Both the program code and input are ground parameters. -/
def univReturnsZero (p : UnivTerm × UnivTerm) : Prop :=
  ∃ t : UnivTerm, UnivAtom.evalAt t p.1 p.2 (.num 0) ∈ univCandidate false

theorem univReturnsZero_iff (c : Nat.Partrec.Code) (n : ℕ) :
    univReturnsZero (.ofCode c, .num n) ↔ 0 ∈ c.eval n := by
  simp only [univReturnsZero, univCandidate_eq_univIntended, univIntended]
  constructor
  · rintro ⟨_, k, code, x, y, _, hc, hx, hy, hit⟩
    rw [UnivTerm.ofCode_injective hc, UnivTerm.num_injective hx, UnivTerm.num_injective hy]
    exact Nat.Partrec.Code.evaln_sound hit
  · intro h
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp h
    exact ⟨.num k, k, c, n, 0, rfl, rfl, rfl, rfl, hk⟩

theorem univReturnsZero_re : REPred univReturnsZero := by
  let atom : (UnivTerm × UnivTerm) × ℕ → UnivAtom :=
    fun p => .evalAt (ofNatUnivTerm p.2) p.1.1 p.1.2 (.num 0)
  have ha : Primrec atom := by
    apply Primrec.encode_iff.mp
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 9)
      (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (Primrec.encode.comp ((Primrec.ofNat UnivTerm).comp Primrec.snd))
          (Primrec.encode.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const (encodeUnivTerm (.num 0)))))) (Primrec.const 7)
  have h := Partrec.rfind (p := fun p n => Part.some (decideUnivStepAtom (atom (p,n)))) (primrec_decideUnivStepAtom.comp ha).to_comp.partrec
  refine REPred.of_eq h.dom_re fun p => ?_
  refine (Nat.rfind_dom (p := fun n => Part.some (decideUnivStepAtom (atom (p,n))))).trans ?_
  simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, (decideUnivStepAtom_iff _).mp hn.symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨encodeUnivTerm t, Eq.symm ((decideUnivStepAtom_iff _).mpr ?_)⟩
    simpa only [atom, ofNat_encodeUnivTerm] using ht

theorem univReturnsZero_manyOneHard (P : ℕ → Prop) (hP : REPred P) :
    P ≤₀ univReturnsZero := by
  obtain ⟨c, hc⟩ := zero_output_program hP
  refine ⟨fun n => (UnivTerm.ofCode c, UnivTerm.num n),
    Computable.pair (Computable.const (UnivTerm.ofCode c)) computable_univTerm_num, fun n => ?_⟩
  rw [univReturnsZero_iff, hc]
  simp

theorem univStepExists_manyOneHard (P : ℕ → Prop) (hP : REPred P) :
    P ≤₀ univStepExists := by
  obtain ⟨c, hc⟩ := rePred_exists_code hP
  refine ⟨fun n => (UnivTerm.ofCode c, UnivTerm.num n),
    Computable.pair (Computable.const (UnivTerm.ofCode c)) computable_univTerm_num, fun n => ?_⟩
  rw [univStepExists_iff_dom, hc n]

/-- **Theorem B3.3 (Full Positive Atomic Diagram is $\Sigma^0_1$-Complete & Undecidable!)**:
    Adding the single LPO-oriented projection clause `haltsCode(c, n) ← evalAt(t, c, n, v)`
    (31 finite clauses total) makes the **positive ground atomic diagram**
    `PosUnivDiag A := A ∈ univCandidate true` BOTH `REPred` AND many-one hard for ALL `REPred`! -/
def PosUnivDiag (A : UnivAtom) : Prop :=
  A ∈ univCandidate true

private theorem posUnivDiag_non_halts_iff {A : UnivAtom}
    (hnh : match A with | .haltsCode _ _ => False | _ => True) :
    (bif decideUnivStepAtom A then Part.some () else Part.none).Dom ↔ PosUnivDiag A := by
  have hsame : A ∈ univCandidate true ↔ A ∈ univCandidate false := by
    rw [univCandidate_eq_univIntended, univCandidate_eq_univIntended]
    cases A <;> simp [univIntended] at hnh ⊢
  rw [PosUnivDiag, hsame, ← decideUnivStepAtom_iff]
  cases decideUnivStepAtom A <;> simp

theorem posUnivDiag_re : REPred PosUnivDiag := by
  let f : UnivAtom →. Unit := fun A =>
    match A with
    | .haltsCode c n =>
        (c.toCode? : Part Nat.Partrec.Code).bind fun code =>
        (n.toNat? : Part ℕ).bind fun x => (code.eval x).map fun _ => ()
    | _ => bif decideUnivStepAtom A then Part.some () else Part.none
  have hf : Partrec f := by
    let g : ℕ →. Unit := fun k =>
      bif decide (k % 9 = 8) then
        let q := k / 9
        ((ofNatUnivTerm q.unpair.1).toCode? : Part Nat.Partrec.Code).bind fun code =>
        ((ofNatUnivTerm q.unpair.2).toNat? : Part ℕ).bind fun x => (code.eval x).map fun _ => ()
      else
        bif decideUnivStepAtom (ofNatUnivAtom k) then Part.some () else Part.none
    have hofT : Computable ofNatUnivTerm := (Primrec.ofNat UnivTerm).to_comp
    have hofA : Computable ofNatUnivAtom := (Primrec.ofNat UnivAtom).to_comp
    have hbr1 : Partrec (fun k : ℕ =>
        ((ofNatUnivTerm (k / 9).unpair.1).toCode? : Part Nat.Partrec.Code).bind fun code =>
        ((ofNatUnivTerm (k / 9).unpair.2).toNat? : Part ℕ).bind fun x => (code.eval x).map fun _ => ()) := by
      have hq := Primrec.nat_div.to_comp.comp Computable.id (Computable.const 9)
      have hc := primrec_toCode.to_comp.comp (hofT.comp (Computable.fst.comp (Computable.unpair.comp hq)))
      have hn := primrec_toNat.to_comp.comp (hofT.comp (Computable.snd.comp (Computable.unpair.comp hq)))
      refine Partrec.bind (Computable.ofOption hc) ?_
      refine Partrec.bind (Computable.ofOption (hn.comp Computable.fst)) ?_
      exact Partrec.map (Nat.Partrec.Code.eval_part.comp (Computable.snd.comp Computable.fst) Computable.snd)
        (Computable.const ()).to₂
    have hbr2 : Partrec (fun k : ℕ => bif decideUnivStepAtom (ofNatUnivAtom k) then Part.some () else Part.none) :=
      Partrec.cond (primrec_decideUnivStepAtom.to_comp.comp hofA) (Computable.const ()).partrec Partrec.none
    have hg : Partrec g :=
      Partrec.cond (PrimrecPred.decide (Primrec.eq.comp
        (Primrec.nat_mod.comp Primrec.id (Primrec.const 9)) (Primrec.const 8))).to_comp
        hbr1 hbr2
    have hfg : f = fun A => g (Encodable.encode A) := by
      funext A
      have hback : ofNatUnivAtom (encodeUnivAtom A) = A := ofNat_encodeUnivAtom A
      cases A with
      | nat x =>
          have hm : encodeUnivAtom (.nat x) % 9 = 0 := by dsimp [encodeUnivAtom]; omega
          change (bif decideUnivStepAtom (.nat x) then Part.some () else Part.none) = g (encodeUnivAtom (.nat x))
          dsimp only [g]; rw [hm, hback]; rfl
      | isCode c =>
          have hm : encodeUnivAtom (.isCode c) % 9 = 1 := by dsimp [encodeUnivAtom]; omega
          change (bif decideUnivStepAtom (.isCode c) then Part.some () else Part.none) = g (encodeUnivAtom (.isCode c))
          dsimp only [g]; rw [hm, hback]; rfl
      | le x y =>
          have hm : encodeUnivAtom (.le x y) % 9 = 2 := by dsimp [encodeUnivAtom]; omega
          change (bif decideUnivStepAtom (.le x y) then Part.some () else Part.none) = g (encodeUnivAtom (.le x y))
          dsimp only [g]; rw [hm, hback]; rfl
      | lt x y =>
          have hm : encodeUnivAtom (.lt x y) % 9 = 3 := by dsimp [encodeUnivAtom]; omega
          change (bif decideUnivStepAtom (.lt x y) then Part.some () else Part.none) = g (encodeUnivAtom (.lt x y))
          dsimp only [g]; rw [hm, hback]; rfl
      | add x y w =>
          have hm : encodeUnivAtom (.add x y w) % 9 = 4 := by dsimp [encodeUnivAtom]; omega
          change (bif decideUnivStepAtom (.add x y w) then Part.some () else Part.none) = g (encodeUnivAtom (.add x y w))
          dsimp only [g]; rw [hm, hback]; rfl
      | mul x y w =>
          have hm : encodeUnivAtom (.mul x y w) % 9 = 5 := by dsimp [encodeUnivAtom]; omega
          change (bif decideUnivStepAtom (.mul x y w) then Part.some () else Part.none) = g (encodeUnivAtom (.mul x y w))
          dsimp only [g]; rw [hm, hback]; rfl
      | pairRel a b p =>
          have hm : encodeUnivAtom (.pairRel a b p) % 9 = 6 := by dsimp [encodeUnivAtom]; omega
          change (bif decideUnivStepAtom (.pairRel a b p) then Part.some () else Part.none) = g (encodeUnivAtom (.pairRel a b p))
          dsimp only [g]; rw [hm, hback]; rfl
      | evalAt t c n v =>
          have hm : encodeUnivAtom (.evalAt t c n v) % 9 = 7 := by dsimp [encodeUnivAtom]; omega
          change (bif decideUnivStepAtom (.evalAt t c n v) then Part.some () else Part.none) = g (encodeUnivAtom (.evalAt t c n v))
          dsimp only [g]; rw [hm, hback]; rfl
      | haltsCode c n =>
          have hdm := div9_mod9 (Nat.pair (encodeUnivTerm c) (encodeUnivTerm n)) 8 (by decide)
          change f (.haltsCode c n) = g (9 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 8)
          dsimp only [f, g]; rw [hdm.2, hdm.1, Nat.unpair_pair, ofNat_encodeUnivTerm, ofNat_encodeUnivTerm]; rfl
    rw [hfg]
    exact hg.comp Computable.encode
  refine REPred.of_eq hf.dom_re fun A => ?_
  cases A with
  | haltsCode c n =>
      simp only [f, PosUnivDiag, univCandidate_eq_univIntended, univIntended, true_and]
      cases hc : c.toCode? with
      | none =>
          simp only [Part.coe_none, Part.bind_none, Part.not_none_dom, false_iff]
          rintro ⟨code, _, rfl, _⟩; rw [UnivTerm.toCode?_ofCode] at hc; cases hc
      | some code =>
          cases hn : n.toNat? with
          | none =>
              simp only [Part.coe_some, Part.coe_none, Part.bind_some, Part.bind_none, Part.not_none_dom, false_iff]
              rintro ⟨_, x, _, rfl, _⟩; rw [UnivTerm.toNat?_num] at hn; cases hn
          | some x =>
              have h1 := UnivTerm.toCode?_eq_some_iff.mp hc; subst h1
              have h2 := UnivTerm.toNat?_eq_some_iff.mp hn; subst h2
              simp only [Part.coe_some, Part.bind_some]
              change (code.eval x).Dom ↔ _
              constructor
              · intro hd; exact ⟨code, x, rfl, rfl, hd⟩
              · rintro ⟨code', x', hc', hx', hd⟩
                rw [UnivTerm.ofCode_injective hc', UnivTerm.num_injective hx']; exact hd
  | nat _ => exact posUnivDiag_non_halts_iff trivial
  | isCode _ => exact posUnivDiag_non_halts_iff trivial
  | le _ _ => exact posUnivDiag_non_halts_iff trivial
  | lt _ _ => exact posUnivDiag_non_halts_iff trivial
  | add _ _ _ => exact posUnivDiag_non_halts_iff trivial
  | mul _ _ _ => exact posUnivDiag_non_halts_iff trivial
  | pairRel _ _ _ => exact posUnivDiag_non_halts_iff trivial
  | evalAt _ _ _ _ => exact posUnivDiag_non_halts_iff trivial

theorem posUnivDiag_manyOneHard (P : ℕ → Prop) (hP : REPred P) :
    P ≤₀ PosUnivDiag := by
  obtain ⟨c, hc⟩ := rePred_exists_code hP
  have hmk : Computable (fun n : ℕ => UnivAtom.haltsCode (.ofCode c) (.num n)) := by
    have henc : Computable (fun n : ℕ => Encodable.encode (UnivAtom.haltsCode (.ofCode c) (.num n))) := by
      have heq : (fun n : ℕ => Encodable.encode (UnivAtom.haltsCode (.ofCode c) (.num n))) =
          fun n => 9 * Nat.pair (encodeUnivTerm (.ofCode c)) (Encodable.encode (UnivTerm.num n)) + 8 := by
        funext n; rfl
      rw [heq]
      exact Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 9)
          (Primrec₂.natPair.to_comp.comp (Computable.const _) (Computable.encode.comp computable_univTerm_num)))
        (Computable.const 8)
    exact Computable.of_eq ((Primrec.ofNat UnivAtom).to_comp.comp henc) fun n =>
      Denumerable.ofNat_encode _
  refine ⟨fun n => .haltsCode (.ofCode c) (.num n), hmk, fun n => ?_⟩
  simp only [PosUnivDiag, univCandidate_eq_univIntended, univIntended, true_and]
  rw [← hc n]
  constructor
  · intro hd; exact ⟨c, n, rfl, rfl, hd⟩
  · rintro ⟨c', n', hc', hn', hd⟩
    rw [UnivTerm.ofCode_injective hc', UnivTerm.num_injective hn']; exact hd

/-- Therefore `PosUnivDiag` is NOT computable (`¬ ComputablePred PosUnivDiag`)! -/
theorem posUnivDiag_not_computable : ¬ ComputablePred PosUnivDiag := by
  intro hcomp
  have hred : Computable (fun c : Nat.Partrec.Code => UnivAtom.haltsCode (.ofCode c) .z) := by
    have henc : Computable (fun c : Nat.Partrec.Code => Encodable.encode (UnivAtom.haltsCode (.ofCode c) .z)) := by
      have heq : (fun c : Nat.Partrec.Code => Encodable.encode (UnivAtom.haltsCode (.ofCode c) .z)) =
          fun c => 9 * Nat.pair (Encodable.encode (UnivTerm.ofCode c)) 0 + 8 := funext fun _ => rfl
      rw [heq]
      exact Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 9)
          (Primrec₂.natPair.to_comp.comp (Computable.encode.comp primrec_ofCode.to_comp) (Computable.const 0)))
        (Computable.const 8)
    exact Computable.of_eq ((Primrec.ofNat UnivAtom).to_comp.comp henc) fun c =>
      Denumerable.ofNat_encode _
  obtain ⟨decP, hdecP⟩ := hcomp
  let _ : DecidablePred PosUnivDiag := decP
  have hcomp_pull : ComputablePred (fun c : Nat.Partrec.Code => PosUnivDiag (UnivAtom.haltsCode (.ofCode c) .z)) :=
    ⟨inferInstance, hdecP.comp hred⟩
  have hcomp_halt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    refine ComputablePred.of_eq hcomp_pull fun c => ?_
    simp only [PosUnivDiag, univCandidate_eq_univIntended, univIntended, true_and]
    constructor
    · rintro ⟨c', x', hc', hx', hd⟩
      have hceq : c = c' := UnivTerm.ofCode_injective hc'
      have hx0 : 0 = x' := UnivTerm.num_injective hx'
      subst hceq; subst hx0; exact hd
    · intro hd; exact ⟨c, 0, rfl, rfl, hd⟩
  exact ComputablePred.halting_problem 0 hcomp_halt

/-- **Theorem B3.4 (Complete Signed Diagram vs. Positive Diagram — Post's Theorem & Turing Degree `0'`)**:
    The complete signed atomic diagram `SignedUnivDiag (sign, A)` (`true ↦ A ∈ I`, `false ↦ A ∉ I`)
    is **STRICTLY NOT `REPred`** (NOT c.e.!), while its characteristic function is
    **Turing-equivalent (`≡ᵀ`)** to `PosUnivDiag`'s characteristic function (degree `0'`, $\Delta^0_2$)! -/
def SignedUnivDiag (p : Bool × UnivAtom) : Prop :=
  if p.1 then PosUnivDiag p.2 else ¬ PosUnivDiag p.2

theorem signedUnivDiag_not_re : ¬ REPred SignedUnivDiag := by
  intro hre
  have hpos_re : REPred PosUnivDiag :=
    REPred.of_eq (hre.comp (Computable.pair (Computable.const true) Computable.id))
      fun A => by simp [SignedUnivDiag]
  have hneg_re : REPred (fun A => ¬ PosUnivDiag A) :=
    REPred.of_eq (hre.comp (Computable.pair (Computable.const false) Computable.id))
      fun A => by simp [SignedUnivDiag]
  exact posUnivDiag_not_computable
    (ComputablePred.computable_iff_re_compl_re'.mpr ⟨hpos_re, hneg_re⟩)

/-- Total `0/1` characteristic function `ℕ →. ℕ` of a predicate on any `Primcodable` type `α`
    (for Mathlib's `TuringEquivalent` on `ℕ →. ℕ`). -/
noncomputable def charPart {α : Type*} [Primcodable α] (P : α → Prop) : ℕ →. ℕ :=
  letI := Classical.decPred P
  fun n => Part.some (match Encodable.decode₂ α n with | some a => if P a then 1 else 0 | none => 0)

theorem signedUnivDiag_turingEquivalent_posUnivDiag :
    charPart SignedUnivDiag ≡ᵀ charPart PosUnivDiag := by
  have hbindPFun : ∀ (a : ℕ) (g : ℕ →. ℕ), Part.bind (Part.some a) g = g a := by
    intro a g; ext z; simp [Part.bind]
  have hbindFun : ∀ (a : ℕ) (g : ℕ → Part ℕ), Part.bind (Part.some a) g = g a := by
    intro a g; ext z; simp [Part.bind]
  have hpairSome : ∀ (a b : ℕ), (Nat.pair <$> Part.some a <*> Part.some b) = Part.some (Nat.pair a b) := by
    intro a b; ext z; simp [Part.map, Seq.seq, Part.bind, eq_comm]
  constructor
  · -- `charPart SignedUnivDiag ≤ᵀ charPart PosUnivDiag`: 1 oracle query + flip bit when sign = false!
    show RecursiveIn {charPart PosUnivDiag} (charPart SignedUnivDiag)
    rw [RecursiveIn.iff_nat]
    let signTag : ℕ → ℕ := fun n =>
      match Encodable.decode₂ (Bool × UnivAtom) n with
      | none => 0
      | some p => bif p.1 then 2 else 1
    let atomEnc : ℕ → ℕ := fun n =>
      match Encodable.decode₂ (Bool × UnivAtom) n with
      | none => 0
      | some p => Encodable.encode p.2
    let post : ℕ → ℕ := fun q =>
      if q.unpair.1 = 0 then 0
      else if q.unpair.1 = 2 then q.unpair.2
      else 1 - q.unpair.2
    have hsign : Nat.Primrec signTag := Primrec.nat_iff.mp <|
      Primrec.of_eq
        (Primrec.option_casesOn (@Primrec.decode₂ (Bool × UnivAtom) _) (Primrec.const 0)
          (Primrec₂.curry.mpr (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 2) (Primrec.const 1))))
        fun n => by
          dsimp only [signTag]
          cases Encodable.decode₂ (Bool × UnivAtom) n with
          | none => rfl
          | some p => cases p.1 <;> rfl
    have hatom : Nat.Primrec atomEnc := Primrec.nat_iff.mp <|
      Primrec.of_eq
        (Primrec.option_casesOn (@Primrec.decode₂ (Bool × UnivAtom) _) (Primrec.const 0)
          (Primrec₂.curry.mpr (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))))
        fun n => by
          dsimp only [atomEnc]
          cases Encodable.decode₂ (Bool × UnivAtom) n <;> rfl
    have hpost : Nat.Primrec post := Primrec.nat_iff.mp <|
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)) (Primrec.const 0)
        (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
          (Primrec.snd.comp Primrec.unpair)
          (Primrec.nat_sub.comp (Primrec.const 1) (Primrec.snd.comp Primrec.unpair)))
    have hrec : Nat.RecursiveIn {charPart PosUnivDiag}
        (fun n => Part.bind (Nat.pair <$> (Part.some (signTag n)) <*> (Part.bind (Part.some (atomEnc n)) (charPart PosUnivDiag)))
          fun q => Part.some (post q)) :=
      Nat.RecursiveIn.comp hpost.recursiveIn
        (Nat.RecursiveIn.pair hsign.recursiveIn
          (Nat.RecursiveIn.comp (.oracle _ (Set.mem_singleton _)) hatom.recursiveIn))
    refine Nat.RecursiveIn.of_eq hrec fun n => ?_
    rw [hbindPFun]
    dsimp only [signTag, atomEnc]
    cases hd : Encodable.decode₂ (Bool × UnivAtom) n with
    | none =>
        dsimp only
        unfold charPart
        rw [hd, hpairSome, hbindFun]
        simp [post, Nat.unpair_pair]
    | some p =>
        rcases p with ⟨b, A⟩
        dsimp only
        unfold charPart
        rw [hd, Encodable.decode₂_encode, hpairSome, hbindFun]
        cases b <;> by_cases hA : PosUnivDiag A <;>
          simp [post, Nat.unpair_pair, SignedUnivDiag, hA]
  · -- `charPart PosUnivDiag ≤ᵀ charPart SignedUnivDiag`: query `(true, ofNat UnivAtom n)`!
    show RecursiveIn {charPart SignedUnivDiag} (charPart PosUnivDiag)
    rw [RecursiveIn.iff_nat]
    let encTrue : ℕ → ℕ := fun n => Encodable.encode (true, ofNatUnivAtom n)
    have henc : Nat.Primrec encTrue := Primrec.nat_iff.mp <|
      Primrec.encode.comp (Primrec.pair (Primrec.const true) (Primrec.ofNat UnivAtom))
    have hrec : Nat.RecursiveIn {charPart SignedUnivDiag}
        (fun n => Part.bind (Part.some (encTrue n)) (charPart SignedUnivDiag)) :=
      Nat.RecursiveIn.comp (.oracle _ (Set.mem_singleton _)) henc.recursiveIn
    refine Nat.RecursiveIn.of_eq hrec fun n => ?_
    rw [hbindPFun]
    have hdec : Encodable.decode₂ UnivAtom n = some (ofNatUnivAtom n) := by
      simp [Encodable.decode₂, Encodable.decode, Encodable.encode, encode_ofNatUnivAtom]
    dsimp only [charPart, encTrue]
    rw [Encodable.decode₂_encode, hdec]
    by_cases hA : PosUnivDiag (ofNatUnivAtom n) <;> simp [SignedUnivDiag, hA]

end UniversalFixedFiniteSaturation

#print axioms groundingOfMinskySource_eq
#print axioms alien_state_not_in_candidate_reaches
#print axioms alien_clock_not_in_candidate
#print axioms minskyKBO_counter_increment_tie
#print axioms minskyKBO_finite_initial_segment
#print axioms no_posWeight_kbo_orients_projHalts
#print axioms minskyZeroWeightKBO_orients_projHalts
#print axioms minskyZeroWeightKBO_infinite_initial_segment
#print axioms minskySource_lpo_saturated_and_same_candidate
#print axioms minskyLPO_infinite_initial_segment
#print axioms univGndClauses_ordResSaturated
#print axioms univCandidate_eq_univIntended
#print axioms univStep_ground_diagram_computable
#print axioms univReturnsZero_re
#print axioms univReturnsZero_manyOneHard
#print axioms univStepExists_re
#print axioms univStepExists_manyOneHard
#print axioms posUnivDiag_re
#print axioms posUnivDiag_manyOneHard
#print axioms posUnivDiag_not_computable
#print axioms signedUnivDiag_not_re
#print axioms signedUnivDiag_turingEquivalent_posUnivDiag

end Mettapedia.Logic.SaturatedModels.UniversalMinskyBoundary

