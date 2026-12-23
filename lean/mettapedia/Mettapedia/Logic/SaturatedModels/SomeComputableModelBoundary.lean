module

public import Mettapedia.Logic.SaturatedModels.UniversalMinskyBoundary

/-!
# Gold Target Q2.3: Computable Models of Finite LPO-Saturated Theories

Investigates whether a finite consistent genuinely LPO-saturated first-order clause set
can lack computable models altogether, separating:
- ground-only Herbrand computable presentations vs. full computable first-order structures,
- undecidable designated candidate models (`univCandidate true`) vs. existence of *some*
  computable model (`Set.univ`),
- a uniform positive **Stratified Hybrid Computable Model Theorem** (via the
  **Minimum-Constant Witness Lemma** for simplification orders), and
- exact formal obstruction theorems for seven attempted recursive-inseparability and
  Kleene-tree encodings (pinpointing the exact lost saturation obligation or restored
  computable model in each case).

## Main Results

1. **Part 1 — Computable Model Presentations & Recursive Inseparability**:
   - `ComputableGroundModel` and `ComputableFullUnivModel` (computable domain, computable
     equality, computable interpretations of all 10 function symbols and all predicates).
   - `RecInsepA`, `RecInsepB` (`0 ∈ c.eval x` vs. `1 ∈ c.eval x`), proved disjoint, `REPred`,
     and recursively inseparable (`no_computable_separator`) via diagonalization directly
     on `Nat.Partrec.Code`.
   - `insepSourceClauses`: 32 finite Horn clauses extending `univSourceClauses false` with
     `Sep(c, x) ∨ ¬ evalAt(t, c, x, z)` and `¬ Sep(c, x) ∨ ¬ evalAt(t, c, x, s z)`.
   - `insepSourceClauses_consistent`, `insep_no_computable_ground_model`, AND
     `insep_no_computable_full_fo_model` (ruling out *all* computable structures, including
     non-Herbrand / non-standard domains!).

2. **Part 2 — Uniform Positive Computable-Model Subclasses**:
   - `univTrue_admits_computable_ground_model` & `univTrue_admits_computable_full_model`:
     the fixed 31-clause LPO-saturated universal theory whose canonical candidate model is
     $\Sigma^0_1$-complete (`posUnivDiag_not_computable`) nevertheless admits a trivial
     computable model (`Set.univ`).
   - `allHasPos_computable_model` & `allHasNeg_computable_model`: any clause set lacking a
     computable model must contain both an all-positive clause and an all-negative clause.
   - `eligiblePosAtoms` / `eligibleNegAtoms` and the **Minimum-Constant Witness Lemma**
     (`lpo_minConst_le_all`, `exists_ground_lpo_max_iff_minConst`): for any concrete LPO with
     least constant `cMin`, existential maximality over extra variables reduces to substituting
     `cMin`, making `eligiblePosAtoms` decidable (`ComputablePred`) for finite schemas.
   - **Stratified Hybrid Computable Model Theorem (`stratified_hybrid_computable_model`)**:
     for any consistent ordered-resolution-saturated set `N` and downward-closed computable
     lower stratum `U` such that `OrdResCandidate N ∩ U` is computable, `eligiblePosAtoms N`
     is computable, and `eligiblePosAtoms N ∩ eligibleNegAtoms N ⊆ U`, the hybrid model
     `I_hyb := (OrdResCandidate N ∩ U) ∪ (eligiblePosAtoms N \ U)` is a **computable model**
     of `N`.
   - Corollaries: resolution-free LPO saturations (`U = ∅`) and dual `eligibleNeg_complement_model`.

3. **Part 3 — Exact Formal Obstructions for Seven Attempted Q2.3 Encodings**:
   - Obstruction 1 (`insep_high_sep_not_saturated`): `Sep > evalAt` enables maximal resolution
     on `Sep` producing `¬ evalAt(t1, c, x, 0) ∨ ¬ evalAt(t2, c, x, 1)`.
   - Obstruction 2 (`insep_low_sep_not_saturated`): `evalAt > Sep` enables maximal resolution
     against positive `evalAt` step clauses.
   - Obstruction 3 (`insep_R0_resolvent_not_semantically_redundant`): adding `R_0` still fails
     Bachmair–Ganzinger *semantic* redundancy (`{ D ∈ Gnd(N) | D <_C R } ⊭ R`) at the very
     first backward step against `czero`, AND generates strictly growing backward resolvents.
   - Obstruction 4 (`twoPred_split_not_saturated`): two-predicate split (`P0`, `P1`, `¬P0 ∨ ¬P1`)
     forces immediate resolution under either precedence order between `P0` and `P1`.
   - Obstruction 5 (`tautology_guard_has_computable_model`): tautology-guarding (`G ∨ Sep ∨ ¬A`,
     `¬G ∨ ¬Sep ∨ ¬B`) preserves saturation via tautology, but restores the constant computable
     model `G := True, Sep := False`.
   - Obstruction 6 (`insep_selection_dilemma`): under ordered resolution with *any* negative
     selection function `Sel`, either a `¬ evalAt` literal is immediately resolved against `N_step`,
     or `Sep` resolves producing `R_0` whose selected literal resolves against `N_step`.
   - Obstruction 7 (`kleeneTree_no_simplification_upward_orientation`): for Kleene's binary tree,
     no LPO/simplification order can orient the König upward-closure clause
     `Dead(w) ∨ ¬ Dead(b0 w) ∨ ¬ Dead(b1 w)` with `+Dead(w)` maximal (by the subterm property).
-/

namespace Mettapedia.Logic.SaturatedModels.SomeComputableModelBoundary

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.EffectiveBoundaries
open Mettapedia.Logic.SaturatedModels.UniversalMinskyBoundary

public section

/-! ## Part 1: Computable Model Definitions & Recursive Inseparability -/

/-- A **computable ground Herbrand model** of a ground clause set `N`:
    a Herbrand interpretation whose atomic membership predicate is `ComputablePred`. -/
def ComputableGroundModel {Atom : Type*} [Primcodable Atom] (N : Set (ResClause Atom)) : Prop :=
  ∃ I : Set Atom, ComputablePred (fun A => A ∈ I) ∧ ∀ C ∈ N, C.holds I

/-- Extended universal atom type adding the single binary separation predicate `sep c n`. -/
inductive InsepAtom : Type where
  | base : UnivAtom → InsepAtom
  | sep : UnivTerm → UnivTerm → InsepAtom
  deriving DecidableEq

/-- Open (variable-bearing) atoms for the 32-clause finite Horn inseparability theory. -/
inductive OpenInsepAtom : Type where
  | base : OpenUnivAtom → OpenInsepAtom
  | sep : OpenUnivTerm → OpenUnivTerm → OpenInsepAtom
  deriving DecidableEq

def OpenInsepAtom.ground (γ : Fin 11 → UnivTerm) : OpenInsepAtom → InsepAtom
  | .base A => .base (A.ground γ)
  | .sep c n => .sep (c.ground γ) (n.ground γ)

structure OpenInsepLit : Type where
  atom : OpenInsepAtom
  neg : Bool
  deriving DecidableEq

abbrev OpenInsepClause := List OpenInsepLit

def groundInsepClause (γ : Fin 11 → UnivTerm) (C : OpenInsepClause) : ResClause InsepAtom :=
  (C.map fun L => ({ atom := L.atom.ground γ, neg := L.neg } : ResLit InsepAtom)).dedup

/-- Bijective Gödel encoding of `InsepAtom` (`Denumerable`, hence `Primcodable`). -/
def encodeInsepAtom : InsepAtom → ℕ
  | .base A => 2 * encodeUnivAtom A
  | .sep c n => 2 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 1

def ofNatInsepAtom (k : ℕ) : InsepAtom :=
  if k % 2 = 0 then .base (ofNatUnivAtom (k / 2))
  else .sep (ofNatUnivTerm (k / 2).unpair.1) (ofNatUnivTerm (k / 2).unpair.2)

theorem ofNat_encodeInsepAtom (A : InsepAtom) : ofNatInsepAtom (encodeInsepAtom A) = A := by
  cases A with
  | base B =>
      have hm : (2 * encodeUnivAtom B) % 2 = 0 := by omega
      have hd : (2 * encodeUnivAtom B) / 2 = encodeUnivAtom B := by omega
      simp [encodeInsepAtom, ofNatInsepAtom, hm, hd, ofNat_encodeUnivAtom]
  | sep c n =>
      have hd : (2 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 1) / 2 =
          Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) := by omega
      simp [encodeInsepAtom, ofNatInsepAtom, hd, Nat.unpair_pair, ofNat_encodeUnivTerm]

theorem encode_ofNatInsepAtom (k : ℕ) : encodeInsepAtom (ofNatInsepAtom k) = k := by
  unfold ofNatInsepAtom
  split_ifs with h
  · simp [encodeInsepAtom, encode_ofNatUnivAtom]; omega
  · simp [encodeInsepAtom, encode_ofNatUnivTerm, Nat.pair_unpair]; omega

instance : Denumerable InsepAtom :=
  Denumerable.mk'
    { toFun := encodeInsepAtom
      invFun := ofNatInsepAtom
      left_inv := ofNat_encodeInsepAtom
      right_inv := encode_ofNatInsepAtom }

/-- **Full Computable First-Order Structure** for the universal+separation signature
    (arbitrary nonempty computable domain `D`, computable equality, computable interpretations
    of ALL 10 function symbols, and computable interpretations of ALL 10 predicate symbols —
    explicitly covering non-Herbrand and non-standard domains!). -/
structure ComputableFullInsepStructure where
  D : Type
  [primD : Primcodable D]
  [nonemptyD : Nonempty D]
  eqRel : D → D → Prop
  eq_equiv : Equivalence eqRel
  eq_comp : ComputablePred (fun p : D × D => eqRel p.1 p.2)
  -- 10 function interpretations (matching `UnivTerm`: 5 constants, 2 unary, 3 binary)
  zD : D
  sD : D → D
  czeroD : D
  csuccD : D
  cleftD : D
  crightD : D
  crfindD : D → D
  cpairD : D → D → D
  ccompD : D → D → D
  cprecD : D → D → D
  sD_comp : Computable sD
  crfindD_comp : Computable crfindD
  cpairD_comp : Computable₂ cpairD
  ccompD_comp : Computable₂ ccompD
  cprecD_comp : Computable₂ cprecD
  -- 10 predicate interpretations (matching `InsepAtom`)
  natD : D → Prop
  isCodeD : D → Prop
  leD : D → D → Prop
  ltD : D → D → Prop
  addD : D → D → D → Prop
  mulD : D → D → D → Prop
  pairRelD : D → D → D → Prop
  evalAtD : D → D → D → D → Prop
  haltsCodeD : D → D → Prop
  sepD : D → D → Prop
  natD_comp : ComputablePred natD
  isCodeD_comp : ComputablePred isCodeD
  leD_comp : ComputablePred (fun p : D × D => leD p.1 p.2)
  ltD_comp : ComputablePred (fun p : D × D => ltD p.1 p.2)
  addD_comp : ComputablePred (fun p : (D × D) × D => addD p.1.1 p.1.2 p.2)
  mulD_comp : ComputablePred (fun p : (D × D) × D => mulD p.1.1 p.1.2 p.2)
  pairRelD_comp : ComputablePred (fun p : (D × D) × D => pairRelD p.1.1 p.1.2 p.2)
  evalAtD_comp : ComputablePred (fun p : (D × D) × (D × D) => evalAtD p.1.1 p.1.2 p.2.1 p.2.2)
  haltsCodeD_comp : ComputablePred (fun p : D × D => haltsCodeD p.1 p.2)
  sepD_comp : ComputablePred (fun p : D × D => sepD p.1 p.2)

attribute [instance] ComputableFullInsepStructure.primD ComputableFullInsepStructure.nonemptyD

def ComputableFullInsepStructure.evalTerm (M : ComputableFullInsepStructure) (ρ : Fin 11 → M.D) :
    OpenUnivTerm → M.D
  | .var i => ρ i
  | .z => M.zD
  | .s t => M.sD (M.evalTerm ρ t)
  | .czero => M.czeroD
  | .csucc => M.csuccD
  | .cleft => M.cleftD
  | .cright => M.crightD
  | .crfind c => M.crfindD (M.evalTerm ρ c)
  | .cpair c₁ c₂ => M.cpairD (M.evalTerm ρ c₁) (M.evalTerm ρ c₂)
  | .ccomp c₁ c₂ => M.ccompD (M.evalTerm ρ c₁) (M.evalTerm ρ c₂)
  | .cprec c₁ c₂ => M.cprecD (M.evalTerm ρ c₁) (M.evalTerm ρ c₂)

def ComputableFullInsepStructure.evalGroundTerm (M : ComputableFullInsepStructure) : UnivTerm → M.D
  | .z => M.zD
  | .s t => M.sD (M.evalGroundTerm t)
  | .czero => M.czeroD
  | .csucc => M.csuccD
  | .cleft => M.cleftD
  | .cright => M.crightD
  | .crfind c => M.crfindD (M.evalGroundTerm c)
  | .cpair c₁ c₂ => M.cpairD (M.evalGroundTerm c₁) (M.evalGroundTerm c₂)
  | .ccomp c₁ c₂ => M.ccompD (M.evalGroundTerm c₁) (M.evalGroundTerm c₂)
  | .cprec c₁ c₂ => M.cprecD (M.evalGroundTerm c₁) (M.evalGroundTerm c₂)

theorem ComputableFullInsepStructure.evalTerm_ground (M : ComputableFullInsepStructure)
    (γ : Fin 11 → UnivTerm) (t : OpenUnivTerm) :
    M.evalGroundTerm (t.ground γ) = M.evalTerm (fun i => M.evalGroundTerm (γ i)) t := by
  induction t with
  | var _ | z | czero | csucc | cleft | cright => rfl
  | s t ih => simp [OpenUnivTerm.ground, evalGroundTerm, evalTerm, ih]
  | crfind c ih => simp [OpenUnivTerm.ground, evalGroundTerm, evalTerm, ih]
  | cpair c₁ c₂ ih1 ih2 => simp [OpenUnivTerm.ground, evalGroundTerm, evalTerm, ih1, ih2]
  | ccomp c₁ c₂ ih1 ih2 => simp [OpenUnivTerm.ground, evalGroundTerm, evalTerm, ih1, ih2]
  | cprec c₁ c₂ ih1 ih2 => simp [OpenUnivTerm.ground, evalGroundTerm, evalTerm, ih1, ih2]

def ComputableFullInsepStructure.holdsUnivAtom (M : ComputableFullInsepStructure) (ρ : Fin 11 → M.D) :
    OpenUnivAtom → Prop
  | .nat x => M.natD (M.evalTerm ρ x)
  | .isCode c => M.isCodeD (M.evalTerm ρ c)
  | .le x y => M.leD (M.evalTerm ρ x) (M.evalTerm ρ y)
  | .lt x y => M.ltD (M.evalTerm ρ x) (M.evalTerm ρ y)
  | .add x y w => M.addD (M.evalTerm ρ x) (M.evalTerm ρ y) (M.evalTerm ρ w)
  | .mul x y w => M.mulD (M.evalTerm ρ x) (M.evalTerm ρ y) (M.evalTerm ρ w)
  | .pairRel a b p => M.pairRelD (M.evalTerm ρ a) (M.evalTerm ρ b) (M.evalTerm ρ p)
  | .evalAt t c n v => M.evalAtD (M.evalTerm ρ t) (M.evalTerm ρ c) (M.evalTerm ρ n) (M.evalTerm ρ v)
  | .haltsCode c n => M.haltsCodeD (M.evalTerm ρ c) (M.evalTerm ρ n)

def ComputableFullInsepStructure.holdsAtom (M : ComputableFullInsepStructure) (ρ : Fin 11 → M.D) :
    OpenInsepAtom → Prop
  | .base A => M.holdsUnivAtom ρ A
  | .sep c n => M.sepD (M.evalTerm ρ c) (M.evalTerm ρ n)

def ComputableFullInsepStructure.holdsClause (M : ComputableFullInsepStructure) (C : OpenInsepClause) : Prop :=
  ∀ ρ : Fin 11 → M.D, ∃ L ∈ C, if L.neg then ¬ M.holdsAtom ρ L.atom else M.holdsAtom ρ L.atom

def ComputableFullInsepStructure.models (M : ComputableFullInsepStructure) (S : List OpenInsepClause) : Prop :=
  ∀ C ∈ S, M.holdsClause C

/-- In any computable full FO structure `M`, the numeral interpretation `n ↦ M.evalGroundTerm (.num n)`
    is `Computable`! -/
theorem ComputableFullInsepStructure.computable_evalNum (M : ComputableFullInsepStructure) :
    Computable (fun n : ℕ => M.evalGroundTerm (.num n)) := by
  have heq : (fun n : ℕ => M.evalGroundTerm (.num n)) =
      fun n => Nat.rec (motive := fun _ => M.D) M.zD (fun _ acc => M.sD acc) n := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => simp [UnivTerm.num, evalGroundTerm, ih]
  rw [heq]
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × M.D) => M.sD p.2) :=
    M.sD_comp.comp (Computable.snd.comp Computable.snd)
  exact Computable.nat_rec Computable.id (Computable.const M.zD) hstep

/-- In any computable full FO structure `M`, the code interpretation `c ↦ M.evalGroundTerm (.ofCode c)`
    is `Computable` (via strong course-of-values recursion on `Nat.Partrec.Code.encodeCode`)! -/
theorem ComputableFullInsepStructure.computable_evalCode (M : ComputableFullInsepStructure) :
    Computable (fun c : Nat.Partrec.Code => M.evalGroundTerm (.ofCode c)) := by
  let fNat : ℕ → M.D := fun n => M.evalGroundTerm (.ofCode (Nat.Partrec.Code.ofNatCode n))
  have hfNat : Computable fNat := by
    let step : ℕ → List M.D → M.D := fun n acc =>
      if n = 0 then M.czeroD
      else if n = 1 then M.csuccD
      else if n = 2 then M.cleftD
      else if n = 3 then M.crightD
      else
        let m := n - 4
        let q := (m / 2) / 2
        let b1 := m % 2
        let b2 := (m / 2) % 2
        if b1 = 0 then
          if b2 = 0 then M.cpairD (acc.getD q.unpair.1 M.zD) (acc.getD q.unpair.2 M.zD)
          else M.ccompD (acc.getD q.unpair.1 M.zD) (acc.getD q.unpair.2 M.zD)
        else
          if b2 = 0 then M.cprecD (acc.getD q.unpair.1 M.zD) (acc.getD q.unpair.2 M.zD)
          else M.crfindD (acc.getD q M.zD)
    have hgetD : Computable₂ (fun (acc : List M.D) (i : ℕ) => acc.getD i M.zD) := by
      have hsnd : Computable₂ (fun (_ : Option M.D) (d : M.D) => d) := Computable.snd
      have hopt : Computable (fun o : Option M.D => o.getD M.zD) :=
        Computable.of_eq (Computable.option_casesOn Computable.id (Computable.const M.zD) hsnd)
          fun o => by cases o <;> rfl
      refine Computable.of_eq (hopt.comp Primrec.list_getElem?.to_comp) ?_
      rintro ⟨l, i⟩; simp [List.getD_eq_getElem?_getD]
    have hstep : Computable₂ step := by
      have hm : Computable (fun p : ℕ × List M.D => p.1 - 4) :=
        Primrec.nat_sub.to_comp.comp Computable.fst (Computable.const 4)
      have hm2 : Computable (fun p : ℕ × List M.D => (p.1 - 4) / 2) :=
        Primrec.nat_div.to_comp.comp hm (Computable.const 2)
      have hq : Computable (fun p : ℕ × List M.D => ((p.1 - 4) / 2) / 2) :=
        Primrec.nat_div.to_comp.comp hm2 (Computable.const 2)
      have hq1 : Computable (fun p : ℕ × List M.D => (((p.1 - 4) / 2) / 2).unpair.1) :=
        Computable.fst.comp (Computable.unpair.comp hq)
      have hq2 : Computable (fun p : ℕ × List M.D => (((p.1 - 4) / 2) / 2).unpair.2) :=
        Computable.snd.comp (Computable.unpair.comp hq)
      have ha1 := hgetD.comp Computable.snd hq1
      have ha2 := hgetD.comp Computable.snd hq2
      have haq := hgetD.comp Computable.snd hq
      have hfst : Primrec (fun p : ℕ × List M.D => p.1) := Primrec.fst
      have heq0 := (PrimrecPred.decide (Primrec.eq.comp hfst (Primrec.const 0))).to_comp
      have heq1 := (PrimrecPred.decide (Primrec.eq.comp hfst (Primrec.const 1))).to_comp
      have heq2 := (PrimrecPred.decide (Primrec.eq.comp hfst (Primrec.const 2))).to_comp
      have heq3 := (PrimrecPred.decide (Primrec.eq.comp hfst (Primrec.const 3))).to_comp
      have hb1 := (PrimrecPred.decide (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hfst (Primrec.const 4)) (Primrec.const 2))
        (Primrec.const 0))).to_comp
      have hb2 := (PrimrecPred.decide (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp hfst (Primrec.const 4)) (Primrec.const 2)) (Primrec.const 2))
        (Primrec.const 0))).to_comp
      refine Computable.of_eq
        (Computable.cond heq0 (Computable.const M.czeroD)
        (Computable.cond heq1 (Computable.const M.csuccD)
        (Computable.cond heq2 (Computable.const M.cleftD)
        (Computable.cond heq3 (Computable.const M.crightD)
        (Computable.cond hb1
          (Computable.cond hb2 (M.cpairD_comp.comp ha1 ha2) (M.ccompD_comp.comp ha1 ha2))
          (Computable.cond hb2 (M.cprecD_comp.comp ha1 ha2) (M.crfindD_comp.comp haq))))))) ?_
      rintro ⟨n, acc⟩
      dsimp only [step]
      split_ifs <;> simp_all
    let tbl : ℕ → List M.D := fun n => (List.range n).map fNat
    have hstep_eq : ∀ n, fNat n = step n (tbl n) := by
      have hbodd_iff : ∀ k : ℕ, k.bodd = false ↔ k % 2 = 0 := by
        intro k
        have hbit := Nat.bit_bodd_div2 k
        cases h : k.bodd <;> simp [h, Nat.bit_val] at hbit ⊢ <;> omega
      intro n
      match n with
      | 0 | 1 | 2 | 3 => simp [fNat, step, Nat.Partrec.Code.ofNatCode, UnivTerm.ofCode, evalGroundTerm]
      | m + 4 =>
          have hq : m / 2 / 2 < m + 4 := by omega
          have h1 : (m / 2 / 2).unpair.1 < m + 4 := lt_of_le_of_lt (Nat.unpair_left_le _) hq
          have h2 : (m / 2 / 2).unpair.2 < m + 4 := lt_of_le_of_lt (Nat.unpair_right_le _) hq
          have hdiv2 : m.div2 = m / 2 := Nat.div2_val m
          have hdiv22 : m.div2.div2 = m / 2 / 2 := by rw [Nat.div2_val, Nat.div2_val]
          have hb1_iff : m.bodd = false ↔ m % 2 = 0 := hbodd_iff m
          have hb2_iff : m.div2.bodd = false ↔ (m / 2) % 2 = 0 := by rw [hdiv2]; exact hbodd_iff (m / 2)
          dsimp only [fNat, step, tbl]
          simp only [Nat.Partrec.Code.ofNatCode.eq_5, hdiv22]
          cases hmb1 : m.bodd <;> cases hmb2 : m.div2.bodd
          · have e1 : m % 2 = 0 := hb1_iff.mp hmb1
            have e2 : (m / 2) % 2 = 0 := hb2_iff.mp hmb2
            simp [e1, e2, UnivTerm.ofCode, evalGroundTerm, List.getD_eq_getElem?_getD, h1, h2]
          · have e1 : m % 2 = 0 := hb1_iff.mp hmb1
            have e2 : (m / 2) % 2 ≠ 0 := fun h => by rw [hb2_iff.mpr h] at hmb2; cases hmb2
            simp [e1, e2, UnivTerm.ofCode, evalGroundTerm, List.getD_eq_getElem?_getD, h1, h2]
          · have e1 : m % 2 ≠ 0 := fun h => by rw [hb1_iff.mpr h] at hmb1; cases hmb1
            have e2 : (m / 2) % 2 = 0 := hb2_iff.mp hmb2
            simp [e1, e2, UnivTerm.ofCode, evalGroundTerm, List.getD_eq_getElem?_getD, h1, h2]
          · have e1 : m % 2 ≠ 0 := fun h => by rw [hb1_iff.mpr h] at hmb1; cases hmb1
            have e2 : (m / 2) % 2 ≠ 0 := fun h => by rw [hb2_iff.mpr h] at hmb2; cases hmb2
            simp [e1, e2, UnivTerm.ofCode, evalGroundTerm, List.getD_eq_getElem?_getD, hq]
    have htbl : Computable tbl := by
      have heq : tbl = fun n => Nat.rec (motive := fun _ => List M.D) [] (fun k acc => acc ++ [step k acc]) n := by
        funext n
        induction n with
        | zero => rfl
        | succ n ih =>
            simp only [tbl, List.range_succ, List.map_append, List.map_singleton]
            rw [← ih, ← hstep_eq n]
      rw [heq]
      have hrecStep : Computable₂ (fun (_ : ℕ) (p : ℕ × List M.D) => p.2 ++ [step p.1 p.2]) :=
        Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
          (Primrec.list_cons.to_comp.comp
            (hstep.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
            (Computable.const []))
      exact Computable.nat_rec Computable.id (Computable.const []) hrecStep
    exact Computable.of_eq (hstep.comp Computable.id htbl) fun n => (hstep_eq n).symm
  refine Computable.of_eq (hfNat.comp Computable.encode) fun c => ?_
  have hinv : Nat.Partrec.Code.ofNatCode (Encodable.encode c) = c := by
    rw [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode]
  simp [fNat, hinv]

/-! ### 1B. Recursively Inseparable $\Sigma^0_1$ Pair on `Nat.Partrec.Code` -/

/-- First $\Sigma^0_1$ set: pairs `(c, n)` on which code `c` halts with output `0`. -/
def RecInsepA (p : Nat.Partrec.Code × ℕ) : Prop :=
  0 ∈ p.1.eval p.2

/-- Second $\Sigma^0_1$ set: pairs `(c, n)` on which code `c` halts with output `1`. -/
def RecInsepB (p : Nat.Partrec.Code × ℕ) : Prop :=
  1 ∈ p.1.eval p.2

theorem recInsep_disjoint (p : Nat.Partrec.Code × ℕ) :
    ¬ (RecInsepA p ∧ RecInsepB p) := by
  rintro ⟨h0, h1⟩
  have h01 : (0 : ℕ) = 1 := Part.mem_unique h0 h1
  exact Nat.zero_ne_one h01

theorem recInsepA_re : REPred RecInsepA := by
  let f : Nat.Partrec.Code × ℕ →. Unit := fun p =>
    (p.1.eval p.2).bind fun v => bif decide (v = 0) then Part.some () else Part.none
  have hf : Partrec f :=
    Partrec.bind Nat.Partrec.Code.eval_part
      (Partrec.cond (PrimrecPred.decide (Primrec.eq.comp Primrec.snd (Primrec.const 0))).to_comp
        (Computable.const ()).partrec Partrec.none)
  refine REPred.of_eq hf.dom_re fun p => ?_
  simp only [f, RecInsepA, Part.dom_iff_mem, Part.mem_bind_iff]
  constructor
  · rintro ⟨_, v, hv, hcond⟩
    cases h0 : decide (v = 0)
    · simp [h0] at hcond
    · have : v = 0 := of_decide_eq_true h0
      subst this; exact hv
  · intro h0
    exact ⟨(), 0, h0, by simp⟩

theorem recInsepB_re : REPred RecInsepB := by
  let f : Nat.Partrec.Code × ℕ →. Unit := fun p =>
    (p.1.eval p.2).bind fun v => bif decide (v = 1) then Part.some () else Part.none
  have hf : Partrec f :=
    Partrec.bind Nat.Partrec.Code.eval_part
      (Partrec.cond (PrimrecPred.decide (Primrec.eq.comp Primrec.snd (Primrec.const 1))).to_comp
        (Computable.const ()).partrec Partrec.none)
  refine REPred.of_eq hf.dom_re fun p => ?_
  simp only [f, RecInsepB, Part.dom_iff_mem, Part.mem_bind_iff]
  constructor
  · rintro ⟨_, v, hv, hcond⟩
    cases h1 : decide (v = 1)
    · simp [h1] at hcond
    · have : v = 1 := of_decide_eq_true h1
      subst this; exact hv
  · intro h1
    exact ⟨(), 1, h1, by simp⟩

/-- **Diagonalization Theorem (Recursive Inseparability)**:
    NO computable predicate `S : Nat.Partrec.Code × ℕ → Prop` separates `RecInsepA` from `RecInsepB`! -/
theorem no_computable_separator :
    ¬ ∃ S : Nat.Partrec.Code × ℕ → Prop,
        ComputablePred S ∧ (∀ p, RecInsepA p → S p) ∧ (∀ p, RecInsepB p → ¬ S p) := by
  rintro ⟨S, ⟨decS, hScomp⟩, hA, hB⟩
  let _ : DecidablePred S := decS
  let diag : ℕ → ℕ := fun n => bif decide (S (Denumerable.ofNat Nat.Partrec.Code n, n)) then 1 else 0
  have hdiag_comp : Computable diag :=
    Computable.cond
      (hScomp.comp (Computable.pair (Primrec.ofNat Nat.Partrec.Code).to_comp Computable.id))
      (Computable.const 1) (Computable.const 0)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hdiag_comp.partrec)
  let n₀ : ℕ := Encodable.encode c
  have hc_eval : c.eval n₀ = Part.some (diag n₀) := congrFun hc n₀
  have hof : Denumerable.ofNat Nat.Partrec.Code n₀ = c := Denumerable.ofNat_encode c
  by_cases hSn : S (c, n₀)
  · have h1 : diag n₀ = 1 := by simp [diag, hof, hSn]
    have hmem1 : RecInsepB (c, n₀) := by
      show 1 ∈ c.eval n₀
      rw [hc_eval, h1]; exact Part.mem_some 1
    exact hB (c, n₀) hmem1 hSn
  · have h0 : diag n₀ = 0 := by simp [diag, hof, hSn]
    have hmem0 : RecInsepA (c, n₀) := by
      show 0 ∈ c.eval n₀
      rw [hc_eval, h0]; exact Part.mem_some 0
    exact hSn (hA (c, n₀) hmem0)

/-! ### 1C. The 32-Clause Finite Consistent Horn Theory with NO Computable Model AT ALL -/

private abbrev iPos (A : OpenInsepAtom) : OpenInsepLit := ⟨A, false⟩
private abbrev iNeg (A : OpenInsepAtom) : OpenInsepLit := ⟨A, true⟩

def liftUnivClause (C : OpenUnivClause) : OpenInsepClause :=
  C.map fun L => ⟨.base L.atom, L.neg⟩

/-- The 32 finite first-order Horn clauses:
    30 step clauses from `univSourceClauses false` + 2 separation clauses:
    - `Sep(c, x) ∨ ¬ evalAt(t, c, x, 0)`
    - `¬ Sep(c, x) ∨ ¬ evalAt(t, c, x, 1)`. -/
def insepSourceClauses : List OpenInsepClause :=
  (univSourceClauses false).map liftUnivClause ++
  [ [iPos (.sep (.var 1) (.var 2)), iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) .z))],
    [iNeg (.sep (.var 1) (.var 2)), iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) (.s .z)))] ]

theorem insepSourceClauses_length : insepSourceClauses.length = 32 := by
  decide

def insepGndClauses : Set (ResClause InsepAtom) :=
  { C | ∃ schema ∈ insepSourceClauses, ∃ γ : Fin 11 → UnivTerm, C = groundInsepClause γ schema }

/-- Intended Herbrand model of `insepSourceClauses` (witnessing consistency!). -/
def insepIntended : Set InsepAtom :=
  { A | match A with
    | .base B => B ∈ univIntended false
    | .sep c n => ∃ code x, c = .ofCode code ∧ n = .num x ∧ RecInsepA (code, x) }

theorem insepSourceClauses_consistent :
    ∀ C ∈ insepGndClauses, ResClause.holds insepIntended C := by
  rintro C ⟨schema, hmem, γ, rfl⟩
  suffices hraw : ∃ L ∈ schema, (⟨L.atom.ground γ, L.neg⟩ : ResLit InsepAtom).holds insepIntended by
    obtain ⟨L, hL, hholds⟩ := hraw
    exact ⟨⟨L.atom.ground γ, L.neg⟩, List.mem_dedup.mpr (List.mem_map.mpr ⟨L, hL, rfl⟩), hholds⟩
  unfold insepSourceClauses at hmem
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨s, hs, rfl⟩ | rfl | rfl
  · have hmod := (@ordResCandidate_models_and_least UnivAtom univAtomLPOOrder univAtomLPO_wf _
      (univGndClauses_strictlyHeadMaximalHorn false)).1
    have hC : groundUnivClause γ s ∈ univGndClauses false := ⟨s, hs, γ, rfl⟩
    obtain ⟨L, hL, hholds⟩ := hmod _ hC
    change ResLit.holds (univCandidate false) L at hholds
    rw [univCandidate_eq_univIntended] at hholds
    obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hL)
    exact ⟨⟨.base L0.atom, L0.neg⟩, List.mem_map.mpr ⟨L0, hL0, rfl⟩, by
      cases hneg : L0.neg <;> simp_all [ResLit.holds, OpenInsepAtom.ground, insepIntended]⟩
  · -- Clause 31: `Sep(c, x) ∨ ¬ evalAt(t, c, x, 0)`
    by_cases hev : UnivAtom.evalAt (γ 0) (γ 1) (γ 2) .z ∈ univIntended false
    · obtain ⟨k, code, x, y, _, hc, hx, hy, hevn⟩ := hev
      have hy0 : y = 0 := UnivTerm.num_injective hy.symm
      subst hy0
      exact ⟨iPos (.sep (.var 1) (.var 2)), List.mem_cons_self,
        ⟨code, x, hc, hx, Nat.Partrec.Code.evaln_sound hevn⟩⟩
    · exact ⟨iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) .z)),
        List.mem_cons_of_mem _ List.mem_cons_self, hev⟩
  · -- Clause 32: `¬ Sep(c, x) ∨ ¬ evalAt(t, c, x, 1)`
    by_cases hev : UnivAtom.evalAt (γ 0) (γ 1) (γ 2) (.s .z) ∈ univIntended false
    · obtain ⟨k, code, x, y, _, hc, hx, hy, hevn⟩ := hev
      have hy1 : y = 1 := UnivTerm.num_injective hy.symm
      subst hy1
      refine ⟨iNeg (.sep (.var 1) (.var 2)), List.mem_cons_self, ?_⟩
      rintro ⟨code', x', hc', hx', hA0⟩
      rw [UnivTerm.ofCode_injective (hc'.symm.trans hc),
          UnivTerm.num_injective (hx'.symm.trans hx)] at hA0
      exact recInsep_disjoint (code, x) ⟨hA0, Nat.Partrec.Code.evaln_sound hevn⟩
    · exact ⟨iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) (.s .z))),
        List.mem_cons_of_mem _ List.mem_cons_self, hev⟩

/-- **Every ground Herbrand model `I` of `insepGndClauses` forces `Sep` to separate `RecInsepA` and `RecInsepB`!** -/
theorem insep_ground_model_separates {I : Set InsepAtom}
    (hI : ∀ C ∈ insepGndClauses, ResClause.holds I C) :
    (∀ p, RecInsepA p → InsepAtom.sep (.ofCode p.1) (.num p.2) ∈ I) ∧
    (∀ p, RecInsepB p → InsepAtom.sep (.ofCode p.1) (.num p.2) ∉ I) := by
  have hbase_sub : univCandidate false ⊆ { B : UnivAtom | InsepAtom.base B ∈ I } := by
    have hleast := (@ordResCandidate_models_and_least UnivAtom univAtomLPOOrder univAtomLPO_wf _
      (univGndClauses_strictlyHeadMaximalHorn false)).2
    refine hleast _ ?_
    rintro C ⟨s, hs, γ, rfl⟩
    have hC : groundInsepClause γ (liftUnivClause s) ∈ insepGndClauses :=
      ⟨liftUnivClause s, List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩), γ, rfl⟩
    obtain ⟨L, hL, hholds⟩ := hI _ hC
    obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hL)
    obtain ⟨Lu, hLu, rfl⟩ := List.mem_map.mp hL0
    refine ⟨⟨Lu.atom.ground γ, Lu.neg⟩, List.mem_dedup.mpr (List.mem_map.mpr ⟨Lu, hLu, rfl⟩), ?_⟩
    cases hneg : Lu.neg <;> simp_all [ResLit.holds, OpenInsepAtom.ground]
  constructor
  · rintro ⟨c, x⟩ hA
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hA
    have hev : InsepAtom.base (.evalAt (.num k) (.ofCode c) (.num x) .z) ∈ I :=
      hbase_sub (by
        rw [univCandidate_eq_univIntended]
        exact ⟨k, c, x, 0, rfl, rfl, rfl, rfl, hk⟩)
    let γ : Fin 11 → UnivTerm := fun i =>
      match i.val with | 0 => .num k | 1 => .ofCode c | _ => .num x
    have hC : groundInsepClause γ [iPos (.sep (.var 1) (.var 2)),
        iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) .z))] ∈ insepGndClauses :=
      ⟨_, List.mem_append_right _ List.mem_cons_self, γ, rfl⟩
    obtain ⟨L, hL, hholds⟩ := hI _ hC
    have hL' := List.mem_dedup.mp hL
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl
    · exact hholds
    · exact absurd hev hholds
  · rintro ⟨c, x⟩ hB hSep
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hB
    have hev : InsepAtom.base (.evalAt (.num k) (.ofCode c) (.num x) (.s .z)) ∈ I :=
      hbase_sub (by
        rw [univCandidate_eq_univIntended]
        exact ⟨k, c, x, 1, rfl, rfl, rfl, rfl, hk⟩)
    let γ : Fin 11 → UnivTerm := fun i =>
      match i.val with | 0 => .num k | 1 => .ofCode c | _ => .num x
    have hC : groundInsepClause γ [iNeg (.sep (.var 1) (.var 2)),
        iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) (.s .z)))] ∈ insepGndClauses :=
      ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), γ, rfl⟩
    obtain ⟨L, hL, hholds⟩ := hI _ hC
    have hL' := List.mem_dedup.mp hL
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl
    · exact hholds hSep
    · exact hholds hev

/-- **Theorem B4.0a (No Computable Ground Herbrand Model)**:
    The 32-clause consistent finite Horn theory `insepSourceClauses` has NO computable ground Herbrand model! -/
theorem insep_no_computable_ground_model :
    ¬ ComputableGroundModel insepGndClauses := by
  rintro ⟨I, ⟨decI, hIcomp⟩, hImod⟩
  let _ : DecidablePred (fun A => A ∈ I) := decI
  have ⟨hA, hB⟩ := insep_ground_model_separates hImod
  have hmk : Computable (fun p : Nat.Partrec.Code × ℕ => InsepAtom.sep (.ofCode p.1) (.num p.2)) := by
    have henc : Computable (fun p : Nat.Partrec.Code × ℕ =>
        Encodable.encode (InsepAtom.sep (.ofCode p.1) (.num p.2))) := by
      have heq : (fun p : Nat.Partrec.Code × ℕ => Encodable.encode (InsepAtom.sep (.ofCode p.1) (.num p.2))) =
          fun p => 2 * Nat.pair (Encodable.encode (UnivTerm.ofCode p.1)) (Encodable.encode (UnivTerm.num p.2)) + 1 :=
        funext fun _ => rfl
      rw [heq]
      exact Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec₂.natPair.to_comp.comp
            (Computable.encode.comp (primrec_ofCode.to_comp.comp Computable.fst))
            (Computable.encode.comp (computable_univTerm_num.comp Computable.snd))))
        (Computable.const 1)
    exact Computable.of_eq ((Primrec.ofNat InsepAtom).to_comp.comp henc) fun p =>
      Denumerable.ofNat_encode _
  exact no_computable_separator ⟨fun p => InsepAtom.sep (.ofCode p.1) (.num p.2) ∈ I,
    ⟨inferInstance, hIcomp.comp hmk⟩, hA, hB⟩

/-- **Theorem B4.0b (No Computable Full First-Order Model — Including Non-Standard Domains!)**:
    The 32-clause consistent finite Horn theory `insepSourceClauses` has NO computable full
    first-order structure AT ALL (over ANY computable domain `D`, computable equality, computable
    function symbols, and computable predicate symbols)! -/
theorem insep_no_computable_full_fo_model :
    ¬ ∃ M : ComputableFullInsepStructure, M.models insepSourceClauses := by
  rintro ⟨M, hM⟩
  -- Pull back `M` along `evalGroundTerm` to a Herbrand interpretation on `InsepAtom`!
  let I : Set InsepAtom :=
    { A | match A with
      | .base (.nat x) => M.natD (M.evalGroundTerm x)
      | .base (.isCode c) => M.isCodeD (M.evalGroundTerm c)
      | .base (.le x y) => M.leD (M.evalGroundTerm x) (M.evalGroundTerm y)
      | .base (.lt x y) => M.ltD (M.evalGroundTerm x) (M.evalGroundTerm y)
      | .base (.add x y w) => M.addD (M.evalGroundTerm x) (M.evalGroundTerm y) (M.evalGroundTerm w)
      | .base (.mul x y w) => M.mulD (M.evalGroundTerm x) (M.evalGroundTerm y) (M.evalGroundTerm w)
      | .base (.pairRel a b p) => M.pairRelD (M.evalGroundTerm a) (M.evalGroundTerm b) (M.evalGroundTerm p)
      | .base (.evalAt t c n v) =>
          M.evalAtD (M.evalGroundTerm t) (M.evalGroundTerm c) (M.evalGroundTerm n) (M.evalGroundTerm v)
      | .base (.haltsCode c n) => M.haltsCodeD (M.evalGroundTerm c) (M.evalGroundTerm n)
      | .sep c n => M.sepD (M.evalGroundTerm c) (M.evalGroundTerm n) }
  have hImod : ∀ C ∈ insepGndClauses, ResClause.holds I C := by
    rintro C ⟨schema, hmem, γ, rfl⟩
    obtain ⟨L, hL, hholds⟩ := hM schema hmem (fun i => M.evalGroundTerm (γ i))
    refine ⟨⟨L.atom.ground γ, L.neg⟩, List.mem_dedup.mpr (List.mem_map.mpr ⟨L, hL, rfl⟩), ?_⟩
    have hAtom_iff : M.holdsAtom (fun i => M.evalGroundTerm (γ i)) L.atom ↔ L.atom.ground γ ∈ I := by
      cases L.atom with
      | sep c n =>
          simp [ComputableFullInsepStructure.holdsAtom, OpenInsepAtom.ground, I,
            ComputableFullInsepStructure.evalTerm_ground]
      | base A =>
          cases A <;> simp [ComputableFullInsepStructure.holdsAtom,
            ComputableFullInsepStructure.holdsUnivAtom, OpenInsepAtom.ground,
            OpenUnivAtom.ground, I, ComputableFullInsepStructure.evalTerm_ground]
    cases hneg : L.neg
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hholds
      exact hAtom_iff.mp hholds
    · simp only [hneg, ↓reduceIte] at hholds
      exact fun hm => hholds (hAtom_iff.mpr hm)
  have ⟨hA, hB⟩ := insep_ground_model_separates hImod
  obtain ⟨decSep, hSepComp⟩ := M.sepD_comp
  let _ : DecidablePred (fun p : M.D × M.D => M.sepD p.1 p.2) := decSep
  let hMap : Nat.Partrec.Code × ℕ → M.D × M.D := fun p =>
    (M.evalGroundTerm (.ofCode p.1), M.evalGroundTerm (.num p.2))
  have hMapComp : Computable hMap := Computable.pair
    (M.computable_evalCode.comp Computable.fst)
    (M.computable_evalNum.comp Computable.snd)
  have hScomp : ComputablePred (fun p : Nat.Partrec.Code × ℕ =>
      M.sepD (M.evalGroundTerm (.ofCode p.1)) (M.evalGroundTerm (.num p.2))) :=
    ⟨fun p => decSep (hMap p), hSepComp.comp hMapComp⟩
  exact no_computable_separator ⟨_, hScomp, hA, hB⟩

/-! ## Part 2: Uniform Positive Computable-Model Subclasses -/

/-- **Theorem B4.1a (Undecidable Designated Candidate $\not\Rightarrow$ No Computable Model!)**:
    Even though the designated Bachmair–Ganzinger candidate model `univCandidate true` of
    `univSourceClauses true` (31 LPO-saturated clauses) is $\Sigma^0_1$-complete and NOT computable
    (`posUnivDiag_not_computable`), the SAME theory admits the trivial computable Herbrand model
    `Set.univ` (every ground atom true)! -/
theorem univTrue_admits_computable_ground_model :
    ComputableGroundModel (univGndClauses true) := by
  refine ⟨Set.univ, ⟨fun _ => isTrue trivial, Computable.const true⟩, ?_⟩
  intro C hC
  obtain ⟨_, A, hpos, _⟩ := univGndClauses_strictlyHeadMaximalHorn true C hC
  exact ⟨⟨A, false⟩, hpos.1, trivial⟩

/-- **Theorem B4.1b (Computable 1-Element Full FO Model of `univSourceClauses true`)**:
    `univSourceClauses true` even admits a 1-element computable full FO model (`D = Unit`, all
    predicates constantly `True`)! -/
def unitTrueFullModel : ComputableFullInsepStructure where
  D := Unit
  eqRel := Eq
  eq_equiv := eq_equivalence
  eq_comp := ⟨inferInstance, (PrimrecPred.decide Primrec.eq).to_comp⟩
  zD := ()
  sD := fun _ => ()
  czeroD := ()
  csuccD := ()
  cleftD := ()
  crightD := ()
  crfindD := fun _ => ()
  cpairD := fun _ _ => ()
  ccompD := fun _ _ => ()
  cprecD := fun _ _ => ()
  sD_comp := Computable.const ()
  crfindD_comp := Computable.const ()
  cpairD_comp := Computable.const ()
  ccompD_comp := Computable.const ()
  cprecD_comp := Computable.const ()
  natD := fun _ => True
  isCodeD := fun _ => True
  leD := fun _ _ => True
  ltD := fun _ _ => True
  addD := fun _ _ _ => True
  mulD := fun _ _ _ => True
  pairRelD := fun _ _ _ => True
  evalAtD := fun _ _ _ _ => True
  haltsCodeD := fun _ _ => True
  sepD := fun _ _ => True
  natD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  isCodeD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  leD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  ltD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  addD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  mulD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  pairRelD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  evalAtD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  haltsCodeD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩
  sepD_comp := ⟨fun _ => isTrue trivial, Computable.const true⟩

theorem univTrue_admits_computable_full_model :
    unitTrueFullModel.models ((univSourceClauses true).map liftUnivClause) := by
  intro C hC ρ
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hC
  have hC0 := univGndClauses_strictlyHeadMaximalHorn true (groundUnivClause (fun _ => .z) s)
    ⟨s, hs, fun _ => .z, rfl⟩
  obtain ⟨_, A, hA, _⟩ := hC0
  obtain ⟨L, hL, hLeq⟩ := List.mem_map.mp (List.mem_dedup.mp hA.1)
  have hneg : L.neg = false := congrArg ResLit.neg hLeq
  refine ⟨⟨.base L.atom, false⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨L, hL, by simp [hneg]⟩
  · cases L.atom <;> trivial

/-- **Theorem B4.2a (All-Has-Positive $\implies$ Trivial Computable Model `Set.univ`)**: -/
theorem allHasPos_computable_model {Atom : Type*} [Primcodable Atom] (N : Set (ResClause Atom))
    (hpos : ∀ C ∈ N, ∃ A, ({ atom := A, neg := false } : ResLit Atom) ∈ C) :
    ComputableGroundModel N :=
  ⟨Set.univ, ⟨fun _ => isTrue trivial, Computable.const true⟩, fun C hC =>
    let ⟨A, hA⟩ := hpos C hC
    ⟨⟨A, false⟩, hA, trivial⟩⟩

/-- **Theorem B4.2b (All-Has-Negative $\implies$ Trivial Computable Model `∅`)**: -/
theorem allHasNeg_computable_model {Atom : Type*} [Primcodable Atom] (N : Set (ResClause Atom))
    (hneg : ∀ C ∈ N, ∃ A, ({ atom := A, neg := true } : ResLit Atom) ∈ C) :
    ComputableGroundModel N :=
  ⟨∅, ⟨fun _ => isFalse id, Computable.const false⟩, fun C hC =>
    let ⟨A, hA⟩ := hneg C hC
    ⟨⟨A, true⟩, hA, id⟩⟩

/-- **Necessity Corollary**: Any clause set `N` with NO computable ground model MUST contain
    BOTH an all-positive clause AND an all-negative clause! -/
theorem no_computable_model_requires_allPos_and_allNeg {Atom : Type*} [Primcodable Atom]
    (N : Set (ResClause Atom)) (hno : ¬ ComputableGroundModel N) :
    (∃ C ∈ N, ∀ L ∈ C, L.neg = false) ∧ (∃ C ∈ N, ∀ L ∈ C, L.neg = true) := by
  constructor
  · by_contra hall
    push Not at hall
    apply hno
    refine allHasNeg_computable_model N fun C hC => ?_
    obtain ⟨L, hL, hne⟩ := hall C hC
    cases hn : L.neg with
    | false => exact absurd hn hne
    | true => exact ⟨L.atom, by cases L; simp at hn; subst hn; exact hL⟩
  · by_contra hall
    push Not at hall
    apply hno
    refine allHasPos_computable_model N fun C hC => ?_
    obtain ⟨L, hL, hne⟩ := hall C hC
    cases hn : L.neg with
    | true => exact absurd hn hne
    | false => exact ⟨L.atom, by cases L; simp at hn; subst hn; exact hL⟩

/-! ### 2B. Minimum-Constant Witness Lemma & Stratified Hybrid Computable Model Theorem -/

/-- A literal `L` is maximal in `C` (in the atom linear order) when `L ∈ C` and every literal
    in `C` has atom `≤ L.atom`. -/
def HasMaxLit {Atom : Type*} [LinearOrder Atom] (C : ResClause Atom) (L : ResLit Atom) : Prop :=
  L ∈ C ∧ ∀ L' ∈ C, L'.atom ≤ L.atom

/-- Every nonempty ground clause has at least one maximal literal in the atom order. -/
theorem exists_hasMaxLit {Atom : Type*} [LinearOrder Atom] (C : ResClause Atom) (hne : C ≠ []) :
    ∃ L, HasMaxLit C L := by
  induction C with
  | nil => exact absurd rfl hne
  | cons L tl ih =>
      cases tl with
      | nil =>
          exact ⟨L, List.mem_cons_self, fun L' hL' => by
            simp only [List.mem_singleton] at hL'; subst hL'; exact le_rfl⟩
      | cons L₂ tl' =>
          obtain ⟨Lm, hLm_in, hLm_max⟩ := ih (List.cons_ne_nil L₂ tl')
          by_cases hle : L.atom ≤ Lm.atom
          · refine ⟨Lm, List.mem_cons_of_mem _ hLm_in, fun L' hL' => ?_⟩
            rcases List.mem_cons.mp hL' with rfl | htl
            · exact hle
            · exact hLm_max L' htl
          · have hlt : Lm.atom ≤ L.atom := le_of_not_ge hle
            refine ⟨L, List.mem_cons_self, fun L' hL' => ?_⟩
            rcases List.mem_cons.mp hL' with rfl | htl
            · exact le_rfl
            · exact le_trans (hLm_max L' htl) hlt

/-- The set of ground atoms occurring as a maximal positive literal of some clause in `N`. -/
def eligiblePosAtoms {Atom : Type*} [LinearOrder Atom] (N : Set (ResClause Atom)) : Set Atom :=
  { A | ∃ C ∈ N, HasMaxLit C ⟨A, false⟩ }

/-- The set of ground atoms occurring as a maximal negative literal of some clause in `N`. -/
def eligibleNegAtoms {Atom : Type*} [LinearOrder Atom] (N : Set (ResClause Atom)) : Set Atom :=
  { A | ∃ C ∈ N, HasMaxLit C ⟨A, true⟩ }

/-- Every clause `C` with a maximal positive literal is automatically satisfied by `eligiblePosAtoms N`. -/
theorem eligiblePosAtoms_models_posMax {Atom : Type*} [LinearOrder Atom] {N : Set (ResClause Atom)}
    {C : ResClause Atom} (hC : C ∈ N) {A : Atom} (hmax : HasMaxLit C ⟨A, false⟩) :
    ResClause.holds (eligiblePosAtoms N) C :=
  ⟨⟨A, false⟩, hmax.1, ⟨C, hC, hmax⟩⟩

/-- **Theorem B4.3 (Stratified Hybrid Computable Model Theorem)**:
    Let `N` be ANY ground clause set admitting a model `I₀` (for instance, `OrdResCandidate N`
    for any consistent ordered-resolution-saturated `N`), and let `U : Set Atom` be ANY
    downward-closed computable lower stratum (`∀ A ∈ U, ∀ B ≤ A, B ∈ U`) such that:
    1. `I₀ ∩ U` is computable (`ComputablePred`),
    2. `eligiblePosAtoms N` is computable (`ComputablePred`), and
    3. `eligiblePosAtoms N ∩ eligibleNegAtoms N ⊆ U` (no positive-negative maximal overlap
       above `U`).
    Then the hybrid Herbrand interpretation
    `I_hyb := (I₀ ∩ U) ∪ (eligiblePosAtoms N \ U)`
    is a **COMPUTABLE HERBRAND MODEL** of `N`! -/
theorem stratified_hybrid_computable_model {Atom : Type*} [Primcodable Atom] [LinearOrder Atom]
    (N : Set (ResClause Atom)) (hcons : [] ∉ N)
    (I₀ : Set Atom) (hI₀_mod : ∀ C ∈ N, ResClause.holds I₀ C)
    (U : Set Atom)
    (hU_down : ∀ A ∈ U, ∀ B, B ≤ A → B ∈ U)
    (hU_comp : ComputablePred (fun A => A ∈ U))
    (hI₀_U_comp : ComputablePred (fun A => A ∈ I₀ ∧ A ∈ U))
    (hEpos_comp : ComputablePred (fun A => A ∈ eligiblePosAtoms N))
    (hOverlap : eligiblePosAtoms N ∩ eligibleNegAtoms N ⊆ U) :
    ComputableGroundModel N := by
  let I_hyb : Set Atom := { A | (A ∈ U ∧ A ∈ I₀) ∨ (A ∉ U ∧ A ∈ eligiblePosAtoms N) }
  have hI_comp : ComputablePred (fun A => A ∈ I_hyb) := by
    obtain ⟨dU, hU⟩ := hU_comp
    obtain ⟨dC, hC⟩ := hI₀_U_comp
    obtain ⟨dE, hE⟩ := hEpos_comp
    let _ : DecidablePred (fun A => A ∈ U) := dU
    let _ : DecidablePred (fun A => A ∈ I₀ ∧ A ∈ U) := dC
    let _ : DecidablePred (fun A => A ∈ eligiblePosAtoms N) := dE
    let f : Atom → Bool := fun A =>
      bif decide (A ∈ U) then decide (A ∈ I₀ ∧ A ∈ U)
      else decide (A ∈ eligiblePosAtoms N)
    have hf : Computable f := Computable.cond hU hC hE
    have hiff : ∀ A, f A = true ↔ A ∈ I_hyb := by
      intro A
      by_cases hAU : A ∈ U
      · simp [f, I_hyb, hAU]
      · simp [f, I_hyb, hAU]
    exact ComputablePred.of_eq (Computable.computablePred (by simpa [decide_eq_true_eq] using hf)) hiff
  refine ⟨I_hyb, hI_comp, fun C hC => ?_⟩
  have hCne : C ≠ [] := fun hnil => hcons (hnil ▸ hC)
  obtain ⟨Lmax, hmax⟩ := exists_hasMaxLit C hCne
  by_cases hmaxU : Lmax.atom ∈ U
  · -- Entire clause lies in the downward-closed stratum `U`, where `I_hyb` agrees with `I₀`!
    obtain ⟨L, hL, hholds⟩ := hI₀_mod C hC
    have hLU : L.atom ∈ U := hU_down Lmax.atom hmaxU L.atom (hmax.2 L hL)
    refine ⟨L, hL, ?_⟩
    cases hneg : L.neg
    · simp only [ResLit.holds, hneg, Bool.false_eq_true, ↓reduceIte] at hholds ⊢
      exact Or.inl ⟨hLU, hholds⟩
    · simp only [ResLit.holds, hneg, ↓reduceIte] at hholds ⊢
      rintro (⟨_, h1⟩ | ⟨hnot, _⟩)
      · exact hholds h1
      · exact hnot hLU
  · -- Maximal atom `Lmax.atom ∉ U`!
    cases hneg : Lmax.neg with
    | false =>
        have hmaxPos : HasMaxLit C ⟨Lmax.atom, false⟩ := by
          cases Lmax; simp at hneg; subst hneg; exact hmax
        refine ⟨⟨Lmax.atom, false⟩, hmaxPos.1, ?_⟩
        exact Or.inr ⟨hmaxU, ⟨C, hC, hmaxPos⟩⟩
    | true =>
        have hmaxNeg : HasMaxLit C ⟨Lmax.atom, true⟩ := by
          cases Lmax; simp at hneg; subst hneg; exact hmax
        refine ⟨⟨Lmax.atom, true⟩, hmaxNeg.1, ?_⟩
        rintro (⟨hU, _⟩ | ⟨_, hEpos⟩)
        · exact hmaxU hU
        · exact hmaxU (hOverlap ⟨hEpos, ⟨C, hC, hmaxNeg⟩⟩)

/-- **Corollary B4.3a (Resolution-Free Saturated Theories Always Have a Computable Model!)**:
    Whenever `eligiblePosAtoms N` is computable and disjoint from `eligibleNegAtoms N`
    (no ground resolution step enabled), `eligiblePosAtoms N` itself is a computable
    Herbrand model of `N`! -/
theorem resolutionFree_computable_model {Atom : Type*} [Primcodable Atom] [LinearOrder Atom]
    (N : Set (ResClause Atom)) (hcons : [] ∉ N)
    (hEpos_comp : ComputablePred (fun A => A ∈ eligiblePosAtoms N))
    (hDisj : ∀ A, ¬ (A ∈ eligiblePosAtoms N ∧ A ∈ eligibleNegAtoms N)) :
    ComputableGroundModel N := by
  refine ⟨eligiblePosAtoms N, hEpos_comp, fun C hC => ?_⟩
  have hCne : C ≠ [] := fun hnil => hcons (hnil ▸ hC)
  obtain ⟨Lmax, hmax⟩ := exists_hasMaxLit C hCne
  cases hneg : Lmax.neg with
  | false =>
      have hmaxPos : HasMaxLit C ⟨Lmax.atom, false⟩ := by
        cases Lmax; simp at hneg; subst hneg; exact hmax
      exact ⟨⟨Lmax.atom, false⟩, hmaxPos.1, ⟨C, hC, hmaxPos⟩⟩
  | true =>
      have hmaxNeg : HasMaxLit C ⟨Lmax.atom, true⟩ := by
        cases Lmax; simp at hneg; subst hneg; exact hmax
      exact ⟨⟨Lmax.atom, true⟩, hmaxNeg.1, fun hEpos => hDisj Lmax.atom ⟨hEpos, ⟨C, hC, hmaxNeg⟩⟩⟩

/-- **Corollary B4.3b (Dual Eligible-Negative Complement Model)**:
    Whenever `eligibleNegAtoms N` is computable and disjoint from `eligiblePosAtoms N`,
    its complement `(eligibleNegAtoms N)ᶜ` is ALSO a computable Herbrand model of `N`! -/
theorem eligibleNeg_complement_computable_model {Atom : Type*} [Primcodable Atom] [LinearOrder Atom]
    (N : Set (ResClause Atom)) (hcons : [] ∉ N)
    (hEneg_comp : ComputablePred (fun A => A ∈ eligibleNegAtoms N))
    (hDisj : ∀ A, ¬ (A ∈ eligiblePosAtoms N ∧ A ∈ eligibleNegAtoms N)) :
    ComputableGroundModel N := by
  obtain ⟨dN, hN⟩ := hEneg_comp
  let _ : DecidablePred (fun A => A ∈ eligibleNegAtoms N) := dN
  have hComp : ComputablePred (fun A => A ∉ eligibleNegAtoms N) :=
    ComputablePred.of_eq
      (Computable.computablePred (p := fun A => !decide (A ∈ eligibleNegAtoms N) = true)
        (by simpa [decide_eq_true_eq] using Primrec.not.to_comp.comp hN))
      (fun A => by by_cases h : A ∈ eligibleNegAtoms N <;> simp [h])
  refine ⟨(eligibleNegAtoms N)ᶜ, hComp, fun C hC => ?_⟩
  have hCne : C ≠ [] := fun hnil => hcons (hnil ▸ hC)
  obtain ⟨Lmax, hmax⟩ := exists_hasMaxLit C hCne
  cases hneg : Lmax.neg with
  | false =>
      have hmaxPos : HasMaxLit C ⟨Lmax.atom, false⟩ := by
        cases Lmax; simp at hneg; subst hneg; exact hmax
      exact ⟨⟨Lmax.atom, false⟩, hmaxPos.1, fun hEneg => hDisj Lmax.atom ⟨⟨C, hC, hmaxPos⟩, hEneg⟩⟩
  | true =>
      have hmaxNeg : HasMaxLit C ⟨Lmax.atom, true⟩ := by
        cases Lmax; simp at hneg; subst hneg; exact hmax
      exact ⟨⟨Lmax.atom, true⟩, hmaxNeg.1, fun hn => hn ⟨C, hC, hmaxNeg⟩⟩

/-! ### 2C. Minimum-Constant Witness Lemma for Concrete LPO (Effective Decidability of `E^+(N)`) -/

/-- Minimum-constant property for LPO: if `cMin : σ.constants` has minimal precedence
    (`∀ sym, sym ≠ .inl cMin → spec.prec (.inl cMin) < spec.prec sym`), then EVERY ground term `t`
    satisfies `t = .const cMin ∨ lpoGroundGt spec t (.const cMin)`! -/
theorem lpo_minConst_le_all {σ : LPSignature} (spec : LPOSpec σ)
    (cMin : σ.constants)
    (hmin : ∀ sym : SymId σ, sym ≠ .inl cMin → spec.prec (.inl cMin) < spec.prec sym) :
    ∀ t : GroundTerm σ, t = .const cMin ∨ lpoGroundGt spec t (.const cMin) := by
  intro t
  cases t with
  | const d =>
      by_cases hd : d = cMin
      · exact Or.inl (congrArg GroundTerm.const hd)
      · right
        unfold lpoGroundGt
        exact hmin (.inl d) (fun h => hd (Sum.inl.inj h))
  | app f args =>
      right
      unfold lpoGroundGt
      exact Or.inr (hmin (.inr f) (by simp))

def lpoLe {σ : LPSignature} (spec : LPOSpec σ) (s t : GroundTerm σ) : Prop :=
  s = t ∨ lpoGroundGt spec t s

private theorem lpo_gt_of_gt_le {σ : LPSignature} (spec : LPOSpec σ)
    {a b c : GroundTerm σ} (hab : lpoGroundGt spec a b) (hbc : lpoLe spec c b) :
    lpoGroundGt spec a c := by
  rcases hbc with rfl | h2
  · exact hab
  · exact lpoGroundGt_trans spec hab h2

/-- Context-monotonicity of `lpoGroundGt`: replacing arguments by `≥_LPO` terms produces a `≥_LPO` result! -/
theorem lpoLe_app_mono {σ : LPSignature} (spec : LPOSpec σ)
    (f : σ.functionSymbols) (args₁ args₂ : Fin (σ.functionArity f) → GroundTerm σ)
    (h : ∀ i, lpoLe spec (args₁ i) (args₂ i)) :
    lpoLe spec (.app f args₁) (.app f args₂) := by
  by_cases hall : ∀ i, args₁ i = args₂ i
  · left; congr 1; funext i; exact hall i
  · right
    push Not at hall
    have hex : ∃ n : ℕ, ∃ hn : n < σ.functionArity f, args₁ ⟨n, hn⟩ ≠ args₂ ⟨n, hn⟩ := by
      obtain ⟨i, hi⟩ := hall; exact ⟨i.val, i.isLt, hi⟩
    classical
    let n₀ := Nat.find hex
    obtain ⟨hn₀_lt, hne₀⟩ := Nat.find_spec hex
    let i₀ : Fin (σ.functionArity f) := ⟨n₀, hn₀_lt⟩
    have hgt₀ : lpoGroundGt spec (args₂ i₀) (args₁ i₀) :=
      (h i₀).resolve_left hne₀
    have hpref : ∀ j : Fin (σ.functionArity f), j < i₀ → args₂ j = args₁ j := by
      intro j hj
      by_contra hneq
      have hle : n₀ ≤ j.val := Nat.find_min' hex ⟨j.isLt, Ne.symm hneq⟩
      exact Nat.not_lt.mpr hle hj
    unfold lpoGroundGt
    right; right
    refine ⟨rfl, ⟨i₀, hpref, hgt₀⟩, fun j => ?_⟩
    exact lpo_gt_of_gt_le spec (lpoGroundGt_subterm spec f args₂ j) (h j)

/-- **Substitution Monotonicity for LPO**: pointwise `γ₁ ≤_LPO γ₂` lifts to every open term `u : Term σ`! -/
theorem lpoLe_groundTerm_mono {σ : LPSignature} (spec : LPOSpec σ)
    {γ₁ γ₂ : Grounding σ} (hγ : ∀ v, lpoLe spec (γ₁ v) (γ₂ v)) (u : Term σ) :
    lpoLe spec (γ₁.groundTerm u) (γ₂.groundTerm u) := by
  induction u with
  | var v => exact hγ v
  | const c => exact Or.inl rfl
  | app f args ih => exact lpoLe_app_mono spec f _ _ ih

/-- **Minimum-Constant Witness Lemma (Track B4 — Effective Decidability of `E^+(N)` under LPO!)**:
    Given a ground atom `A`, an extra-variable list of side terms `sides : List (Term σ)`,
    and any fixed partial assignment `γ₀` for the variables occurring in `A` (`fixed : σ.vars → Bool`):
    there EXISTS a ground extension `γ` of `γ₀` making `A >_LPO γ.groundTerm u` for every `u ∈ sides`
    **IF AND ONLY IF** the single computable substitution sending every non-fixed variable to
    the minimum constant `cMin` satisfies `A >_LPO γMin.groundTerm u` for every `u ∈ sides`! -/
theorem exists_lpo_extension_iff_minConst {σ : LPSignature}
    (spec : LPOSpec σ) (cMin : σ.constants)
    (hmin : ∀ sym : SymId σ, sym ≠ .inl cMin → spec.prec (.inl cMin) < spec.prec sym)
    (fixed : σ.vars → Bool) (γ₀ : Grounding σ)
    (A : GroundTerm σ) (sides : List (Term σ)) :
    (∃ γ : Grounding σ, (∀ v, fixed v = true → γ v = γ₀ v) ∧
        ∀ u ∈ sides, lpoGroundGt spec A (γ.groundTerm u)) ↔
    (∀ u ∈ sides, lpoGroundGt spec A
        (Grounding.groundTerm (fun v => if fixed v then γ₀ v else .const cMin) u)) := by
  let γMin : Grounding σ := fun v => if fixed v then γ₀ v else .const cMin
  constructor
  · rintro ⟨γ, hfix, hlt⟩ u hu
    have hle : ∀ v, lpoLe spec (γMin v) (γ v) := by
      intro v
      dsimp only [γMin]
      cases hf : fixed v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases lpo_minConst_le_all spec cMin hmin (γ v) with heq | hgt
        · exact Or.inl heq.symm
        · exact Or.inr hgt
      · simp only [↓reduceIte]
        exact Or.inl (hfix v hf).symm
    exact lpo_gt_of_gt_le spec (hlt u hu) (lpoLe_groundTerm_mono spec hle u)
  · intro hminOk
    exact ⟨γMin, fun v hv => by simp [γMin, hv], hminOk⟩

/-! ## Part 3: Exact Formal Obstructions for Seven Attempted Q2.3 Encodings -/

/-! ### 3A. Obstructions 1 & 2: Direct 1-Predicate Separation (`Sep > evalAt` and `evalAt > Sep`) -/

/-- **Obstruction 1 (`insep_high_sep_not_saturated`)**:
    Under ANY linear order on `InsepAtom` in which `sep (.ofCode .zero) .z` dominates
    `evalAt (.num 1) (.ofCode .zero) .z .z` and `evalAt (.num 1) (.ofCode .zero) .z (.s .z)`
    (e.g., ANY LPO with `prec(sep) > prec(evalAt)`), `insepGndClauses` is **NOT** saturated:
    maximal resolution on `sep` produces `¬ evalAt(1, czero, 0, 0) ∨ ¬ evalAt(1, czero, 0, 1)`,
    which is NOT even semantically subsumed by any clause in `insepGndClauses`! -/
theorem insep_high_sep_not_saturated (ord : LinearOrder InsepAtom)
    (hgt0 : @LT.lt InsepAtom ord.toLT
      (.base (.evalAt (.num 1) (.ofCode .zero) .z .z))
      (.sep (.ofCode .zero) .z))
    (hgt1 : @LT.lt InsepAtom ord.toLT
      (.base (.evalAt (.num 1) (.ofCode .zero) .z (.s .z)))
      (.sep (.ofCode .zero) .z)) :
    ¬ @OrdResSaturated InsepAtom ord inferInstance insepGndClauses := by
  let _ : LinearOrder InsepAtom := ord
  intro hsat
  let c0 := UnivTerm.ofCode .zero
  let A0 : InsepAtom := .base (.evalAt (.num 1) c0 .z .z)
  let A1 : InsepAtom := .base (.evalAt (.num 1) c0 .z (.s .z))
  let S0 : InsepAtom := .sep c0 .z
  let γ : Fin 11 → UnivTerm := fun i => match i.val with | 0 => .num 1 | 1 => c0 | _ => .z
  let C1 : ResClause InsepAtom := [⟨S0, false⟩, ⟨A0, true⟩]
  let C2 : ResClause InsepAtom := [⟨S0, true⟩, ⟨A1, true⟩]
  have hC1 : C1 ∈ insepGndClauses := by
    refine ⟨_, List.mem_append_right _ List.mem_cons_self, γ, ?_⟩
    decide
  have hC2 : C2 ∈ insepGndClauses := by
    refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), γ, ?_⟩
    decide
  have hmax1 : HasStrictMaxPos C1 S0 := by
    refine ⟨List.mem_cons_self, fun L hL hne => ?_⟩
    simp only [C1, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact absurd rfl hne
    · exact hgt0
  have hmax2 : ⟨S0, true⟩ ∈ C2 ∧ ∀ L ∈ C2, L.atom ≤ S0 := by
    refine ⟨List.mem_cons_self, fun L hL => ?_⟩
    simp only [C2, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact le_rfl
    · exact le_of_lt hgt1
  obtain ⟨R, ⟨schema, hs, γ', rfl⟩, hsub⟩ := hsat.1 C1 hC1 C2 hC2 S0 hmax1 hmax2
  -- Show no clause `R ∈ insepGndClauses` implies `[⟨A0, true⟩, ⟨A1, true⟩]`!
  -- Clauses 1..31 all hold in `Set.univ`, which falsifies `[⟨A0, true⟩, ⟨A1, true⟩]`.
  -- Clause 32 holds in `I_nosep := { B | ∀ u v, B ≠ .sep u v }`, which also falsifies `[⟨A0, true⟩, ⟨A1, true⟩]`!
  have hres_false : ∀ I : Set InsepAtom, A0 ∈ I → A1 ∈ I →
      ¬ ResClause.holds I (C1.filter (· ≠ ⟨S0, false⟩) ++ C2.filter (· ≠ ⟨S0, true⟩)) := by
    intro I hA0 hA1 ⟨L, hL, hholds⟩
    simp only [C1, C2, List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hL
    rcases hL with ⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩
    · exact hne rfl
    · exact hholds hA0
    · exact hne rfl
    · exact hholds hA1
  unfold insepSourceClauses at hs
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨su, hsu, rfl⟩ | rfl | rfl
  · apply hres_false Set.univ trivial trivial
    apply hsub
    obtain ⟨_, B, hB, _⟩ := univGndClauses_strictlyHeadMaximalHorn false (groundUnivClause γ' su) ⟨su, hsu, γ', rfl⟩
    obtain ⟨Lu, hLu, hLuEq⟩ := List.mem_map.mp (List.mem_dedup.mp hB.1)
    have hneg : Lu.neg = false := congrArg ResLit.neg hLuEq
    exact ⟨⟨.base (Lu.atom.ground γ'), false⟩,
      List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨.base Lu.atom, false⟩,
        List.mem_map.mpr ⟨Lu, hLu, by simp [hneg]⟩, rfl⟩), trivial⟩
  · apply hres_false Set.univ trivial trivial
    apply hsub
    exact ⟨⟨.sep (γ' 1) (γ' 2), false⟩,
      List.mem_dedup.mpr (List.mem_map.mpr ⟨iPos (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), trivial⟩
  · let I_nosep : Set InsepAtom := { B | match B with | .sep _ _ => False | .base _ => True }
    apply hres_false I_nosep trivial trivial
    apply hsub
    exact ⟨⟨.sep (γ' 1) (γ' 2), true⟩,
      List.mem_dedup.mpr (List.mem_map.mpr ⟨iNeg (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), id⟩

/-- **Obstruction 2 (`insep_low_sep_not_saturated`)**:
    Under ANY linear order on `InsepAtom` in which `evalAt (.num 1) (.ofCode .zero) .z .z`
    dominates BOTH `sep (.ofCode .zero) .z` AND `le .z .z` (e.g., ANY LPO with
    `prec(evalAt) > prec(sep)` and `prec(evalAt) > prec(le)`), `insepGndClauses` is **NOT**
    saturated: `evalAt(1, czero, 0, 0) ∨ ¬ le(0, 0)` resolves immediately with
    `sep(czero, 0) ∨ ¬ evalAt(1, czero, 0, 0)`, producing `¬ le(0, 0) ∨ sep(czero, 0)`,
    which is NOT semantically subsumed by any clause in `insepGndClauses`! -/
theorem insep_low_sep_not_saturated (ord : LinearOrder InsepAtom)
    (hgtSep : @LT.lt InsepAtom ord.toLT
      (.sep (.ofCode .zero) .z)
      (.base (.evalAt (.num 1) (.ofCode .zero) .z .z)))
    (hgtLe : @LT.lt InsepAtom ord.toLT
      (.base (.le .z .z))
      (.base (.evalAt (.num 1) (.ofCode .zero) .z .z))) :
    ¬ @OrdResSaturated InsepAtom ord inferInstance insepGndClauses := by
  let _ : LinearOrder InsepAtom := ord
  intro hsat
  let A0 : InsepAtom := .base (.evalAt (.num 1) .czero .z .z)
  let L0 : InsepAtom := .base (.le .z .z)
  let S0 : InsepAtom := .sep .czero .z
  let γ1 : Fin 11 → UnivTerm := fun _ => .z
  let γ2 : Fin 11 → UnivTerm := fun i => match i.val with | 0 => .num 1 | 1 => .czero | _ => .z
  let C1 : ResClause InsepAtom := [⟨A0, false⟩, ⟨L0, true⟩]
  let C2 : ResClause InsepAtom := [⟨S0, false⟩, ⟨A0, true⟩]
  have hC1 : C1 ∈ insepGndClauses := by
    refine ⟨liftUnivClause [⟨.evalAt (.s (.var 0)) .czero (.var 1) .z, false⟩, ⟨.le (.var 1) (.var 0), true⟩],
      List.mem_append_left _ (List.mem_map.mpr ⟨_, by simp [univSourceClauses], rfl⟩), γ1, ?_⟩
    decide
  have hC2 : C2 ∈ insepGndClauses := by
    refine ⟨_, List.mem_append_right _ List.mem_cons_self, γ2, ?_⟩
    decide
  have hmax1 : HasStrictMaxPos C1 A0 := by
    refine ⟨List.mem_cons_self, fun L hL hne => ?_⟩
    simp only [C1, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact absurd rfl hne
    · exact hgtLe
  have hmax2 : ⟨A0, true⟩ ∈ C2 ∧ ∀ L ∈ C2, L.atom ≤ A0 := by
    refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun L hL => ?_⟩
    simp only [C2, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact le_of_lt hgtSep
    · exact le_rfl
  obtain ⟨R, ⟨schema, hs, γ', rfl⟩, hsub⟩ := hsat.1 C1 hC1 C2 hC2 A0 hmax1 hmax2
  have hres_false : ∀ I : Set InsepAtom, L0 ∈ I → S0 ∉ I →
      ¬ ResClause.holds I (C1.filter (· ≠ ⟨A0, false⟩) ++ C2.filter (· ≠ ⟨A0, true⟩)) := by
    intro I hL0 hS0 ⟨L, hL, hholds⟩
    simp only [C1, C2, List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hL
    rcases hL with ⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩
    · exact hne rfl
    · exact hholds hL0
    · exact hS0 hholds
    · exact hne rfl
  unfold insepSourceClauses at hs
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨su, hsu, rfl⟩ | rfl | rfl
  · let I_noS0 : Set InsepAtom := { B | B ≠ S0 }
    apply hres_false I_noS0 (by decide) (fun h => h rfl)
    apply hsub
    obtain ⟨_, B, hB, _⟩ := univGndClauses_strictlyHeadMaximalHorn false (groundUnivClause γ' su) ⟨su, hsu, γ', rfl⟩
    obtain ⟨Lu, hLu, hLuEq⟩ := List.mem_map.mp (List.mem_dedup.mp hB.1)
    have hneg : Lu.neg = false := congrArg ResLit.neg hLuEq
    refine ⟨⟨.base (Lu.atom.ground γ'), false⟩,
      List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨.base Lu.atom, false⟩,
        List.mem_map.mpr ⟨Lu, hLu, by simp [hneg]⟩, rfl⟩), ?_⟩
    intro heq; dsimp [S0] at heq; cases heq
  · let I_onlyL0 : Set InsepAtom := {L0}
    apply hres_false I_onlyL0 rfl (by decide)
    apply hsub
    refine ⟨⟨.base (.evalAt (γ' 0) (γ' 1) (γ' 2) .z), true⟩,
      List.mem_dedup.mpr (List.mem_map.mpr ⟨iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) .z)),
        List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩), ?_⟩
    intro heq
    have hEq : InsepAtom.base (.evalAt (γ' 0) (γ' 1) (γ' 2) .z) = InsepAtom.base (.le .z .z) := heq
    cases hEq
  · let I_onlyL0 : Set InsepAtom := {L0}
    apply hres_false I_onlyL0 rfl (by decide)
    apply hsub
    refine ⟨⟨.sep (γ' 1) (γ' 2), true⟩,
      List.mem_dedup.mpr (List.mem_map.mpr ⟨iNeg (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), ?_⟩
    intro heq
    have hEq : InsepAtom.sep (γ' 1) (γ' 2) = InsepAtom.base (.le .z .z) := heq
    cases hEq

/-! ### 3B. Obstruction 3: Adding `R_0` Fails Even Bachmair–Ganzinger *Semantic* Redundancy! -/

/-- The 33-clause theory adding `R_0 := ¬ evalAt(t1, c, x, 0) ∨ ¬ evalAt(t2, c, x, 1)`
    to `insepSourceClauses`. -/
def insepPlusR0Clauses : List OpenInsepClause :=
  insepSourceClauses ++
  [ [iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) .z)),
     iNeg (.base (.evalAt (.var 3) (.var 1) (.var 2) (.s .z)))] ]

def insepPlusR0Gnd : Set (ResClause InsepAtom) :=
  { C | ∃ schema ∈ insepPlusR0Clauses, ∃ γ : Fin 11 → UnivTerm, C = groundInsepClause γ schema }

/-- Single-clock perturbed deterministic evaluator at clock `t = 1`:
    identical to `Nat.Partrec.Code.evaln 1` EXCEPT `evalnBad1 .zero 1 = some 1`!
    Crucially, `evalnBad1` is still a **single-valued partial function** (`Option ℕ`), so no
    `(c, n)` can ever evaluate to both `0` and `1`, preserving `R_0` and both `Sep` clauses! -/
def evalnBad1 : Nat.Partrec.Code → ℕ → Option ℕ
  | .zero, 0 => some 0
  | .zero, 1 => some 1
  | .zero, _ + 2 => none
  | .succ, 0 => some 1
  | .succ, _ + 1 => none
  | .left, 0 => some 0
  | .left, _ + 1 => none
  | .right, 0 => some 0
  | .right, _ + 1 => none
  | .pair cf cg, 0 => Nat.pair <$> evalnBad1 cf 0 <*> evalnBad1 cg 0
  | .pair _ _, _ + 1 => none
  | .comp cf cg, 0 => (evalnBad1 cg 0).bind (evalnBad1 cf)
  | .comp _ _, _ + 1 => none
  | .prec cf _, 0 => evalnBad1 cf 0
  | .prec _ _, _ + 1 => none
  | .rfind' cf, 0 => match evalnBad1 cf 0 with | some 0 => some 0 | _ => none
  | .rfind' _, _ + 1 => none

private theorem local_univLPO_evalAt_code (t c c' n v n' v' : UnivTerm)
    (hc : lpoGroundGt univLPO (encodeUnivTermG c) (encodeUnivTermG c')) :
    lpoGroundGt univLPO (encodeUnivAtomG (.evalAt t c n v)) (encodeUnivAtomG (.evalAt t c' n' v')) := by
  unfold encodeUnivAtomG lpoGroundGt
  right; right
  refine ⟨rfl, ⟨1, fun k hk => ?_, hc⟩, ?_⟩
  · rcases k with ⟨kv, hkv⟩
    have hlt : kv < 1 := hk
    have hk0 : (⟨kv, hkv⟩ : Fin 4) = 0 := Fin.ext (show kv = 0 by omega)
    rw [hk0]
    rfl
  · intro j; fin_cases j
    · exact univAtom_gt_term (by decide) _ t
    · exact univAtom_gt_term (by decide) _ c'
    · exact univAtom_gt_term (by decide) _ n'
    · exact univAtom_gt_term (by decide) _ v'

private theorem univLPO_num_gt_of_gt {a b : ℕ} (h : b < a) :
    lpoGroundGt univLPO (encodeUnivTermG (.num a)) (encodeUnivTermG (.num b)) := by
  induction a with
  | zero => omega
  | succ a ih =>
      have hsub : lpoGroundGt univLPO (encodeUnivTermG (.num (a + 1))) (encodeUnivTermG (.num a)) := by
        simpa [UnivTerm.num, encodeUnivTermG] using
          lpoGroundGt_subterm univLPO .s ![encodeUnivTermG (.num a)] ⟨0, by decide⟩
      by_cases hab : b = a
      · subst hab; exact hsub
      · exact lpoGroundGt_trans univLPO hsub (ih (by omega))

/-- **Obstruction 3 (`insep_R0_resolvent_not_semantically_redundant`)**:
    Even after adding `R_0 := ¬ evalAt(t1, c, x, 0) ∨ ¬ evalAt(t2, c, x, 1)`, the backward
    resolvent `R := ¬ le(1, 1) ∨ ¬ evalAt(1, czero, 1, 1)` (from resolving `R_0` at
    `t1 = 2, t2 = 1, c = czero, x = 1` with `evalAt(2, czero, 1, 0) ∨ ¬ le(1, 1)`) is
    **NOT** semantically implied by the set of clauses in `insepPlusR0Gnd` whose atoms all
    lie strictly below `evalAt(2, czero, 1, 0)` under any order agreeing with `univLPO` on
    base atoms!
    Specifically, `I_bad` uses `evalnBad1` at clock `t = 1` plus the single atom
    `evalAt(2, czero, 0, 0)` at clock `t = 2`, satisfying EVERY clause in `smallClauses`
    while falsifying `R` — proving Bachmair–Ganzinger semantic redundancy CANNOT dismiss `R`! -/
theorem insep_R0_resolvent_not_semantically_redundant
    (ord : LinearOrder InsepAtom)
    (h_base_ord : ∀ A B : UnivAtom,
      @LT.lt InsepAtom ord.toLT (.base A) (.base B) ↔
        lpoGroundGt univLPO (encodeUnivAtomG B) (encodeUnivAtomG A)) :
    let R : ResClause InsepAtom :=
      [⟨.base (.le (.num 1) (.num 1)), true⟩, ⟨.base (.evalAt (.num 1) .czero (.num 1) (.s .z)), true⟩]
    let smallClauses : Set (ResClause InsepAtom) :=
      { D ∈ insepPlusR0Gnd | ∀ L ∈ D, @LT.lt InsepAtom ord.toLT L.atom (.base (.evalAt (.num 2) .czero (.num 1) .z)) }
    ∃ I : Set InsepAtom, (∀ D ∈ smallClauses, D.holds I) ∧ ¬ R.holds I := by
  let _ : LinearOrder InsepAtom := ord
  let boundU : UnivAtom := .evalAt (.num 2) .czero (.num 1) .z
  let evalBadPred : UnivTerm → UnivTerm → UnivTerm → UnivTerm → Prop := fun t c n v =>
    (∃ code x y, t = .num 1 ∧ c = .ofCode code ∧ n = .num x ∧ v = .num y ∧ evalnBad1 code x = some y) ∨
    (t = .num 2 ∧ c = .czero ∧ n = .z ∧ v = .z)
  let I_bad : Set InsepAtom :=
    { A | match A with
      | .base (.evalAt t c n v) => evalBadPred t c n v
      | .base B => B ∈ univIntended false
      | .sep c n => ∃ code x, c = .ofCode code ∧ n = .num x ∧ evalnBad1 code x = some 0 }
  -- Key helper 1: single-valuedness of `evalBadPred`!
  have hsingle : ∀ t₁ t₂ c n, ¬ (evalBadPred t₁ c n .z ∧ evalBadPred t₂ c n (.s .z)) := by
    rintro t₁ t₂ c n ⟨h0, h1⟩
    rcases h0 with ⟨c0, x0, y0, _, hc0, hx0, hy0, hev0⟩ | ⟨_, hc0, hx0, _⟩
    · have hy0' : y0 = 0 := UnivTerm.num_injective hy0.symm; subst hy0'
      rcases h1 with ⟨c1, x1, y1, _, hc1, hx1, hy1, hev1⟩ | ⟨_, _, _, h01⟩
      · have hy1' : y1 = 1 := UnivTerm.num_injective hy1.symm; subst hy1'
        rw [UnivTerm.ofCode_injective (hc1.symm.trans hc0),
            UnivTerm.num_injective (hx1.symm.trans hx0)] at hev1
        rw [hev0] at hev1; cases hev1
      · cases h01
    · rcases h1 with ⟨c1, x1, y1, _, hc1, hx1, hy1, hev1⟩ | ⟨_, _, _, h01⟩
      · have hy1' : y1 = 1 := UnivTerm.num_injective hy1.symm; subst hy1'
        have hc1' : c1 = .zero := UnivTerm.ofCode_injective (hc1.symm.trans hc0)
        have hx1' : x1 = 0 := UnivTerm.num_injective (hx1.symm.trans hx0)
        subst hc1'; subst hx1'
        simp [evalnBad1] at hev1
      · cases h01
  -- Key helper 2: if `evalAt (.num (k+1)) (.ofCode code) (.num x) v < boundU` in `univLPO`,
  -- then EITHER `k = 0`, OR (`k = 1 ∧ code = .zero ∧ x = 0`)!
  have hclock_bound : ∀ (k x : ℕ) (code : Nat.Partrec.Code) (v : UnivTerm),
      lpoGroundGt univLPO (encodeUnivAtomG boundU)
        (encodeUnivAtomG (.evalAt (.num (k + 1)) (.ofCode code) (.num x) v)) →
      k = 0 ∨ (k = 1 ∧ code = .zero ∧ x = 0) := by
    intro k x code v hlt
    have hno_sub : ∀ (i : Fin 4),
        ¬ lpoGroundGt univLPO (![encodeUnivTermG (.num 2), encodeUnivTermG .czero,
            encodeUnivTermG (.num 1), encodeUnivTermG .z] i)
          (encodeUnivAtomG (.evalAt (.num (k + 1)) (.ofCode code) (.num x) v)) := by
      intro i hsub
      have hgt : lpoGroundGt univLPO (encodeUnivAtomG (.evalAt (.num (k + 1)) (.ofCode code) (.num x) v))
          (![encodeUnivTermG (.num 2), encodeUnivTermG .czero,
            encodeUnivTermG (.num 1), encodeUnivTermG .z] i) := by
        fin_cases i <;> exact univAtom_gt_term (by decide) _ _
      exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hgt hsub)
    have hno_eq : ∀ (i : Fin 4),
        ![encodeUnivTermG (.num 2), encodeUnivTermG .czero,
            encodeUnivTermG (.num 1), encodeUnivTermG .z] i ≠
          encodeUnivAtomG (.evalAt (.num (k + 1)) (.ofCode code) (.num x) v) := by
      intro i heq
      fin_cases i <;> cases heq
    unfold boundU encodeUnivAtomG lpoGroundGt at hlt
    rcases hlt with ⟨i, hi⟩ | ⟨hprec, _⟩ | ⟨_, ⟨j, hpref, hjgt⟩, _⟩
    · rcases hi with heq | hsub
      · exact absurd heq (hno_eq i)
      · exact absurd hsub (hno_sub i)
    · exact absurd hprec (by decide)
    · fin_cases j
      · -- `j = 0`: `num 2 >_LPO num (k + 1)` → forces `k = 0`!
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · by_cases hk1 : k = 1
          · subst hk1; exact absurd hjgt (lpoGroundGt_irrefl univLPO _)
          · exact absurd (lpoGroundGt_trans univLPO hjgt (univLPO_num_gt_of_gt (by omega)))
              (lpoGroundGt_irrefl univLPO _)
      · -- `j = 1`: `czero >_LPO ofCode code` → IMPOSSIBLE since `prec(czero) = 1` is minimal among codes!
        exfalso
        have hge : encodeUnivTermG (.ofCode code) = encodeUnivTermG .czero ∨
            lpoGroundGt univLPO (encodeUnivTermG (.ofCode code)) (encodeUnivTermG .czero) := by
          cases code with
          | zero => exact Or.inl rfl
          | succ | left | right =>
              right; unfold UnivTerm.ofCode encodeUnivTermG lpoGroundGt; decide
          | pair _ _ | comp _ _ | prec _ _ | rfind' _ =>
              right; unfold UnivTerm.ofCode encodeUnivTermG lpoGroundGt; right; decide
        rcases hge with heq | hgt
        · rw [heq] at hjgt; exact lpoGroundGt_irrefl univLPO _ hjgt
        · exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hjgt hgt)
      · -- `j = 2`: `num 2 = num (k + 1)`, `czero = ofCode code`, AND `num 1 >_LPO num x` → `k = 1, code = .zero, x = 0`!
        have hk1 : k = 1 := by
          have h0eq : encodeUnivTermG (.num 2) = encodeUnivTermG (.num (k + 1)) := by
            simpa using hpref ⟨0, by decide⟩ (by decide)
          have h0 := UnivTerm.num_injective (encodeUnivTermG_injective h0eq)
          omega
        have hc0 : code = .zero := by
          have h1eq : encodeUnivTermG .czero = encodeUnivTermG (.ofCode code) := by
            simpa using hpref ⟨1, by decide⟩ (by decide)
          exact UnivTerm.ofCode_injective (encodeUnivTermG_injective h1eq).symm
        have hx0 : x = 0 := by
          by_cases hx : x = 0
          · exact hx
          · exfalso
            by_cases hx1 : x = 1
            · subst hx1; exact lpoGroundGt_irrefl univLPO _ hjgt
            · exact lpoGroundGt_irrefl univLPO _
                (lpoGroundGt_trans univLPO hjgt (univLPO_num_gt_of_gt (by omega)))
        exact Or.inr ⟨hk1, hc0, hx0⟩
      · -- `j = 3`: `z >_LPO v` — IMPOSSIBLE since `z` is the minimum term (`prec(z) = 0`)!
        exfalso
        have hmin : encodeUnivTermG v = encodeUnivTermG .z ∨
            lpoGroundGt univLPO (encodeUnivTermG v) (encodeUnivTermG .z) := by
          cases v with
          | z => exact Or.inl rfl
          | czero | csucc | cleft | cright =>
              right; unfold encodeUnivTermG lpoGroundGt; decide
          | s _ | crfind _ | cpair _ _ | ccomp _ _ | cprec _ _ =>
              right; unfold encodeUnivTermG lpoGroundGt; right; decide
        rcases hmin with heq | hgt
        · rw [heq] at hjgt; exact lpoGroundGt_irrefl univLPO _ hjgt
        · exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hjgt hgt)
  -- Now verify `I_bad` satisfies EVERY clause `D ∈ smallClauses` and falsifies `R`!
  refine ⟨I_bad, ?_, ?_⟩
  · rintro D ⟨⟨schema, hs, γ, rfl⟩, hsmall⟩
    suffices hraw : ∃ L ∈ schema, (⟨L.atom.ground γ, L.neg⟩ : ResLit InsepAtom).holds I_bad by
      obtain ⟨L, hL, hholds⟩ := hraw
      exact ⟨⟨L.atom.ground γ, L.neg⟩, List.mem_dedup.mpr (List.mem_map.mpr ⟨L, hL, rfl⟩), hholds⟩
    have by_body : ∀ (head : OpenInsepAtom) (body : List OpenInsepAtom),
        ((∀ B ∈ body, B.ground γ ∈ I_bad) → head.ground γ ∈ I_bad) →
        ∃ L ∈ (iPos head :: body.map iNeg),
          (⟨L.atom.ground γ, L.neg⟩ : ResLit InsepAtom).holds I_bad := by
      intro head body himp
      by_cases hall : ∀ B ∈ body, B.ground γ ∈ I_bad
      · exact ⟨iPos head, List.mem_cons_self, himp hall⟩
      · push Not at hall
        obtain ⟨B, hB, hnot⟩ := hall
        exact ⟨iNeg B, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨B, hB, rfl⟩), hnot⟩
    have hhead_small : ∀ A : UnivAtom,
        (⟨.base A, false⟩ : ResLit InsepAtom) ∈ groundInsepClause γ schema →
        lpoGroundGt univLPO (encodeUnivAtomG boundU) (encodeUnivAtomG A) := by
      intro A hA
      exact (h_base_ord A boundU).mp (hsmall _ hA)
    unfold insepPlusR0Clauses insepSourceClauses at hs
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (⟨su, hsu, rfl⟩ | rfl | rfl) | rfl
    · unfold univSourceClauses at hsu
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsu
      have hI_non_ev : ∀ B : UnivAtom,
          (match B with | .evalAt _ _ _ _ => False | _ => True) →
          (InsepAtom.base B ∈ I_bad ↔ B ∈ univIntended false) := by
        intro B hne
        cases B with
        | evalAt _ _ _ _ => exact False.elim hne
        | nat _ | isCode _ | le _ _ | lt _ _ | add _ _ _ | mul _ _ _ | pairRel _ _ _ | haltsCode _ _ =>
            exact Iff.rfl
      have from_univ : (∀ L ∈ su, match L.atom with | .evalAt _ _ _ _ => False | _ => True) →
          ∃ L ∈ liftUnivClause su, (⟨L.atom.ground γ, L.neg⟩ : ResLit InsepAtom).holds I_bad := by
        intro hnoev
        have hmod := (@ordResCandidate_models_and_least UnivAtom univAtomLPOOrder univAtomLPO_wf _
          (univGndClauses_strictlyHeadMaximalHorn false)).1
        have hC : groundUnivClause γ su ∈ univGndClauses false :=
          ⟨su, by unfold univSourceClauses; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]; exact hsu, γ, rfl⟩
        obtain ⟨L, hL, hholds⟩ := hmod _ hC
        change ResLit.holds (univCandidate false) L at hholds
        rw [univCandidate_eq_univIntended] at hholds
        obtain ⟨Lu, hLu, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hL)
        have hne_open := hnoev Lu hLu
        have hne_gnd : match Lu.atom.ground γ with | .evalAt _ _ _ _ => False | _ => True := by
          cases hAtom : Lu.atom with
          | evalAt _ _ _ _ => rw [hAtom] at hne_open; exact False.elim hne_open
          | nat _ | isCode _ | le _ _ | lt _ _ | add _ _ _ | mul _ _ _ | pairRel _ _ _ | haltsCode _ _ =>
              trivial
        refine ⟨⟨.base Lu.atom, Lu.neg⟩, List.mem_map.mpr ⟨Lu, hLu, rfl⟩, ?_⟩
        cases hneg : Lu.neg with
        | false =>
            rw [ResLit.holds] at hholds ⊢
            simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hholds ⊢
            exact (hI_non_ev _ hne_gnd).mpr hholds
        | true =>
            rw [ResLit.holds] at hholds ⊢
            simp only [hneg, ↓reduceIte] at hholds ⊢
            exact fun h => hholds ((hI_non_ev _ hne_gnd).mp h)
      rcases hsu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · exact from_univ (by simp)
      · -- 21. `czero`
        refine by_body (.base (.evalAt (.s (.var 0)) .czero (.var 1) .z)) [.base (.le (.var 1) (.var 0))] fun h => ?_
        obtain ⟨x, k, hx, hk, hle⟩ := h _ List.mem_cons_self
        have hlt := hhead_small (.evalAt (.s (γ 0)) .czero (γ 1) .z)
          (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
        change γ 0 = .num k at hk; change γ 1 = .num x at hx
        rw [hk, hx] at hlt
        rcases hclock_bound k x .zero .z hlt with rfl | ⟨rfl, _, rfl⟩
        · have hx0 : x = 0 := by omega
          subst hx0
          exact Or.inl ⟨.zero, 0, 0, congrArg UnivTerm.s hk, rfl, hx, rfl, rfl⟩
        · exact Or.inr ⟨congrArg UnivTerm.s hk, rfl, hx, rfl⟩
      · -- 22. `csucc`
        refine by_body (.base (.evalAt (.s (.var 0)) .csucc (.var 1) (.s (.var 1)))) [.base (.le (.var 1) (.var 0))] fun h => ?_
        obtain ⟨x, k, hx, hk, hle⟩ := h _ List.mem_cons_self
        have hlt := hhead_small (.evalAt (.s (γ 0)) .csucc (γ 1) (.s (γ 1)))
          (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
        change γ 0 = .num k at hk; change γ 1 = .num x at hx
        rw [hk, hx] at hlt
        rcases hclock_bound k x .succ (.s (.num x)) hlt with rfl | ⟨_, hc0, _⟩
        · have hx0 : x = 0 := by omega
          subst hx0
          exact Or.inl ⟨.succ, 0, 1, congrArg UnivTerm.s hk, rfl, hx, congrArg UnivTerm.s hx, rfl⟩
        · cases hc0
      · -- 23. `cleft`
        refine by_body (.base (.evalAt (.s (.var 0)) .cleft (.var 1) (.var 2)))
          [.base (.le (.var 1) (.var 0)), .base (.pairRel (.var 2) (.var 3) (.var 1))] fun h => ?_
        obtain ⟨p, k, hp, hk, hle⟩ := h _ List.mem_cons_self
        obtain ⟨a, b, ha, _, hpair⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hlt := hhead_small (.evalAt (.s (γ 0)) .cleft (γ 1) (γ 2))
          (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
        change γ 0 = .num k at hk; change γ 1 = .num p at hp
        rw [hk, hp] at hlt
        rcases hclock_bound k p .left (γ 2) hlt with rfl | ⟨_, hc0, _⟩
        · have hp0 : p = 0 := by omega
          have hpair0 : Nat.pair a b = 0 := UnivTerm.num_injective (hpair.symm.trans (hp0 ▸ hp))
          have ha0 : a = 0 := by
            have := congrArg (fun m => m.unpair.1) hpair0; simpa [Nat.unpair_pair] using this
          subst hp0; subst ha0
          exact Or.inl ⟨.left, 0, 0, congrArg UnivTerm.s hk, rfl, hp, ha, rfl⟩
        · cases hc0
      · -- 24. `cright`
        refine by_body (.base (.evalAt (.s (.var 0)) .cright (.var 1) (.var 3)))
          [.base (.le (.var 1) (.var 0)), .base (.pairRel (.var 2) (.var 3) (.var 1))] fun h => ?_
        obtain ⟨p, k, hp, hk, hle⟩ := h _ List.mem_cons_self
        obtain ⟨a, b, _, hb, hpair⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hlt := hhead_small (.evalAt (.s (γ 0)) .cright (γ 1) (γ 3))
          (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
        change γ 0 = .num k at hk; change γ 1 = .num p at hp
        rw [hk, hp] at hlt
        rcases hclock_bound k p .right (γ 3) hlt with rfl | ⟨_, hc0, _⟩
        · have hp0 : p = 0 := by omega
          have hpair0 : Nat.pair a b = 0 := UnivTerm.num_injective (hpair.symm.trans (hp0 ▸ hp))
          have hb0 : b = 0 := by
            have := congrArg (fun m => m.unpair.2) hpair0; simpa [Nat.unpair_pair] using this
          subst hp0; subst hb0
          exact Or.inl ⟨.right, 0, 0, congrArg UnivTerm.s hk, rfl, hp, hb, rfl⟩
        · cases hc0
      · -- 25. `cpair`
        refine by_body (.base (.evalAt (.s (.var 0)) (.cpair (.var 1) (.var 2)) (.var 3) (.var 4)))
          [.base (.le (.var 3) (.var 0)), .base (.evalAt (.s (.var 0)) (.var 1) (.var 3) (.var 5)),
           .base (.evalAt (.s (.var 0)) (.var 2) (.var 3) (.var 6)), .base (.pairRel (.var 5) (.var 6) (.var 4))] fun h => ?_
        obtain ⟨n, k, hn, hk, hle⟩ := h _ List.mem_cons_self
        obtain hev1 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain hev2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨v1, v2, hv1, hv2, hp⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        rcases hev1 with ⟨cf, x1, y1, ht1, hcf, hx1, hy1, hbad1⟩ | ⟨ht2, _, _, _⟩
        · have hγ0 : γ 0 = .z := UnivTerm.s.inj ht1
          have hk0 : k = 0 := UnivTerm.num_injective (hk.symm.trans hγ0); subst hk0
          have hn0 : n = 0 := by omega
          subst hn0
          have hx10 : x1 = 0 := UnivTerm.num_injective (hx1.symm.trans hn); subst hx10
          have hv1' : v1 = y1 := UnivTerm.num_injective (hv1.symm.trans hy1); subst hv1'
          rcases hev2 with ⟨cg, x2, y2, _, hcg, hx2, hy2, hbad2⟩ | ⟨ht2, _, _, _⟩
          · have hx20 : x2 = 0 := UnivTerm.num_injective (hx2.symm.trans hn); subst hx20
            have hv2' : v2 = y2 := UnivTerm.num_injective (hv2.symm.trans hy2); subst hv2'
            refine Or.inl ⟨.pair cf cg, 0, Nat.pair v1 v2, ht1, congrArg₂ UnivTerm.cpair hcf hcg, hn, hp, ?_⟩
            simp [evalnBad1, hbad1, hbad2]
          · have h12 : (1 : ℕ) = 2 := UnivTerm.num_injective (ht1.symm.trans ht2); omega
        · exfalso
          have hlt := hhead_small (.evalAt (.s (γ 0)) (.cpair (γ 1) (γ 2)) (γ 3) (γ 4))
            (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
          have h12 : γ 0 = .num 1 := UnivTerm.s.inj ht2
          have hgt_cpair : lpoGroundGt univLPO (encodeUnivTermG (.cpair (γ 1) (γ 2))) (encodeUnivTermG .czero) := by
            unfold encodeUnivTermG lpoGroundGt; right; decide
          have hgt_atom : lpoGroundGt univLPO (encodeUnivAtomG (.evalAt (.s (γ 0)) (.cpair (γ 1) (γ 2)) (γ 3) (γ 4)))
              (encodeUnivAtomG boundU) := by
            rw [h12]
            exact local_univLPO_evalAt_code (.num 2) (.cpair (γ 1) (γ 2)) .czero (γ 3) (γ 4) (.num 1) .z hgt_cpair
          exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hlt hgt_atom)
      · -- 26. `ccomp`
        refine by_body (.base (.evalAt (.s (.var 0)) (.ccomp (.var 1) (.var 2)) (.var 3) (.var 4)))
          [.base (.le (.var 3) (.var 0)), .base (.evalAt (.s (.var 0)) (.var 2) (.var 3) (.var 5)),
           .base (.evalAt (.s (.var 0)) (.var 1) (.var 5) (.var 4))] fun h => ?_
        obtain ⟨n, k, hn, hk, hle⟩ := h _ List.mem_cons_self
        obtain hev2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain hev1 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rcases hev2 with ⟨cg, x2, m, ht1, hcg, hx2, hm, hbad2⟩ | ⟨ht2, _, _, _⟩
        · have hγ0 : γ 0 = .z := UnivTerm.s.inj ht1
          have hk0 : k = 0 := UnivTerm.num_injective (hk.symm.trans hγ0); subst hk0
          have hn0 : n = 0 := by omega
          subst hn0
          have hx20 : x2 = 0 := UnivTerm.num_injective (hx2.symm.trans hn); subst hx20
          rcases hev1 with ⟨cf, m1, v, _, hcf, hm1, hv, hbad1⟩ | ⟨ht2, _, _, _⟩
          · have hm' : m1 = m := UnivTerm.num_injective (hm1.symm.trans hm); subst hm'
            refine Or.inl ⟨.comp cf cg, 0, v, ht1, congrArg₂ UnivTerm.ccomp hcf hcg, hn, hv, ?_⟩
            simp [evalnBad1, hbad2, hbad1]
          · have h12 : (1 : ℕ) = 2 := UnivTerm.num_injective (ht1.symm.trans ht2); omega
        · exfalso
          have hlt := hhead_small (.evalAt (.s (γ 0)) (.ccomp (γ 1) (γ 2)) (γ 3) (γ 4))
            (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
          have h12 : γ 0 = .num 1 := UnivTerm.s.inj ht2
          have hgt_c : lpoGroundGt univLPO (encodeUnivTermG (.ccomp (γ 1) (γ 2))) (encodeUnivTermG .czero) := by
            unfold encodeUnivTermG lpoGroundGt; right; decide
          have hgt_atom : lpoGroundGt univLPO (encodeUnivAtomG (.evalAt (.s (γ 0)) (.ccomp (γ 1) (γ 2)) (γ 3) (γ 4)))
              (encodeUnivAtomG boundU) := by
            rw [h12]
            exact local_univLPO_evalAt_code (.num 2) (.ccomp (γ 1) (γ 2)) .czero (γ 3) (γ 4) (.num 1) .z hgt_c
          exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hlt hgt_atom)
      · -- 27. `cprec` base
        refine by_body (.base (.evalAt (.s (.var 0)) (.cprec (.var 1) (.var 2)) (.var 3) (.var 4)))
          [.base (.le (.var 3) (.var 0)), .base (.isCode (.var 2)),
           .base (.pairRel (.var 5) .z (.var 3)), .base (.evalAt (.s (.var 0)) (.var 1) (.var 5) (.var 4))] fun h => ?_
        obtain ⟨p, k, hp, hk, hle⟩ := h _ List.mem_cons_self
        obtain ⟨cg, hcg⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨a, z0, ha, hz0, hpair⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain hev1 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        rcases hev1 with ⟨cf, a1, v, ht1, hcf, ha1, hv, hbad1⟩ | ⟨ht2, _, _, _⟩
        · have hγ0 : γ 0 = .z := UnivTerm.s.inj ht1
          have hk0 : k = 0 := UnivTerm.num_injective (hk.symm.trans hγ0); subst hk0
          have hp0 : p = 0 := by omega
          have hz0' : z0 = 0 := UnivTerm.num_injective hz0.symm; subst hz0'
          have hpair0 : Nat.pair a 0 = 0 := UnivTerm.num_injective (hpair.symm.trans (hp0 ▸ hp))
          have ha0 : a = 0 := by
            have := congrArg (fun m => m.unpair.1) hpair0; simpa [Nat.unpair_pair] using this
          subst hp0; subst ha0
          have ha10 : a1 = 0 := UnivTerm.num_injective (ha1.symm.trans ha); subst ha10
          exact Or.inl ⟨.prec cf cg, 0, v, ht1, congrArg₂ UnivTerm.cprec hcf hcg, hp, hv, hbad1⟩
        · exfalso
          have hlt := hhead_small (.evalAt (.s (γ 0)) (.cprec (γ 1) (γ 2)) (γ 3) (γ 4))
            (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
          have h12 : γ 0 = .num 1 := UnivTerm.s.inj ht2
          have hgt_c : lpoGroundGt univLPO (encodeUnivTermG (.cprec (γ 1) (γ 2))) (encodeUnivTermG .czero) := by
            unfold encodeUnivTermG lpoGroundGt; right; decide
          have hgt_atom : lpoGroundGt univLPO (encodeUnivAtomG (.evalAt (.s (γ 0)) (.cprec (γ 1) (γ 2)) (γ 3) (γ 4)))
              (encodeUnivAtomG boundU) := by
            rw [h12]
            exact local_univLPO_evalAt_code (.num 2) (.cprec (γ 1) (γ 2)) .czero (γ 3) (γ 4) (.num 1) .z hgt_c
          exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hlt hgt_atom)
      · -- 28. `cprec` step
        refine by_body (.base (.evalAt (.s (.var 0)) (.cprec (.var 1) (.var 2)) (.var 3) (.var 4)))
          [.base (.le (.var 3) (.var 0)), .base (.pairRel (.var 5) (.s (.var 6)) (.var 3)),
           .base (.pairRel (.var 5) (.var 6) (.var 7)),
           .base (.evalAt (.var 0) (.cprec (.var 1) (.var 2)) (.var 7) (.var 8)),
           .base (.pairRel (.var 6) (.var 8) (.var 9)),
           .base (.pairRel (.var 5) (.var 9) (.var 10)),
           .base (.evalAt (.s (.var 0)) (.var 2) (.var 10) (.var 4))] fun h => ?_
        exfalso
        obtain hev_rec := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        rcases hev_rec with ⟨_, _, _, ht1, _, _, _, _⟩ | ⟨_, hc0, _, _⟩
        · have hlt := hhead_small (.evalAt (.s (γ 0)) (.cprec (γ 1) (γ 2)) (γ 3) (γ 4))
            (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
          change γ 0 = .num 1 at ht1
          rw [ht1] at hlt
          have hgt_c : lpoGroundGt univLPO (encodeUnivTermG (.cprec (γ 1) (γ 2))) (encodeUnivTermG .czero) := by
            unfold encodeUnivTermG lpoGroundGt; right; decide
          have hgt_atom := local_univLPO_evalAt_code (.num 2) (.cprec (γ 1) (γ 2)) .czero (γ 3) (γ 4) (.num 1) .z hgt_c
          exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hlt hgt_atom)
        · cases hc0
      · -- 29. `crfind` hit
        refine by_body (.base (.evalAt (.s (.var 0)) (.crfind (.var 1)) (.var 2) (.var 4)))
          [.base (.le (.var 2) (.var 0)), .base (.pairRel (.var 3) (.var 4) (.var 2)),
           .base (.evalAt (.s (.var 0)) (.var 1) (.var 2) .z)] fun h => ?_
        obtain ⟨p, k, hp, hk, hle⟩ := h _ List.mem_cons_self
        obtain ⟨a, m, _, hm, hpair⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain hev1 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rcases hev1 with ⟨cf, p1, z0, ht1, hcf, hp1, hz0, hbad1⟩ | ⟨ht2, _, _, _⟩
        · have hγ0 : γ 0 = .z := UnivTerm.s.inj ht1
          have hk0 : k = 0 := UnivTerm.num_injective (hk.symm.trans hγ0); subst hk0
          have hp0 : p = 0 := by omega
          have hpair0 : Nat.pair a m = 0 := UnivTerm.num_injective (hpair.symm.trans (hp0 ▸ hp))
          have hm0 : m = 0 := by
            have := congrArg (fun q => q.unpair.2) hpair0; simpa [Nat.unpair_pair] using this
          subst hp0; subst hm0
          have hp10 : p1 = 0 := UnivTerm.num_injective (hp1.symm.trans hp); subst hp10
          have hz0' : z0 = 0 := UnivTerm.num_injective hz0.symm; subst hz0'
          refine Or.inl ⟨.rfind' cf, 0, 0, ht1, congrArg UnivTerm.crfind hcf, hp, hm, ?_⟩
          simp [evalnBad1, hbad1]
        · exfalso
          have hlt := hhead_small (.evalAt (.s (γ 0)) (.crfind (γ 1)) (γ 2) (γ 4))
            (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
          have h12 : γ 0 = .num 1 := UnivTerm.s.inj ht2
          have hgt_c : lpoGroundGt univLPO (encodeUnivTermG (.crfind (γ 1))) (encodeUnivTermG .czero) := by
            unfold encodeUnivTermG lpoGroundGt; right; decide
          have hgt_atom : lpoGroundGt univLPO (encodeUnivAtomG (.evalAt (.s (γ 0)) (.crfind (γ 1)) (γ 2) (γ 4)))
              (encodeUnivAtomG boundU) := by
            rw [h12]
            exact local_univLPO_evalAt_code (.num 2) (.crfind (γ 1)) .czero (γ 2) (γ 4) (.num 1) .z hgt_c
          exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hlt hgt_atom)
      · -- 30. `crfind` miss
        refine by_body (.base (.evalAt (.s (.var 0)) (.crfind (.var 1)) (.var 2) (.var 5)))
          [.base (.le (.var 2) (.var 0)), .base (.pairRel (.var 3) (.var 4) (.var 2)),
           .base (.evalAt (.s (.var 0)) (.var 1) (.var 2) (.s (.var 6))),
           .base (.pairRel (.var 3) (.s (.var 4)) (.var 7)),
           .base (.evalAt (.var 0) (.crfind (.var 1)) (.var 7) (.var 5))] fun h => ?_
        exfalso
        obtain hev_rec := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        rcases hev_rec with ⟨_, _, _, ht1, _, _, _, _⟩ | ⟨_, hc0, _, _⟩
        · have hlt := hhead_small (.evalAt (.s (γ 0)) (.crfind (γ 1)) (γ 2) (γ 5))
            (List.mem_dedup.mpr (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))
          change γ 0 = .num 1 at ht1
          rw [ht1] at hlt
          have hgt_c : lpoGroundGt univLPO (encodeUnivTermG (.crfind (γ 1))) (encodeUnivTermG .czero) := by
            unfold encodeUnivTermG lpoGroundGt; right; decide
          have hgt_atom := local_univLPO_evalAt_code (.num 2) (.crfind (γ 1)) .czero (γ 2) (γ 5) (.num 1) .z hgt_c
          exact lpoGroundGt_irrefl univLPO _ (lpoGroundGt_trans univLPO hlt hgt_atom)
        · cases hc0
    · -- Clause 31: `Sep(c, x) ∨ ¬ evalAt(t, c, x, 0)`
      refine by_body (.sep (.var 1) (.var 2)) [.base (.evalAt (.var 0) (.var 1) (.var 2) .z)] fun h => ?_
      rcases h _ List.mem_cons_self with ⟨code, x, y, _, hc, hx, hy, hev⟩ | ⟨_, hc, hx, _⟩
      · have hy0 : y = 0 := UnivTerm.num_injective hy.symm; subst hy0
        exact ⟨code, x, hc, hx, hev⟩
      · exact ⟨.zero, 0, hc, hx, rfl⟩
    · -- Clause 32: `¬ Sep(c, x) ∨ ¬ evalAt(t, c, x, 1)`
      by_cases hev : evalBadPred (γ 0) (γ 1) (γ 2) (.s .z)
      · refine ⟨iNeg (.sep (.var 1) (.var 2)), List.mem_cons_self, ?_⟩
        rintro ⟨code, x, hc, hx, h0⟩
        exact hsingle (.num 1) (γ 0) (γ 1) (γ 2)
          ⟨Or.inl ⟨code, x, 0, rfl, hc, hx, rfl, h0⟩, hev⟩
      · exact ⟨iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) (.s .z))),
          List.mem_cons_of_mem _ List.mem_cons_self, hev⟩
    · -- Clause 33 (`R_0`): `¬ evalAt(t1, c, x, 0) ∨ ¬ evalAt(t2, c, x, 1)`
      by_cases h0 : evalBadPred (γ 0) (γ 1) (γ 2) .z
      · exact ⟨iNeg (.base (.evalAt (.var 3) (.var 1) (.var 2) (.s .z))),
          List.mem_cons_of_mem _ List.mem_cons_self, fun h1 => hsingle (γ 0) (γ 3) (γ 1) (γ 2) ⟨h0, h1⟩⟩
      · exact ⟨iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) .z)), List.mem_cons_self, h0⟩
  · -- `I_bad` falsifies `R = [¬ le(1, 1), ¬ evalAt(1, czero, 1, 1)]`!
    intro hR
    simp only [ResClause.holds, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with ⟨L, rfl | rfl, hholds⟩
    · exact hholds ⟨1, 1, rfl, rfl, Nat.le_refl 1⟩
    · exact hholds (Or.inl ⟨.zero, 1, 1, rfl, rfl, rfl, rfl, rfl⟩)

/-! ### 3C. Obstruction 4: Two-Predicate Split (`P0`, `P1`, `¬P0 ∨ ¬P1`) -/

/-- **Obstruction 4 (`twoPred_split_not_saturated`)**:
    In any two-predicate split encoding (`P0 ∨ ¬ A`, `P1 ∨ ¬ B`, `¬ P0 ∨ ¬ P1`) where both
    `P0` and `P1` dominate `A` and `B`, under EITHER order `P0 < P1` OR `P1 < P0`,
    one of the two positive clauses immediately resolves with `¬ P0 ∨ ¬ P1`, and NO clause
    in `{C0, C1, Cneg}` even semantically subsumes the resolvent! -/
theorem twoPred_split_not_saturated {Atom : Type*} [LinearOrder Atom] [DecidableEq Atom]
    (P0 P1 A B : Atom) (hP01 : P0 ≠ P1)
    (hA0 : A < P0) (hB1 : B < P1)
    (hP0A : P0 ≠ A) (hP1B : P1 ≠ B) :
    let C0 : ResClause Atom := [⟨P0, false⟩, ⟨A, true⟩]
    let C1 : ResClause Atom := [⟨P1, false⟩, ⟨B, true⟩]
    let Cneg : ResClause Atom := [⟨P0, true⟩, ⟨P1, true⟩]
    ¬ OrdResSaturated ({C0, C1, Cneg} : Set (ResClause Atom)) := by
  intro C0 C1 Cneg hsat
  rcases lt_or_gt_of_ne hP01 with hlt | hgt
  · -- `P0 < P1`: `P1` resolves `C1` and `Cneg` → `[⟨B, true⟩, ⟨P0, true⟩]`!
    have hmax1 : HasStrictMaxPos C1 P1 := ⟨List.mem_cons_self, fun L hL hne => by
      simp only [C1, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl; exact absurd rfl hne; exact hB1⟩
    have hmaxN : ⟨P1, true⟩ ∈ Cneg ∧ ∀ L ∈ Cneg, L.atom ≤ P1 :=
      ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun L hL => by
        simp only [Cneg, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl; exact le_of_lt hlt; exact le_rfl⟩
    obtain ⟨R, hRmem, hsub⟩ := hsat.1 C1 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      Cneg (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) P1 hmax1 hmaxN
    have hres_false : ∀ I : Set Atom, B ∈ I → P0 ∈ I →
        ¬ ResClause.holds I (C1.filter (· ≠ ⟨P1, false⟩) ++ Cneg.filter (· ≠ ⟨P1, true⟩)) := by
      intro I hB hP0 ⟨L, hL, hholds⟩
      simp only [C1, Cneg, List.mem_append, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq] at hL
      rcases hL with ⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩
      · exact hne rfl
      · exact hholds hB
      · exact hholds hP0
      · exact hne rfl
    rcases hRmem with rfl | rfl | rfl
    · apply hres_false ({P0, B} : Set Atom) (Or.inr rfl) (Or.inl rfl)
      exact hsub _ ⟨⟨P0, false⟩, List.mem_cons_self, Or.inl rfl⟩
    · apply hres_false ({P0, P1, B} : Set Atom) (Or.inr (Or.inr rfl)) (Or.inl rfl)
      exact hsub _ ⟨⟨P1, false⟩, List.mem_cons_self, Or.inr (Or.inl rfl)⟩
    · apply hres_false ({P0, B} : Set Atom) (Or.inr rfl) (Or.inl rfl)
      refine hsub _ ⟨⟨P1, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rintro (h | h)
      · exact hP01 h.symm
      · exact hP1B h
  · -- `P1 < P0`: symmetric, `P0` resolves `C0` and `Cneg` → `[⟨A, true⟩, ⟨P1, true⟩]`!
    have hmax0 : HasStrictMaxPos C0 P0 := ⟨List.mem_cons_self, fun L hL hne => by
      simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl; exact absurd rfl hne; exact hA0⟩
    have hmaxN : ⟨P0, true⟩ ∈ Cneg ∧ ∀ L ∈ Cneg, L.atom ≤ P0 :=
      ⟨List.mem_cons_self, fun L hL => by
        simp only [Cneg, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl; exact le_rfl; exact le_of_lt hgt⟩
    obtain ⟨R, hRmem, hsub⟩ := hsat.1 C0 (Set.mem_insert _ _)
      Cneg (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) P0 hmax0 hmaxN
    have hres_false : ∀ I : Set Atom, A ∈ I → P1 ∈ I →
        ¬ ResClause.holds I (C0.filter (· ≠ ⟨P0, false⟩) ++ Cneg.filter (· ≠ ⟨P0, true⟩)) := by
      intro I hA hP1 ⟨L, hL, hholds⟩
      simp only [C0, Cneg, List.mem_append, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq] at hL
      rcases hL with ⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩
      · exact hne rfl
      · exact hholds hA
      · exact hne rfl
      · exact hholds hP1
    rcases hRmem with rfl | rfl | rfl
    · apply hres_false ({P0, P1, A} : Set Atom) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      exact hsub _ ⟨⟨P0, false⟩, List.mem_cons_self, Or.inl rfl⟩
    · apply hres_false ({P1, A} : Set Atom) (Or.inr rfl) (Or.inl rfl)
      exact hsub _ ⟨⟨P1, false⟩, List.mem_cons_self, Or.inl rfl⟩
    · apply hres_false ({P1, A} : Set Atom) (Or.inr rfl) (Or.inl rfl)
      refine hsub _ ⟨⟨P0, true⟩, List.mem_cons_self, ?_⟩
      rintro (h | h)
      · exact hP01 h
      · exact hP0A h

/-! ### 3D. Obstruction 5: Tautology-Guarded Separation Preserves Saturation BUT Restores a Computable Model! -/

/-- **Obstruction 5 (`tautology_guard_saturated_but_computable_model`)**:
    Guarding the two separation clauses with a higher predicate `G > Sep > evalAt`:
    `G(c, x) ∨ Sep(c, x) ∨ ¬ evalAt(t, c, x, 0)` and `¬ G(c, x) ∨ ¬ Sep(c, x) ∨ ¬ evalAt(t, c, x, 1)`
    makes EVERY resolution on `G` produce a **tautology** (`Sep ∨ ¬ Sep ∨ ...`), so saturation
    IS preserved — **YET** the constant computable assignment `G := True, Sep := False` (and
    every base atom `True`) is a computable model, destroying recursive inseparability! -/
inductive GuardedAtom : Type where
  | base : UnivAtom → GuardedAtom
  | sep : UnivTerm → UnivTerm → GuardedAtom
  | guard : UnivTerm → UnivTerm → GuardedAtom
  deriving DecidableEq

def encodeGuardedAtom : GuardedAtom → ℕ
  | .base A => 3 * encodeUnivAtom A
  | .sep c n => 3 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 1
  | .guard c n => 3 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 2

def ofNatGuardedAtom (k : ℕ) : GuardedAtom :=
  if k % 3 = 0 then .base (ofNatUnivAtom (k / 3))
  else if k % 3 = 1 then .sep (ofNatUnivTerm (k / 3).unpair.1) (ofNatUnivTerm (k / 3).unpair.2)
  else .guard (ofNatUnivTerm (k / 3).unpair.1) (ofNatUnivTerm (k / 3).unpair.2)

instance : Denumerable GuardedAtom :=
  Denumerable.mk'
    { toFun := encodeGuardedAtom
      invFun := ofNatGuardedAtom
      left_inv := fun A => by
        cases A with
        | base B =>
            have h1 : (3 * encodeUnivAtom B) % 3 = 0 := by omega
            have h2 : (3 * encodeUnivAtom B) / 3 = encodeUnivAtom B := by omega
            simp [encodeGuardedAtom, ofNatGuardedAtom, h1, h2, ofNat_encodeUnivAtom]
        | sep c n =>
            have h1 : (3 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 1) % 3 = 1 := by omega
            have h2 : (3 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 1) / 3 =
                Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) := by omega
            simp [encodeGuardedAtom, ofNatGuardedAtom, h1, h2, Nat.unpair_pair, ofNat_encodeUnivTerm]
        | guard c n =>
            have h1 : (3 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 2) % 3 = 2 := by omega
            have h2 : (3 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 2) / 3 =
                Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) := by omega
            simp [encodeGuardedAtom, ofNatGuardedAtom, h1, h2, Nat.unpair_pair, ofNat_encodeUnivTerm]
      right_inv := fun k => by
        unfold ofNatGuardedAtom
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with h | h | h
        · simp [h, encodeGuardedAtom, encode_ofNatUnivAtom]; omega
        · simp [h, encodeGuardedAtom, encode_ofNatUnivTerm, Nat.pair_unpair]; omega
        · simp [h, encodeGuardedAtom, encode_ofNatUnivTerm, Nat.pair_unpair]; omega }

def guardedInsepGnd : Set (ResClause GuardedAtom) :=
  { C | ∃ C0 ∈ univGndClauses false, C = C0.map (fun L => ⟨.base L.atom, L.neg⟩) } ∪
  { C | ∃ t c n : UnivTerm,
      C = [⟨.guard c n, false⟩, ⟨.sep c n, false⟩, ⟨.base (.evalAt t c n .z), true⟩] ∨
      C = [⟨.guard c n, true⟩, ⟨.sep c n, true⟩, ⟨.base (.evalAt t c n (.s .z)), true⟩] }

theorem tautology_guard_has_computable_model :
    ComputableGroundModel guardedInsepGnd := by
  let I : Set GuardedAtom := { A | match A with | .sep _ _ => False | _ => True }
  have hIcomp : ComputablePred (fun A => A ∈ I) := by
    let f : GuardedAtom → Bool := fun A => match A with | .sep _ _ => false | _ => true
    have hf : Primrec f := by
      have heq : f = fun A => decide (Encodable.encode A % 3 ≠ 1) := by
        funext A
        cases A with
        | base B =>
            simp [f, Encodable.encode, encodeGuardedAtom]
        | sep c n =>
            have : (3 * Nat.pair (encodeUnivTerm c) (encodeUnivTerm n) + 1) % 3 = 1 := by omega
            simp [f, Encodable.encode, encodeGuardedAtom, this]
        | guard c n =>
            simp [f, Encodable.encode, encodeGuardedAtom]
      rw [heq]
      exact PrimrecPred.decide (PrimrecPred.not (Primrec.eq.comp
        (Primrec.nat_mod.comp Primrec.encode (Primrec.const 3)) (Primrec.const 1)))
    have hf_pred : ComputablePred (fun A => f A = true) :=
      Computable.computablePred (by simpa [decide_eq_true_eq] using hf.to_comp)
    exact ComputablePred.of_eq hf_pred fun A => by cases A <;> simp [f, I]
  refine ⟨I, hIcomp, fun C hC => ?_⟩
  rcases hC with ⟨C0, hC0, rfl⟩ | ⟨t, c, n, rfl | rfl⟩
  · obtain ⟨_, A, hA, _⟩ := univGndClauses_strictlyHeadMaximalHorn false C0 hC0
    exact ⟨⟨.base A, false⟩, List.mem_map.mpr ⟨⟨A, false⟩, hA.1, rfl⟩, trivial⟩
  · exact ⟨⟨.guard c n, false⟩, List.mem_cons_self, trivial⟩
  · exact ⟨⟨.sep c n, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, id⟩

/-! ### 3E. Obstruction 6: Ordered Resolution with *Any* Negative Literal Selection Function `Sel` -/

/-- Ordered resolution saturation **with an explicit negative literal selection function `Sel`**:
    for a clause `C`, a negative literal `⟨A, true⟩` is eligible if either `⟨A, true⟩ ∈ Sel C`
    OR (`Sel C = []` and `HasMaxLit C ⟨A, true⟩`); a positive literal `⟨A, false⟩` is eligible
    iff `Sel C = []` and `HasStrictMaxPos C A`. Every inference's resolvent must be semantically
    subsumed by some clause in `N` (matching `OrdResSaturated`). -/
def isNegEligible {Atom : Type*} [LinearOrder Atom] (Sel : ResClause Atom → List (ResLit Atom))
    (C : ResClause Atom) (A : Atom) : Prop :=
  (⟨A, true⟩ ∈ Sel C ∧ ⟨A, true⟩ ∈ C) ∨ (Sel C = [] ∧ HasMaxLit C ⟨A, true⟩)

def isPosEligible {Atom : Type*} [LinearOrder Atom] (Sel : ResClause Atom → List (ResLit Atom))
    (C : ResClause Atom) (A : Atom) : Prop :=
  Sel C = [] ∧ HasStrictMaxPos C A

def OrdResSelSaturated {Atom : Type*} [LinearOrder Atom] [DecidableEq Atom]
    (Sel : ResClause Atom → List (ResLit Atom)) (N : Set (ResClause Atom)) : Prop :=
  ∀ C₁ C₂ A, C₁ ∈ N → C₂ ∈ N → isPosEligible Sel C₁ A → isNegEligible Sel C₂ A →
    ∃ R ∈ N, ∀ I : Set Atom, ResClause.holds I R →
      ResClause.holds I (C₁.filter (· ≠ ⟨A, false⟩) ++ C₂.filter (· ≠ ⟨A, true⟩))

/-- A valid negative selection function only selects negative literals actually occurring in `C`. -/
def ValidNegSel {Atom : Type*} (Sel : ResClause Atom → List (ResLit Atom)) : Prop :=
  ∀ C L, L ∈ Sel C → L ∈ C ∧ L.neg = true

/-- **Obstruction 6 (`insep_selection_dilemma`)**:
    Using the single compound code `cComp := .ccomp .czero .czero` (whose step clause 26 has a
    free output variable `v`, hence unifies with BOTH `v = 0` AND `v = 1`!):
    for ANY linear order on `InsepAtom` agreeing with `univLPO` on step clauses (`evalAt(1, cComp, 0, v)`
    dominating its premises for `v ∈ {0, 1}`) and ANY valid negative selection function `Sel`
    leaving those two positive step clauses unselected (`Sel = []`),
    **NO valid choice of `Sel` on the separation clauses makes `insepGndClauses` saturated!** -/
theorem insep_selection_dilemma (ord : LinearOrder InsepAtom)
    (Sel : ResClause InsepAtom → List (ResLit InsepAtom))
    (hvalid : ValidNegSel Sel)
    (hstep_unsel0 : Sel [⟨.base (.evalAt (.num 1) (.ccomp .czero .czero) .z .z), false⟩,
      ⟨.base (.le .z .z), true⟩, ⟨.base (.evalAt (.num 1) .czero .z .z), true⟩] = [])
    (hstep_unsel1 : Sel [⟨.base (.evalAt (.num 1) (.ccomp .czero .czero) .z (.s .z)), false⟩,
      ⟨.base (.le .z .z), true⟩, ⟨.base (.evalAt (.num 1) .czero .z .z), true⟩,
      ⟨.base (.evalAt (.num 1) .czero .z (.s .z)), true⟩] = [])
    (hgt_le0 : @LT.lt InsepAtom ord.toLT (.base (.le .z .z)) (.base (.evalAt (.num 1) (.ccomp .czero .czero) .z .z)))
    (hgt_sub0 : @LT.lt InsepAtom ord.toLT (.base (.evalAt (.num 1) .czero .z .z))
      (.base (.evalAt (.num 1) (.ccomp .czero .czero) .z .z)))
    (hgt_le1 : @LT.lt InsepAtom ord.toLT (.base (.le .z .z)) (.base (.evalAt (.num 1) (.ccomp .czero .czero) .z (.s .z))))
    (hgt_sub1a : @LT.lt InsepAtom ord.toLT (.base (.evalAt (.num 1) .czero .z .z))
      (.base (.evalAt (.num 1) (.ccomp .czero .czero) .z (.s .z))))
    (hgt_sub1b : @LT.lt InsepAtom ord.toLT (.base (.evalAt (.num 1) .czero .z (.s .z)))
      (.base (.evalAt (.num 1) (.ccomp .czero .czero) .z (.s .z)))) :
    ¬ @OrdResSelSaturated InsepAtom ord inferInstance Sel insepGndClauses := by
  let _ : LinearOrder InsepAtom := ord
  intro hsat
  let cc : UnivTerm := .ccomp .czero .czero
  let A0 : InsepAtom := .base (.evalAt (.num 1) cc .z .z)
  let A1 : InsepAtom := .base (.evalAt (.num 1) cc .z (.s .z))
  let L0 : InsepAtom := .base (.le .z .z)
  let E0 : InsepAtom := .base (.evalAt (.num 1) .czero .z .z)
  let E1 : InsepAtom := .base (.evalAt (.num 1) .czero .z (.s .z))
  let S0 : InsepAtom := .sep cc .z
  let Cstep0 : ResClause InsepAtom := [⟨A0, false⟩, ⟨L0, true⟩, ⟨E0, true⟩]
  let Cstep1 : ResClause InsepAtom := [⟨A1, false⟩, ⟨L0, true⟩, ⟨E0, true⟩, ⟨E1, true⟩]
  let CsepA : ResClause InsepAtom := [⟨S0, false⟩, ⟨A0, true⟩]
  let CsepB : ResClause InsepAtom := [⟨S0, true⟩, ⟨A1, true⟩]
  have hCstep0 : Cstep0 ∈ insepGndClauses := by
    let γ0 : Fin 11 → UnivTerm := fun i => match i.val with | 1 | 2 => .czero | _ => .z
    refine ⟨liftUnivClause [⟨.evalAt (.s (.var 0)) (.ccomp (.var 1) (.var 2)) (.var 3) (.var 4), false⟩,
        ⟨.le (.var 3) (.var 0), true⟩, ⟨.evalAt (.s (.var 0)) (.var 2) (.var 3) (.var 5), true⟩,
        ⟨.evalAt (.s (.var 0)) (.var 1) (.var 5) (.var 4), true⟩],
      List.mem_append_left _ (List.mem_map.mpr ⟨_, by simp [univSourceClauses], rfl⟩), γ0, ?_⟩
    decide
  have hCstep1 : Cstep1 ∈ insepGndClauses := by
    let γ1 : Fin 11 → UnivTerm := fun i => match i.val with | 1 | 2 => .czero | 4 => .s .z | _ => .z
    refine ⟨liftUnivClause [⟨.evalAt (.s (.var 0)) (.ccomp (.var 1) (.var 2)) (.var 3) (.var 4), false⟩,
        ⟨.le (.var 3) (.var 0), true⟩, ⟨.evalAt (.s (.var 0)) (.var 2) (.var 3) (.var 5), true⟩,
        ⟨.evalAt (.s (.var 0)) (.var 1) (.var 5) (.var 4), true⟩],
      List.mem_append_left _ (List.mem_map.mpr ⟨_, by simp [univSourceClauses], rfl⟩), γ1, ?_⟩
    decide
  have hCsepA : CsepA ∈ insepGndClauses := by
    let γ : Fin 11 → UnivTerm := fun i => match i.val with | 0 => .num 1 | 1 => cc | _ => .z
    refine ⟨_, List.mem_append_right _ List.mem_cons_self, γ, ?_⟩
    decide
  have hCsepB : CsepB ∈ insepGndClauses := by
    let γ : Fin 11 → UnivTerm := fun i => match i.val with | 0 => .num 1 | 1 => cc | _ => .z
    refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), γ, ?_⟩
    decide
  have hpos0 : isPosEligible Sel Cstep0 A0 := ⟨hstep_unsel0, List.mem_cons_self, fun L hL hne => by
    simp only [Cstep0, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hgt_le0
    · exact hgt_sub0⟩
  have hpos1 : isPosEligible Sel Cstep1 A1 := ⟨hstep_unsel1, List.mem_cons_self, fun L hL hne => by
    simp only [Cstep1, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hgt_le1
    · exact hgt_sub1a
    · exact hgt_sub1b⟩
  -- Helper 1: `Cstep0` + `CsepA` on `A0` yields `[¬L0, ¬E0, +S0]`, not semantically subsumed!
  have hkill_A0 : ¬ isNegEligible Sel CsepA A0 := by
    intro hnegA
    obtain ⟨R, ⟨schema, hs, γ', rfl⟩, hsub⟩ := hsat Cstep0 CsepA A0 hCstep0 hCsepA hpos0 hnegA
    have hres_false : ∀ I : Set InsepAtom, L0 ∈ I → E0 ∈ I → S0 ∉ I →
        ¬ ResClause.holds I (Cstep0.filter (· ≠ ⟨A0, false⟩) ++ CsepA.filter (· ≠ ⟨A0, true⟩)) := by
      intro I hL0 hE0 hS0 ⟨L, hL, hholds⟩
      simp only [Cstep0, CsepA, List.mem_append, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq] at hL
      rcases hL with ⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩
      · exact hne rfl
      · exact hholds hL0
      · exact hholds hE0
      · exact hS0 hholds
      · exact hne rfl
    unfold insepSourceClauses at hs
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with ⟨su, hsu, rfl⟩ | rfl | rfl
    · let I1 : Set InsepAtom := { B | B ≠ S0 }
      apply hres_false I1 (by decide) (by decide) (fun h => h rfl)
      apply hsub
      obtain ⟨_, B, hB, _⟩ := univGndClauses_strictlyHeadMaximalHorn false (groundUnivClause γ' su) ⟨su, hsu, γ', rfl⟩
      obtain ⟨Lu, hLu, hLuEq⟩ := List.mem_map.mp (List.mem_dedup.mp hB.1)
      have hneg : Lu.neg = false := congrArg ResLit.neg hLuEq
      refine ⟨⟨.base (Lu.atom.ground γ'), false⟩,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨.base Lu.atom, false⟩,
          List.mem_map.mpr ⟨Lu, hLu, by simp [hneg]⟩, rfl⟩), ?_⟩
      intro heq; dsimp [S0] at heq; cases heq
    · by_cases hpair : γ' 1 = cc ∧ γ' 2 = .z
      · let I2 : Set InsepAtom := {L0, E0}
        apply hres_false I2 (Or.inl rfl) (Or.inr rfl) (by rintro (h | h) <;> (dsimp [S0, L0, E0] at h; cases h))
        apply hsub
        refine ⟨⟨.base (.evalAt (γ' 0) (γ' 1) (γ' 2) .z), true⟩,
          List.mem_dedup.mpr (List.mem_map.mpr ⟨iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) .z)),
            List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩), ?_⟩
        rintro (h | h)
        · dsimp [L0] at h; cases h
        · have h2 := (UnivAtom.evalAt.inj (InsepAtom.base.inj h)).2.1
          rw [hpair.1] at h2; dsimp [cc] at h2; cases h2
      · let I1 : Set InsepAtom := { B | B ≠ S0 }
        apply hres_false I1 (by decide) (by decide) (fun h => h rfl)
        apply hsub
        refine ⟨⟨.sep (γ' 1) (γ' 2), false⟩,
          List.mem_dedup.mpr (List.mem_map.mpr ⟨iPos (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), ?_⟩
        intro heq; dsimp [S0] at heq; exact hpair ⟨(InsepAtom.sep.inj heq).1, (InsepAtom.sep.inj heq).2⟩
    · let I2 : Set InsepAtom := {L0, E0}
      apply hres_false I2 (Or.inl rfl) (Or.inr rfl) (by rintro (h | h) <;> (dsimp [S0, L0, E0] at h; cases h))
      apply hsub
      refine ⟨⟨.sep (γ' 1) (γ' 2), true⟩,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨iNeg (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), ?_⟩
      rintro (h | h) <;> (dsimp [L0, E0] at h; cases h)
  -- Helper 2: `Cstep1` + `CsepB` on `A1` yields `[¬L0, ¬E0, ¬E1, ¬S0]`, not semantically subsumed!
  have hkill_A1 : ¬ isNegEligible Sel CsepB A1 := by
    intro hnegB
    obtain ⟨R, ⟨schema, hs, γ', rfl⟩, hsub⟩ := hsat Cstep1 CsepB A1 hCstep1 hCsepB hpos1 hnegB
    have hres_false : ∀ I : Set InsepAtom, L0 ∈ I → E0 ∈ I → E1 ∈ I → S0 ∈ I →
        ¬ ResClause.holds I (Cstep1.filter (· ≠ ⟨A1, false⟩) ++ CsepB.filter (· ≠ ⟨A1, true⟩)) := by
      intro I hL0 hE0 hE1 hS0 ⟨L, hL, hholds⟩
      simp only [Cstep1, CsepB, List.mem_append, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq] at hL
      rcases hL with ⟨rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩
      · exact hne rfl
      · exact hholds hL0
      · exact hholds hE0
      · exact hholds hE1
      · exact hholds hS0
      · exact hne rfl
    unfold insepSourceClauses at hs
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with ⟨su, hsu, rfl⟩ | rfl | rfl
    · apply hres_false Set.univ trivial trivial trivial trivial
      apply hsub
      obtain ⟨_, B, hB, _⟩ := univGndClauses_strictlyHeadMaximalHorn false (groundUnivClause γ' su) ⟨su, hsu, γ', rfl⟩
      obtain ⟨Lu, hLu, hLuEq⟩ := List.mem_map.mp (List.mem_dedup.mp hB.1)
      have hneg : Lu.neg = false := congrArg ResLit.neg hLuEq
      exact ⟨⟨.base (Lu.atom.ground γ'), false⟩,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨.base Lu.atom, false⟩,
          List.mem_map.mpr ⟨Lu, hLu, by simp [hneg]⟩, rfl⟩), trivial⟩
    · apply hres_false Set.univ trivial trivial trivial trivial
      apply hsub
      exact ⟨⟨.sep (γ' 1) (γ' 2), false⟩,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨iPos (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), trivial⟩
    · let I3 : Set InsepAtom := {L0, E0, E1, S0}
      apply hres_false I3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      apply hsub
      by_cases hpair : γ' 1 = cc ∧ γ' 2 = .z
      · refine ⟨⟨.base (.evalAt (γ' 0) (γ' 1) (γ' 2) (.s .z)), true⟩,
          List.mem_dedup.mpr (List.mem_map.mpr ⟨iNeg (.base (.evalAt (.var 0) (.var 1) (.var 2) (.s .z))),
            List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩), ?_⟩
        rintro (h | h | h | h)
        · dsimp [L0] at h; cases h
        · have h2 := (UnivAtom.evalAt.inj (InsepAtom.base.inj h)).2.1
          rw [hpair.1] at h2; dsimp [cc] at h2; cases h2
        · have h2 := (UnivAtom.evalAt.inj (InsepAtom.base.inj h)).2.1
          rw [hpair.1] at h2; dsimp [cc] at h2; cases h2
        · dsimp [S0] at h; cases h
      · refine ⟨⟨.sep (γ' 1) (γ' 2), true⟩,
          List.mem_dedup.mpr (List.mem_map.mpr ⟨iNeg (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), ?_⟩
        rintro (h | h | h | h)
        · dsimp [L0] at h; cases h
        · dsimp [E0] at h; cases h
        · dsimp [E1] at h; cases h
        · dsimp [S0] at h; exact hpair ⟨(InsepAtom.sep.inj h).1, (InsepAtom.sep.inj h).2⟩
  -- Step 1: `Sel CsepA` must be `[]`!
  have hSelA_nil : Sel CsepA = [] := by
    cases h : Sel CsepA with
    | nil => rfl
    | cons L rest =>
        have ⟨hLin, hLneg⟩ := hvalid CsepA L (h ▸ List.mem_cons_self)
        simp only [CsepA, List.mem_cons, List.not_mem_nil, or_false] at hLin
        rcases hLin with rfl | rfl
        · cases hLneg
        · exact absurd (Or.inl ⟨h ▸ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩) hkill_A0
  -- Step 2: Therefore `A0 < S0`!
  have hS0_gt_A0 : A0 < S0 := by
    rcases lt_trichotomy A0 S0 with hlt | heq | hgt
    · exact hlt
    · exact absurd heq (by decide)
    · exfalso
      apply hkill_A0
      refine Or.inr ⟨hSelA_nil, List.mem_cons_of_mem _ List.mem_cons_self, fun L hL => ?_⟩
      simp only [CsepA, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact le_of_lt hgt
      · exact le_rfl
  have hposS0 : isPosEligible Sel CsepA S0 := ⟨hSelA_nil, List.mem_cons_self, fun L hL hne => by
    simp only [CsepA, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl; exact absurd rfl hne; exact hS0_gt_A0⟩
  -- Step 3: `S0` CANNOT be negatively eligible in `CsepB` (else `CsepA` + `CsepB` yields `[¬A0, ¬A1]`)!
  have hkill_S0 : ¬ isNegEligible Sel CsepB S0 := by
    intro hnegS
    obtain ⟨R, ⟨schema, hs, γ', rfl⟩, hsub⟩ := hsat CsepA CsepB S0 hCsepA hCsepB hposS0 hnegS
    have hres_false : ∀ I : Set InsepAtom, A0 ∈ I → A1 ∈ I →
        ¬ ResClause.holds I (CsepA.filter (· ≠ ⟨S0, false⟩) ++ CsepB.filter (· ≠ ⟨S0, true⟩)) := by
      intro I hA0 hA1 ⟨L, hL, hholds⟩
      simp only [CsepA, CsepB, List.mem_append, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq] at hL
      rcases hL with ⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩
      · exact hne rfl
      · exact hholds hA0
      · exact hne rfl
      · exact hholds hA1
    unfold insepSourceClauses at hs
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with ⟨su, hsu, rfl⟩ | rfl | rfl
    · apply hres_false Set.univ trivial trivial
      apply hsub
      obtain ⟨_, B, hB, _⟩ := univGndClauses_strictlyHeadMaximalHorn false (groundUnivClause γ' su) ⟨su, hsu, γ', rfl⟩
      obtain ⟨Lu, hLu, hLuEq⟩ := List.mem_map.mp (List.mem_dedup.mp hB.1)
      have hneg : Lu.neg = false := congrArg ResLit.neg hLuEq
      exact ⟨⟨.base (Lu.atom.ground γ'), false⟩,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨⟨.base Lu.atom, false⟩,
          List.mem_map.mpr ⟨Lu, hLu, by simp [hneg]⟩, rfl⟩), trivial⟩
    · apply hres_false Set.univ trivial trivial
      apply hsub
      exact ⟨⟨.sep (γ' 1) (γ' 2), false⟩,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨iPos (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), trivial⟩
    · let I_nosep : Set InsepAtom := { B | match B with | .sep _ _ => False | .base _ => True }
      apply hres_false I_nosep trivial trivial
      apply hsub
      exact ⟨⟨.sep (γ' 1) (γ' 2), true⟩,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨iNeg (.sep (.var 1) (.var 2)), List.mem_cons_self, rfl⟩), id⟩
  -- Step 4: Inspect `Sel CsepB` — every literal of `CsepB` is blocked (`hkill_S0`, `hkill_A1`)!
  cases h : Sel CsepB with
  | cons L rest =>
      have ⟨hLin, _⟩ := hvalid CsepB L (h ▸ List.mem_cons_self)
      simp only [CsepB, List.mem_cons, List.not_mem_nil, or_false] at hLin
      rcases hLin with rfl | rfl
      · exact hkill_S0 (Or.inl ⟨h ▸ List.mem_cons_self, List.mem_cons_self⟩)
      · exact hkill_A1 (Or.inl ⟨h ▸ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  | nil =>
      rcases lt_trichotomy S0 A1 with hlt | heq | hgt
      · apply hkill_A1
        refine Or.inr ⟨h, List.mem_cons_of_mem _ List.mem_cons_self, fun L hL => ?_⟩
        simp only [CsepB, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl; exact le_of_lt hlt; exact le_rfl
      · exact absurd heq (by decide)
      · apply hkill_S0
        refine Or.inr ⟨h, List.mem_cons_self, fun L hL => ?_⟩
        simp only [CsepB, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl; exact le_rfl; exact le_of_lt hgt

/-! ### 3F. Obstruction 7: Kleene Tree König Upward-Closure Cannot Be Oriented by Any LPO/Simplification Order! -/

/-- Signature for a binary Kleene tree with constructors `nil`, `b0`, `b1` and predicates `Dead`, `OnPath`. -/
inductive KleeneFunc : Type where
  | nil : KleeneFunc
  | b0 : KleeneFunc
  | b1 : KleeneFunc
  | dead : KleeneFunc
  | onPath : KleeneFunc
  deriving DecidableEq, Repr

abbrev kleeneSig : LPSignature.{0, 0, 0} where
  constants := PEmpty
  vars := PEmpty
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := KleeneFunc
  functionArity
    | .nil => 0
    | .b0 => 1
    | .b1 => 1
    | .dead => 1
    | .onPath => 1

/-- **Obstruction 7 (`kleeneTree_no_lpo_upward_orientation`)**:
    For ANY LPO `spec` on `kleeneSig` (ANY well-founded precedence!) and ANY ground tree node `w`:
    `Dead(b0 w) >_LPO Dead(w)` and `Dead(b1 w) >_LPO Dead(w)` ALWAYS hold by the subterm
    property! Therefore NO LPO can ever orient the König upward-closure clause
    `Dead(w) ∨ ¬ Dead(b0 w) ∨ ¬ Dead(b1 w)` with `+Dead(w)` as its maximal literal! -/
theorem kleeneTree_no_lpo_upward_orientation (spec : LPOSpec kleeneSig) (w : GroundTerm kleeneSig) :
    lpoGroundGt spec
      (GroundTerm.app (σ := kleeneSig) KleeneFunc.dead ![GroundTerm.app (σ := kleeneSig) KleeneFunc.b0 ![w]])
      (GroundTerm.app (σ := kleeneSig) KleeneFunc.dead ![w]) ∧
    ¬ lpoGroundGt spec
      (GroundTerm.app (σ := kleeneSig) KleeneFunc.dead ![w])
      (GroundTerm.app (σ := kleeneSig) KleeneFunc.dead ![GroundTerm.app (σ := kleeneSig) KleeneFunc.b0 ![w]]) := by
  have hsub : lpoGroundGt spec (GroundTerm.app (σ := kleeneSig) KleeneFunc.b0 ![w]) w := by
    simpa using lpoGroundGt_subterm spec (f := KleeneFunc.b0) ![w] ⟨0, by decide⟩
  have hgt : lpoGroundGt spec
      (GroundTerm.app (σ := kleeneSig) KleeneFunc.dead ![GroundTerm.app (σ := kleeneSig) KleeneFunc.b0 ![w]])
      (GroundTerm.app (σ := kleeneSig) KleeneFunc.dead ![w]) := by
    unfold lpoGroundGt
    right; right
    refine ⟨rfl, ⟨⟨0, by decide⟩, fun k hk => absurd hk (Fin.not_lt_zero k), by simpa using hsub⟩, ?_⟩
    intro j
    have hj : j = ⟨0, by decide⟩ := by fin_cases j; rfl
    subst hj
    have h1 : lpoGroundGt spec
        (GroundTerm.app (σ := kleeneSig) KleeneFunc.dead ![GroundTerm.app (σ := kleeneSig) KleeneFunc.b0 ![w]])
        (GroundTerm.app (σ := kleeneSig) KleeneFunc.b0 ![w]) := by
      simpa using lpoGroundGt_subterm spec (f := KleeneFunc.dead)
        ![GroundTerm.app (σ := kleeneSig) KleeneFunc.b0 ![w]] ⟨0, by decide⟩
    exact lpoGroundGt_trans spec h1 hsub
  exact ⟨hgt, fun hrev => lpoGroundGt_irrefl spec _ (lpoGroundGt_trans spec hgt hrev)⟩

end

#print axioms recInsep_disjoint
#print axioms recInsepA_re
#print axioms recInsepB_re
#print axioms no_computable_separator
#print axioms insepSourceClauses_consistent
#print axioms insep_no_computable_ground_model
#print axioms insep_no_computable_full_fo_model
#print axioms univTrue_admits_computable_ground_model
#print axioms univTrue_admits_computable_full_model
#print axioms no_computable_model_requires_allPos_and_allNeg
#print axioms stratified_hybrid_computable_model
#print axioms resolutionFree_computable_model
#print axioms eligibleNeg_complement_computable_model
#print axioms exists_lpo_extension_iff_minConst
#print axioms insep_high_sep_not_saturated
#print axioms insep_low_sep_not_saturated
#print axioms insep_R0_resolvent_not_semantically_redundant
#print axioms twoPred_split_not_saturated
#print axioms tautology_guard_has_computable_model
#print axioms insep_selection_dilemma
#print axioms kleeneTree_no_lpo_upward_orientation

end Mettapedia.Logic.SaturatedModels.SomeComputableModelBoundary
