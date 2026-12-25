module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.CandidateInstances
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.CandidateTable
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.SelectedSuperposition
public import Mathlib.Computability.Halting

/-!
# Clauses as lists of triples, for every signature

A literal is written as a triple (sign, larger side, smaller side) and a clause as a list of
triples. The list versions compute what the clause versions of `CandidateTable` compute
(`producesT_eq`, `evaluateT_eq`), and the instances without selected literal and with all sides at
or below a term are listed from the terms at or below it (`mem_cutListT_iff`).

For a numbering of the ground terms with primitive recursive term operations (`TermPrimrec`), all of
this is primitive recursive when the order and the selection are (`primrec_evaluateT`,
`primrec_cutListT`). Consequence (`computable_candidate_below`): **if the order lists the terms at or
below each term primitive recursively, the candidate model of the instances without selected literal
is computable**, for every finite clause list, without saturation. For a finite signature, with the
numbering of `GeneralTerms` (`computable_candidate_below_finite`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

section Order

set_option linter.concreteInstances false

variable {σ : LPSignature} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ]

/-! ## Triples -/

/-- A literal as sign (`true` for a disequation), larger side, smaller side. -/
abbrev Trip (σ : LPSignature) := Bool × GroundTerm σ × GroundTerm σ

def litOf (x : Trip σ) : Lit (GroundTerm σ) := Lit.make x.1 x.2.1 x.2.2

def clauseOf (D : List (Trip σ)) : Clause (GroundTerm σ) :=
  ((D.map litOf : List (Lit (GroundTerm σ))) : Multiset (Lit (GroundTerm σ)))

/-- The larger side first. -/
def normT (x : Trip σ) : Trip σ := (x.1, max x.2.1 x.2.2, min x.2.1 x.2.2)

def Normal (x : Trip σ) : Prop := x.2.2 ≤ x.2.1

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem normal_normT (x : Trip σ) : Normal (normT x) := min_le_max

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem litOf_normT (x : Trip σ) : litOf (normT x) = litOf x := by
  unfold litOf normT Lit.make
  ext <;> simp

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem litOf_of_normal {x : Trip σ} (h : Normal x) : litOf x = ⟨x.2.1, x.1, x.2.2, h⟩ := by
  unfold litOf Lit.make
  ext <;> simp [max_eq_left h, min_eq_right h]

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem litOf_inj {x y : Trip σ} (hx : Normal x) (hy : Normal y) : litOf x = litOf y ↔ x = y := by
  rw [litOf_of_normal hx, litOf_of_normal hy]
  constructor
  · intro e
    have h1 := congrArg Lit.lhs e
    have h2 := congrArg Lit.negative e
    have h3 := congrArg Lit.rhs e
    simp only at h1 h2 h3
    exact Prod.ext h2 (Prod.ext h1 h3)
  · rintro rfl; rfl

/-- The order of literals, on triples. -/
def tripLt (x y : Trip σ) : Prop :=
  x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.2 < y.2.2)))

instance (x y : Trip σ) : Decidable (tripLt x y) := by unfold tripLt; infer_instance

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem litOf_lt_iff {x y : Trip σ} (hx : Normal x) (hy : Normal y) : litOf x < litOf y ↔ tripLt x y := by
  rw [litOf_of_normal hx, litOf_of_normal hy, Lit.lt_iff]
  rfl

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem pos_eq_litOf {s r : GroundTerm σ} (h : r < s) : Lit.pos s r h.le = litOf (false, s, r) := by
  rw [litOf_of_normal (show Normal ((false, s, r) : Trip σ) from h.le)]
  rfl

/-! ## Production, with lists -/

/-- A literal evaluated by comparing values. -/
def holdsT (val : GroundTerm σ → GroundTerm σ) (x : Trip σ) : Bool :=
  if x.1 then decide (val x.2.1 ≠ val x.2.2) else decide (val x.2.1 = val x.2.2)

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem holdsVal_litOf (val : GroundTerm σ → GroundTerm σ) {x : Trip σ} (h : Normal x) :
    holdsVal val (litOf x) = holdsT val x := by
  rw [litOf_of_normal h]
  rfl

/-- `producesB` with a list of triples; strict maximality is "occurs once, and every other literal is
smaller". -/
def producesT (table : Table σ) (s : GroundTerm σ) (D : List (Trip σ)) (r : GroundTerm σ) : Bool :=
  decide (r < s) && decide ((false, s, r) ∈ D) && decide (D.count (false, s, r) = 1) &&
    decide (∀ M ∈ D, M ≠ (false, s, r) → tripLt M (false, s, r)) &&
    decide (∀ M ∈ D, holdsT (valBelow table s) M = false) && decide (withArgs table s = s) &&
    decide (∀ M ∈ D, M ≠ (false, s, r) → M.2.1 = s → look table r ≠ look table M.2.2)

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
/-- Membership in the erased multiset, for a literal that occurs once. -/
theorem mem_erase_iff_of_count {l : List (Lit (GroundTerm σ))} {L M : Lit (GroundTerm σ)} (h : l.count L = 1) :
    M ∈ (↑l : Multiset (Lit (GroundTerm σ))).erase L ↔ M ∈ l ∧ M ≠ L := by
  rw [Multiset.coe_erase, Multiset.mem_coe]
  constructor
  · intro hm
    refine ⟨List.mem_of_mem_erase hm, fun e => ?_⟩
    subst e
    have := List.count_erase_self (a := M) (l := l)
    rw [h] at this
    exact (List.count_pos_iff.mpr hm).ne' this
  · rintro ⟨hm, ne⟩
    exact (List.mem_erase_of_ne ne).mpr hm

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem count_map_litOf {D : List (Trip σ)} (hD : ∀ x ∈ D, Normal x) {x : Trip σ} (hx : Normal x) :
    (D.map litOf).count (litOf x) = D.count x := by
  induction D with
  | nil => rfl
  | cons y D ih =>
    simp only [List.map_cons, List.count_cons]
    rw [ih fun z hz => hD z (List.mem_cons_of_mem _ hz)]
    congr 1
    have hy := hD y List.mem_cons_self
    simp only [beq_iff_eq, litOf_inj hy hx]

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
/-- **The list version decides the same.** -/
theorem producesT_eq (table : Table σ) (s : GroundTerm σ) {D : List (Trip σ)} (hD : ∀ x ∈ D, Normal x)
    (r : GroundTerm σ) : producesT table s D r = producesB table s (clauseOf D) r := by
  unfold producesT producesB
  by_cases h : r < s
  · simp only [h, ↓reduceDIte]
    have hx : Normal ((false, s, r) : Trip σ) := h.le
    have mem : Lit.pos s r h.le ∈ clauseOf D ↔ (false, s, r) ∈ D := by
      rw [pos_eq_litOf h, clauseOf, Multiset.mem_coe, List.mem_map]
      constructor
      · rintro ⟨y, hy, e⟩
        rw [(litOf_inj (hD y hy) hx).mp e] at hy
        exact hy
      · exact fun hm => ⟨_, hm, rfl⟩
    have holds : (∀ M ∈ clauseOf D, holdsVal (valBelow table s) M = false) ↔
        ∀ M ∈ D, holdsT (valBelow table s) M = false := by
      simp only [clauseOf, Multiset.mem_coe, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun M hM => by rw [holdsVal_litOf _ (hD M hM)]
    by_cases hc : D.count (false, s, r) = 1
    · have hc' : (D.map litOf).count (Lit.pos s r h.le) = 1 := by
        rw [pos_eq_litOf h, count_map_litOf hD hx, hc]
      have strict : (∀ M ∈ (clauseOf D).erase (Lit.pos s r h.le), M < Lit.pos s r h.le) ↔
          ∀ M ∈ D, M ≠ (false, s, r) → tripLt M (false, s, r) := by
        simp only [clauseOf]
        constructor
        · intro hall M hM ne
          have := hall (litOf M) ((mem_erase_iff_of_count hc').mpr ⟨List.mem_map.mpr ⟨M, hM, rfl⟩,
            fun e => ne ((litOf_inj (hD M hM) hx).mp (e.trans (pos_eq_litOf h)))⟩)
          rw [pos_eq_litOf h] at this
          exact (litOf_lt_iff (hD M hM) hx).mp this
        · intro hall M hM
          obtain ⟨hm, ne⟩ := (mem_erase_iff_of_count hc').mp hM
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
          have ne' : y ≠ (false, s, r) := fun e => ne (by rw [e, pos_eq_litOf h])
          rw [pos_eq_litOf h]
          exact (litOf_lt_iff (hD y hy) hx).mpr (hall y hy ne')
      have rest : (∀ M ∈ (clauseOf D).erase (Lit.pos s r h.le), M.lhs = s → look table r ≠ look table M.rhs) ↔
          ∀ M ∈ D, M ≠ (false, s, r) → M.2.1 = s → look table r ≠ look table M.2.2 := by
        simp only [clauseOf]
        constructor
        · intro hall M hM ne
          have := hall (litOf M) ((mem_erase_iff_of_count hc').mpr ⟨List.mem_map.mpr ⟨M, hM, rfl⟩,
            fun e => ne ((litOf_inj (hD M hM) hx).mp (e.trans (pos_eq_litOf h)))⟩)
          rw [litOf_of_normal (hD M hM)] at this
          exact this
        · intro hall M hM
          obtain ⟨hm, ne⟩ := (mem_erase_iff_of_count hc').mp hM
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
          have ne' : y ≠ (false, s, r) := fun e => ne (by rw [e, pos_eq_litOf h])
          rw [litOf_of_normal (hD y hy)]
          exact hall y hy ne'
      simp only [decide_eq_decide.mpr mem, decide_eq_decide.mpr strict, decide_eq_decide.mpr holds,
        decide_eq_decide.mpr rest, hc, decide_true, Bool.true_and, Bool.and_true]
    · have hc' : (D.map litOf).count (Lit.pos s r h.le) ≠ 1 := by
        rw [pos_eq_litOf h, count_map_litOf hD hx]; exact hc
      have fail : ¬ ((Lit.pos s r h.le ∈ clauseOf D) ∧
          ∀ M ∈ (clauseOf D).erase (Lit.pos s r h.le), M < Lit.pos s r h.le) := by
        rintro ⟨hm, hall⟩
        apply hc'
        have pos : 0 < (D.map litOf).count (Lit.pos s r h.le) :=
          List.count_pos_iff.mpr (Multiset.mem_coe.mp hm)
        by_contra ne
        have two : 2 ≤ (D.map litOf).count (Lit.pos s r h.le) := by omega
        have inErase : Lit.pos s r h.le ∈ (clauseOf D).erase (Lit.pos s r h.le) := by
          rw [clauseOf, Multiset.coe_erase, Multiset.mem_coe]
          apply List.count_pos_iff.mp
          rw [List.count_erase_self]; omega
        exact lt_irrefl _ (hall _ inErase)
      by_cases hm : Lit.pos s r h.le ∈ clauseOf D
      · have hall : ¬ ∀ M ∈ (clauseOf D).erase (Lit.pos s r h.le), M < Lit.pos s r h.le :=
          fun hall => fail ⟨hm, hall⟩
        simp [hc, hall]
      · simp [hc, hm]
  · simp [h]

/-! ## The run, with lists -/

def ruleAtT (terms : List (GroundTerm σ)) (cutLT : List (List (Trip σ))) (table : Table σ) (s : GroundTerm σ) :
    Option (GroundTerm σ) :=
  terms.find? fun r => cutLT.any fun D => producesT table s D r

def evalStepT (terms : List (GroundTerm σ)) (cutLT : List (List (Trip σ))) (st : Table σ × Table σ)
    (s : GroundTerm σ) : Table σ × Table σ :=
  (st.1 ++ [(s, nfAt st.1 (ruleAtT terms cutLT st.1 s) s)],
    st.2 ++ ((ruleAtT terms cutLT st.1 s).map fun r => (s, r)).toList)

def evaluateT (terms : List (GroundTerm σ)) (cutLT : List (List (Trip σ))) : Table σ × Table σ :=
  terms.foldl (evalStepT terms cutLT) ([], [])

omit [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem any_congr_mem {α : Type*} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.any_cons, h x List.mem_cons_self, any_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem ruleAtT_eq (terms : List (GroundTerm σ)) {cutLT : List (List (Trip σ))}
    (normal : ∀ D ∈ cutLT, ∀ x ∈ D, Normal x) (table : Table σ) (s : GroundTerm σ) :
    ruleAtT terms cutLT table s = ruleAt terms (cutLT.map clauseOf) table s := by
  unfold ruleAtT ruleAt
  congr 1
  funext r
  rw [List.any_map]
  exact any_congr_mem fun D hD => producesT_eq table s (normal D hD) r

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
/-- **The list version of the run gives the same tables.** -/
theorem evaluateT_eq (terms : List (GroundTerm σ)) {cutLT : List (List (Trip σ))}
    (normal : ∀ D ∈ cutLT, ∀ x ∈ D, Normal x) :
    evaluateT terms cutLT = evaluate terms (cutLT.map clauseOf) := by
  unfold evaluateT evaluate
  have : evalStepT terms cutLT = evalStep terms (cutLT.map clauseOf) := by
    funext st s
    unfold evalStepT evalStep
    rw [ruleAtT_eq terms normal]
  rw [this]

/-! ## Instances, with lists of values -/

variable [DecidableEq σ.vars]

/-- An instance of a clause as triples, the larger side first; values by position, `d` elsewhere. -/
def instL (d : GroundTerm σ) (C : VClause σ) (vals : List (GroundTerm σ)) : List (Trip σ) :=
  C.map fun l => normT (l.1, termInst (θL (VClause.vars C) vals d) l.2.1, termInst (θL (VClause.vars C) vals d) l.2.2)

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem clauseOf_instL (d : GroundTerm σ) (C : VClause σ) (vals : List (GroundTerm σ)) :
    clauseOf (instL d C vals) = VClause.inst (θL (VClause.vars C) vals d) C := by
  unfold clauseOf instL VClause.inst
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp, litOf_normT]
  rfl

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem normal_instL (d : GroundTerm σ) (C : VClause σ) (vals : List (GroundTerm σ)) :
    ∀ x ∈ instL d C vals, Normal x := by
  intro x hx
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
  exact normal_normT _

/-- All lists of length `k` with entries from `L`. -/
def tuplesOf (L : List (GroundTerm σ)) : ℕ → List (List (GroundTerm σ))
  | 0 => [[]]
  | k + 1 => L.flatMap fun v => (tuplesOf L k).map (v :: ·)

omit [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem mem_tuplesOf {L : List (GroundTerm σ)} : ∀ {k : ℕ} {vals : List (GroundTerm σ)},
    vals ∈ tuplesOf L k ↔ vals.length = k ∧ ∀ v ∈ vals, v ∈ L
  | 0, vals => by cases vals <;> simp [tuplesOf]
  | k + 1, vals => by
      cases vals with
      | nil => simp [tuplesOf]
      | cons v vals =>
        simp only [tuplesOf, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
          add_left_inj, List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨w, hw, ws, hws, rfl, rfl⟩
          obtain ⟨h1, h2⟩ := mem_tuplesOf.mp hws
          exact ⟨h1, hw, h2⟩
        · rintro ⟨h1, hv, h2⟩
          exact ⟨v, hv, vals, mem_tuplesOf.mpr ⟨h1, h2⟩, rfl, rfl⟩

omit [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem θL_P {P : GroundTerm σ → Prop} {xs : List σ.vars} {vals : List (GroundTerm σ)} {d : GroundTerm σ}
    (hvals : ∀ v ∈ vals, P v) (hd : P d) (x : σ.vars) : P (θL xs vals d x) := by
  unfold θL
  rw [List.getD_eq_getElem?_getD]
  cases h : vals[xs.idxOf x]? with
  | none => exact hd
  | some v => exact hvals v (List.mem_of_getElem? h)

omit [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem θL_map (θ : σ.vars → GroundTerm σ) (d : GroundTerm σ) {xs : List σ.vars} {x : σ.vars} (hx : x ∈ xs) :
    θL xs (xs.map θ) d x = θ x := by
  unfold θL
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hx]
  rfl

/-- The instances without selected literal and with all sides at or below `m`, as triples, from the
list of the terms at or below `m`; `sel` decides whether nothing is selected. -/
def cutListT (P : GroundTerm σ → Prop) [DecidablePred P] (d : GroundTerm σ) (F : List (VClause σ))
    (sel : List (Trip σ) → Bool) (m : GroundTerm σ) (terms : List (GroundTerm σ)) : List (List (Trip σ)) :=
  F.flatMap fun C => (tuplesOf (terms.filter fun u => decide (P u)) (VClause.vars C).length).filterMap
    fun vals => if (instL d C vals).all (fun M => decide (M.2.1 ≤ m)) && sel (instL d C vals) then
      some (instL d C vals) else none

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem normal_cutListT (P : GroundTerm σ → Prop) [DecidablePred P] (d : GroundTerm σ) (F : List (VClause σ))
    (sel : List (Trip σ) → Bool) (m : GroundTerm σ) (terms : List (GroundTerm σ)) :
    ∀ D ∈ cutListT P d F sel m terms, ∀ x ∈ D, Normal x := by
  intro D hD
  obtain ⟨C, -, hD⟩ := List.mem_flatMap.mp hD
  obtain ⟨vals, -, hv⟩ := List.mem_filterMap.mp hD
  split at hv
  · cases hv; exact normal_instL d C vals
  · cases hv

omit [WellFoundedLT (GroundTerm σ)] in
/-- **The list of triples lists the cut.** -/
theorem mem_cutListT_iff {P : GroundTerm σ → Prop} [DecidablePred P] {d : GroundTerm σ} (hd : P d)
    {F : List (VClause σ)} {S : Selection (GroundTerm σ)} {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) {m : GroundTerm σ} {terms : List (GroundTerm σ)}
    (hall : ∀ u, u ∈ terms ↔ u ≤ m) (D : Clause (GroundTerm σ)) :
    D ∈ (cutListT P d F sel m terms).map clauseOf ↔ D ∈ cut (free S (instances P F)) m := by
  constructor
  · intro hD
    obtain ⟨D', hD', rfl⟩ := List.mem_map.mp hD
    obtain ⟨C, hC, hD'⟩ := List.mem_flatMap.mp hD'
    obtain ⟨vals, hvals, hv⟩ := List.mem_filterMap.mp hD'
    split at hv
    · next cond =>
      cases hv
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at cond
      obtain ⟨small, hs⟩ := cond
      have hP : ∀ v ∈ vals, P v := fun v hv' =>
        of_decide_eq_true (List.mem_filter.mp ((mem_tuplesOf.mp hvals).2 v hv')).2
      refine ⟨⟨⟨C, hC, θL (VClause.vars C) vals d, θL_P hP hd, clauseOf_instL d C vals⟩, (hsel _).mp hs⟩, ?_⟩
      intro M hM
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hM)
      rw [litOf_of_normal (normal_instL d C vals x hx)]
      exact small x hx
    · cases hv
  · rintro ⟨⟨⟨C, hC, θ, hθ, rfl⟩, hs⟩, small⟩
    let vals := (VClause.vars C).map θ
    have agree : ∀ x ∈ VClause.vars C, θL (VClause.vars C) vals d x = θ x := fun x hx => θL_map θ d hx
    have same : VClause.inst (θL (VClause.vars C) vals d) C = VClause.inst θ C := VClause.inst_congr C agree
    have hvals : vals ∈ tuplesOf (terms.filter fun u => decide (P u)) (VClause.vars C).length := by
      refine mem_tuplesOf.mpr ⟨by simp [vals], fun v hv => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      obtain ⟨M, hM, le⟩ := le_lhs_of_mem_vars θ hx
      exact List.mem_filter.mpr ⟨(hall _).mpr (le.trans (small M hM)), decide_eq_true (hθ x)⟩
    have hcl : clauseOf (instL d C vals) = VClause.inst θ C := (clauseOf_instL d C vals).trans same
    refine List.mem_map.mpr ⟨instL d C vals, List.mem_flatMap.mpr ⟨C, hC, List.mem_filterMap.mpr
      ⟨vals, hvals, ?_⟩⟩, hcl⟩
    have cond : ((instL d C vals).all (fun M => decide (M.2.1 ≤ m)) && sel (instL d C vals)) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun x hx => ?_, (hsel _).mpr (hcl ▸ hs)⟩
      have := small (litOf x) (by rw [← hcl]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
      rwa [litOf_of_normal (normal_instL d C vals x hx)] at this
    simp only [cond, ↓reduceIte]

end Order

/-! ## Primitive recursion -/

section Effective

set_option linter.concreteInstances false

variable {σ : LPSignature} [LinearOrder (GroundTerm σ)] [Primcodable (GroundTerm σ)] [TermPrimrec σ]

omit [Primcodable (GroundTerm σ)] [TermPrimrec σ] in
theorem look_eq_lookup [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] (table : Table σ)
    (u : GroundTerm σ) : look table u = (table.lookup u).getD u := by
  induction table with
  | nil => rfl
  | cons p table ih =>
    obtain ⟨k, v⟩ := p
    unfold look at ih ⊢
    simp only [List.find?_cons, List.lookup_cons]
    by_cases e : k = u
    · subst e; simp
    · have e' : (u == k) = false := by simp [Ne.symm e]
      simp only [e, decide_false, e']
      exact ih

omit [TermPrimrec σ] in
theorem primrec_look [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] :
    Primrec₂ (look : Table σ → GroundTerm σ → GroundTerm σ) := by
  have : Primrec₂ fun (table : Table σ) (u : GroundTerm σ) => (table.lookup u).getD u :=
    Primrec.option_getD.comp₂ (Primrec.listLookup.comp₂ Primrec₂.right Primrec₂.left) Primrec₂.right
  exact this.of_eq fun table u => (look_eq_lookup table u).symm

omit [Primcodable (GroundTerm σ)] [TermPrimrec σ] in
theorem withArgs_eq [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] (table : Table σ)
    (t : GroundTerm σ) : withArgs table t = replaceArgs t ((argList t).map (look table)) := by
  rw [replaceArgs_map]
  cases t <;> rfl

theorem primrec_withArgs [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] :
    Primrec₂ (withArgs : Table σ → GroundTerm σ → GroundTerm σ) := by
  have : Primrec₂ fun (table : Table σ) (t : GroundTerm σ) => replaceArgs t ((argList t).map (look table)) :=
    TermPrimrec.primrec_replaceArgs.comp₂ Primrec₂.right
      (Primrec.list_map (TermPrimrec.primrec_argList.comp Primrec.snd)
        (primrec_look.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
  exact this.of_eq fun table t => (withArgs_eq table t).symm

/-! ## The order -/

variable (hlt : PrimrecRel fun a b : GroundTerm σ => a < b)
include hlt

omit [TermPrimrec σ] in
theorem primrecRel_le : PrimrecRel fun a b : GroundTerm σ => a ≤ b :=
  (PrimrecPred.not (PrimrecPred.comp hlt (Primrec.pair Primrec.snd Primrec.fst))).of_eq fun _ => not_lt

omit [TermPrimrec σ] in
theorem primrec_max : Primrec₂ (max : GroundTerm σ → GroundTerm σ → GroundTerm σ) :=
  (Primrec.ite (primrecRel_le hlt) Primrec.snd Primrec.fst).of_eq fun p => (max_def p.1 p.2).symm

omit [TermPrimrec σ] in
theorem primrec_min : Primrec₂ (min : GroundTerm σ → GroundTerm σ → GroundTerm σ) :=
  (Primrec.ite (primrecRel_le hlt) Primrec.fst Primrec.snd).of_eq fun p => (min_def p.1 p.2).symm

omit [TermPrimrec σ] in
theorem primrec_normT : Primrec (normT : Trip σ → Trip σ) :=
  Primrec.pair Primrec.fst (Primrec.pair ((primrec_max hlt).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    ((primrec_min hlt).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

omit [TermPrimrec σ] in
theorem primrecRel_tripLt : PrimrecRel (tripLt : Trip σ → Trip σ → Prop) := by
  have lt1 : PrimrecRel fun x y : Trip σ => x.2.1 < y.2.1 :=
    PrimrecPred.comp hlt (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have eq1 : PrimrecRel fun x y : Trip σ => x.2.1 = y.2.1 :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have lt0 : PrimrecRel fun x y : Trip σ => x.1 = false ∧ y.1 = true :=
    PrimrecPred.and (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const false)))
      (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const true)))
  have eq0 : PrimrecRel fun x y : Trip σ => x.1 = y.1 :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have lt2 : PrimrecRel fun x y : Trip σ => x.2.2 < y.2.2 :=
    PrimrecPred.comp hlt (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (PrimrecPred.or lt1 (PrimrecPred.and eq1 (PrimrecPred.or lt0 (PrimrecPred.and eq0 lt2)))).of_eq ?_
  intro p
  unfold tripLt
  have : (p.1.1 < p.2.1) ↔ (p.1.1 = false ∧ p.2.1 = true) := by
    cases p.1.1 <;> cases p.2.1 <;> decide
  rw [this]

/-! ## Values below `s` -/

variable [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ]
variable {α : Type*} [Primcodable α]

omit hlt in
theorem primrec_nfBelow {table : α → Table σ} {s : α → GroundTerm σ} (h1 : Primrec table) (h2 : Primrec s) :
    Primrec fun a => nfBelow (table a) (s a) := by
  unfold nfBelow
  have hw := primrec_withArgs.comp h1 h2
  exact Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair hw h2)) h2 (primrec_look.comp h1 hw)

omit hlt in
theorem primrec_valBelow {table : α → Table σ} {s u : α → GroundTerm σ} (h1 : Primrec table) (h2 : Primrec s)
    (h3 : Primrec u) : Primrec fun a => valBelow (table a) (s a) (u a) := by
  unfold valBelow
  exact Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair h3 h2)) (primrec_nfBelow h1 h2)
    (primrec_look.comp h1 h3)

omit hlt in
theorem primrec_holdsT {table : α → Table σ} {s : α → GroundTerm σ} {x : α → Trip σ} (h1 : Primrec table)
    (h2 : Primrec s) (h3 : Primrec x) : Primrec fun a => holdsT (valBelow (table a) (s a)) (x a) := by
  unfold holdsT
  have v1 := primrec_valBelow h1 h2 (Primrec.fst.comp (Primrec.snd.comp h3))
  have v2 := primrec_valBelow h1 h2 (Primrec.snd.comp (Primrec.snd.comp h3))
  have e := PrimrecPred.comp Primrec.eq (Primrec.pair v1 v2)
  refine Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp h3) (Primrec.const true)))
    (PrimrecPred.not e).decide e.decide |>.of_eq fun a => ?_
  cases (x a).1 <;> simp

/-! ## Counting -/

omit hlt [LinearOrder (GroundTerm σ)] [Primcodable (GroundTerm σ)] [TermPrimrec σ] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] in
theorem count_eq_foldr {β : Type*} [DecidableEq β] (x : β) (l : List β) :
    l.count x = l.foldr (fun a n => n + if a = x then 1 else 0) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.count_cons, List.foldr_cons, ih]; simp

omit hlt [LinearOrder (GroundTerm σ)] [Primcodable (GroundTerm σ)] [TermPrimrec σ] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] in
theorem primrec_count {β : Type*} [Primcodable β] [DecidableEq β] {l : α → List β} {x : α → β}
    (hl : Primrec l) (hx : Primrec x) : Primrec fun a => (l a).count (x a) := by
  have : Primrec fun a => (l a).foldr (fun b n => n + if b = x a then 1 else 0) 0 :=
    Primrec.list_foldr hl (Primrec.const 0) (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.snd) (hx.comp Primrec.fst)))
        (Primrec.const 1) (Primrec.const 0))).to₂
  exact this.of_eq fun a => (count_eq_foldr _ _).symm

/-! ## Production and the run -/

theorem primrec_producesT {table : α → Table σ} {s : α → GroundTerm σ} {D : α → List (Trip σ)}
    {r : α → GroundTerm σ} (h1 : Primrec table) (h2 : Primrec s) (h3 : Primrec D) (h4 : Primrec r) :
    Primrec fun a => producesT (table a) (s a) (D a) (r a) := by
  unfold producesT
  have hx : Primrec fun a => ((false, s a, r a) : Trip σ) := Primrec.pair (Primrec.const false) (Primrec.pair h2 h4)
  have c1 : Primrec fun a => decide (r a < s a) := (PrimrecPred.comp hlt (Primrec.pair h4 h2)).decide
  have c2 : Primrec fun a => decide ((false, s a, r a) ∈ D a) :=
    ((PrimrecPred.comp (PrimrecRel.exists_mem_list (Primrec.eq (α := Trip σ))) (Primrec.pair h3 hx)).decide).of_eq
      fun a => by simp
  have c3 : Primrec fun a => decide ((D a).count (false, s a, r a) = 1) :=
    (PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_count h3 hx) (Primrec.const 1))).decide
  have rel4 : PrimrecRel fun (M x : Trip σ) => M ≠ x → tripLt M x :=
    (PrimrecPred.or Primrec.eq (primrecRel_tripLt hlt)).of_eq fun p => by
      by_cases e : p.1 = p.2 <;> simp [e]
  have c4 : Primrec fun a => decide (∀ M ∈ D a, M ≠ (false, s a, r a) → tripLt M (false, s a, r a)) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel4) (Primrec.pair h3 hx)).decide
  have rel5 : PrimrecRel fun (M : Trip σ) (b : Table σ × GroundTerm σ) => holdsT (valBelow b.1 b.2) M = false :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_holdsT (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd) Primrec.fst) (Primrec.const false))
  have c5 : Primrec fun a => decide (∀ M ∈ D a, holdsT (valBelow (table a) (s a)) M = false) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel5) (Primrec.pair h3 (Primrec.pair h1 h2))).decide
  have c6 : Primrec fun a => decide (withArgs (table a) (s a) = s a) :=
    (PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_withArgs.comp h1 h2) h2)).decide
  have rel7 : PrimrecRel fun (M : Trip σ) (b : Trip σ × Table σ × GroundTerm σ × GroundTerm σ) =>
      M ≠ b.1 → M.2.1 = b.2.2.1 → look b.2.1 b.2.2.2 ≠ look b.2.1 M.2.2 := by
    have e1 : PrimrecRel fun (M : Trip σ) (b : Trip σ × Table σ × GroundTerm σ × GroundTerm σ) => M = b.1 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
    have e2 : PrimrecRel fun (M : Trip σ) (b : Trip σ × Table σ × GroundTerm σ × GroundTerm σ) =>
        M.2.1 = b.2.2.1 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    have e3 : PrimrecRel fun (M : Trip σ) (b : Trip σ × Table σ × GroundTerm σ × GroundTerm σ) =>
        look b.2.1 b.2.2.2 = look b.2.1 M.2.2 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair
        (primrec_look.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (primrec_look.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    refine (PrimrecPred.or e1 (PrimrecPred.or (PrimrecPred.not e2) (PrimrecPred.not e3))).of_eq fun p => ?_
    by_cases a : p.1 = p.2.1 <;> by_cases b : p.1.2.1 = p.2.2.2.1 <;> simp [a, b]
  have c7 : Primrec fun a => decide (∀ M ∈ D a, M ≠ (false, s a, r a) → M.2.1 = s a →
      look (table a) (r a) ≠ look (table a) M.2.2) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel7) (Primrec.pair h3 (Primrec.pair hx
      (Primrec.pair h1 (Primrec.pair h2 h4))))).decide
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp c1 c2) c3) c4) c5) c6) c7

omit hlt [LinearOrder (GroundTerm σ)] [Primcodable (GroundTerm σ)] [TermPrimrec σ] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] in
theorem find?_eq_getElem?_findIdx {β : Type*} (p : β → Bool) : ∀ l : List β, l.find? p = l[l.findIdx p]?
  | [] => rfl
  | a :: l => by
      rw [List.find?_cons, List.findIdx_cons]
      cases p a
      · simp [find?_eq_getElem?_findIdx p l]
      · simp

theorem primrec_ruleAtT {terms : α → List (GroundTerm σ)} {cutLT : α → List (List (Trip σ))}
    {table : α → Table σ} {s : α → GroundTerm σ} (h1 : Primrec terms) (h2 : Primrec cutLT) (h3 : Primrec table)
    (h4 : Primrec s) : Primrec fun a => ruleAtT (terms a) (cutLT a) (table a) (s a) := by
  unfold ruleAtT
  have hp : Primrec₂ fun a r => (cutLT a).any fun D => producesT (table a) (s a) D r :=
    (Primrec.list_any (h2.comp Primrec.fst) (primrec_producesT hlt (h3.comp (Primrec.fst.comp Primrec.fst))
      (h4.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
  refine (Primrec.list_getElem?.comp h1 (Primrec.list_findIdx h1 hp)).of_eq fun a => ?_
  rw [find?_eq_getElem?_findIdx]

omit hlt [Primcodable (GroundTerm σ)] [TermPrimrec σ] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem nfAt_eq (table : Table σ) (rule : Option (GroundTerm σ)) (s : GroundTerm σ) :
    nfAt table rule s = if withArgs table s = s then (rule.map (look table)).getD s
      else look table (withArgs table s) := by
  unfold nfAt
  cases rule <;> rfl

omit hlt in
theorem primrec_nfAt {table : α → Table σ} {rule : α → Option (GroundTerm σ)} {s : α → GroundTerm σ}
    (h1 : Primrec table) (h2 : Primrec rule) (h3 : Primrec s) : Primrec fun a => nfAt (table a) (rule a) (s a) := by
  have hw := primrec_withArgs.comp h1 h3
  refine (Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair hw h3))
    (Primrec.option_getD.comp (Primrec.option_map h2 (primrec_look.comp (h1.comp Primrec.fst) Primrec.snd).to₂) h3)
    (primrec_look.comp h1 hw)).of_eq fun a => (nfAt_eq _ _ _).symm

theorem primrec_evaluateT {terms : α → List (GroundTerm σ)} {cutLT : α → List (List (Trip σ))}
    (h1 : Primrec terms) (h2 : Primrec cutLT) : Primrec fun a => evaluateT (terms a) (cutLT a) := by
  unfold evaluateT
  have hrule : Primrec fun p : α × ((Table σ × Table σ) × GroundTerm σ) =>
      ruleAtT (terms p.1) (cutLT p.1) p.2.1.1 p.2.2 :=
    primrec_ruleAtT hlt (h1.comp Primrec.fst) (h2.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ fun (a : α) (p : (Table σ × Table σ) × GroundTerm σ) =>
      evalStepT (terms a) (cutLT a) p.1 p.2 := by
    unfold evalStepT
    refine (Primrec.pair (Primrec.list_append.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (primrec_nfAt (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) hrule (Primrec.snd.comp Primrec.snd)))
        (Primrec.const [])))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.optionToList.comp (Primrec.option_map hrule
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂)))).to₂
  exact Primrec.list_foldl h1 (Primrec.const ([], [])) hstep

/-! ## Instances -/

variable [DecidableEq σ.vars]

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem primrec_instL_list (d : GroundTerm σ) (xs : List σ.vars) : ∀ C : VClause σ,
    Primrec fun vals : List (GroundTerm σ) =>
      C.map fun l => normT (l.1, termInst (θL xs vals d) l.2.1, termInst (θL xs vals d) l.2.2)
  | [] => Primrec.const []
  | l :: C => by
      simp only [List.map_cons]
      exact Primrec.list_cons.comp ((primrec_normT hlt).comp (Primrec.pair (Primrec.const l.1)
        (Primrec.pair (TermPrimrec.primrec_termInst xs d l.2.1) (TermPrimrec.primrec_termInst xs d l.2.2))))
        (primrec_instL_list d xs C)

omit hlt [LinearOrder (GroundTerm σ)] [TermPrimrec σ] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ]
  [DecidableEq σ.vars] in
theorem primrec_tuplesOf : ∀ k : ℕ, Primrec fun L : List (GroundTerm σ) => tuplesOf L k
  | 0 => Primrec.const _
  | k + 1 => Primrec.list_flatMap Primrec.id
      (Primrec.list_map ((primrec_tuplesOf k).comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

omit hlt [LinearOrder (GroundTerm σ)] [Primcodable (GroundTerm σ)] [TermPrimrec σ] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] [DecidableEq σ.vars] in
theorem primrec_flatMap_const {β γ : Type*} [Primcodable γ] (g : β → α → List γ) :
    ∀ F : List β, (∀ C ∈ F, Primrec (g C)) → Primrec fun a => F.flatMap fun C => g C a
  | [], _ => Primrec.const []
  | C :: F, h => by
      simp only [List.flatMap_cons]
      exact Primrec.list_append.comp (h C List.mem_cons_self)
        (primrec_flatMap_const g F fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem primrec_cutListT {P : GroundTerm σ → Prop} [DecidablePred P] (hP : PrimrecPred P) (d : GroundTerm σ)
    (F : List (VClause σ)) {sel : List (Trip σ) → Bool} (hsel : Primrec sel) :
    Primrec fun x : GroundTerm σ × List (GroundTerm σ) => cutListT P d F sel x.1 x.2 := by
  refine primrec_flatMap_const (α := GroundTerm σ × List (GroundTerm σ)) _ F fun C _ => ?_
  have hi := primrec_instL_list hlt d (VClause.vars C) C
  have hcond : PrimrecPred fun p : (GroundTerm σ × List (GroundTerm σ)) × List (GroundTerm σ) =>
      ((instL d C p.2).all (fun M => decide (M.2.1 ≤ p.1.1)) && sel (instL d C p.2)) = true := by
    refine PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.and.comp ?_ (hsel.comp (hi.comp Primrec.snd)))
      (Primrec.const true))
    exact Primrec.list_all (hi.comp Primrec.snd) ((PrimrecPred.comp (primrecRel_le hlt)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).decide).to₂
  exact Primrec.listFilterMap ((primrec_tuplesOf _).comp ((Primrec.listFilter hP).comp Primrec.snd))
    (Primrec.ite hcond (Primrec.option_some.comp (hi.comp Primrec.snd)) (Primrec.const none)).to₂

/-! ## The candidate model is computable -/

/-- **With finitely many smaller terms, listed primitive recursively, the candidate model is
computable.** For every finite list `F` of clauses with variables and every selection decided
primitive recursively, the candidate model of the instances of `F` (values in `P`) without selected
literal is computable; saturation is not needed. -/
theorem computable_candidate_below {P : GroundTerm σ → Prop} [DecidablePred P] (hP : PrimrecPred P)
    {d : GroundTerm σ} (hd : P d) {below : GroundTerm σ → List (GroundTerm σ)}
    (sorted : ∀ m, (below m).Pairwise (· < ·)) (hall : ∀ m u, u ∈ below m ↔ u ≤ m) (hbelow : Primrec below)
    {S : Selection (GroundTerm σ)} {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel) (F : List (VClause σ)) :
    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (free S (instances P F))).rel p.1 p.2 := by
  have hm : Primrec fun p : GroundTerm σ × GroundTerm σ => max p.1 p.2 := primrec_max hlt
  have hrun : Primrec fun p : GroundTerm σ × GroundTerm σ => evaluateT (below (max p.1 p.2))
      (cutListT P d F sel (max p.1 p.2) (below (max p.1 p.2))) :=
    primrec_evaluateT hlt (hbelow.comp hm) ((primrec_cutListT hlt hP d F hselp).comp (Primrec.pair hm (hbelow.comp hm)))
  have hG : PrimrecPred fun p : GroundTerm σ × GroundTerm σ =>
      look (evaluateT (below (max p.1 p.2)) (cutListT P d F sel (max p.1 p.2) (below (max p.1 p.2)))).1 p.1 =
        look (evaluateT (below (max p.1 p.2)) (cutListT P d F sel (max p.1 p.2) (below (max p.1 p.2)))).1 p.2 :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_look.comp (Primrec.fst.comp hrun) Primrec.fst)
      (primrec_look.comp (Primrec.fst.comp hrun) Primrec.snd))
  refine ComputablePred.computable_iff.mpr ⟨_, hG.decide.to_comp, funext fun p => propext ?_⟩
  rw [decide_eq_true_iff, evaluateT_eq _ (normal_cutListT P d F sel _ _)]
  exact evaluate_joins (sorted _) (hall _) (mem_cutListT_iff hd hsel (hall _)) (le_max_left _ _)
    (le_max_right _ _)

end Effective

/-! ## For every finite signature -/

/-- **For every finite signature**, numbered as in `GeneralTerms`: with a primitive recursive order
whose smaller terms are listed primitive recursively, the candidate model of the instances without
selected literal is computable. -/
theorem computable_candidate_below_finite {σ : LPSignature} (Sg : FiniteSig σ) [LinearOrder (GroundTerm σ)]
    [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars]
    {P : GroundTerm σ → Prop} [DecidablePred P] (hP : letI := Sg.primcodable; PrimrecPred P)
    {d : GroundTerm σ} (hd : P d) (hlt : letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b)
    {below : GroundTerm σ → List (GroundTerm σ)} (sorted : ∀ m, (below m).Pairwise (· < ·))
    (hall : ∀ m u, u ∈ below m ↔ u ≤ m) (hbelow : letI := Sg.primcodable; Primrec below)
    {S : Selection (GroundTerm σ)} {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : letI := Sg.primcodable; Primrec sel)
    (F : List (VClause σ)) :
    letI := Sg.primcodable
    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (free S (instances P F))).rel p.1 p.2 := by
  let _ := Sg.primcodable
  have := Sg.termPrimrec
  exact computable_candidate_below hlt hP hd sorted hall hbelow hsel hselp F

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.computable_candidate_below_finite
