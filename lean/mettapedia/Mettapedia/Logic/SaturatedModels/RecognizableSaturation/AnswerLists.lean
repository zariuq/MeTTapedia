module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.FiniteDownsets
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedCoding

/-!
# The run with clauses as lists of triples

The same run as `evaluate`, with a literal written as a triple (sign, larger side, smaller side)
and a clause as a list of triples. Nothing here is new mathematics: `producesT_eq` and
`evaluateT_eq` say that the list version computes the same values as `producesB` and `evaluate`, on
the clauses the lists describe. The list version is what a program computes; its computability is
shown in `AnswerComputable`.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

section Order

/- As in `FiniteDownsets`, the order is a hypothesis although one instance exists globally. -/
set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig]

/-! ## Triples -/

/-- A literal as sign (`true` for a disequation), larger side, smaller side. -/
abbrev Trip := Bool × T × T

def litOf (x : Trip) : Lit T := Lit.make x.1 x.2.1 x.2.2

def clauseOf (D : List Trip) : Clause T := ((D.map litOf : List (Lit T)) : Multiset (Lit T))

/-- The larger side first. -/
def normT (x : Trip) : Trip := (x.1, max x.2.1 x.2.2, min x.2.1 x.2.2)

def Normal (x : Trip) : Prop := x.2.2 ≤ x.2.1

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem normal_normT (x : Trip) : Normal (normT x) := min_le_max

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem litOf_normT (x : Trip) : litOf (normT x) = litOf x := by
  unfold litOf normT Lit.make
  ext <;> simp

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem litOf_of_normal {x : Trip} (h : Normal x) : litOf x = ⟨x.2.1, x.1, x.2.2, h⟩ := by
  unfold litOf Lit.make
  ext <;> simp [max_eq_left h, min_eq_right h]

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem litOf_inj {x y : Trip} (hx : Normal x) (hy : Normal y) : litOf x = litOf y ↔ x = y := by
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
def tripLt (x y : Trip) : Prop :=
  x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.2 < y.2.2)))

instance (x y : Trip) : Decidable (tripLt x y) := by unfold tripLt; infer_instance

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem litOf_lt_iff {x y : Trip} (hx : Normal x) (hy : Normal y) : litOf x < litOf y ↔ tripLt x y := by
  rw [litOf_of_normal hx, litOf_of_normal hy, Lit.lt_iff]
  rfl

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem pos_eq_litOf {s r : T} (h : r < s) : Lit.pos s r h.le = litOf (false, s, r) := by
  rw [litOf_of_normal (show Normal (false, s, r) from h.le)]
  rfl

/-! ## Production, with lists -/

/-- A literal evaluated by comparing values. -/
def holdsT (val : T → T) (x : Trip) : Bool :=
  if x.1 then decide (val x.2.1 ≠ val x.2.2) else decide (val x.2.1 = val x.2.2)

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem holdsVal_litOf (val : T → T) {x : Trip} (h : Normal x) : holdsVal val (litOf x) = holdsT val x := by
  rw [litOf_of_normal h]
  rfl

/-- `producesB` with a list of triples; strict maximality is "occurs once, and every other literal is
smaller". -/
def producesT (table : Table sig) (s : T) (D : List Trip) (r : T) : Bool :=
  decide (r < s) && decide ((false, s, r) ∈ D) && decide (D.count (false, s, r) = 1) &&
    decide (∀ M ∈ D, M ≠ (false, s, r) → tripLt M (false, s, r)) &&
    decide (∀ M ∈ D, holdsT (valBelow table s) M = false) && decide (withArgs table s = s) &&
    decide (∀ M ∈ D, M ≠ (false, s, r) → M.2.1 = s → look table r ≠ look table M.2.2)

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
/-- Membership in the erased multiset, for a literal that occurs once. -/
theorem mem_erase_iff_of_count {l : List (Lit T)} {L M : Lit T} (h : l.count L = 1) :
    M ∈ (↑l : Multiset (Lit T)).erase L ↔ M ∈ l ∧ M ≠ L := by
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

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem count_map_litOf {D : List Trip} (hD : ∀ x ∈ D, Normal x) {x : Trip} (hx : Normal x) :
    (D.map litOf).count (litOf x) = D.count x := by
  induction D with
  | nil => rfl
  | cons y D ih =>
    simp only [List.map_cons, List.count_cons]
    rw [ih fun z hz => hD z (List.mem_cons_of_mem _ hz)]
    congr 1
    have hy := hD y List.mem_cons_self
    simp only [beq_iff_eq, litOf_inj hy hx]

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
/-- **The list version decides the same.** -/
theorem producesT_eq (table : Table sig) (s : T) {D : List Trip} (hD : ∀ x ∈ D, Normal x) (r : T) :
    producesT table s D r = producesB table s (clauseOf D) r := by
  unfold producesT producesB
  by_cases h : r < s
  · simp only [h, ↓reduceDIte]
    have hx : Normal (false, s, r) := h.le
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
    · -- the literal occurs not once: both sides are false
      have hc' : (D.map litOf).count (Lit.pos s r h.le) ≠ 1 := by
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

def ruleAtT (terms : List T) (cutLT : List (List Trip)) (table : Table sig) (s : T) : Option T :=
  terms.find? fun r => cutLT.any fun D => producesT table s D r

def evalStepT (terms : List T) (cutLT : List (List Trip)) (st : Table sig × Table sig) (s : T) :
    Table sig × Table sig :=
  (st.1 ++ [(s, nfAt st.1 (ruleAtT terms cutLT st.1 s) s)],
    st.2 ++ ((ruleAtT terms cutLT st.1 s).map fun r => (s, r)).toList)

def evaluateT (terms : List T) (cutLT : List (List Trip)) : Table sig × Table sig :=
  terms.foldl (evalStepT terms cutLT) ([], [])

omit [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem any_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.any_cons, h x List.mem_cons_self, any_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem ruleAtT_eq (terms : List T) {cutLT : List (List Trip)} (normal : ∀ D ∈ cutLT, ∀ x ∈ D, Normal x)
    (table : Table sig) (s : T) : ruleAtT terms cutLT table s = ruleAt terms (cutLT.map clauseOf) table s := by
  unfold ruleAtT ruleAt
  congr 1
  funext r
  rw [List.any_map]
  exact any_congr_mem fun D hD => producesT_eq table s (normal D hD) r

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
/-- **The list version of the run gives the same tables.** -/
theorem evaluateT_eq (terms : List T) {cutLT : List (List Trip)} (normal : ∀ D ∈ cutLT, ∀ x ∈ D, Normal x) :
    evaluateT terms cutLT = evaluate terms (cutLT.map clauseOf) := by
  unfold evaluateT evaluate
  have : evalStepT terms cutLT = evalStep terms (cutLT.map clauseOf) := by
    funext st s
    unfold evalStepT evalStep
    rw [ruleAtT_eq terms normal]
  rw [this]

/-! ## Instances, with lists of values -/

/-- The assignment of the listed values to the listed variables, `d` elsewhere. -/
def θOf (xs : List ℕ) (vals : List T) (d : T) : ℕ → T := fun x => ((xs.zip vals).lookup x).getD d

/-- An instance of a clause as triples, the larger side first. -/
def instL (C : VClause sig) (vals : List T) : List Trip :=
  C.map fun l => normT (l.1, termInst (θOf (VClause.vars C) vals L) l.2.1, termInst (θOf (VClause.vars C) vals L) l.2.2)

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem clauseOf_instL (C : VClause sig) (vals : List T) :
    clauseOf (instL C vals) = VClause.inst (θOf (VClause.vars C) vals L) C := by
  unfold clauseOf instL VClause.inst
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp, litOf_normT]
  rfl

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem normal_instL (C : VClause sig) (vals : List T) : ∀ x ∈ instL C vals, Normal x := by
  intro x hx
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
  exact normal_normT _

/-- All lists of length `k` with entries from `L`. -/
def tuplesOf (L : List T) : ℕ → List (List T)
  | 0 => [[]]
  | k + 1 => L.flatMap fun v => (tuplesOf L k).map (v :: ·)

omit [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem mem_tuplesOf {L : List T} : ∀ {k : ℕ} {vals : List T},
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

omit [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem lookup_zip_map (θ : ℕ → T) : ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs →
    (xs.zip (xs.map θ)).lookup x = some (θ x)
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
      by_cases e : x = y
      · subst e; simp
      · have : (x == y) = false := by simp [e]
        rw [this]
        exact lookup_zip_map θ ((List.mem_cons.mp h).resolve_left e)

omit [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem θOf_data {xs : List ℕ} {vals : List T} (hvals : ∀ v ∈ vals, Data v) (x : ℕ) :
    Data (θOf xs vals L x) := by
  unfold θOf
  cases h : (xs.zip vals).lookup x with
  | none => exact data_L
  | some v =>
    simp only [Option.getD_some]
    obtain ⟨y, hy⟩ : ∃ y, (y, v) ∈ xs.zip vals := by
      induction xs generalizing vals with
      | nil => simp at h
      | cons z zs ih =>
        cases vals with
        | nil => simp at h
        | cons w ws =>
          simp only [List.zip_cons_cons, List.lookup_cons] at h
          split at h
          · cases h; exact ⟨z, List.mem_cons_self⟩
          · obtain ⟨y, hy⟩ := ih (fun u hu => hvals u (List.mem_cons_of_mem _ hu)) h
            exact ⟨y, List.mem_cons_of_mem _ hy⟩
    exact hvals v (List.of_mem_zip hy).2

/-- The instances without selected literal and with all sides at or below `m`, as triples, from the
list of the terms at or below `m`; `sel` decides whether nothing is selected. -/
def cutListT (F : List (VClause sig)) (sel : List Trip → Bool) (m : T) (terms : List T) :
    List (List Trip) :=
  F.flatMap fun C => (tuplesOf (terms.filter fun u => decide (Data u)) (VClause.vars C).length).filterMap
    fun vals => if (instL C vals).all (fun M => decide (M.2.1 ≤ m)) && sel (instL C vals) then
      some (instL C vals) else none

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem normal_cutListT (F : List (VClause sig)) (sel : List Trip → Bool) (m : T) (terms : List T) :
    ∀ D ∈ cutListT F sel m terms, ∀ x ∈ D, Normal x := by
  intro D hD
  obtain ⟨C, -, hD⟩ := List.mem_flatMap.mp hD
  obtain ⟨vals, -, hv⟩ := List.mem_filterMap.mp hD
  split at hv
  · cases hv; exact normal_instL C vals
  · cases hv

omit [WellFoundedLT (GroundTerm sig)] in
/-- **The list of triples lists the cut.** -/
theorem mem_cutListT_iff {F : List (VClause sig)} {S : Selection T} {sel : List Trip → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) {m : T} {terms : List T}
    (hall : ∀ u, u ∈ terms ↔ u ≤ m) (D : Clause T) :
    D ∈ (cutListT F sel m terms).map clauseOf ↔ D ∈ cut (free S (instances Data F)) m := by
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
      have hdata : ∀ v ∈ vals, Data v := fun v hv' =>
        of_decide_eq_true (List.mem_filter.mp ((mem_tuplesOf.mp hvals).2 v hv')).2
      refine ⟨⟨⟨C, hC, θOf (VClause.vars C) vals L, θOf_data hdata, clauseOf_instL C vals⟩, (hsel _).mp hs⟩, ?_⟩
      intro M hM
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hM)
      rw [litOf_of_normal (normal_instL C vals x hx)]
      exact small x hx
    · cases hv
  · rintro ⟨⟨⟨C, hC, θ, hθ, rfl⟩, hs⟩, small⟩
    let vals := (VClause.vars C).map θ
    have agree : ∀ x ∈ VClause.vars C, θOf (VClause.vars C) vals L x = θ x := by
      intro x hx
      unfold θOf
      rw [lookup_zip_map θ hx]
      rfl
    have same : VClause.inst (θOf (VClause.vars C) vals L) C = VClause.inst θ C := VClause.inst_congr C agree
    have hvals : vals ∈ tuplesOf (terms.filter fun u => decide (Data u)) (VClause.vars C).length := by
      refine mem_tuplesOf.mpr ⟨by simp [vals], fun v hv => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      obtain ⟨M, hM, le⟩ := le_lhs_of_mem_vars θ hx
      exact List.mem_filter.mpr ⟨(hall _).mpr (le.trans (small M hM)), decide_eq_true (hθ x)⟩
    have hcl : clauseOf (instL C vals) = VClause.inst θ C := (clauseOf_instL C vals).trans same
    refine List.mem_map.mpr ⟨instL C vals, List.mem_flatMap.mpr ⟨C, hC, List.mem_filterMap.mpr
      ⟨vals, hvals, ?_⟩⟩, hcl⟩
    have cond : ((instL C vals).all (fun M => decide (M.2.1 ≤ m)) && sel (instL C vals)) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun x hx => ?_, (hsel _).mpr (hcl ▸ hs)⟩
      have := small (litOf x) (by rw [← hcl]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
      rwa [litOf_of_normal (normal_instL C vals x hx)] at this
    simp only [cond, ↓reduceIte]

/-! ## The answer, with lists -/

/-- The answer to `sep(t)`, computed with lists of triples. -/
def answerT (below : T → List T) (sel : List Trip → Bool) (F : List (VClause sig)) (t : BTree) : Bool :=
  decide (look (evaluateT (below (max (Sp (emb t)) Tt))
      (cutListT F sel (max (Sp (emb t)) Tt) (below (max (Sp (emb t)) Tt)))).1 (Sp (emb t)) =
    look (evaluateT (below (max (Sp (emb t)) Tt))
      (cutListT F sel (max (Sp (emb t)) Tt) (below (max (Sp (emb t)) Tt)))).1 Tt)

/-- **The list version answers as `answer`.** -/
theorem answer_iff_answerT (below : T → List T) (sorted : ∀ m, (below m).Pairwise (· < ·))
    (hall : ∀ m u, u ∈ below m ↔ u ≤ m) {S : Selection T} {sel : List Trip → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (F : List (VClause sig)) (t : BTree) :
    answer below S F t ↔ answerT below sel F t = true := by
  unfold answerT
  rw [decide_eq_true_iff, evaluateT_eq _ (normal_cutListT F sel _ _)]
  have hu : Sp (emb t) ≤ max (Sp (emb t)) Tt := le_max_left _ _
  have hv : Tt ≤ max (Sp (emb t)) Tt := le_max_right _ _
  rw [← evaluate_joins (sorted _) (hall _) (mem_cutListT_iff hsel (hall _)) hu hv]
  exact (instances_joins_iff (sorted _) (hall _) data_L hu hv).symm

end Order

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses
