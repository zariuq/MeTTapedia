module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.CandidateEvaluation

/-!
# The candidate model below a term, computed

Given the terms at or below `m` in increasing order and the clauses of `N` with all terms at or
below `m` (the cut), `evaluate` goes through the terms once. At each term `s` it knows the normal
forms of the smaller terms; from them it decides which clauses produce a rule at `s`
(`producesB`), takes the least right side (`ruleAt`, by `candidate_iff_least`), and records the
normal form of `s` (`nfAt`).

* `evaluate_normal`: every listed term gets its normal form in the candidate system of `N`.
* `evaluate_joins`: two listed terms are equal in the candidate model iff their recorded normal
  forms agree.

Everything is evaluated with the decidable order and equality of terms; nothing is searched beyond
the two lists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

open Mettapedia.Logic.LP
open _root_.Relation (ReflTransGen Join)

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)] [GroundSimplification sig]
  [WellFoundedLT (GroundTerm sig)]

/-- A table of terms and their normal forms, in the order computed. -/
abbrev Table (sig : LPSignature) := List (GroundTerm sig × GroundTerm sig)

/-- The recorded value of `u`, or `u` itself. -/
def look (table : Table sig) (u : GroundTerm sig) : GroundTerm sig :=
  ((table.find? fun p => p.1 = u).map (·.2)).getD u

/-- The term with its arguments replaced by their recorded values. -/
def withArgs (table : Table sig) : GroundTerm sig → GroundTerm sig
  | .const c => .const c
  | .app f args => .app f fun i => look table (args i)

/-- The normal form of `s` over the rules below `s`. -/
def nfBelow (table : Table sig) (s : GroundTerm sig) : GroundTerm sig :=
  if withArgs table s = s then s else look table (withArgs table s)

/-- The value of `u` over the rules below `s`. -/
def valBelow (table : Table sig) (s u : GroundTerm sig) : GroundTerm sig :=
  if u = s then nfBelow table s else look table u

/-- A literal evaluated by comparing values. -/
def holdsVal (val : GroundTerm sig → GroundTerm sig) (M : Lit (GroundTerm sig)) : Bool :=
  if M.negative then decide (val M.lhs ≠ val M.rhs) else decide (val M.lhs = val M.rhs)

/-- Does `D` produce `s → r` over the rules below `s`? -/
def producesB (table : Table sig) (s : GroundTerm sig) (D : Clause (GroundTerm sig))
    (r : GroundTerm sig) : Bool :=
  if h : r < s then
    decide (Lit.pos s r h.le ∈ D) && decide (∀ M ∈ D.erase (Lit.pos s r h.le), M < Lit.pos s r h.le) &&
      decide (∀ M ∈ D, holdsVal (valBelow table s) M = false) && decide (withArgs table s = s) &&
      decide (∀ M ∈ D.erase (Lit.pos s r h.le), M.lhs = s → look table r ≠ look table M.rhs)
  else false

/-- The least right side produced at `s`. -/
def ruleAt (terms : List (GroundTerm sig)) (cutL : List (Clause (GroundTerm sig))) (table : Table sig)
    (s : GroundTerm sig) : Option (GroundTerm sig) :=
  terms.find? fun r => cutL.any fun D => producesB table s D r

/-- The normal form of `s` in the whole candidate system. -/
def nfAt (table : Table sig) (rule : Option (GroundTerm sig)) (s : GroundTerm sig) : GroundTerm sig :=
  if withArgs table s = s then (match rule with | some r => look table r | none => s)
  else look table (withArgs table s)

def evalStep (terms : List (GroundTerm sig)) (cutL : List (Clause (GroundTerm sig)))
    (st : Table sig × Table sig) (s : GroundTerm sig) : Table sig × Table sig :=
  (st.1 ++ [(s, nfAt st.1 (ruleAt terms cutL st.1 s) s)],
    st.2 ++ ((ruleAt terms cutL st.1 s).map fun r => (s, r)).toList)

/-- **The candidate system below `m`, computed**: normal forms of all listed terms, and the rules. -/
def evaluate (terms : List (GroundTerm sig)) (cutL : List (Clause (GroundTerm sig))) :
    Table sig × Table sig :=
  terms.foldl (evalStep terms cutL) ([], [])

/-! ## Lookups -/

omit [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)] in
theorem look_append_of_mem {table : Table sig} {u : GroundTerm sig} (h : u ∈ table.map Prod.fst)
    (extra : Table sig) : look (table ++ extra) u = look table u := by
  unfold look
  rw [List.find?_append]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have : (table.find? fun q => q.1 = p.1).isSome := List.find?_isSome.mpr ⟨p, hp, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp this
  rw [hq]
  rfl

omit [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)] in
theorem look_append_self {table : Table sig} {s : GroundTerm sig} (h : s ∉ table.map Prod.fst)
    (x : GroundTerm sig) : look (table ++ [(s, x)]) s = x := by
  unfold look
  rw [List.find?_append]
  have : table.find? (fun q => q.1 = s) = none := by
    rw [List.find?_eq_none]
    intro q hq e
    exact h (List.mem_map.mpr ⟨q, hq, by simpa using e⟩)
  rw [this]
  simp

/-! ## The invariant -/

variable {N : Set (Clause (GroundTerm sig))}

/-- After the terms `pre`: their recorded values are their normal forms, the rules are the
candidate rules at them, and the table lists exactly `pre`. -/
structure Good (N : Set (Clause (GroundTerm sig))) (pre : List (GroundTerm sig))
    (st : Table sig × Table sig) : Prop where
  keys : st.1.map Prod.fst = pre
  normal : ∀ u ∈ pre, IsNormal (candidate N) u (look st.1 u)
  rules : ∀ l r, (l, r) ∈ st.2 ↔ l ∈ pre ∧ candidate N l r

/-! ## The system extended by one rule at `s` -/

/-- One step of the extended system from `s` is the new rule. -/
theorem step_extended {s r v : GroundTerm sig}
    (irr : ∀ v, ¬ Rw (candidateBelow N s) s v)
    (step : Rw (fun a b => candidateBelow N s a b ∨ (a = s ∧ b = r)) s v) : v = r := by
  obtain ⟨c, l, r', rule, e1, e2⟩ := step
  rcases rule with rule | ⟨rfl, rfl⟩
  · exact absurd (show Rw (candidateBelow N s) s (c.fill r') from ⟨c, l, r', rule, e1, rfl⟩) (irr _)
  · have := c.eq_hole_of_fill_eq e1.symm
    subst this
    simpa using e2

theorem joins_extended_iff {s r a b : GroundTerm sig} (hr : r < s) (ha : a < s) (hb : b < s) :
    Joins (fun x y => candidateBelow N s x y ∨ (x = s ∧ y = r)) a b ↔ Joins (candidateBelow N s) a b := by
  constructor
  · refine joins_restrict (R := candidateBelow N s) (m := max a b) ?_ ?_ (le_max_left _ _) (le_max_right _ _)
    · rintro l r' (rule | ⟨rfl, rfl⟩)
      · exact candidateBelow_decreasing s _ _ rule
      · exact hr
    · rintro l r' (rule | ⟨rfl, rfl⟩) out
      · exact absurd rule out
      · exact max_lt ha hb
  · exact Joins.mono fun _ _ rule => Or.inl rule

theorem joins_extended_top {s r b : GroundTerm sig} (hr : r < s) (hb : b < s)
    (irr : ∀ v, ¬ Rw (candidateBelow N s) s v) :
    Joins (fun x y => candidateBelow N s x y ∨ (x = s ∧ y = r)) s b ↔ Joins (candidateBelow N s) r b := by
  constructor
  · rintro ⟨w, left, right⟩
    cases left.cases_head with
    | inl e =>
      subst e
      have := steps_le (R := fun x y => candidateBelow N s x y ∨ (x = s ∧ y = r)) (by
        rintro l r' (rule | ⟨rfl, rfl⟩)
        · exact candidateBelow_decreasing s _ _ rule
        · exact hr) right
      exact absurd (this.trans_lt hb) (lt_irrefl _)
    | inr first =>
      obtain ⟨v, step, rest⟩ := first
      have := step_extended irr step
      subst this
      exact (joins_extended_iff hr hr hb).mp ⟨w, rest, right⟩
  · intro join
    obtain ⟨w, left, right⟩ := (joins_extended_iff hr hr hb).mpr join
    exact ⟨w, (ReflTransGen.single (Rw.root (Or.inr ⟨rfl, rfl⟩))).trans left, right⟩

/-! ## Values below `s` -/

section Step

variable {pre : List (GroundTerm sig)} {st : Table sig × Table sig} {s : GroundTerm sig}
  (good : Good N pre st) (below : ∀ u, u < s → (u ≤ s → u ∈ pre))

include good below

theorem look_normal_below {u : GroundTerm sig} (hu : u < s) :
    IsNormal (candidateBelow N s) u (look st.1 u) :=
  (normal_below_iff hu).mpr (good.normal u (below u hu hu.le))

theorem withArgs_steps : ReflTransGen (Rw (candidate N)) s (withArgs st.1 s) ∧ withArgs st.1 s ≤ s := by
  cases s with
  | const c => exact ⟨.refl, le_rfl⟩
  | app f args =>
    have hargs : ∀ i, IsNormal (candidate N) (args i) (look st.1 (args i)) := fun i =>
      good.normal _ (below _ (GroundSimplification.subterm f args i) (GroundSimplification.subterm f args i).le)
    have steps := steps_args (R := candidate N) (f := f) fun i => (hargs i).1
    exact ⟨steps, steps_le (fun _ _ rule => candidate_decreasing rule) steps⟩

/-- Are the arguments of `s` normal? -/
theorem withArgs_eq_iff : withArgs st.1 s = s ↔ ∀ v, ¬ Rw (candidateBelow N s) s v := by
  cases s with
  | const c =>
    simp only [withArgs, true_iff]
    intro v step
    exact lt_irrefl _ (rw_const_root step).2
  | app f args =>
    have hargs : ∀ i, IsNormal (candidateBelow N (.app f args)) (args i) (look st.1 (args i)) :=
      fun i => look_normal_below good below (GroundSimplification.subterm f args i)
    constructor
    · intro e v step
      have normal : ∀ i v, ¬ Rw (candidateBelow N (.app f args)) (args i) v := by
        intro i v' step'
        have e' : look st.1 (args i) = args i := congrFun (eq_of_heq (GroundTerm.app.inj e).2) i
        have hn := (hargs i).2 v'
        rw [e'] at hn
        exact hn step'
      have rule := rw_root_of_args normal step
      exact lt_irrefl _ rule.2
    · intro irr
      simp only [withArgs]
      congr 1
      funext i
      have h := (hargs i).1
      cases h.cases_head with
      | inl e => exact e.symm
      | inr step =>
        obtain ⟨v, s1, -⟩ := step
        exact absurd (rw_arg s1) (irr _)

theorem nfBelow_normal : IsNormal (candidateBelow N s) s (nfBelow st.1 s) := by
  unfold nfBelow
  split
  · next e => exact ⟨.refl, (withArgs_eq_iff good below).mp e⟩
  · next e =>
    obtain ⟨steps, le⟩ := withArgs_steps good below
    have lt : withArgs st.1 s < s := lt_of_le_of_ne le e
    have hn := look_normal_below good below lt
    -- the steps to `withArgs` use rules below `s`
    have high : ∀ l r, candidate N l r → ¬ candidateBelow N s l r → s < l ∨ s = l := by
      intro l r rule out
      rcases lt_trichotomy l s with h | h | h
      · exact absurd ⟨rule, h⟩ out
      · exact Or.inr h.symm
      · exact Or.inl h
    -- the arguments are smaller than `s`, so their reductions stay below `s`
    cases s with
    | const c => exact absurd rfl e
    | app f args =>
      have hargs : ∀ i, IsNormal (candidateBelow N (.app f args)) (args i) (look st.1 (args i)) :=
        fun i => look_normal_below good below (GroundSimplification.subterm f args i)
      exact normal_args (R := candidateBelow N (.app f args)) hargs hn

theorem valBelow_normal {u : GroundTerm sig} (hu : u ≤ s) :
    IsNormal (candidateBelow N s) u (valBelow st.1 s u) := by
  unfold valBelow
  split
  · next e => subst e; exact nfBelow_normal good below
  · next e => exact look_normal_below good below (lt_of_le_of_ne hu e)

theorem holdsVal_iff {M : Lit (GroundTerm sig)} (hM : M.lhs ≤ s) :
    holdsVal (valBelow st.1 s) M = true ↔ M.Holds (Joins (candidateBelow N s)) := by
  have conf := candidateBelow_confluent (N := N) s
  have key := joins_iff_normal conf (valBelow_normal good below hM)
    (valBelow_normal good below (M.oriented.trans hM))
  unfold holdsVal Lit.Holds
  cases M.negative <;> simp [key]

/-- **`producesB` decides production at `s`.** -/
theorem producesB_iff {D : Clause (GroundTerm sig)} {r : GroundTerm sig} :
    producesB st.1 s D r = true ↔ Produces (candidateBelow N s) D s r := by
  unfold producesB
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨mem, strict⟩, false_in⟩, args⟩, rest⟩
      have irr := (withArgs_eq_iff good below).mp args
      have max : ∀ M ∈ D, M ≤ Lit.pos s r h.le := by
        intro M inD
        by_cases e : M = Lit.pos s r h.le
        · exact e.le
        · exact (strict M ((Multiset.mem_erase_of_ne e).mpr inD)).le
      have small : ∀ M ∈ D, M.lhs ≤ s := fun M inD => Lit.lhs_le_of_le (max M inD)
      refine ⟨h, mem, strict, ?_, irr, ?_⟩
      · rintro ⟨M, inD, holds⟩
        have := false_in M inD
        rw [(holdsVal_iff good below (small M inD)).mpr holds] at this
        exact Bool.noConfusion this
      · rintro ⟨M, inRest, holds⟩
        have inD := Multiset.mem_of_mem_erase inRest
        have lt := strict M inRest
        rcases (small M inD).lt_or_eq with hl | hl
        · -- below `s` the extended system agrees with the old one
          have hrhs := M.oriented.trans_lt hl
          have holds' : M.Holds (Joins (candidateBelow N s)) := by
            unfold Lit.Holds at holds ⊢
            by_cases hneg : M.negative = true
            · simp only [hneg, ↓reduceIte] at holds ⊢
              exact fun j => holds ((joins_extended_iff h hl hrhs).mpr j)
            · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at holds ⊢
              exact (joins_extended_iff h hl hrhs).mp holds
          have := false_in M inD
          rw [(holdsVal_iff good below hl.le).mpr holds'] at this
          exact Bool.noConfusion this
        · -- a literal at `s` below the maximal one is a positive equation with a smaller side
          rcases Lit.le_pos_iff.mp lt.le with h' | ⟨-, sign, rhs⟩
          · exact absurd hl h'.ne
          have hrhs : M.rhs < r := lt_of_le_of_ne rhs fun e => lt.ne (Lit.ext hl sign e)
          have holds' : Joins (candidateBelow N s) r M.rhs := by
            have := (Lit.holds_of_positive sign).mp holds
            rw [hl] at this
            exact (joins_extended_top h (hrhs.trans h) irr).mp this
          have hlook := (joins_iff_normal (candidateBelow_confluent s)
            (look_normal_below good below h) (look_normal_below good below (hrhs.trans h))).mp holds'
          exact rest M inRest hl hlook
    · intro p
      have max := p.max
      have small : ∀ M ∈ D, M.lhs ≤ s := fun M inD => Lit.lhs_le_of_le (max M inD)
      refine ⟨⟨⟨⟨p.mem, p.strict⟩, ?_⟩, (withArgs_eq_iff good below).mpr p.irreducible⟩, ?_⟩
      · intro M inD
        cases hv : holdsVal (valBelow st.1 s) M
        · rfl
        · exact absurd ⟨M, inD, (holdsVal_iff good below (small M inD)).mp hv⟩ p.falseIn
      · intro M inRest hl hlook
        have lt := p.strict M inRest
        rcases Lit.le_pos_iff.mp lt.le with h' | ⟨-, sign, rhs⟩
        · exact absurd hl h'.ne
        have hrhs : M.rhs < r := lt_of_le_of_ne rhs fun e => lt.ne (Lit.ext hl sign e)
        have join : Joins (candidateBelow N s) r M.rhs :=
          (joins_iff_normal (candidateBelow_confluent s) (look_normal_below good below h)
            (look_normal_below good below (hrhs.trans h))).mpr hlook
        apply p.rest
        refine ⟨M, inRest, (Lit.holds_of_positive sign).mpr ?_⟩
        rw [hl]
        exact (joins_extended_top h (hrhs.trans h) p.irreducible).mpr join
  · next h =>
    simp only [Bool.false_eq_true, false_iff]
    exact fun p => h p.decreasing

/-! ## The rule and the normal form at `s` -/

variable {m : GroundTerm sig} {terms : List (GroundTerm sig)} {cutL : List (Clause (GroundTerm sig))}

omit good below [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)] in
theorem find?_sorted_iff {p : GroundTerm sig → Bool} {r : GroundTerm sig} :
    ∀ {L : List (GroundTerm sig)}, L.Pairwise (· < ·) →
      (L.find? p = some r ↔ r ∈ L ∧ p r = true ∧ ∀ r' ∈ L, r' < r → p r' = false)
  | [], _ => by simp
  | a :: L, sorted => by
      rw [List.pairwise_cons] at sorted
      rw [List.find?_cons]
      cases hp : p a
      · rw [find?_sorted_iff sorted.2]
        constructor
        · rintro ⟨mem, pr, least⟩
          refine ⟨List.mem_cons_of_mem _ mem, pr, fun r' hr' lt => ?_⟩
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact hp
          · exact least r' hr' lt
        · rintro ⟨mem, pr, least⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · rw [hp] at pr; exact Bool.noConfusion pr
          · exact ⟨mem, pr, fun r' hr' lt => least r' (List.mem_cons_of_mem _ hr') lt⟩
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨List.mem_cons_self, hp, fun r' hr' lt => ?_⟩
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact absurd lt (lt_irrefl _)
          · exact absurd (sorted.1 r' hr') (not_lt.mpr lt.le)
        · rintro ⟨mem, pr, least⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · rfl
          · have := least a List.mem_cons_self (sorted.1 r mem)
            rw [hp] at this; exact Bool.noConfusion this

theorem producesAt_iff (hcut : ∀ D, D ∈ cutL ↔ D ∈ cut N m) (hs : s ≤ m) {r : GroundTerm sig} :
    ProducesAt N s r ↔ (cutL.any fun D => producesB st.1 s D r) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨D, member, q⟩
    have inCut : D ∈ cut N m := ⟨member, fun M inD => (Lit.lhs_le_of_le (q.max M inD)).trans hs⟩
    exact ⟨D, (hcut D).mpr inCut, (producesB_iff good below).mpr q⟩
  · rintro ⟨D, inL, hb⟩
    exact ⟨D, ((hcut D).mp inL).1, (producesB_iff good below).mp hb⟩

/-- **The rule found at `s` is the candidate rule.** -/
theorem ruleAt_iff (sorted : terms.Pairwise (· < ·)) (hall : ∀ u, u ∈ terms ↔ u ≤ m)
    (hcut : ∀ D, D ∈ cutL ↔ D ∈ cut N m) (hs : s ≤ m) {r : GroundTerm sig} :
    ruleAt terms cutL st.1 s = some r ↔ candidate N s r := by
  unfold ruleAt
  rw [find?_sorted_iff sorted, candidate_iff_least, ← producesAt_iff good below hcut hs]
  constructor
  · rintro ⟨-, pr, least⟩
    refine ⟨pr, fun r' lt hp' => ?_⟩
    have hr : r < s := by obtain ⟨D, -, q⟩ := pr; exact q.decreasing
    have := least r' ((hall r').mpr ((lt.trans hr).le.trans hs)) lt
    rw [← Bool.not_eq_true] at this
    exact this ((producesAt_iff good below hcut hs).mp hp')
  · rintro ⟨pr, least⟩
    have hr : r < s := by obtain ⟨D, -, q⟩ := pr; exact q.decreasing
    refine ⟨(hall r).mpr (hr.le.trans hs), pr, fun r' _ lt => ?_⟩
    cases h : (cutL.any fun D => producesB st.1 s D r')
    · rfl
    · exact absurd ((producesAt_iff good below hcut hs).mpr h) (least r' lt)

/-- **The recorded normal form of `s`.** -/
theorem nfAt_normal (sorted : terms.Pairwise (· < ·)) (hall : ∀ u, u ∈ terms ↔ u ≤ m)
    (hcut : ∀ D, D ∈ cutL ↔ D ∈ cut N m) (hs : s ≤ m) :
    IsNormal (candidate N) s (nfAt st.1 (ruleAt terms cutL st.1 s) s) := by
  unfold nfAt
  split
  · next e =>
    -- the arguments of `s` are normal, so `s` is rewritten only at its root
    have root : ∀ v, Rw (candidate N) s v → candidate N s v := by
      intro v step
      cases s with
      | const c => exact rw_const_root step
      | app f args =>
        refine rw_root_of_args (fun i v' step' => ?_) step
        have e' : look st.1 (args i) = args i := congrFun (eq_of_heq (GroundTerm.app.inj e).2) i
        have hn := (good.normal _ (below _ (GroundSimplification.subterm f args i)
          (GroundSimplification.subterm f args i).le)).2 v'
        rw [e'] at hn
        exact hn step'
    cases hr : ruleAt terms cutL st.1 s with
    | some r =>
      have rule := (ruleAt_iff good below sorted hall hcut hs).mp hr
      have hr' : r < s := candidate_decreasing rule
      have hn := good.normal r (below r hr' hr'.le)
      exact ⟨(ReflTransGen.single (Rw.root rule)).trans hn.1, hn.2⟩
    | none =>
      refine ⟨.refl, fun v step => ?_⟩
      have rule := root v step
      rw [(ruleAt_iff good below sorted hall hcut hs).mpr rule] at hr
      cases hr
  · next e =>
    obtain ⟨steps, le⟩ := withArgs_steps good below
    have lt : withArgs st.1 s < s := lt_of_le_of_ne le e
    have hn := good.normal _ (below _ lt lt.le)
    exact ⟨steps.trans hn.1, hn.2⟩

end Step

/-! ## The whole run -/

variable {m : GroundTerm sig} {terms : List (GroundTerm sig)} {cutL : List (Clause (GroundTerm sig))}

theorem evalStep_good (sorted : terms.Pairwise (· < ·)) (hall : ∀ u, u ∈ terms ↔ u ≤ m)
    (hcut : ∀ D, D ∈ cutL ↔ D ∈ cut N m) {pre rest : List (GroundTerm sig)} {s : GroundTerm sig}
    (split : terms = pre ++ s :: rest) {st : Table sig × Table sig} (good : Good N pre st) :
    Good N (pre ++ [s]) (evalStep terms cutL st s) := by
  have hs : s ≤ m := (hall s).mp (by rw [split]; simp)
  have sortedSplit := sorted
  rw [split, List.pairwise_append] at sortedSplit
  obtain ⟨-, sortedRest, cross⟩ := sortedSplit
  have notPre : s ∉ pre := fun h => lt_irrefl s (cross s h s List.mem_cons_self)
  have below : ∀ u, u < s → (u ≤ s → u ∈ pre) := by
    intro u lt _
    have mem : u ∈ terms := (hall u).mpr (lt.le.trans hs)
    rw [split] at mem
    rcases List.mem_append.mp mem with h | h
    · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd lt (lt_irrefl _)
      · exact absurd ((List.pairwise_cons.mp sortedRest).1 u h) (not_lt.mpr lt.le)
  have keys : s ∉ st.1.map Prod.fst := by rw [good.keys]; exact notPre
  refine ⟨?_, ?_, ?_⟩
  · simp [evalStep, good.keys]
  · intro u mem
    rcases List.mem_append.mp mem with h | h
    · rw [show (evalStep terms cutL st s).1 = st.1 ++ _ from rfl,
        look_append_of_mem (by rw [good.keys]; exact h)]
      exact good.normal u h
    · rw [List.mem_singleton.mp h]
      rw [show (evalStep terms cutL st s).1 = st.1 ++ _ from rfl, look_append_self keys]
      exact nfAt_normal good below sorted hall hcut hs
  · intro l r
    show (l, r) ∈ st.2 ++ _ ↔ _
    rw [List.mem_append, good.rules, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨h, c⟩ | h)
      · exact ⟨Or.inl h, c⟩
      · cases hr : ruleAt terms cutL st.1 s with
        | none => rw [hr] at h; simp at h
        | some r' =>
          rw [hr] at h
          simp only [Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Or.inr rfl, (ruleAt_iff good below sorted hall hcut hs).mp hr⟩
    · rintro ⟨h | rfl, c⟩
      · exact Or.inl ⟨h, c⟩
      · refine Or.inr ?_
        rw [(ruleAt_iff good below sorted hall hcut hs).mpr c]
        simp

theorem fold_good (sorted : terms.Pairwise (· < ·)) (hall : ∀ u, u ∈ terms ↔ u ≤ m)
    (hcut : ∀ D, D ∈ cutL ↔ D ∈ cut N m) :
    ∀ (rest pre : List (GroundTerm sig)) (st : Table sig × Table sig), terms = pre ++ rest →
      Good N pre st → Good N terms (rest.foldl (evalStep terms cutL) st)
  | [], pre, st, split, good => by simpa [split] using good
  | s :: rest, pre, st, split, good => by
      rw [List.foldl_cons]
      exact fold_good sorted hall hcut rest (pre ++ [s]) _ (by simpa using split)
        (evalStep_good sorted hall hcut split good)

/-- **The run is correct**: every listed term gets its normal form, and the rules are the candidate
rules at the listed terms. -/
theorem evaluate_good (sorted : terms.Pairwise (· < ·)) (hall : ∀ u, u ∈ terms ↔ u ≤ m)
    (hcut : ∀ D, D ∈ cutL ↔ D ∈ cut N m) : Good N terms (evaluate terms cutL) :=
  fold_good sorted hall hcut terms [] ([], []) (by simp) ⟨rfl, by simp, by simp⟩

/-- **Equality in the candidate model below `m`, decided by the run.** -/
theorem evaluate_joins (sorted : terms.Pairwise (· < ·)) (hall : ∀ u, u ∈ terms ↔ u ≤ m)
    (hcut : ∀ D, D ∈ cutL ↔ D ∈ cut N m) {u v : GroundTerm sig} (hu : u ≤ m) (hv : v ≤ m) :
    Joins (candidate N) u v ↔ look (evaluate terms cutL).1 u = look (evaluate terms cutL).1 v := by
  have good := evaluate_good sorted hall hcut
  exact joins_iff_normal candidate_confluent (good.normal u ((hall u).mpr hu))
    (good.normal v ((hall v).mpr hv))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.producesB_iff
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.evaluate_joins
