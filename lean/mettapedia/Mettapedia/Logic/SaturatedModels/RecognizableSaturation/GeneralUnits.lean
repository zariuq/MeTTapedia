module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTriples

/-!
# After negative selection the model is computable, for every finite signature

If a negative literal is selected in every clause that has one, a saturated set of Horn clauses holds
in the candidate model of its positive unit clauses (`horn_negative_selection`). For the instances of
a finite clause list `F` with values in `P`, this model is decided by rewriting with the ordered
instances of the unit equations of `F` (`OrdRule`): two terms are equal in it exactly when their
normal forms agree (`joins_iff_ordNormal`).

The normal forms are computed with tables. `rootStep` finds an ordered instance at the root of a
term: the values of the variables of the larger side are subterms of the term, and the other
variables get the least term of `P` (`rootStep_complete`, `rootStep_sound`). In a valid table every
listed value is a normal form (`valid_normal`), and every term can be added to a valid table
(`exists_extension`). Validity is primitive recursive if the comparison is, for every numbering with
primitive recursive term operations; an unbounded search for a valid table decides the model
(`computable_units`). For a finite signature, numbered as in `GeneralTerms`: `computable_units_finite`.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms
open _root_.Relation (ReflTransGen)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

universe u v

/-! ## The unit equations -/

section Units

variable {σ : LPSignature.{u, u, v, u}}

/-- The equation of a positive unit clause. -/
def unitEq : VClause σ → Option (Term σ × Term σ)
  | [(false, a, b)] => some (a, b)
  | _ => none

theorem unitEq_eq_some {C : VClause σ} {a b : Term σ} : unitEq C = some (a, b) ↔ C = [(false, a, b)] := by
  constructor
  · intro h
    unfold unitEq at h
    split at h
    · next a' b' => cases h; rfl
    · cases h
  · rintro rfl; rfl

/-- The equations of the positive unit clauses of `F`, each both ways round. -/
def unitEqs (F : List (VClause σ)) : List (Term σ × Term σ) :=
  F.flatMap fun C => match unitEq C with
    | some (a, b) => [(a, b), (b, a)]
    | none => []

theorem mem_unitEqs {F : List (VClause σ)} {e : Term σ × Term σ} :
    e ∈ unitEqs F ↔ ∃ a b, [(false, a, b)] ∈ F ∧ (e = (a, b) ∨ e = (b, a)) := by
  unfold unitEqs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨C, hC, he⟩
    cases h : unitEq C with
    | none => rw [h] at he; cases he
    | some p =>
      obtain ⟨a, b⟩ := p
      rw [h] at he
      refine ⟨a, b, unitEq_eq_some.mp h ▸ hC, ?_⟩
      simpa using he
  · rintro ⟨a, b, hC, he⟩
    refine ⟨_, hC, ?_⟩
    rw [show unitEq [(false, a, b)] = some (a, b) from rfl]
    rcases he with rfl | rfl <;> simp

end Units

/-! ## Monotonicity of instances -/

section Order

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [GroundSimplification σ]

/-- **Larger arguments give a larger term.** -/
theorem app_mono (f : σ.functionSymbols) {xs ys : Fin (σ.functionArity f) → GroundTerm σ}
    (h : ∀ i, xs i ≤ ys i) : GroundTerm.app f xs ≤ GroundTerm.app f ys := by
  have key : ∀ k : ℕ, GroundTerm.app f (fun i => if i.val < k then xs i else ys i) ≤ GroundTerm.app f ys := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : k < σ.functionArity f
      · have e : (fun i : Fin (σ.functionArity f) => if i.val < k + 1 then xs i else ys i) =
            Function.update (fun i => if i.val < k then xs i else ys i) ⟨k, hk⟩ (xs ⟨k, hk⟩) := by
          funext i
          by_cases hi : i = ⟨k, hk⟩
          · subst hi; simp
          · rw [Function.update_of_ne hi]
            have : i.val ≠ k := fun e => hi (Fin.ext e)
            by_cases h1 : i.val < k
            · simp [h1, show i.val < k + 1 by omega]
            · simp [h1, show ¬ i.val < k + 1 by omega]
        rw [e]
        rcases (h ⟨k, hk⟩).lt_or_eq with hlt | heq
        · refine le_trans (le_of_lt ?_) ih
          exact GroundSimplification.monotone f _ ⟨k, hk⟩ (xs ⟨k, hk⟩) (by simpa using hlt)
        · rw [Function.update_eq_self_iff.mpr (by simpa using heq)]
          exact ih
      · have e : (fun i : Fin (σ.functionArity f) => if i.val < k + 1 then xs i else ys i) =
            (fun i => if i.val < k then xs i else ys i) := by
          funext i
          have := i.isLt
          simp [show i.val < k + 1 by omega, show i.val < k by omega]
        rw [e]
        exact ih
  have := key (σ.functionArity f)
  simpa using this

/-- **Instances grow with the values of their variables.** -/
theorem termInst_le {θ θ' : σ.vars → GroundTerm σ} :
    ∀ t : Term σ, (∀ x ∈ termVars t, θ x ≤ θ' x) → termInst θ t ≤ termInst θ' t
  | .var x, h => h x (by simp [termVars])
  | .const _, _ => le_rfl
  | .app f args, h => app_mono f fun i =>
      termInst_le (args i) fun x hx => h x (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩)

end Order

/-! ## Ordered rewriting decides the model -/

section Model

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ]

/-- The least term of `P`. -/
noncomputable def leastP (P : GroundTerm σ → Prop) {d : GroundTerm σ} (hd : P d) : GroundTerm σ :=
  wellFounded_lt.min {t : GroundTerm σ | P t} ⟨d, hd⟩

omit [GroundSimplification σ] in
theorem leastP_mem {P : GroundTerm σ → Prop} {d : GroundTerm σ} (hd : P d) : P (leastP P hd) :=
  wellFounded_lt.min_mem {t : GroundTerm σ | P t} ⟨d, hd⟩

omit [GroundSimplification σ] in
theorem leastP_le {P : GroundTerm σ → Prop} {d : GroundTerm σ} (hd : P d) {t : GroundTerm σ} (h : P t) :
    leastP P hd ≤ t :=
  not_lt.mp (wellFounded_lt.not_lt_min {t : GroundTerm σ | P t} h)

/-- **The ordered instances of the unit equations**: `u → v` for an instance of an equation of `F`,
with values in `P`, whose right side is the smaller. -/
def OrdRule (P : GroundTerm σ → Prop) (F : List (VClause σ)) (u v : GroundTerm σ) : Prop :=
  ∃ e ∈ unitEqs F, ∃ θ : σ.vars → GroundTerm σ, (∀ x, P (θ x)) ∧ u = termInst θ e.1 ∧ v = termInst θ e.2 ∧ v < u

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem ordRule_decreasing (P : GroundTerm σ → Prop) (F : List (VClause σ)) : ∀ u v, OrdRule P F u v → v < u :=
  fun _ _ ⟨_, _, _, _, _, _, h⟩ => h

/-- The positive unit clauses of the instances. -/
def units (P : GroundTerm σ → Prop) (F : List (VClause σ)) : Set (Clause (GroundTerm σ)) :=
  {D | D ∈ instances P F ∧ ∃ L, D = {L} ∧ L.negative = false}

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem inst_eq_singleton {C : VClause σ} {θ : σ.vars → GroundTerm σ} {L : Lit (GroundTerm σ)}
    (h : C.inst θ = {L}) : ∃ c, C = [c] ∧ L = Lit.make c.1 (termInst θ c.2.1) (termInst θ c.2.2) := by
  unfold VClause.inst at h
  rw [← Multiset.coe_singleton, Multiset.coe_eq_coe, List.perm_singleton, List.map_eq_singleton_iff] at h
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨c, rfl, hc.symm⟩

omit [GroundSimplification σ] in
/-- **The produced rules are ordered instances.** -/
theorem candidate_ordRule {P : GroundTerm σ → Prop} {F : List (VClause σ)} {l r : GroundTerm σ}
    (h : candidate (units P F) l r) : OrdRule P F l r := by
  obtain ⟨D, ⟨⟨C, hC, θ, hθ, rfl⟩, L, hL, sign⟩, p⟩ := h
  obtain ⟨c, rfl, rfl⟩ := inst_eq_singleton hL
  have hd := p.decreasing
  have hmem : Lit.pos l r hd.le ∈ VClause.inst θ [c] := p.mem
  rw [hL, Multiset.mem_singleton] at hmem
  obtain ⟨b, a1, a2⟩ := c
  have sign' : b = false := sign
  subst sign'
  have e1 : l = max (termInst θ a1) (termInst θ a2) := congrArg Lit.lhs hmem
  have e2 : r = min (termInst θ a1) (termInst θ a2) := congrArg Lit.rhs hmem
  have hlt := hd
  rcases le_total (termInst θ a2) (termInst θ a1) with h12 | h12
  · rw [max_eq_left h12] at e1
    rw [min_eq_right h12] at e2
    exact ⟨(a1, a2), mem_unitEqs.mpr ⟨a1, a2, hC, Or.inl rfl⟩, θ, hθ, e1, e2, hlt⟩
  · rw [max_eq_right h12] at e1
    rw [min_eq_left h12] at e2
    exact ⟨(a2, a1), mem_unitEqs.mpr ⟨a1, a2, hC, Or.inr rfl⟩, θ, hθ, e1, e2, hlt⟩

omit [GroundSimplification σ] in
theorem rw_ordRule {P : GroundTerm σ → Prop} {F : List (VClause σ)} {u v : GroundTerm σ}
    (h : Rw (candidate (units P F)) u v) : Rw (OrdRule P F) u v := by
  obtain ⟨c, l, r, rule, rfl, rfl⟩ := h
  exact ⟨c, l, r, candidate_ordRule rule, rfl, rfl⟩

variable {P : GroundTerm σ → Prop} {S : Selection (GroundTerm σ)} {F : List (VClause σ)}

/-- **Every ordered instance holds in the model**, after negative selection. -/
theorem ordRule_joins (horn : ∀ C ∈ instances P F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances P F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances P F)) (noEmpty : (0 : Clause (GroundTerm σ)) ∉ instances P F)
    {u v : GroundTerm σ} (h : OrdRule P F u v) : Joins (candidate (units P F)) u v := by
  obtain ⟨e, he, θ, hθ, rfl, rfl, -⟩ := h
  obtain ⟨a, b, hC, he⟩ := mem_unitEqs.mp he
  have models := horn_negative_selection horn picks saturated noEmpty _ ⟨_, hC, θ, hθ, rfl⟩
  obtain ⟨M, hM, holds⟩ := models
  have hM' : M = Lit.make false (termInst θ a) (termInst θ b) := by
    simpa [VClause.inst] using hM
  rw [hM', Lit.holds_make (fun _ _ j => j.symm)] at holds
  simp only [Bool.false_eq_true, ↓reduceIte] at holds
  rcases he with rfl | rfl
  · exact holds
  · exact holds.symm

theorem steps_joins (horn : ∀ C ∈ instances P F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances P F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances P F)) (noEmpty : (0 : Clause (GroundTerm σ)) ∉ instances P F)
    {u v : GroundTerm σ} (h : ReflTransGen (Rw (OrdRule P F)) u v) : (candidateModel (units P F)).rel u v := by
  induction h with
  | refl => exact (candidateModel (units P F)).equivalence.refl _
  | tail _ step ih =>
    obtain ⟨c, l, r, rule, rfl, rfl⟩ := step
    exact (candidateModel (units P F)).equivalence.trans ih
      ((candidateModel (units P F)).compatible c (ordRule_joins horn picks saturated noEmpty rule))

/-- **The model is decided by normal forms of ordered rewriting.** -/
theorem joins_iff_ordNormal (horn : ∀ C ∈ instances P F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances P F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances P F)) (noEmpty : (0 : Clause (GroundTerm σ)) ∉ instances P F)
    {a b na nb : GroundTerm σ} (ha : IsNormal (OrdRule P F) a na) (hb : IsNormal (OrdRule P F) b nb) :
    Joins (candidate (units P F)) a b ↔ na = nb := by
  have normal : ∀ {t n : GroundTerm σ}, IsNormal (OrdRule P F) t n → IsNormal (candidate (units P F)) n n :=
    fun h => ⟨.refl, fun v step => h.2 v (rw_ordRule step)⟩
  have to_rel : ∀ {u v : GroundTerm σ}, ReflTransGen (Rw (OrdRule P F)) u v → (candidateModel (units P F)).rel u v :=
    fun h => steps_joins horn picks saturated noEmpty h
  constructor
  · intro join
    have j : (candidateModel (units P F)).rel na nb :=
      (candidateModel (units P F)).equivalence.trans
        ((candidateModel (units P F)).equivalence.symm (to_rel ha.1))
        ((candidateModel (units P F)).equivalence.trans join (to_rel hb.1))
    exact (joins_iff_normal candidate_confluent (normal ha) (normal hb)).mp j
  · rintro rfl
    exact (candidateModel (units P F)).equivalence.trans (to_rel ha.1)
      ((candidateModel (units P F)).equivalence.symm (to_rel hb.1))

end Model

/-! ## The root step and tables -/

section Root

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] [DecidableEq σ.vars]

/-- The value listed for a term, or the term itself. -/
def lk (tab : List (GroundTerm σ × GroundTerm σ)) (s : GroundTerm σ) : GroundTerm σ := (tab.lookup s).getD s

/-- The term with its arguments replaced by their listed values. -/
def withLook (tab : List (GroundTerm σ × GroundTerm σ)) : GroundTerm σ → GroundTerm σ
  | .const c => .const c
  | .app f args => .app f fun i => lk tab (args i)

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem mem_of_lookup {tab : List (GroundTerm σ × GroundTerm σ)} {k w : GroundTerm σ} (h : tab.lookup k = some w) :
    (k, w) ∈ tab := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem lookup_append_of_isSome {l₁ l₂ : List (GroundTerm σ × GroundTerm σ)} {k : GroundTerm σ}
    (h : (l₁.lookup k).isSome = true) : (l₁ ++ l₂).lookup k = l₁.lookup k := by
  rw [List.lookup_append]
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  rw [hm]
  rfl

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem withLook_congr {l₁ l₂ : List (GroundTerm σ × GroundTerm σ)} {t : GroundTerm σ}
    (h : ∀ s ∈ argList t, l₁.lookup s = l₂.lookup s) : withLook l₁ t = withLook l₂ t := by
  cases t with
  | const c => rfl
  | app f args =>
    simp only [withLook, lk]
    congr 1
    funext i
    rw [h (args i) (List.mem_ofFn.mpr ⟨i, rfl⟩)]

omit [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem θL_right {xs : List σ.vars} {vals : List (GroundTerm σ)} (d : GroundTerm σ) (h : vals.length = xs.length)
    {x : σ.vars} (hx : x ∉ xs) : θL xs vals d x = d := by
  unfold θL
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h, List.idxOf_eq_length hx])]
  rfl

theorem head?_isSome_of_mem {α : Type*} {l : List α} {a : α} (h : a ∈ l) : l.head?.isSome = true := by
  cases l with
  | nil => cases h
  | cons b l => rfl

variable (P : GroundTerm σ → Prop) [DecidablePred P] {d : GroundTerm σ} (hd : P d)

/-- The values for the variables of an equation: the listed ones for its larger side, the least term
of `P` for the others. -/
noncomputable def eqθ (e : Term σ × Term σ) (tup : List (GroundTerm σ)) : σ.vars → GroundTerm σ :=
  θL (termVars e.1) tup (leastP P hd)

/-- An ordered instance of `e` at the root of `t`, with the values `tup` for the larger side. -/
noncomputable def tryEq (e : Term σ × Term σ) (t : GroundTerm σ) (tup : List (GroundTerm σ)) : Option (GroundTerm σ) :=
  if (∀ w ∈ tup, P w) ∧ termInst (eqθ P hd e tup) e.1 = t ∧ termInst (eqθ P hd e tup) e.2 < t then
    some (termInst (eqθ P hd e tup) e.2) else none

/-- **An ordered instance at the root**, if there is one. -/
noncomputable def rootStep (F : List (VClause σ)) (t : GroundTerm σ) : Option (GroundTerm σ) :=
  ((unitEqs F).flatMap fun e => (tuplesOf (subterms t) (termVars e.1).length).filterMap (tryEq P hd e t)).head?

omit [GroundSimplification σ] [DecidablePred P] in
theorem eqθ_mem (e : Term σ × Term σ) {tup : List (GroundTerm σ)} (h : ∀ w ∈ tup, P w) (x : σ.vars) :
    P (eqθ P hd e tup x) :=
  θL_P h (leastP_mem hd) x

omit [GroundSimplification σ] in
theorem rootStep_sound {F : List (VClause σ)} {t w : GroundTerm σ} (h : rootStep P hd F t = some w) :
    OrdRule P F t w := by
  unfold rootStep at h
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? h)
  obtain ⟨tup, -, ht⟩ := List.mem_filterMap.mp hv
  unfold tryEq at ht
  split at ht
  · next hc =>
    cases ht
    exact ⟨e, he, eqθ P hd e tup, eqθ_mem P hd e hc.1, hc.2.1.symm, rfl, hc.2.2⟩
  · cases ht

theorem rootStep_complete {F : List (VClause σ)} {t w : GroundTerm σ} (h : OrdRule P F t w) :
    (rootStep P hd F t).isSome := by
  obtain ⟨e, he, θ, hθ, rfl, rfl, hlt⟩ := h
  have htup : (termVars e.1).map θ ∈ tuplesOf (subterms (termInst θ e.1)) (termVars e.1).length := by
    refine mem_tuplesOf.mpr ⟨by simp, fun w hw => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact value_mem_subterms θ e.1 hx
  have hleft : termInst (eqθ P hd e ((termVars e.1).map θ)) e.1 = termInst θ e.1 :=
    termInst_congr e.1 fun x hx => θL_map θ _ hx
  have hright : termInst (eqθ P hd e ((termVars e.1).map θ)) e.2 ≤ termInst θ e.2 := by
    refine termInst_le e.2 fun x _ => ?_
    by_cases hx1 : x ∈ termVars e.1
    · exact (θL_map θ _ hx1).le
    · unfold eqθ
      rw [θL_right _ (by simp) hx1]
      exact leastP_le hd (hθ x)
  have hc : (∀ w ∈ (termVars e.1).map θ, P w) ∧
      termInst (eqθ P hd e ((termVars e.1).map θ)) e.1 = termInst θ e.1 ∧
      termInst (eqθ P hd e ((termVars e.1).map θ)) e.2 < termInst θ e.1 :=
    ⟨fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw; exact hθ x, hleft, lt_of_le_of_lt hright hlt⟩
  have htry : tryEq P hd e (termInst θ e.1) ((termVars e.1).map θ) =
      some (termInst (eqθ P hd e ((termVars e.1).map θ)) e.2) := by
    unfold tryEq
    exact ite_eq_left_iff.mpr fun h => absurd hc h
  have hmem : termInst (eqθ P hd e ((termVars e.1).map θ)) e.2 ∈ (unitEqs F).flatMap fun e' =>
      (tuplesOf (subterms (termInst θ e.1)) (termVars e'.1).length).filterMap (tryEq P hd e' (termInst θ e.1)) :=
    List.mem_flatMap.mpr ⟨e, he, List.mem_filterMap.mpr ⟨_, htup, htry⟩⟩
  unfold rootStep
  exact head?_isSome_of_mem hmem

/-- **A correct entry**: the arguments are listed, and the value is the listed value of the root step
from the term with listed arguments, or that term if there is no root step. -/
def entryOK (F : List (VClause σ)) (tab : List (GroundTerm σ × GroundTerm σ)) (e : GroundTerm σ × GroundTerm σ) :
    Prop :=
  (∀ s ∈ argList e.1, (tab.lookup s).isSome = true) ∧
    ((rootStep P hd F (withLook tab e.1) = none ∧ e.2 = withLook tab e.1) ∨
      ((rootStep P hd F (withLook tab e.1)).isSome = true ∧
        tab.lookup ((rootStep P hd F (withLook tab e.1)).getD e.1) = some e.2))

/-- A table all of whose entries are correct. -/
def Valid (F : List (VClause σ)) (tab : List (GroundTerm σ × GroundTerm σ)) : Prop :=
  ∀ e ∈ tab, entryOK P hd F tab e

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] [DecidablePred P] in
theorem withLook_spec {F : List (VClause σ)} {tab : List (GroundTerm σ × GroundTerm σ)} {t : GroundTerm σ}
    (hk : ∀ s ∈ argList t, (tab.lookup s).isSome = true)
    (hN : ∀ s ∈ argList t, ∀ m, (s, m) ∈ tab → IsNormal (OrdRule P F) s m) :
    ReflTransGen (Rw (OrdRule P F)) t (withLook tab t) ∧
      ∀ w, Rw (OrdRule P F) (withLook tab t) w → OrdRule P F (withLook tab t) w := by
  cases t with
  | const c => exact ⟨.refl, fun w step => rw_const_root step⟩
  | app f args =>
    have hn : ∀ i, IsNormal (OrdRule P F) (args i) (lk tab (args i)) := by
      intro i
      have hmem : args i ∈ argList (GroundTerm.app f args) := List.mem_ofFn.mpr ⟨i, rfl⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hk _ hmem)
      have := hN _ hmem m (mem_of_lookup hm)
      simpa [lk, hm] using this
    exact ⟨steps_args fun i => (hn i).1, fun w step => rw_root_of_args (fun i v => (hn i).2 v) step⟩

omit [WellFoundedLT (GroundTerm σ)] [DecidableEq σ.vars] [DecidablePred P] in
theorem argList_lt {s t : GroundTerm σ} (h : s ∈ argList t) : s < t := by
  cases t with
  | const c => simp [argList] at h
  | app f args =>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact GroundSimplification.subterm f args i

/-- **In a valid table every value is a normal form.** -/
theorem valid_normal {F : List (VClause σ)} {tab : List (GroundTerm σ × GroundTerm σ)} (hv : Valid P hd F tab) :
    ∀ t n, (t, n) ∈ tab → IsNormal (OrdRule P F) t n := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
  intro n hmem
  have hok : entryOK P hd F tab (t, n) := hv _ hmem
  obtain ⟨hargs, hroot⟩ := hok
  dsimp only at hargs hroot
  have hu := withLook_spec P hargs fun s hs m hm => ih s (argList_lt hs) m hm
  have hle : withLook tab t ≤ t := steps_le (ordRule_decreasing P F) hu.1
  rcases hroot with ⟨hnone, rfl⟩ | ⟨hsome, hlook⟩
  · refine ⟨hu.1, fun w step => ?_⟩
    have := rootStep_complete P hd (hu.2 w step)
    rw [hnone] at this
    cases this
  · obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hsome
    rw [hw', Option.getD_some] at hlook
    have hrule := rootStep_sound P hd hw'
    have hwlt : w < t := lt_of_lt_of_le (ordRule_decreasing P F _ _ hrule) hle
    have hwn := ih w hwlt n (mem_of_lookup hlook)
    exact ⟨(hu.1.tail ⟨.hole, _, _, hrule, rfl, rfl⟩).trans hwn.1, hwn.2⟩

omit [GroundSimplification σ] in
theorem entryOK_append {F : List (VClause σ)} {tab extra : List (GroundTerm σ × GroundTerm σ)}
    {e : GroundTerm σ × GroundTerm σ} (h : entryOK P hd F tab e) : entryOK P hd F (tab ++ extra) e := by
  obtain ⟨hargs, hroot⟩ := h
  have hsame : withLook (tab ++ extra) e.1 = withLook tab e.1 :=
    withLook_congr fun s hs => lookup_append_of_isSome (hargs s hs)
  refine ⟨fun s hs => by rw [lookup_append_of_isSome (hargs s hs)]; exact hargs s hs, ?_⟩
  rw [hsame]
  rcases hroot with h1 | ⟨h2, h3⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h2, ?_⟩
    rw [lookup_append_of_isSome (by rw [h3]; rfl), h3]

omit [GroundSimplification σ] in
theorem valid_append {F : List (VClause σ)} {tab extra : List (GroundTerm σ × GroundTerm σ)}
    (hv : Valid P hd F tab) (hextra : ∀ e ∈ extra, entryOK P hd F (tab ++ extra) e) :
    Valid P hd F (tab ++ extra) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact entryOK_append P hd (hv e he)
  · exact hextra e he

/-- **Every term can be added to a valid table.** -/
theorem exists_extension (F : List (VClause σ)) : ∀ (t : GroundTerm σ) (tab : List (GroundTerm σ × GroundTerm σ)),
    Valid P hd F tab → ∃ extra, Valid P hd F (tab ++ extra) ∧ ((tab ++ extra).lookup t).isSome = true := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
  intro tab hv
  by_cases hk : (tab.lookup t).isSome = true
  · exact ⟨[], by simpa using hv, by simpa using hk⟩
  have hlist : ∀ ss : List (GroundTerm σ), (∀ s ∈ ss, s < t) → ∀ tab : List (GroundTerm σ × GroundTerm σ),
      Valid P hd F tab → ∃ extra, Valid P hd F (tab ++ extra) ∧ ∀ s ∈ ss, ((tab ++ extra).lookup s).isSome = true := by
    intro ss
    induction ss with
    | nil => intro _ tab hv; exact ⟨[], by simpa using hv, by simp⟩
    | cons s ss ihs =>
      intro hlt tab hv
      obtain ⟨e1, hv1, hk1⟩ := ih s (hlt s List.mem_cons_self) tab hv
      obtain ⟨e2, hv2, hk2⟩ := ihs (fun s' hs' => hlt s' (List.mem_cons_of_mem _ hs')) (tab ++ e1) hv1
      refine ⟨e1 ++ e2, by simpa using hv2, fun s' hs' => ?_⟩
      rw [← List.append_assoc]
      rcases List.mem_cons.mp hs' with rfl | hs'
      · rw [lookup_append_of_isSome hk1]; exact hk1
      · exact hk2 s' hs'
  obtain ⟨e1, hv1, hk1⟩ := hlist (argList t) (fun s hs => argList_lt hs) tab hv
  have hu := withLook_spec P hk1 fun s _ m hm => valid_normal P hd hv1 s m hm
  have hle : withLook (tab ++ e1) t ≤ t := steps_le (ordRule_decreasing P F) hu.1
  have hk1' : ∀ (rest : List (GroundTerm σ × GroundTerm σ)), ∀ s ∈ argList t,
      ((tab ++ e1 ++ rest).lookup s).isSome = true :=
    fun rest s hs => by rw [lookup_append_of_isSome (hk1 s hs)]; exact hk1 s hs
  have hsame : ∀ (rest : List (GroundTerm σ × GroundTerm σ)), withLook (tab ++ e1 ++ rest) t = withLook (tab ++ e1) t :=
    fun rest => withLook_congr fun s hs => lookup_append_of_isSome (hk1 s hs)
  by_cases hk' : ((tab ++ e1).lookup t).isSome = true
  · exact ⟨e1, hv1, hk'⟩
  have hnew : ∀ (rest : List (GroundTerm σ × GroundTerm σ)) (n : GroundTerm σ),
      ((tab ++ e1 ++ rest ++ [(t, n)]).lookup t).isSome = true ∨ ((tab ++ e1 ++ rest).lookup t).isSome = true := by
    intro rest n
    by_cases h : ((tab ++ e1 ++ rest).lookup t).isSome = true
    · exact Or.inr h
    · left
      rw [List.lookup_append]
      cases hl : (tab ++ e1 ++ rest).lookup t with
      | some x => rw [hl] at h; exact absurd rfl h
      | none => simp
  cases hr : rootStep P hd F (withLook (tab ++ e1) t) with
  | none =>
    refine ⟨e1 ++ [(t, withLook (tab ++ e1) t)], ?_, ?_⟩
    · rw [← List.append_assoc]
      refine valid_append P hd hv1 fun e he => ?_
      rw [List.mem_singleton] at he
      subst he
      refine ⟨hk1' _, Or.inl ⟨?_, ?_⟩⟩
      · rw [hsame]; exact hr
      · rw [hsame]
    · rw [← List.append_assoc]
      rcases hnew [] (withLook (tab ++ e1) t) with h | h
      · simpa using h
      · exact absurd (by simpa using h) hk'
  | some w =>
    have hwt : w < t := lt_of_lt_of_le (ordRule_decreasing P F _ _ (rootStep_sound P hd hr)) hle
    obtain ⟨e2, hv2, hk2⟩ := ih w hwt (tab ++ e1) hv1
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hk2
    refine ⟨e1 ++ e2 ++ [(t, n)], ?_, ?_⟩
    · rw [← List.append_assoc, ← List.append_assoc]
      refine valid_append P hd hv2 fun e he => ?_
      rw [List.mem_singleton] at he
      subst he
      refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
      · intro s hs
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc tab]
        exact hk1' _ s hs
      · rw [List.append_assoc, List.append_assoc, ← List.append_assoc tab, hsame, hr]; rfl
      · rw [List.append_assoc, List.append_assoc, ← List.append_assoc tab, hsame, hr, Option.getD_some,
          ← List.append_assoc, lookup_append_of_isSome hk2, hn]
    · rw [← List.append_assoc, ← List.append_assoc]
      rcases hnew e2 n with h | h
      · exact h
      · rw [lookup_append_of_isSome h]; exact h

end Root

/-! ## Primitive recursion -/

section Effective

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] [DecidableEq σ.vars] [Primcodable (GroundTerm σ)] [TermPrimrec σ]

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] [TermPrimrec σ] in
theorem primrec_lk : Primrec₂ (lk : List (GroundTerm σ × GroundTerm σ) → GroundTerm σ → GroundTerm σ) :=
  (Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.snd Primrec.fst) Primrec.snd).to₂

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] [Primcodable (GroundTerm σ)]
  [TermPrimrec σ] in
theorem withLook_eq (tab : List (GroundTerm σ × GroundTerm σ)) (t : GroundTerm σ) :
    withLook tab t = replaceArgs t ((argList t).map (lk tab)) := by
  rw [replaceArgs_map]
  cases t <;> rfl

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem primrec_withLook :
    Primrec₂ (withLook : List (GroundTerm σ × GroundTerm σ) → GroundTerm σ → GroundTerm σ) := by
  have : Primrec₂ fun (tab : List (GroundTerm σ × GroundTerm σ)) (t : GroundTerm σ) =>
      replaceArgs t ((argList t).map (lk tab)) :=
    TermPrimrec.primrec_replaceArgs.comp₂ Primrec₂.right
      (Primrec.list_map (TermPrimrec.primrec_argList.comp Primrec.snd)
        (primrec_lk.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
  exact this.of_eq fun tab t => (withLook_eq tab t).symm

variable (hlt : PrimrecRel fun a b : GroundTerm σ => a < b)
variable {P : GroundTerm σ → Prop} [DecidablePred P] (hP : PrimrecPred P) {d : GroundTerm σ} (hd : P d)
include hlt hP

omit [GroundSimplification σ] in
theorem primrec_tryEq (e : Term σ × Term σ) : Primrec₂ (tryEq P hd e) := by
  have hθ : ∀ t : Term σ, Primrec fun tup : List (GroundTerm σ) => termInst (eqθ P hd e tup) t := fun t =>
    TermPrimrec.primrec_termInst (termVars e.1) (leastP P hd) t
  have hd' : PrimrecPred fun p : GroundTerm σ × List (GroundTerm σ) => ∀ w ∈ p.2, P w :=
    (PrimrecPred.forall_mem_list hP).comp Primrec.snd
  have h1 : Primrec fun p : GroundTerm σ × List (GroundTerm σ) => termInst (eqθ P hd e p.2) e.1 :=
    (hθ e.1).comp Primrec.snd
  have h2 : Primrec fun p : GroundTerm σ × List (GroundTerm σ) => termInst (eqθ P hd e p.2) e.2 :=
    (hθ e.2).comp Primrec.snd
  exact Primrec.ite (PrimrecPred.and hd' (PrimrecPred.and (Primrec.eq.comp h1 Primrec.fst)
    (PrimrecRel.comp hlt h2 Primrec.fst))) (Primrec.option_some.comp h2) (Primrec.const none)

omit [GroundSimplification σ] in
theorem primrec_rootStep (F : List (VClause σ)) : Primrec (rootStep P hd F) := by
  unfold rootStep
  refine Primrec.list_head?.comp ?_
  refine primrec_flatMap_const (fun e t => (tuplesOf (subterms t) (termVars e.1).length).filterMap (tryEq P hd e t))
    (unitEqs F) fun e _ => ?_
  exact Primrec.listFilterMap ((primrec_tuplesOf _).comp TermPrimrec.primrec_subterms) (primrec_tryEq hlt hP hd e)

omit [GroundSimplification σ] in
theorem primrecRel_entryOK (F : List (VClause σ)) : PrimrecRel (entryOK P hd F) := by
  have hw : Primrec fun p : List (GroundTerm σ × GroundTerm σ) × (GroundTerm σ × GroundTerm σ) =>
      withLook p.1 p.2.1 := primrec_withLook.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hr : Primrec fun p : List (GroundTerm σ × GroundTerm σ) × (GroundTerm σ × GroundTerm σ) =>
      rootStep P hd F (withLook p.1 p.2.1) := (primrec_rootStep hlt hP hd F).comp hw
  have hR : PrimrecRel fun (s : GroundTerm σ) (p : List (GroundTerm σ × GroundTerm σ) × (GroundTerm σ × GroundTerm σ)) =>
      (p.1.lookup s).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Primrec.listLookup.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.const true)
  have hargs : PrimrecPred fun p : List (GroundTerm σ × GroundTerm σ) × (GroundTerm σ × GroundTerm σ) =>
      ∀ s ∈ argList p.2.1, (p.1.lookup s).isSome = true :=
    PrimrecRel.comp (PrimrecRel.forall_mem_list hR)
      (TermPrimrec.primrec_argList.comp (Primrec.fst.comp Primrec.snd)) Primrec.id
  have first : PrimrecPred fun p : List (GroundTerm σ × GroundTerm σ) × (GroundTerm σ × GroundTerm σ) =>
      rootStep P hd F (withLook p.1 p.2.1) = none ∧ p.2.2 = withLook p.1 p.2.1 :=
    PrimrecPred.and (Primrec.eq.comp hr (Primrec.const none)) (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) hw)
  have second : PrimrecPred fun p : List (GroundTerm σ × GroundTerm σ) × (GroundTerm σ × GroundTerm σ) =>
      (rootStep P hd F (withLook p.1 p.2.1)).isSome = true ∧
        p.1.lookup ((rootStep P hd F (withLook p.1 p.2.1)).getD p.2.1) = some p.2.2 :=
    PrimrecPred.and (Primrec.eq.comp (Primrec.option_isSome.comp hr) (Primrec.const true))
      (Primrec.eq.comp (Primrec.listLookup.comp (Primrec.option_getD.comp hr (Primrec.fst.comp Primrec.snd)) Primrec.fst)
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)))
  exact (PrimrecPred.and hargs (PrimrecPred.or first second)).of_eq fun _ => Iff.rfl

omit [GroundSimplification σ] in
theorem primrecPred_valid (F : List (VClause σ)) : PrimrecPred (Valid P hd F) := by
  have hR : PrimrecRel fun (e : GroundTerm σ × GroundTerm σ) (tab : List (GroundTerm σ × GroundTerm σ)) =>
      entryOK P hd F tab e :=
    PrimrecRel.comp (primrecRel_entryOK hlt hP hd F) Primrec.snd Primrec.fst
  exact (PrimrecRel.comp (PrimrecRel.forall_mem_list hR) Primrec.id Primrec.id).of_eq fun _ => Iff.rfl

end Effective

/-! ## The decision -/

section Decision

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] [DecidableEq σ.vars] [Primcodable (GroundTerm σ)] [TermPrimrec σ]

open Classical in
/-- The answer of the table with number `k` to whether `p.1` and `p.2` are equal in the model, if it
is valid and lists both. -/
noncomputable def ans (P : GroundTerm σ → Prop) [DecidablePred P] {d : GroundTerm σ} (hd : P d)
    (F : List (VClause σ)) (p : GroundTerm σ × GroundTerm σ) (k : ℕ) : Option Bool :=
  (Encodable.decode k : Option (List (GroundTerm σ × GroundTerm σ))).bind fun tab =>
    if Valid P hd F tab ∧ (tab.lookup p.1).isSome = true ∧ (tab.lookup p.2).isSome = true then
      some (decide (tab.lookup p.1 = tab.lookup p.2)) else none

omit [GroundSimplification σ] in
theorem primrec_ans (hlt : PrimrecRel fun a b : GroundTerm σ => a < b) {P : GroundTerm σ → Prop} [DecidablePred P]
    (hP : PrimrecPred P) {d : GroundTerm σ} (hd : P d) (F : List (VClause σ)) : Primrec₂ (ans P hd F) := by
  classical
  have hv : PrimrecPred fun x : ((GroundTerm σ × GroundTerm σ) × ℕ) × List (GroundTerm σ × GroundTerm σ) =>
      Valid P hd F x.2 := (primrecPred_valid hlt hP hd F).comp Primrec.snd
  have l1 : Primrec fun x : ((GroundTerm σ × GroundTerm σ) × ℕ) × List (GroundTerm σ × GroundTerm σ) =>
      x.2.lookup x.1.1.1 := Primrec.listLookup.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have l2 : Primrec fun x : ((GroundTerm σ × GroundTerm σ) × ℕ) × List (GroundTerm σ × GroundTerm σ) =>
      x.2.lookup x.1.1.2 := Primrec.listLookup.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hc : PrimrecPred fun x : ((GroundTerm σ × GroundTerm σ) × ℕ) × List (GroundTerm σ × GroundTerm σ) =>
      Valid P hd F x.2 ∧ (x.2.lookup x.1.1.1).isSome = true ∧ (x.2.lookup x.1.1.2).isSome = true :=
    PrimrecPred.and hv (PrimrecPred.and (Primrec.eq.comp (Primrec.option_isSome.comp l1) (Primrec.const true))
      (Primrec.eq.comp (Primrec.option_isSome.comp l2) (Primrec.const true)))
  have hb : Primrec fun x : ((GroundTerm σ × GroundTerm σ) × ℕ) × List (GroundTerm σ × GroundTerm σ) =>
      decide (x.2.lookup x.1.1.1 = x.2.lookup x.1.1.2) := (Primrec.eq.comp l1 l2).decide
  have hg : Primrec₂ fun (y : (GroundTerm σ × GroundTerm σ) × ℕ) (tab : List (GroundTerm σ × GroundTerm σ)) =>
      if Valid P hd F tab ∧ (tab.lookup y.1.1).isSome = true ∧ (tab.lookup y.1.2).isSome = true then
        some (decide (tab.lookup y.1.1 = tab.lookup y.1.2)) else none :=
    Primrec.ite hc (Primrec.option_some.comp hb) (Primrec.const none)
  exact Primrec.option_bind (Primrec.decode.comp Primrec.snd) hg

/-- **After negative selection the model is computable.** If the comparison is primitive recursive,
a negative literal is selected in every clause that has one, and the instances of `F` with values in
`P` are Horn clauses, saturated and without the empty clause, then equality in the candidate model of
their positive units, which satisfies all of them, is decided by a program. -/
theorem computable_units (hlt : PrimrecRel fun a b : GroundTerm σ => a < b) {P : GroundTerm σ → Prop}
    [DecidablePred P] (hP : PrimrecPred P) {d : GroundTerm σ} (hd : P d) {S : Selection (GroundTerm σ)}
    {F : List (VClause σ)}
    (horn : ∀ C ∈ instances P F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances P F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances P F)) (noEmpty : (0 : Clause (GroundTerm σ)) ∉ instances P F) :
    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (units P F)).rel p.1 p.2 := by
  classical
  let g : GroundTerm σ × GroundTerm σ → Bool := fun p => decide ((candidateModel (units P F)).rel p.1 p.2)
  have key : ∀ p, g p ∈ Nat.rfindOpt (ans P hd F p) := by
    intro p
    obtain ⟨e1, hv1, hk1⟩ := exists_extension P hd F p.1 [] (fun e he => by cases he)
    obtain ⟨e2, hv2, hk2⟩ := exists_extension P hd F p.2 ([] ++ e1) hv1
    have hk1' : (([] ++ e1 ++ e2).lookup p.1).isSome = true := by rw [lookup_append_of_isSome hk1]; exact hk1
    have hdom : (Nat.rfindOpt (ans P hd F p)).Dom := by
      refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode ([] ++ e1 ++ e2),
        decide ((([] ++ e1 ++ e2).lookup p.1) = (([] ++ e1 ++ e2).lookup p.2)), ?_⟩
      show ans P hd F p (Encodable.encode ([] ++ e1 ++ e2)) = _
      unfold ans
      rw [Encodable.encodek, Option.bind_some]
      exact ite_eq_left_iff.mpr fun h => absurd ⟨hv2, hk1', hk2⟩ h
    have hspec : ∀ b ∈ Nat.rfindOpt (ans P hd F p), b = g p := by
      intro b hb
      obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
      unfold ans at hk
      cases hdk : (Encodable.decode k : Option (List (GroundTerm σ × GroundTerm σ))) with
      | none => rw [hdk] at hk; cases hk
      | some tab =>
        rw [hdk, Option.bind_some] at hk
        split at hk
        · next hc =>
          obtain ⟨hv, hs1, hs2⟩ := hc
          obtain ⟨n1, hn1⟩ := Option.isSome_iff_exists.mp hs1
          obtain ⟨n2, hn2⟩ := Option.isSome_iff_exists.mp hs2
          have h1 := valid_normal P hd hv _ _ (mem_of_lookup hn1)
          have h2 := valid_normal P hd hv _ _ (mem_of_lookup hn2)
          have := joins_iff_ordNormal horn picks saturated noEmpty h1 h2
          cases hk
          simp only [g, hn1, hn2, Option.some.injEq]
          rw [candidateModel_rel]
          exact decide_eq_decide.mpr this.symm
        · cases hk
    obtain ⟨b, hb⟩ : ∃ b, b ∈ Nat.rfindOpt (ans P hd F p) := ⟨_, Part.get_mem hdom⟩
    rw [← hspec b hb]
    exact hb
  have hg : Computable g := Partrec.of_eq_tot (Partrec.rfindOpt (primrec_ans hlt hP hd F).to_comp) key
  exact ComputablePred.computable_iff.mpr ⟨g, hg, by funext p; simp [g]⟩

end Decision

/-- **For every finite signature**, numbered as in `GeneralTerms`: after negative selection the
candidate model of the positive units of saturated Horn instances is computable, for every order with
a primitive recursive comparison. -/
theorem computable_units_finite {σ : LPSignature.{u, u, v, u}} (Sg : FiniteSig σ) [LinearOrder (GroundTerm σ)]
    [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars]
    (hlt : letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b) {P : GroundTerm σ → Prop}
    [DecidablePred P] (hP : letI := Sg.primcodable; PrimrecPred P) {d : GroundTerm σ} (hd : P d)
    {S : Selection (GroundTerm σ)} {F : List (VClause σ)}
    (horn : ∀ C ∈ instances P F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances P F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances P F)) (noEmpty : (0 : Clause (GroundTerm σ)) ∉ instances P F) :
    letI := Sg.primcodable
    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (units P F)).rel p.1 p.2 := by
  let _ := Sg.primcodable
  have := Sg.termPrimrec
  exact computable_units hlt hP hd horn picks saturated noEmpty

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General
