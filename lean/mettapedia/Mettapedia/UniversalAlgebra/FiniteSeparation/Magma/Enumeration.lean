module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Coding
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.EffectiveConsequences
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Tables
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Variables
public import Mathlib.Computability.Halting

/-!
# Enumerating derivations and finite models

For any finite list `E` of laws in one binary operation:

* `finSepM_allPairs_re`: finite separation of a pair of terms is recursively enumerable, by checking
  all finite tables (`checkAny`).
* `derives_allPairs_re`: derivability is recursively enumerable, by checking Birkhoff derivations
  (`checkDer`).
* `computable_of_finSepM_iff_not_derives`: if `E` has the finite separation property, that is, if
  the two are complementary, then both are decidable.
* `exists_pair_not_derives_not_finSepM`: if one of them is undecidable, some pair of terms is
  neither derivably equal nor separated by a finite model.
* `table_or_derivation_of_finSepM_iff_not_derives`: with the finite separation property, every pair
  has a finite table or a derivation that can be checked.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Enumeration

open Magma.EffectiveConsequences Magma.Tables Magma.Variables Magma.Coding

/-! ## 1. Evaluation and variable bounds are primitive recursive in the term -/

/-- One step of the computation of `evalT T γ (decodeTerm k)` for `k = 0, 1, …, m - 1`. -/
def evalStep (T : List (List ℕ)) (γ : List ℕ) (vals : List ℕ) : List ℕ :=
  let k := vals.length
  let v :=
    if k % 2 = 0 then
      γ.getD (k / 2) 0
    else
      let p := Nat.unpair (k / 2)
      (T.getD (vals.getD p.1 0) []).getD (vals.getD p.2 0) 0
  vals ++ [v]

def evalTable (T : List (List ℕ)) (γ : List ℕ) (m : ℕ) : List ℕ :=
  (evalStep T γ)^[m] []

theorem evalTable_length (T : List (List ℕ)) (γ : List ℕ) :
    ∀ m, (evalTable T γ m).length = m
  | 0 => rfl
  | m + 1 => by
      rw [evalTable, Function.iterate_succ_apply', ← evalTable]
      simp [evalStep, evalTable_length T γ m]

theorem getD_append_left {α : Type} (l₁ l₂ : List α) (d : α) (k : ℕ) (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k d = l₁.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem getD_append_singleton_last {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

theorem evalTable_getD_mono (T : List (List ℕ)) (γ : List ℕ) (k : ℕ) :
    ∀ m, k < m → (evalTable T γ m).getD k 0 = (evalTable T γ (k + 1)).getD k 0
  | 0, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, hk => by
      by_cases hkm : k = m
      · subst hkm; rfl
      · have hlt : k < m := by omega
        rw [evalTable, Function.iterate_succ_apply', ← evalTable, evalStep]
        rw [getD_append_left _ _ _ k (by rw [evalTable_length]; exact hlt)]
        exact evalTable_getD_mono T γ k m hlt

theorem evalTable_getD_eq_evalT (T : List (List ℕ)) (γ : List ℕ) :
    ∀ (t : MagmaTerm) (m : ℕ), encodeTerm t < m → (evalTable T γ m).getD (encodeTerm t) 0 = evalT T γ t
  | .var n, m, hm => by
      rw [evalTable_getD_mono T γ (encodeTerm (.var n)) m hm]
      rw [evalTable, Function.iterate_succ_apply', ← evalTable, evalStep]
      have hlen : (evalTable T γ (encodeTerm (.var n))).length = encodeTerm (.var n) :=
        evalTable_length T γ _
      have hget : (evalTable T γ (encodeTerm (.var n)) ++
          [if (evalTable T γ (encodeTerm (.var n))).length % 2 = 0 then
              γ.getD ((evalTable T γ (encodeTerm (.var n))).length / 2) 0
            else
              let p := Nat.unpair ((evalTable T γ (encodeTerm (.var n))).length / 2)
              (T.getD ((evalTable T γ (encodeTerm (.var n))).getD p.1 0) []).getD
                ((evalTable T γ (encodeTerm (.var n))).getD p.2 0) 0]).getD (encodeTerm (.var n)) 0 =
          if (evalTable T γ (encodeTerm (.var n))).length % 2 = 0 then
            γ.getD ((evalTable T γ (encodeTerm (.var n))).length / 2) 0
          else
            let p := Nat.unpair ((evalTable T γ (encodeTerm (.var n))).length / 2)
            (T.getD ((evalTable T γ (encodeTerm (.var n))).getD p.1 0) []).getD
              ((evalTable T γ (encodeTerm (.var n))).getD p.2 0) 0 := by
        simp [hlen]
      rw [hget, hlen]
      simp [encodeTerm, evalT]
  | .ap a b, m, hm => by
      rw [evalTable_getD_mono T γ (encodeTerm (.ap a b)) m hm]
      rw [evalTable, Function.iterate_succ_apply', ← evalTable, evalStep]
      have hlen : (evalTable T γ (encodeTerm (.ap a b))).length = encodeTerm (.ap a b) :=
        evalTable_length T γ _
      have hget : (evalTable T γ (encodeTerm (.ap a b)) ++
          [if (evalTable T γ (encodeTerm (.ap a b))).length % 2 = 0 then
              γ.getD ((evalTable T γ (encodeTerm (.ap a b))).length / 2) 0
            else
              let p := Nat.unpair ((evalTable T γ (encodeTerm (.ap a b))).length / 2)
              (T.getD ((evalTable T γ (encodeTerm (.ap a b))).getD p.1 0) []).getD
                ((evalTable T γ (encodeTerm (.ap a b))).getD p.2 0) 0]).getD (encodeTerm (.ap a b)) 0 =
          if (evalTable T γ (encodeTerm (.ap a b))).length % 2 = 0 then
            γ.getD ((evalTable T γ (encodeTerm (.ap a b))).length / 2) 0
          else
            let p := Nat.unpair ((evalTable T γ (encodeTerm (.ap a b))).length / 2)
            (T.getD ((evalTable T γ (encodeTerm (.ap a b))).getD p.1 0) []).getD
              ((evalTable T γ (encodeTerm (.ap a b))).getD p.2 0) 0 := by
        simp [hlen]
      rw [hget, hlen]
      have hodd : ¬ (encodeTerm (.ap a b)) % 2 = 0 := by simp [encodeTerm]
      have hdiv : (encodeTerm (.ap a b)) / 2 = Nat.pair (encodeTerm a) (encodeTerm b) := by
        simp [encodeTerm]; omega
      have ha : encodeTerm a < encodeTerm (.ap a b) := by
        have := Nat.left_le_pair (encodeTerm a) (encodeTerm b); simp [encodeTerm]; omega
      have hb : encodeTerm b < encodeTerm (.ap a b) := by
        have := Nat.right_le_pair (encodeTerm a) (encodeTerm b); simp [encodeTerm]; omega
      simp only [hodd, ↓reduceIte, hdiv, Nat.unpair_pair]
      rw [evalTable_getD_eq_evalT T γ a _ ha, evalTable_getD_eq_evalT T γ b _ hb]
      rfl

/-- `evalT` is primitive recursive in `T`, `γ` and `t` together. -/
theorem evalT_var_primrec :
    Primrec (fun x : (List (List ℕ) × List ℕ) × MagmaTerm => evalT x.1.1 x.1.2 x.2) := by
  have hstep : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ => evalStep y.1.1 y.1.2 y.2) := by
    have hT : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ => y.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hγ : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ => y.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hvals : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ => y.2) := Primrec.snd
    have hk : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ => y.2.length) :=
      Primrec.list_length.comp hvals
    have hcond : PrimrecPred (fun y : (List (List ℕ) × List ℕ) × List ℕ => y.2.length % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0)
    have hdiv : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ => y.2.length / 2) :=
      Primrec.nat_div.comp hk (Primrec.const 2)
    have hthen : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ => y.1.2.getD (y.2.length / 2) 0) :=
      (Primrec.list_getD 0).comp hγ hdiv
    have hunp : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ => Nat.unpair (y.2.length / 2)) :=
      Primrec.unpair.comp hdiv
    have h1 : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ =>
        y.2.getD (Nat.unpair (y.2.length / 2)).1 0) :=
      (Primrec.list_getD 0).comp hvals (Primrec.fst.comp hunp)
    have h2 : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ =>
        y.2.getD (Nat.unpair (y.2.length / 2)).2 0) :=
      (Primrec.list_getD 0).comp hvals (Primrec.snd.comp hunp)
    have helse : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ =>
        (y.1.1.getD (y.2.getD (Nat.unpair (y.2.length / 2)).1 0) []).getD
          (y.2.getD (Nat.unpair (y.2.length / 2)).2 0) 0) :=
      (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hT h1) h2
    have hv : Primrec (fun y : (List (List ℕ) × List ℕ) × List ℕ =>
        if y.2.length % 2 = 0 then y.1.2.getD (y.2.length / 2) 0
        else (y.1.1.getD (y.2.getD (Nat.unpair (y.2.length / 2)).1 0) []).getD
          (y.2.getD (Nat.unpair (y.2.length / 2)).2 0) 0) :=
      Primrec.ite hcond hthen helse
    exact Primrec.list_append.comp hvals (Primrec.list_cons.comp hv (Primrec.const []))
  have henc : Primrec (fun x : (List (List ℕ) × List ℕ) × MagmaTerm => encodeTerm x.2) :=
    Primrec.encode.comp Primrec.snd
  have htab : Primrec (fun x : (List (List ℕ) × List ℕ) × MagmaTerm =>
      evalTable x.1.1 x.1.2 (encodeTerm x.2 + 1)) :=
    Primrec.nat_iterate (Primrec.succ.comp henc) (Primrec.const [])
      (hstep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  exact ((Primrec.list_getD 0).comp htab henc).of_eq fun x =>
    evalTable_getD_eq_evalT x.1.1 x.1.2 x.2 (encodeTerm x.2 + 1) (Nat.lt_succ_self _)

/-- One step of the same computation for `maxVar`. -/
def maxVarStep (vals : List ℕ) : List ℕ :=
  let k := vals.length
  let v :=
    if k % 2 = 0 then
      k / 2 + 1
    else
      let p := Nat.unpair (k / 2)
      max (vals.getD p.1 0) (vals.getD p.2 0)
  vals ++ [v]

def maxVarTable (m : ℕ) : List ℕ := maxVarStep^[m] []

theorem maxVarTable_length : ∀ m, (maxVarTable m).length = m
  | 0 => rfl
  | m + 1 => by
      rw [maxVarTable, Function.iterate_succ_apply', ← maxVarTable]
      simp [maxVarStep, maxVarTable_length m]

theorem maxVarTable_getD_mono (k : ℕ) :
    ∀ m, k < m → (maxVarTable m).getD k 0 = (maxVarTable (k + 1)).getD k 0
  | 0, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, hk => by
      by_cases hkm : k = m
      · subst hkm; rfl
      · have hlt : k < m := by omega
        rw [maxVarTable, Function.iterate_succ_apply', ← maxVarTable, maxVarStep]
        rw [getD_append_left _ _ _ k (by rw [maxVarTable_length]; exact hlt)]
        exact maxVarTable_getD_mono k m hlt

theorem maxVarTable_getD_eq : ∀ (t : MagmaTerm) (m : ℕ), encodeTerm t < m →
    (maxVarTable m).getD (encodeTerm t) 0 = maxVar t
  | .var n, m, hm => by
      rw [maxVarTable_getD_mono (encodeTerm (.var n)) m hm]
      rw [maxVarTable, Function.iterate_succ_apply', ← maxVarTable, maxVarStep]
      have hlen : (maxVarTable (encodeTerm (.var n))).length = encodeTerm (.var n) :=
        maxVarTable_length _
      have hget : (maxVarTable (encodeTerm (.var n)) ++
          [if (maxVarTable (encodeTerm (.var n))).length % 2 = 0 then
              (maxVarTable (encodeTerm (.var n))).length / 2 + 1
            else
              let p := Nat.unpair ((maxVarTable (encodeTerm (.var n))).length / 2)
              max ((maxVarTable (encodeTerm (.var n))).getD p.1 0)
                ((maxVarTable (encodeTerm (.var n))).getD p.2 0)]).getD (encodeTerm (.var n)) 0 =
          if (maxVarTable (encodeTerm (.var n))).length % 2 = 0 then
            (maxVarTable (encodeTerm (.var n))).length / 2 + 1
          else
            let p := Nat.unpair ((maxVarTable (encodeTerm (.var n))).length / 2)
            max ((maxVarTable (encodeTerm (.var n))).getD p.1 0)
              ((maxVarTable (encodeTerm (.var n))).getD p.2 0) := by
        simp [hlen]
      rw [hget, hlen]
      simp [encodeTerm, maxVar]
  | .ap a b, m, hm => by
      rw [maxVarTable_getD_mono (encodeTerm (.ap a b)) m hm]
      rw [maxVarTable, Function.iterate_succ_apply', ← maxVarTable, maxVarStep]
      have hlen : (maxVarTable (encodeTerm (.ap a b))).length = encodeTerm (.ap a b) :=
        maxVarTable_length _
      have hget : (maxVarTable (encodeTerm (.ap a b)) ++
          [if (maxVarTable (encodeTerm (.ap a b))).length % 2 = 0 then
              (maxVarTable (encodeTerm (.ap a b))).length / 2 + 1
            else
              let p := Nat.unpair ((maxVarTable (encodeTerm (.ap a b))).length / 2)
              max ((maxVarTable (encodeTerm (.ap a b))).getD p.1 0)
                ((maxVarTable (encodeTerm (.ap a b))).getD p.2 0)]).getD (encodeTerm (.ap a b)) 0 =
          if (maxVarTable (encodeTerm (.ap a b))).length % 2 = 0 then
            (maxVarTable (encodeTerm (.ap a b))).length / 2 + 1
          else
            let p := Nat.unpair ((maxVarTable (encodeTerm (.ap a b))).length / 2)
            max ((maxVarTable (encodeTerm (.ap a b))).getD p.1 0)
              ((maxVarTable (encodeTerm (.ap a b))).getD p.2 0) := by
        simp [hlen]
      rw [hget, hlen]
      have hodd : ¬ (encodeTerm (.ap a b)) % 2 = 0 := by simp [encodeTerm]
      have hdiv : (encodeTerm (.ap a b)) / 2 = Nat.pair (encodeTerm a) (encodeTerm b) := by
        simp [encodeTerm]; omega
      have ha : encodeTerm a < encodeTerm (.ap a b) := by
        have := Nat.left_le_pair (encodeTerm a) (encodeTerm b); simp [encodeTerm]; omega
      have hb : encodeTerm b < encodeTerm (.ap a b) := by
        have := Nat.right_le_pair (encodeTerm a) (encodeTerm b); simp [encodeTerm]; omega
      simp only [hodd, ↓reduceIte, hdiv, Nat.unpair_pair]
      rw [maxVarTable_getD_eq a _ ha, maxVarTable_getD_eq b _ hb]
      rfl

theorem maxVar_primrec : Primrec maxVar := by
  have hstep : Primrec maxVarStep := by
    have hk : Primrec (fun vals : List ℕ => vals.length) := Primrec.list_length
    have hcond : PrimrecPred (fun vals : List ℕ => vals.length % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0)
    have hdiv : Primrec (fun vals : List ℕ => vals.length / 2) :=
      Primrec.nat_div.comp hk (Primrec.const 2)
    have hthen : Primrec (fun vals : List ℕ => vals.length / 2 + 1) := Primrec.succ.comp hdiv
    have hunp : Primrec (fun vals : List ℕ => Nat.unpair (vals.length / 2)) :=
      Primrec.unpair.comp hdiv
    have h1 : Primrec (fun vals : List ℕ => vals.getD (Nat.unpair (vals.length / 2)).1 0) :=
      (Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp hunp)
    have h2 : Primrec (fun vals : List ℕ => vals.getD (Nat.unpair (vals.length / 2)).2 0) :=
      (Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp hunp)
    have helse : Primrec (fun vals : List ℕ =>
        max (vals.getD (Nat.unpair (vals.length / 2)).1 0)
          (vals.getD (Nat.unpair (vals.length / 2)).2 0)) :=
      Primrec.nat_max.comp h1 h2
    have hv := Primrec.ite hcond hthen helse
    exact Primrec.list_append.comp Primrec.id (Primrec.list_cons.comp hv (Primrec.const []))
  have henc : Primrec (fun t : MagmaTerm => encodeTerm t) := Primrec.encode
  have htab : Primrec (fun t : MagmaTerm => maxVarTable (encodeTerm t + 1)) :=
    Primrec.nat_iterate (Primrec.succ.comp henc) (Primrec.const []) (hstep.comp Primrec.snd)
  exact ((Primrec.list_getD 0).comp htab henc).of_eq fun t =>
    maxVarTable_getD_eq t (encodeTerm t + 1) (Nat.lt_succ_self _)

/-! ## 2. Finite separation is recursively enumerable -/

/-- Strict upper bound on all variable indices occurring in any equation of `E`. -/
def varBoundE : List (MagmaTerm × MagmaTerm) → ℕ
  | [] => 0
  | r :: rest => max (max (maxVar r.1) (maxVar r.2)) (varBoundE rest)

private theorem occurs_lt_maxVar' : ∀ (t : MagmaTerm) (i : ℕ), t.occurs i = true → i < maxVar t
  | .var n, i, h => by
      have : n = i := by simpa [MagmaTerm.occurs] using h
      subst this; exact Nat.lt_succ_self n
  | .ap a b, i, h => by
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Nat.lt_of_lt_of_le (occurs_lt_maxVar' a i h) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (occurs_lt_maxVar' b i h) (Nat.le_max_right _ _)

theorem mem_E_occurs_lt : ∀ (E : List (MagmaTerm × MagmaTerm)) (r : MagmaTerm × MagmaTerm), r ∈ E →
    ∀ i, (r.1.occurs i = true → i < varBoundE E) ∧ (r.2.occurs i = true → i < varBoundE E)
  | [], _, hr, _ => absurd hr List.not_mem_nil
  | r' :: rest, r, hr, i => by
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · exact Nat.lt_of_lt_of_le (occurs_lt_maxVar' r.1 i h)
            (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        · exact Nat.lt_of_lt_of_le (occurs_lt_maxVar' r.2 i h)
            (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      · have ih := mem_E_occurs_lt rest r hr i
        exact ⟨fun h => Nat.lt_of_lt_of_le (ih.1 h) (Nat.le_max_right _ _),
          fun h => Nat.lt_of_lt_of_le (ih.2 h) (Nat.le_max_right _ _)⟩

/-- Checks all tables of a given size, for a finite list of laws `E` and a pair `(s, t)`. -/
def checkAny (E : List (MagmaTerm × MagmaTerm)) (x : (MagmaTerm × MagmaTerm) × ℕ) : Bool :=
  let s := x.1.1
  let t := x.1.2
  let N := x.2 + 1
  let K := max (maxVar s) (maxVar t)
  (tablesN N).any fun T =>
    (allOver (List.range N) (varBoundE E)).all (fun γl => allPairs T γl E) &&
    (allOver (List.range N) K).any (fun γq => evalT T γq s != evalT T γq t)

private theorem asgOf_allOver_getD {K n : ℕ} {γl : List ℕ}
    (h : γl ∈ allOver (List.range (n + 1)) K) (i : ℕ) :
    γl.getD i 0 = (asgOf n γl i).val := by
  simp only [asgOf]
  symm
  apply Nat.mod_eq_of_lt
  obtain ⟨-, hents⟩ := (mem_allOver _ _ _).mp h
  by_cases hi : i < γl.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.mem_range.mp (hents _ (List.getElem_mem hi))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

def asgOfFn (K : ℕ) {N : ℕ} (γ : ℕ → Fin N) : List ℕ :=
  List.ofFn fun i : Fin K => (γ i).val

private theorem asgOfFn_mem (K : ℕ) {N : ℕ} (γ : ℕ → Fin N) :
    asgOfFn K γ ∈ allOver (List.range N) K := by
  refine (mem_allOver _ _ _).mpr ⟨by simp [asgOfFn], ?_⟩
  intro a ha
  simp only [asgOfFn, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact List.mem_range.mpr (γ i).2

private theorem asgOfFn_getD (K : ℕ) {N : ℕ} (γ : ℕ → Fin N) (i : ℕ) (hi : i < K) :
    (asgOfFn K γ).getD i 0 = (γ i).val := by
  simp only [asgOfFn]
  rw [getD_ofFn _ _ _ hi]

theorem checkAny_iff (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) (n : ℕ) :
    checkAny E ((s, t), n) = true ↔ FinSepWithin E s t n := by
  simp only [checkAny, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, allPairs, beq_iff_eq,
    bne_iff_ne]
  constructor
  · rintro ⟨T, hT, hMod, γq, hγq, hne⟩
    refine ⟨opOf n T, ?_, asgOf n γq, ?_⟩
    · intro r hr γ
      have h1 := hMod (asgOfFn (varBoundE E) γ) (asgOfFn_mem (varBoundE E) γ) r hr
      have hl := evalT_eq (opOf n T) T (opOf_lookup hT) γ (asgOfFn (varBoundE E) γ) r.1
        (fun i hi => asgOfFn_getD _ γ i ((mem_E_occurs_lt E r hr i).1 hi))
      have hr' := evalT_eq (opOf n T) T (opOf_lookup hT) γ (asgOfFn (varBoundE E) γ) r.2
        (fun i hi => asgOfFn_getD _ γ i ((mem_E_occurs_lt E r hr i).2 hi))
      exact Fin.ext (by rw [← hl, ← hr', h1])
    · intro heq
      apply hne
      rw [evalT_eq (opOf n T) T (opOf_lookup hT) (asgOf n γq) γq s (fun i _ => asgOf_allOver_getD hγq i),
          evalT_eq (opOf n T) T (opOf_lookup hT) (asgOf n γq) γq t (fun i _ => asgOf_allOver_getD hγq i),
          heq]
  · rintro ⟨op, hM, γ, hne⟩
    let K := max (maxVar s) (maxVar t)
    refine ⟨tableList op, tableList_mem op, ?_, asgOfFn K γ, asgOfFn_mem K γ, ?_⟩
    · intro γl hγl r hr
      rw [evalT_eq op (tableList op) (tableList_lookup op) (asgOf n γl) γl r.1
            (fun i _ => asgOf_allOver_getD hγl i),
          evalT_eq op (tableList op) (tableList_lookup op) (asgOf n γl) γl r.2
            (fun i _ => asgOf_allOver_getD hγl i),
          hM r hr (asgOf n γl)]
    · rw [evalT_eq op (tableList op) (tableList_lookup op) γ (asgOfFn K γ) s
            (fun i hi => asgOfFn_getD K γ i (Nat.lt_of_lt_of_le (occurs_lt_maxVar' s i hi) (Nat.le_max_left _ _))),
          evalT_eq op (tableList op) (tableList_lookup op) γ (asgOfFn K γ) t
            (fun i hi => asgOfFn_getD K γ i (Nat.lt_of_lt_of_le (occurs_lt_maxVar' t i hi) (Nat.le_max_right _ _)))]
      exact fun h => hne (Fin.ext h)

theorem checkAny_primrec (E : List (MagmaTerm × MagmaTerm)) : Primrec (checkAny E) := by
  have hN : Primrec (fun x : (MagmaTerm × MagmaTerm) × ℕ => x.2 + 1) := Primrec.succ.comp Primrec.snd
  have hrows : Primrec (fun N : ℕ => rowsN N) :=
    allOver_primrec.comp Primrec.list_range Primrec.id
  have htables : Primrec (fun x : (MagmaTerm × MagmaTerm) × ℕ => tablesN (x.2 + 1)) :=
    allOver_primrec.comp (hrows.comp hN) hN
  have hassignsE : Primrec (fun x : (MagmaTerm × MagmaTerm) × ℕ => allOver (List.range (x.2 + 1)) (varBoundE E)) :=
    allOver_primrec.comp (Primrec.list_range.comp hN) (Primrec.const (varBoundE E))
  have hK : Primrec (fun x : (MagmaTerm × MagmaTerm) × ℕ => max (maxVar x.1.1) (maxVar x.1.2)) :=
    Primrec.nat_max.comp (maxVar_primrec.comp (Primrec.fst.comp Primrec.fst))
      (maxVar_primrec.comp (Primrec.snd.comp Primrec.fst))
  have hassignsQ : Primrec (fun x : (MagmaTerm × MagmaTerm) × ℕ =>
      allOver (List.range (x.2 + 1)) (max (maxVar x.1.1) (maxVar x.1.2))) :=
    allOver_primrec.comp (Primrec.list_range.comp hN) hK
  have hlaws : Primrec₂ (fun (x : (MagmaTerm × MagmaTerm) × ℕ) (T : List (List ℕ)) =>
      (allOver (List.range (x.2 + 1)) (varBoundE E)).all (fun γl => allPairs T γl E)) :=
    Primrec.list_all (hassignsE.comp Primrec.fst)
      ((allPairs_primrec E).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hq : Primrec₂ (fun (xT : ((MagmaTerm × MagmaTerm) × ℕ) × List (List ℕ)) (γq : List ℕ) =>
      evalT xT.2 γq xT.1.1.1 != evalT xT.2 γq xT.1.1.2) := by
    have hT : Primrec (fun z : (((MagmaTerm × MagmaTerm) × ℕ) × List (List ℕ)) × List ℕ => z.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hs : Primrec (fun z : (((MagmaTerm × MagmaTerm) × ℕ) × List (List ℕ)) × List ℕ => z.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have ht : Primrec (fun z : (((MagmaTerm × MagmaTerm) × ℕ) × List (List ℕ)) × List ℕ => z.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hes : Primrec (fun z : (((MagmaTerm × MagmaTerm) × ℕ) × List (List ℕ)) × List ℕ =>
        evalT z.1.2 z.2 z.1.1.1.1) :=
      evalT_var_primrec.comp (Primrec.pair (Primrec.pair hT Primrec.snd) hs)
    have het : Primrec (fun z : (((MagmaTerm × MagmaTerm) × ℕ) × List (List ℕ)) × List ℕ =>
        evalT z.1.2 z.2 z.1.1.1.2) :=
      evalT_var_primrec.comp (Primrec.pair (Primrec.pair hT Primrec.snd) ht)
    exact Primrec.not.comp (Primrec.beq.comp hes het)
  have hinner : Primrec₂ (fun (x : (MagmaTerm × MagmaTerm) × ℕ) (T : List (List ℕ)) =>
      (allOver (List.range (x.2 + 1)) (varBoundE E)).all (fun γl => allPairs T γl E) &&
      (allOver (List.range (x.2 + 1)) (max (maxVar x.1.1) (maxVar x.1.2))).any
        (fun γq => evalT T γq x.1.1 != evalT T γq x.1.2)) :=
    Primrec.and.comp hlaws (Primrec.list_any (hassignsQ.comp Primrec.fst) hq)
  exact Primrec.list_any htables hinner

/-- Helper: `∃ c : β, check x c = true` is `REPred` for any `Primcodable α, β` and `Primrec` checker. -/
theorem re_of_primrec_witness {α β : Type} [Primcodable α] [Primcodable β]
    {P : α → Prop} (check : α → β → Bool) (hcheck : Primrec₂ check)
    (hiff : ∀ a, P a ↔ ∃ b : β, check a b = true) : REPred P := by
  let f : α → ℕ → Bool := fun a n =>
    match Encodable.decode (α := β) n with
    | some b => check a b
    | none => false
  have hf : Primrec₂ f := by
    have hdec : Primrec (fun p : α × ℕ => Encodable.decode (α := β) p.2) :=
      Primrec.decode.comp Primrec.snd
    have hsome : Primrec₂ (fun (p : α × ℕ) (b : β) => check p.1 b) :=
      hcheck.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    exact (Primrec.option_casesOn hdec (Primrec.const false) hsome).of_eq fun p => by
      dsimp only [f]; cases Encodable.decode (α := β) p.2 <;> rfl
  let p : α → ℕ →. Bool := fun a n => Part.some (f a n)
  have hp : Partrec₂ p := hf.to_comp.partrec
  have hre := Partrec.dom_re (Partrec.rfind hp)
  have heq : (fun a => (Nat.rfind (p a)).Dom) = P := by
    funext a
    apply propext
    rw [Nat.rfind_dom, hiff]
    constructor
    · rintro ⟨n, hn, -⟩
      have hfn : f a n = true := (Part.mem_some_iff.mp hn).symm
      simp only [f] at hfn
      cases hd : Encodable.decode (α := β) n with
      | none => simp [hd] at hfn
      | some b => rw [hd] at hfn; exact ⟨b, hfn⟩
    · rintro ⟨b, hb⟩
      refine ⟨Encodable.encode b, ?_, fun _ => trivial⟩
      apply Part.mem_some_iff.mpr
      simp [f, Encodable.encodek, hb]
  rwa [heq] at hre

/-- For every finite list `E` of laws, finite separation of pairs of terms is recursively
enumerable. -/
theorem finSepM_allPairs_re (E : List (MagmaTerm × MagmaTerm)) :
    REPred (fun p : MagmaTerm × MagmaTerm => FinSepM E p.1 p.2) :=
  re_of_primrec_witness (fun p n => checkAny E (p, n)) (checkAny_primrec E)
    (fun p => by rw [finSepM_iff_within]; exact exists_congr fun n => (checkAny_iff E p.1 p.2 n).symm)

/-! ## 3. Derivability is recursively enumerable -/

/-- Check whether `t` is a compound application `ap a b`. -/
def isAp (t : MagmaTerm) : Bool := encodeTerm t % 2 == 1

def leftChild : MagmaTerm → MagmaTerm
  | .var _ => .var 0
  | .ap a _ => a

def rightChild : MagmaTerm → MagmaTerm
  | .var _ => .var 0
  | .ap _ b => b

theorem isAp_primrec : Primrec isAp :=
  Primrec.beq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)

theorem leftChild_primrec : Primrec leftChild := by
  rw [← Primrec.encode_iff]
  show Primrec (fun t : MagmaTerm => encodeTerm (leftChild t))
  have heq : (fun t : MagmaTerm => encodeTerm (leftChild t)) =
      fun t => if encodeTerm t % 2 = 0 then 0 else (Nat.unpair (encodeTerm t / 2)).1 := by
    funext t
    cases t with
    | var n => simp [leftChild, encodeTerm]
    | ap a b =>
        have hdiv : (2 * Nat.pair (encodeTerm a) (encodeTerm b) + 1) / 2 = Nat.pair (encodeTerm a) (encodeTerm b) := by omega
        simp [leftChild, encodeTerm, hdiv]
  rw [heq]
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))))

theorem rightChild_primrec : Primrec rightChild := by
  rw [← Primrec.encode_iff]
  show Primrec (fun t : MagmaTerm => encodeTerm (rightChild t))
  have heq : (fun t : MagmaTerm => encodeTerm (rightChild t)) =
      fun t => if encodeTerm t % 2 = 0 then 0 else (Nat.unpair (encodeTerm t / 2)).2 := by
    funext t
    cases t with
    | var n => simp [rightChild, encodeTerm]
    | ap a b =>
        have hdiv : (2 * Nat.pair (encodeTerm a) (encodeTerm b) + 1) / 2 = Nat.pair (encodeTerm a) (encodeTerm b) := by omega
        simp [rightChild, encodeTerm, hdiv]
  rw [heq]
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))))

/-- Apply a finite list substitution `σ : List MagmaTerm` to a fixed term `r`. -/
def substL (σ : List MagmaTerm) : MagmaTerm → MagmaTerm
  | .var i => σ.getD i (.var i)
  | .ap a b => .ap (substL σ a) (substL σ b)

theorem substL_eq_subst (σ : List MagmaTerm) : ∀ r : MagmaTerm, substL σ r = r.subst (fun i => σ.getD i (.var i))
  | .var _ => rfl
  | .ap a b => by simp only [substL, MagmaTerm.subst, substL_eq_subst σ a, substL_eq_subst σ b]

theorem substL_ofFn (σ : ℕ → MagmaTerm) (B : ℕ) :
    ∀ r : MagmaTerm, (∀ i, r.occurs i = true → i < B) →
      substL (List.ofFn fun i : Fin B => σ i) r = r.subst σ
  | .var n, h => by
      have hn : n < B := h n (by simp [MagmaTerm.occurs])
      simp only [substL, MagmaTerm.subst]
      exact getD_ofFn _ _ _ hn
  | .ap a b, h => by
      simp only [substL, MagmaTerm.subst]
      rw [substL_ofFn σ B a (fun i hi => h i (by simp [MagmaTerm.occurs, hi])),
          substL_ofFn σ B b (fun i hi => h i (by simp [MagmaTerm.occurs, hi]))]

theorem substL_primrec : ∀ r : MagmaTerm, Primrec (fun σ : List MagmaTerm => substL σ r)
  | .var i => (Primrec.list_getD (MagmaTerm.var i)).comp Primrec.id (Primrec.const i)
  | .ap a b => primrec_term_ap.comp (substL_primrec a) (substL_primrec b)

/-- Check whether one proof step `(s, t, σ)` is justified from `E` and previously proved pairs `prev`. -/
def derStepOk (E : List (MagmaTerm × MagmaTerm)) (prev : List (MagmaTerm × MagmaTerm)) (step : (MagmaTerm × MagmaTerm) × List MagmaTerm) : Bool :=
  let s := step.1.1
  let t := step.1.2
  let σ := step.2
  (s == t) ||
  E.any (fun r => substL σ r.1 == s && substL σ r.2 == t) ||
  prev.any (fun p => p.1 == t && p.2 == s) ||
  prev.any (fun p1 => p1.1 == s && prev.any (fun p2 => p2.1 == p1.2 && p2.2 == t)) ||
  (isAp s && isAp t &&
    prev.any (fun p => p.1 == leftChild s && p.2 == leftChild t) &&
    prev.any (fun p => p.1 == rightChild s && p.2 == rightChild t))

def checkDerAcc (E : List (MagmaTerm × MagmaTerm)) (pf : List ((MagmaTerm × MagmaTerm) × List MagmaTerm)) : Bool × List (MagmaTerm × MagmaTerm) :=
  pf.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2)) (true, [])

/-- Check whether `pf` is a valid Birkhoff proof chain deriving `q.1 ≈ q.2` from `E`. -/
def checkDer (E : List (MagmaTerm × MagmaTerm)) (q : MagmaTerm × MagmaTerm) (pf : List ((MagmaTerm × MagmaTerm) × List MagmaTerm)) : Bool :=
  let res := checkDerAcc E pf
  res.1 && res.2.any (fun p => p.1 == q.1 && p.2 == q.2)

private theorem derStepOk_mono {E : List (MagmaTerm × MagmaTerm)} {prev₁ prev₂ : List (MagmaTerm × MagmaTerm)}
    (hsub : ∀ p ∈ prev₁, p ∈ prev₂) (step : (MagmaTerm × MagmaTerm) × List MagmaTerm)
    (hok : derStepOk E prev₁ step = true) : derStepOk E prev₂ step = true := by
  simp only [derStepOk, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hok ⊢
  rcases hok with (((h | h) | ⟨p, hp, h1, h2⟩) | ⟨p1, hp1, h1, p2, hp2, h2, h3⟩) |
    ⟨⟨⟨ha, hb⟩, p1, hp1, h1⟩, p2, hp2, h2⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr ⟨p, hsub p hp, h1, h2⟩))
  · exact Or.inl (Or.inr ⟨p1, hsub p1 hp1, h1, p2, hsub p2 hp2, h2, h3⟩)
  · exact Or.inr ⟨⟨⟨ha, hb⟩, p1, hsub p1 hp1, h1⟩, p2, hsub p2 hp2, h2⟩

private theorem derStepOk_sound {E : List (MagmaTerm × MagmaTerm)} {prev : List (MagmaTerm × MagmaTerm)}
    (hprev : ∀ p ∈ prev, Derives E p.1 p.2) (step : (MagmaTerm × MagmaTerm) × List MagmaTerm)
    (hok : derStepOk E prev step = true) : Derives E step.1.1 step.1.2 := by
  rcases step with ⟨⟨s, t⟩, σ⟩
  simp only [derStepOk, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hok
  rcases hok with (((rfl | ⟨r, hr, h1, h2⟩) | ⟨p, hp, h1, h2⟩) | ⟨p1, hp1, h1, p2, hp2, h2, h3⟩) |
    ⟨⟨⟨hs, ht⟩, p1, hp1, h1, h2⟩, p2, hp2, h3, h4⟩
  · exact Derives.refl _
  · rw [← h1, ← h2, substL_eq_subst, substL_eq_subst]
    exact Derives.ax hr _
  · have := hprev p hp; rw [h1, h2] at this; exact Derives.symm this
  · have d1 := hprev p1 hp1; have d2 := hprev p2 hp2
    rw [h1] at d1; rw [h2, h3] at d2; exact Derives.trans d1 d2
  · cases s with
    | var n => simp [isAp, encodeTerm] at hs
    | ap a b =>
        cases t with
        | var m => simp [isAp, encodeTerm] at ht
        | ap a' b' =>
            have d1 := hprev p1 hp1; have d2 := hprev p2 hp2
            simp only [leftChild, rightChild] at h1 h2 h3 h4
            rw [h1, h2] at d1; rw [h3, h4] at d2
            exact Derives.cong d1 d2

private theorem checkDerAcc_sound (E : List (MagmaTerm × MagmaTerm)) :
    ∀ (pf : List ((MagmaTerm × MagmaTerm) × List MagmaTerm)) (initOk : Bool) (initPrev : List (MagmaTerm × MagmaTerm)),
      (initOk = true → ∀ p ∈ initPrev, Derives E p.1 p.2) →
      let res := pf.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2)) (initOk, initPrev)
      res.1 = true → ∀ p ∈ res.2, Derives E p.1 p.2
  | [], _, _, hinit, hok, p, hp => hinit hok p hp
  | step :: rest, initOk, initPrev, hinit, hok, p, hp => by
      simp only [List.foldl_cons] at hok hp
      apply checkDerAcc_sound E rest (initOk && derStepOk E initPrev step) (step.1 :: initPrev) _ hok p hp
      intro hboth q hq
      simp only [Bool.and_eq_true] at hboth
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact derStepOk_sound (hinit hboth.1) step hboth.2
      · exact hinit hboth.1 q hq

private theorem checkDerAcc_extend (E : List (MagmaTerm × MagmaTerm)) :
    ∀ (pf : List ((MagmaTerm × MagmaTerm) × List MagmaTerm)) (prev₁ prev₂ : List (MagmaTerm × MagmaTerm)),
      (∀ p ∈ prev₁, p ∈ prev₂) →
      (pf.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2)) (true, prev₁)).1 = true →
      (pf.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2)) (true, prev₂)).1 = true ∧
      ∀ p ∈ (pf.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2)) (true, prev₁)).2,
        p ∈ (pf.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2)) (true, prev₂)).2
  | [], prev₁, prev₂, hsub, _ => ⟨rfl, hsub⟩
  | step :: rest, prev₁, prev₂, hsub, hok => by
      simp only [List.foldl_cons, Bool.true_and] at hok ⊢
      have h1 : derStepOk E prev₁ step = true := by
        cases h : derStepOk E prev₁ step
        · rw [h] at hok
          have hfalse : ∀ (l : List ((MagmaTerm × MagmaTerm) × List MagmaTerm)) (acc : List (MagmaTerm × MagmaTerm)),
              (l.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2)) (false, acc)).1 = false := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons _ _ ih => intro _; simp only [List.foldl_cons, Bool.false_and]; exact ih _
          rw [hfalse] at hok; exact absurd hok (by decide)
        · rfl
      have h2 : derStepOk E prev₂ step = true := derStepOk_mono hsub step h1
      rw [h1] at hok ⊢
      rw [h2]
      exact checkDerAcc_extend E rest (step.1 :: prev₁) (step.1 :: prev₂)
        (fun p hp => by
          simp only [List.mem_cons] at hp ⊢
          rcases hp with rfl | hp
          · exact Or.inl rfl
          · exact Or.inr (hsub p hp)) hok

private theorem checkDerAcc_mem_init (E : List (MagmaTerm × MagmaTerm)) :
    ∀ (pf : List ((MagmaTerm × MagmaTerm) × List MagmaTerm)) (b : Bool) (prev : List (MagmaTerm × MagmaTerm)) (p : MagmaTerm × MagmaTerm),
      p ∈ prev → p ∈ (pf.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2)) (b, prev)).2
  | [], _, _, _, hp => hp
  | step :: rest, b, prev, p, hp => by
      simp only [List.foldl_cons]
      exact checkDerAcc_mem_init E rest _ (step.1 :: prev) p (List.mem_cons_of_mem _ hp)

private theorem derives_exists_chain {E : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : Derives E s t) :
    ∃ pf : List ((MagmaTerm × MagmaTerm) × List MagmaTerm),
      (checkDerAcc E pf).1 = true ∧ (s, t) ∈ (checkDerAcc E pf).2 := by
  induction h with
  | ax hr σ =>
      rename_i r
      let B := max (maxVar r.1) (maxVar r.2)
      let σl : List MagmaTerm := List.ofFn fun i : Fin B => σ i
      refine ⟨[((r.1.subst σ, r.2.subst σ), σl)], ?_, by simp [checkDerAcc]⟩
      simp only [checkDerAcc, List.foldl_cons, List.foldl_nil, Bool.true_and, derStepOk,
        Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, ?_, ?_⟩)))
      · exact substL_ofFn σ B r.1 (fun i hi => Nat.lt_of_lt_of_le (occurs_lt_maxVar' r.1 i hi) (Nat.le_max_left _ _))
      · exact substL_ofFn σ B r.2 (fun i hi => Nat.lt_of_lt_of_le (occurs_lt_maxVar' r.2 i hi) (Nat.le_max_right _ _))
  | refl t =>
      refine ⟨[((t, t), [])], ?_, by simp [checkDerAcc]⟩
      simp [checkDerAcc, derStepOk]
  | symm _ ih =>
      rename_i a b _
      obtain ⟨pf, hok, hmem⟩ := ih
      refine ⟨pf ++ [((b, a), [])], ?_, ?_⟩
      · simp only [checkDerAcc, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.and_eq_true]
        refine ⟨hok, ?_⟩
        simp only [derStepOk, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
        exact Or.inl (Or.inl (Or.inr ⟨(a, b), hmem, rfl, rfl⟩))
      · simp [checkDerAcc, List.foldl_append]
  | trans _ _ ih1 ih2 =>
      rename_i a b c _ _
      obtain ⟨pf1, hok1, hmem1⟩ := ih1
      obtain ⟨pf2, hok2, hmem2⟩ := ih2
      have hpf1 : checkDerAcc E pf1 = (true, (checkDerAcc E pf1).2) := Prod.ext hok1 rfl
      have hext := checkDerAcc_extend E pf2 [] (checkDerAcc E pf1).2 (fun _ hp => absurd hp List.not_mem_nil) hok2
      refine ⟨pf1 ++ pf2 ++ [((a, c), [])], ?_, ?_⟩
      · simp only [checkDerAcc, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.and_eq_true]
        have hok12 : (pf2.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2))
            (checkDerAcc E pf1)).1 = true := by
          rw [hpf1]; exact hext.1
        refine ⟨hok12, ?_⟩
        simp only [derStepOk, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
        have hm1 : (a, b) ∈ (pf2.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2))
            (checkDerAcc E pf1)).2 := checkDerAcc_mem_init E pf2 _ _ _ hmem1
        have hm2 : (b, c) ∈ (pf2.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2))
            (checkDerAcc E pf1)).2 := by
          rw [hpf1]; exact hext.2 (b, c) hmem2
        exact Or.inl (Or.inr ⟨(a, b), hm1, rfl, (b, c), hm2, rfl, rfl⟩)
      · simp [checkDerAcc, List.foldl_append]
  | cong _ _ ih1 ih2 =>
      rename_i a a' b b' _ _
      obtain ⟨pf1, hok1, hmem1⟩ := ih1
      obtain ⟨pf2, hok2, hmem2⟩ := ih2
      have hpf1 : checkDerAcc E pf1 = (true, (checkDerAcc E pf1).2) := Prod.ext hok1 rfl
      have hext := checkDerAcc_extend E pf2 [] (checkDerAcc E pf1).2 (fun _ hp => absurd hp List.not_mem_nil) hok2
      refine ⟨pf1 ++ pf2 ++ [((.ap a b, .ap a' b'), [])], ?_, ?_⟩
      · simp only [checkDerAcc, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.and_eq_true]
        have hok12 : (pf2.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2))
            (checkDerAcc E pf1)).1 = true := by
          rw [hpf1]; exact hext.1
        refine ⟨hok12, ?_⟩
        simp only [derStepOk, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
        have hm1 : (a, a') ∈ (pf2.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2))
            (checkDerAcc E pf1)).2 := checkDerAcc_mem_init E pf2 _ _ _ hmem1
        have hm2 : (b, b') ∈ (pf2.foldl (fun acc step => (acc.1 && derStepOk E acc.2 step, step.1 :: acc.2))
            (checkDerAcc E pf1)).2 := by
          rw [hpf1]; exact hext.2 (b, b') hmem2
        refine Or.inr ⟨⟨⟨?_, ?_⟩, (a, a'), hm1, rfl, rfl⟩, (b, b'), hm2, rfl, rfl⟩
        · simp [isAp, encodeTerm]
        · simp [isAp, encodeTerm]
      · simp [checkDerAcc, List.foldl_append]

theorem derives_iff_exists_checkDer (E : List (MagmaTerm × MagmaTerm)) (q : MagmaTerm × MagmaTerm) :
    Derives E q.1 q.2 ↔ ∃ pf : List ((MagmaTerm × MagmaTerm) × List MagmaTerm), checkDer E q pf = true := by
  constructor
  · intro h
    obtain ⟨pf, hok, hmem⟩ := derives_exists_chain h
    refine ⟨pf, ?_⟩
    simp only [checkDer, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    exact ⟨hok, q, hmem, rfl, rfl⟩
  · rintro ⟨pf, hck⟩
    simp only [checkDer, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hck
    obtain ⟨hok, p, hp, h1, h2⟩ := hck
    have hd := checkDerAcc_sound E pf true [] (fun _ _ h => absurd h List.not_mem_nil) hok p hp
    rwa [h1, h2] at hd

private theorem anySubstE_primrec :
    ∀ E : List (MagmaTerm × MagmaTerm), Primrec (fun x : (MagmaTerm × MagmaTerm) × List MagmaTerm =>
      E.any (fun r => substL x.2 r.1 == x.1.1 && substL x.2 r.2 == x.1.2))
  | [] => Primrec.const false
  | r :: rest => by
      have h1 : Primrec (fun x : (MagmaTerm × MagmaTerm) × List MagmaTerm =>
          substL x.2 r.1 == x.1.1 && substL x.2 r.2 == x.1.2) :=
        Primrec.and.comp
          (Primrec.beq.comp ((substL_primrec r.1).comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
          (Primrec.beq.comp ((substL_primrec r.2).comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      exact (Primrec.or.comp h1 (anySubstE_primrec rest)).of_eq fun x => by simp

theorem derStepOk_primrec (E : List (MagmaTerm × MagmaTerm)) :
    Primrec₂ (derStepOk E) := by
  change Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) => derStepOk E z.1 z.2)
  have hprev : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) => z.1) := Primrec.fst
  have hs : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) => z.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have ht : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) => z.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hrefl : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) => z.2.1.1 == z.2.1.2) :=
    Primrec.beq.comp hs ht
  have hax : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) =>
      E.any (fun r => substL z.2.2 r.1 == z.2.1.1 && substL z.2.2 r.2 == z.2.1.2)) :=
    (anySubstE_primrec E).comp Primrec.snd
  have hsymm : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) =>
      z.1.any (fun p => p.1 == z.2.1.2 && p.2 == z.2.1.1)) :=
    Primrec.list_any hprev
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (ht.comp Primrec.fst))
        (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (hs.comp Primrec.fst)))
  have htrans : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) =>
      z.1.any (fun p1 => p1.1 == z.2.1.1 && z.1.any (fun p2 => p2.1 == p1.2 && p2.2 == z.2.1.2))) :=
    Primrec.list_any hprev
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (hs.comp Primrec.fst))
        (Primrec.list_any (hprev.comp Primrec.fst)
          (Primrec.and.comp
            (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (ht.comp (Primrec.fst.comp Primrec.fst))))))
  have hcongL : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) =>
      z.1.any (fun p => p.1 == leftChild z.2.1.1 && p.2 == leftChild z.2.1.2)) :=
    Primrec.list_any hprev
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (leftChild_primrec.comp (hs.comp Primrec.fst)))
        (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (leftChild_primrec.comp (ht.comp Primrec.fst))))
  have hcongR : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) =>
      z.1.any (fun p => p.1 == rightChild z.2.1.1 && p.2 == rightChild z.2.1.2)) :=
    Primrec.list_any hprev
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (rightChild_primrec.comp (hs.comp Primrec.fst)))
        (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (rightChild_primrec.comp (ht.comp Primrec.fst))))
  have hcong : Primrec (fun z : List (MagmaTerm × MagmaTerm) × ((MagmaTerm × MagmaTerm) × List MagmaTerm) =>
      isAp z.2.1.1 && isAp z.2.1.2 &&
      z.1.any (fun p => p.1 == leftChild z.2.1.1 && p.2 == leftChild z.2.1.2) &&
      z.1.any (fun p => p.1 == rightChild z.2.1.1 && p.2 == rightChild z.2.1.2)) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp (isAp_primrec.comp hs) (isAp_primrec.comp ht))
        hcongL)
      hcongR
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp hrefl hax) hsymm) htrans) hcong

theorem checkDer_primrec (E : List (MagmaTerm × MagmaTerm)) : Primrec₂ (checkDer E) := by
  have hfoldStep : Primrec₂ (fun (_ : List ((MagmaTerm × MagmaTerm) × List MagmaTerm))
      (p : (Bool × List (MagmaTerm × MagmaTerm)) × ((MagmaTerm × MagmaTerm) × List MagmaTerm)) =>
      (p.1.1 && derStepOk E p.1.2 p.2, p.2.1 :: p.1.2)) :=
    Primrec.pair
      (Primrec.and.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        ((derStepOk_primrec E).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have hfold : Primrec (checkDerAcc E) :=
    Primrec.list_foldl Primrec.id (Primrec.const (true, ([] : List (MagmaTerm × MagmaTerm)))) hfoldStep
  have hres : Primrec (fun x : (MagmaTerm × MagmaTerm) × List ((MagmaTerm × MagmaTerm) × List MagmaTerm) => checkDerAcc E x.2) :=
    hfold.comp Primrec.snd
  exact Primrec.and.comp (Primrec.fst.comp hres)
    (Primrec.list_any (Primrec.snd.comp hres)
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))

/-- For every finite list `E` of laws, derivability is recursively enumerable. -/
theorem derives_allPairs_re (E : List (MagmaTerm × MagmaTerm)) :
    REPred (fun p : MagmaTerm × MagmaTerm => Derives E p.1 p.2) :=
  re_of_primrec_witness (checkDer E) (checkDer_primrec E) (derives_iff_exists_checkDer E)

/-! ## 4. Finite separation and derivability together -/

/-- If finite separation is the complement of derivability, that is, if every finitely generated
free algebra of `E` is residually finite, then both are computable. -/
theorem computable_of_finSepM_iff_not_derives (E : List (MagmaTerm × MagmaTerm))
    (hRF : ∀ s t : MagmaTerm, FinSepM E s t ↔ ¬ Derives E s t) :
    ComputablePred (fun p : MagmaTerm × MagmaTerm => Derives E p.1 p.2) ∧
    ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM E p.1 p.2) := by
  have hDerRE : REPred (fun p : MagmaTerm × MagmaTerm => Derives E p.1 p.2) := derives_allPairs_re E
  have hFinRE : REPred (fun p : MagmaTerm × MagmaTerm => FinSepM E p.1 p.2) := finSepM_allPairs_re E
  have hEq1 : (fun p : MagmaTerm × MagmaTerm => ¬ Derives E p.1 p.2) = (fun p : MagmaTerm × MagmaTerm => FinSepM E p.1 p.2) :=
    funext fun p => propext (hRF p.1 p.2).symm
  have hEq2 : (fun p : MagmaTerm × MagmaTerm => ¬ FinSepM E p.1 p.2) = (fun p : MagmaTerm × MagmaTerm => Derives E p.1 p.2) :=
    funext fun p => propext (by rw [hRF p.1 p.2, Classical.not_not])
  classical
  refine ⟨ComputablePred.computable_iff_re_compl_re.mpr ⟨hDerRE, by rwa [hEq1]⟩,
    ComputablePred.computable_iff_re_compl_re.mpr ⟨hFinRE, by rwa [hEq2]⟩⟩

/-- If derivability or finite separation is not computable for `E`, some pair is separated in the
free algebra but identified in every finite model. -/
theorem exists_pair_not_derives_not_finSepM (E : List (MagmaTerm × MagmaTerm))
    (hnot : ¬ ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM E p.1 p.2) ∨
            ¬ ComputablePred (fun p : MagmaTerm × MagmaTerm => Derives E p.1 p.2)) :
    ∃ s t : MagmaTerm, ¬ Derives E s t ∧ ¬ FinSepM E s t := by
  by_contra hall
  push Not at hall
  have hRF : ∀ s t : MagmaTerm, FinSepM E s t ↔ ¬ Derives E s t := fun s t =>
    ⟨fun hfin hder => by
        obtain ⟨M, _, op, hM, γ, hne⟩ := hfin
        exact hne (sound hder op hM γ),
     fun hnder => hall s t hnder⟩
  have ⟨hD, hF⟩ := computable_of_finSepM_iff_not_derives E hRF
  rcases hnot with h | h
  · exact h hF
  · exact h hD

/-- If finite separation is the complement of derivability, every pair has a finite table
(`checkAny E ((s, t), n) = true`) or a derivation (`checkDer E (s, t) pf = true`) as a certificate,
and never both. -/
theorem table_or_derivation_of_finSepM_iff_not_derives (E : List (MagmaTerm × MagmaTerm))
    (hRF : ∀ s t : MagmaTerm, FinSepM E s t ↔ ¬ Derives E s t) (s t : MagmaTerm) :
    ((∃ n, checkAny E ((s, t), n) = true) ∨ (∃ pf, checkDer E (s, t) pf = true)) ∧
    ¬ ((∃ n, checkAny E ((s, t), n) = true) ∧ (∃ pf, checkDer E (s, t) pf = true)) := by
  have hfin : (∃ n, checkAny E ((s, t), n) = true) ↔ FinSepM E s t := by
    rw [finSepM_iff_within]; exact exists_congr fun n => checkAny_iff E s t n
  have hder : (∃ pf, checkDer E (s, t) pf = true) ↔ Derives E s t :=
    (derives_iff_exists_checkDer E (s, t)).symm
  rw [hfin, hder]
  refine ⟨?_, fun ⟨hf, hd⟩ => (hRF s t).mp hf hd⟩
  by_cases h : Derives E s t
  · exact Or.inr h
  · exact Or.inl ((hRF s t).mpr h)

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Enumeration
