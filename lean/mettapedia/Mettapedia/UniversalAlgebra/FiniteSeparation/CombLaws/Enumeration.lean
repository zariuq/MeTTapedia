module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Basics
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryConstantFree
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.EffectiveConsequences
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Tables
public import Mathlib.Computability.Primrec.List

/-!
# Comb laws: what can be enumerated

For a fixed nonempty word `w` and right-comb queries over `n` letters, with explicit primitive
recursive codings:

* `finSepComb_re`: finite separation is recursively enumerable, by checking all magma tables of each
  size.
* `word_eq_iff_eqvGen`, `wordEq_re`, `derivesComb_re`: equality of words in `G w n`, and
  derivability, are recursively enumerable.
* `computable_of_resFin`: if `G w n` is residually finite, both are decidable on these queries.
* `exists_invisible_word_of_not_computable`: if finite separation is not computable, some positive
  word is nontrivial in `G w n` and trivial in all its finite quotients.
* `generator_pow_length_eq_one`, `not_group_exponent_example`: each generator has order dividing the
  length of `w`, but the group need not have this exponent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Enumeration

open Magma Encodings.BinaryConstantFree Magma.EffectiveConsequences Magma.Tables Relation

/-! ## 1. The finite residual, and the orders of generators -/

/-- Elements trivial in every finite quotient of a group `H`. -/
def FinResidual (H : Type) [Group H] : Set H :=
  {g | ∀ (Q : Type) [Group Q] [Finite Q] (φ : H →* Q), φ g = 1}

theorem one_mem_finResidual (H : Type) [Group H] : (1 : H) ∈ FinResidual H :=
  fun _ _ _ φ => map_one φ

theorem mul_mem_finResidual {H : Type} [Group H] {a b : H}
    (ha : a ∈ FinResidual H) (hb : b ∈ FinResidual H) : a * b ∈ FinResidual H :=
  fun Q _ _ φ => by rw [map_mul, ha Q φ, hb Q φ, mul_one]

theorem inv_mem_finResidual {H : Type} [Group H] {a : H} (ha : a ∈ FinResidual H) :
    a⁻¹ ∈ FinResidual H :=
  fun Q _ _ φ => by rw [map_inv, ha Q φ, inv_one]

theorem map_mem_finResidual {H₁ H₂ : Type} [Group H₁] [Group H₂] (ψ : H₁ →* H₂) {a : H₁}
    (ha : a ∈ FinResidual H₁) : ψ a ∈ FinResidual H₂ :=
  fun Q _ _ φ => ha Q (φ.comp ψ)

theorem resFin_iff_finResidual_trivial (H : Type) [Group H] :
    ResFin H ↔ ∀ g ∈ FinResidual H, g = 1 := by
  constructor
  · intro hR g hg
    by_contra hne
    obtain ⟨Q, _, _, φ, hφ⟩ := hR g hne
    exact hφ (hg Q φ)
  · intro h g hne
    by_contra hno
    apply hne
    apply h
    intro Q _ _ φ
    by_contra hφ
    exact hno ⟨Q, inferInstance, inferInstance, φ, hφ⟩

/-- Repeated-generator substitution yields `(of j)^|w| = 1` for every generator `j`. -/
theorem generator_pow_length_eq_one {m n : ℕ} (w : List (Fin m)) (j : Fin n) :
    (PresentedGroup.of j : G w n) ^ w.length = 1 := by
  have h := word_rel (n := n) w (fun _ => j)
  simpa [List.map_const', List.prod_replicate] using h

/-- `G w n` need not have exponent `|w|`: for `w = y y` and `n = 2` the element `y₀ · y₁` of `G w
2` has `(y₀ · y₁)² ≠ 1`, since its image in `S₃` has order 3. -/
theorem not_group_exponent_example :
    ∃ g : G [(0 : Fin 1), 0] 2, g ^ ([(0 : Fin 1), 0] : List (Fin 1)).length ≠ 1 := by
  refine ⟨(PresentedGroup.of 0 : G [(0 : Fin 1), 0] 2) * PresentedGroup.of 1, ?_⟩
  intro h
  have hmap := congrArg sqHom h
  simp only [map_pow, map_mul, map_one, sqHom, PresentedGroup.toGroup.of] at hmap
  have hne : (sqGen 0 * sqGen 1) ^ 2 ≠ 1 := by decide
  exact hne hmap

/-! ## 2. Finite separation of right-comb queries is recursively enumerable -/

section FinSepRE

variable {m n : ℕ}

/-- Evaluate `query u` on a list table `T` and assignment `γl`. -/
def evalCombT (T : List (List ℕ)) (γl : List ℕ) (u : List (Fin n)) : ℕ :=
  u.foldl (fun acc i => (T.getD acc []).getD (γl.getD (i.val + 1) 0) 0) (γl.getD 0 0)

theorem evalCombT_eq_evalT (T : List (List ℕ)) (γl : List ℕ) :
    ∀ (t : MagmaTerm) (u : List (Fin n)),
      u.foldl (fun acc i => (T.getD acc []).getD (γl.getD (i.val + 1) 0) 0) (evalT T γl t) =
        evalT T γl (CombLaws.comb t (u.map yv))
  | _, [] => rfl
  | t, i :: u => by
      simp only [List.foldl_cons, List.map_cons, CombLaws.comb]
      exact evalCombT_eq_evalT T γl (.ap t (yv i)) u

theorem evalCombT_eq_evalT_query (T : List (List ℕ)) (γl : List ℕ) (u : List (Fin n)) :
    evalCombT T γl u = evalT T γl (query u) :=
  evalCombT_eq_evalT T γl (.var 0) u

theorem evalCombT_primrec :
    Primrec (fun p : (List (List ℕ) × List ℕ) × List (Fin n) => evalCombT p.1.1 p.1.2 p.2) := by
  let step : ((List (List ℕ) × List ℕ) × List (Fin n)) → (ℕ × Fin n) → ℕ :=
    fun p q => (p.1.1.getD q.1 []).getD (p.1.2.getD (q.2.val + 1) 0) 0
  have hstep : Primrec₂ step := by
    change Primrec (fun q : ((List (List ℕ) × List ℕ) × List (Fin n)) × (ℕ × Fin n) =>
      (q.1.1.1.getD q.2.1 []).getD (q.1.1.2.getD (q.2.2.val + 1) 0) 0)
    have hT : Primrec (fun q : ((List (List ℕ) × List ℕ) × List (Fin n)) × (ℕ × Fin n) => q.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hγ : Primrec (fun q : ((List (List ℕ) × List ℕ) × List (Fin n)) × (ℕ × Fin n) => q.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hacc : Primrec (fun q : ((List (List ℕ) × List ℕ) × List (Fin n)) × (ℕ × Fin n) => q.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hi : Primrec (fun q : ((List (List ℕ) × List ℕ) × List (Fin n)) × (ℕ × Fin n) =>
        q.2.2.val + 1) :=
      Primrec.succ.comp (Primrec.fin_val.comp (Primrec.snd.comp Primrec.snd))
    exact (Primrec.list_getD 0).comp
      ((Primrec.list_getD []).comp hT hacc)
      ((Primrec.list_getD 0).comp hγ hi)
  exact (Primrec.list_foldl
    (Primrec.snd : Primrec fun p : (List (List ℕ) × List ℕ) × List (Fin n) => p.2)
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
    hstep).of_eq fun _ => rfl

/-- All assignments of length `K` over `Fin N` as lists of `ℕ`. -/
def assignsK (K N : ℕ) : List (List ℕ) := allOver (List.range N) K

theorem asgOf_getD_K {K s : ℕ} {γl : List ℕ} (h : γl ∈ assignsK K (s + 1)) (i : ℕ) :
    γl.getD i 0 = (asgOf s γl i).val := by
  simp only [asgOf]
  symm
  apply Nat.mod_eq_of_lt
  obtain ⟨-, hents⟩ := (mem_allOver _ _ _).mp h
  by_cases hi : i < γl.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.mem_range.mp (hents _ (List.getElem_mem hi))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

def asgListK (K : ℕ) {N : ℕ} (γ : ℕ → Fin N) : List ℕ :=
  List.ofFn fun i : Fin K => (γ i).val

theorem asgListK_mem (K : ℕ) {N : ℕ} (γ : ℕ → Fin N) : asgListK K γ ∈ assignsK K N := by
  refine (mem_allOver _ _ _).mpr ⟨by simp [asgListK], ?_⟩
  intro a ha
  simp only [asgListK, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact List.mem_range.mpr (γ i).2

theorem asgListK_getD (K : ℕ) {N : ℕ} (γ : ℕ → Fin N) (i : ℕ) (hi : i < K) :
    (asgListK K γ).getD i 0 = (γ i).val := by
  simp only [asgListK]
  rw [getD_ofFn _ _ _ hi]

theorem comb_occurs_lt {k : ℕ} :
    ∀ (t : MagmaTerm) (l : List (Fin k)) (i : ℕ),
      (∀ j, t.occurs j = true → j < k + 1) →
      (CombLaws.comb t (l.map yv)).occurs i = true → i < k + 1
  | _, [], i, ht, hi => ht i hi
  | t, a :: l, i, ht, hi => by
      simp only [List.map_cons, CombLaws.comb] at hi
      refine comb_occurs_lt (.ap t (yv a)) l i ?_ hi
      intro j hj
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact ht j hj
      · simp only [yv, MagmaTerm.occurs, beq_iff_eq] at hj
        omega

theorem query_occurs_lt (u : List (Fin n)) (i : ℕ) (hi : (query u).occurs i = true) : i < n + 1 :=
  comb_occurs_lt (.var 0) u i (fun j hj => by simp only [MagmaTerm.occurs, beq_iff_eq] at hj; omega) hi

theorem lawW_occurs_lt (w : List (Fin m)) (i : ℕ) :
    ((lawW w).1.occurs i = true → i < m + 1) ∧ ((lawW w).2.occurs i = true → i < m + 1) := by
  refine ⟨fun h => by simp only [lawW, MagmaTerm.occurs, beq_iff_eq] at h; omega, ?_⟩
  exact fun h => comb_occurs_lt (.var 0) w i
    (fun j hj => by simp only [MagmaTerm.occurs, beq_iff_eq] at hj; omega) h

/-- Exhaustive check on carrier size `s + 1` for `FinSepWithin [lawW w] (query u) (query v) s`. -/
def checkComb (w : List (Fin m)) (p : (List (Fin n) × List (Fin n)) × ℕ) : Bool :=
  let u := p.1.1
  let v := p.1.2
  let N := p.2 + 1
  (tablesN N).any fun T =>
    (assignsK (m + 1) N).all (fun γl => evalT T γl (lawW w).1 == evalT T γl (lawW w).2) &&
    (assignsK (n + 1) N).any (fun γq => evalCombT T γq u != evalCombT T γq v)

theorem checkComb_iff (w : List (Fin m)) (u v : List (Fin n)) (s : ℕ) :
    checkComb w ((u, v), s) = true ↔ FinSepWithin [lawW w] (query u) (query v) s := by
  simp only [checkComb, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    bne_iff_ne]
  constructor
  · rintro ⟨T, hT, hMod, γq, hγq, hne⟩
    refine ⟨opOf s T, ?_, asgOf s γq, ?_⟩
    · intro r hr γ
      rw [List.mem_singleton] at hr
      subst hr
      have h1 := hMod (asgListK (m + 1) γ) (asgListK_mem (m + 1) γ)
      have hl := evalT_eq (opOf s T) T (opOf_lookup hT) γ (asgListK (m + 1) γ) (lawW w).1
        (fun i hi => asgListK_getD (m + 1) γ i ((lawW_occurs_lt w i).1 hi))
      have hr' := evalT_eq (opOf s T) T (opOf_lookup hT) γ (asgListK (m + 1) γ) (lawW w).2
        (fun i hi => asgListK_getD (m + 1) γ i ((lawW_occurs_lt w i).2 hi))
      exact Fin.ext (by rw [← hl, ← hr', h1])
    · intro heq
      apply hne
      rw [evalCombT_eq_evalT_query, evalCombT_eq_evalT_query,
        evalT_eq (opOf s T) T (opOf_lookup hT) (asgOf s γq) γq (query u)
          (fun i _ => asgOf_getD_K hγq i),
        evalT_eq (opOf s T) T (opOf_lookup hT) (asgOf s γq) γq (query v)
          (fun i _ => asgOf_getD_K hγq i), heq]
  · rintro ⟨op, hM, γ, hne⟩
    refine ⟨tableList op, tableList_mem op, ?_, asgListK (n + 1) γ, asgListK_mem (n + 1) γ, ?_⟩
    · intro γl hγl
      rw [evalT_eq op (tableList op) (tableList_lookup op) (asgOf s γl) γl (lawW w).1
            (fun i _ => asgOf_getD_K hγl i),
          evalT_eq op (tableList op) (tableList_lookup op) (asgOf s γl) γl (lawW w).2
            (fun i _ => asgOf_getD_K hγl i),
          hM (lawW w) (List.mem_singleton.2 rfl) (asgOf s γl)]
    · rw [evalCombT_eq_evalT_query, evalCombT_eq_evalT_query,
        evalT_eq op (tableList op) (tableList_lookup op) γ (asgListK (n + 1) γ) (query u)
          (fun i hi => asgListK_getD (n + 1) γ i (query_occurs_lt u i hi)),
        evalT_eq op (tableList op) (tableList_lookup op) γ (asgListK (n + 1) γ) (query v)
          (fun i hi => asgListK_getD (n + 1) γ i (query_occurs_lt v i hi))]
      exact fun h => hne (Fin.ext h)

private theorem list_any_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {L : α → List β} {P : α → β → Bool} (hL : Primrec L)
    (hP : Primrec (fun p : α × β => P p.1 p.2)) :
    Primrec (fun a => (L a).any (P a)) := by
  have h : (fun a => (L a).any (P a)) = fun a => (L a).foldl (fun acc b => acc || P a b) false := by
    funext a
    induction L a with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.any_cons, List.foldl_cons, Bool.false_or]
        cases hPb : P a b
        · simpa using ih
        · clear ih
          induction bs with
          | nil => rfl
          | cons c cs ih2 => simpa using ih2
  rw [h]
  let step : α → Bool × β → Bool := fun a sb => sb.1 || P a sb.2
  have hstep : Primrec₂ step :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hP.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.list_foldl hL (Primrec.const false) hstep).of_eq fun _ => rfl

private theorem list_all_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {L : α → List β} {P : α → β → Bool} (hL : Primrec L)
    (hP : Primrec (fun p : α × β => P p.1 p.2)) :
    Primrec (fun a => (L a).all (P a)) := by
  have h : (fun a => (L a).all (P a)) = fun a => !((L a).any fun b => !(P a b)) := by
    funext a
    simp [List.all_eq_not_any_not]
  rw [h]
  exact Primrec.not.comp (list_any_primrec hL (Primrec.not.comp hP))

private theorem tablesN_primrec : Primrec tablesN := by
  have hrows : Primrec rowsN := allOver_primrec.comp Primrec.list_range Primrec.id
  exact allOver_primrec.comp hrows Primrec.id

private theorem assignsK_primrec (K : ℕ) : Primrec (assignsK K) :=
  allOver_primrec.comp Primrec.list_range (Primrec.const K)

theorem checkComb_primrec (w : List (Fin m)) :
    Primrec (checkComb (n := n) w) := by
  unfold checkComb
  have hN : Primrec (fun p : (List (Fin n) × List (Fin n)) × ℕ => p.2 + 1) :=
    Primrec.succ.comp Primrec.snd
  refine list_any_primrec (tablesN_primrec.comp hN) ?_
  have hmod : Primrec (fun q : ((List (Fin n) × List (Fin n)) × ℕ) × List (List ℕ) =>
      (assignsK (m + 1) (q.1.2 + 1)).all fun γl =>
        evalT q.2 γl (lawW w).1 == evalT q.2 γl (lawW w).2) := by
    refine list_all_primrec ((assignsK_primrec (m + 1)).comp (hN.comp Primrec.fst)) ?_
    exact Primrec.beq.comp
      ((evalT_primrec (lawW w).1).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
      ((evalT_primrec (lawW w).2).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hsep : Primrec (fun q : ((List (Fin n) × List (Fin n)) × ℕ) × List (List ℕ) =>
      (assignsK (n + 1) (q.1.2 + 1)).any fun γq =>
        evalCombT q.2 γq q.1.1.1 != evalCombT q.2 γq q.1.1.2) := by
    refine list_any_primrec ((assignsK_primrec (n + 1)).comp (hN.comp Primrec.fst)) ?_
    let hT : Primrec (fun r : (((List (Fin n) × List (Fin n)) × ℕ) × List (List ℕ)) × List ℕ => r.1.2) :=
      Primrec.snd.comp Primrec.fst
    let hγ : Primrec (fun r : (((List (Fin n) × List (Fin n)) × ℕ) × List (List ℕ)) × List ℕ => r.2) :=
      Primrec.snd
    let hu : Primrec (fun r : (((List (Fin n) × List (Fin n)) × ℕ) × List (List ℕ)) × List ℕ => r.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    let hv : Primrec (fun r : (((List (Fin n) × List (Fin n)) × ℕ) × List (List ℕ)) × List ℕ => r.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have h1 := evalCombT_primrec.comp (Primrec.pair (Primrec.pair hT hγ) hu)
    have h2 := evalCombT_primrec.comp (Primrec.pair (Primrec.pair hT hγ) hv)
    exact Primrec.not.comp (Primrec.beq.comp h1 h2)
  exact Primrec.and.comp hmod hsep

/-- Generic r.e.-ness helper for any `Primcodable α` via `Nat.rfind`. -/
theorem re_of_primrec_exists {α : Type} [Primcodable α] {Q : α → ℕ → Prop}
    (f : α × ℕ → Bool) (hf : Primrec f) (hiff : ∀ a s, f (a, s) = true ↔ Q a s) :
    REPred (fun a => ∃ s, Q a s) := by
  let p : α → ℕ →. Bool := fun a s => Part.some (f (a, s))
  have hpart : Partrec₂ p := hf.to_comp.partrec
  have hre := Partrec.dom_re (Partrec.rfind hpart)
  have heq : (fun a => (Nat.rfind (p a)).Dom) = (fun a => ∃ s, Q a s) := by
    funext a
    apply propext
    rw [Nat.rfind_dom]
    constructor
    · rintro ⟨s, hs, -⟩
      exact ⟨s, (hiff a s).1 (Part.mem_some_iff.1 hs).symm⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, Part.mem_some_iff.2 ((hiff a s).2 hs).symm, fun _ => trivial⟩
  rwa [heq] at hre

/-- Finite separation on right-comb queries is r.e. for every fixed `w, n`. -/
theorem finSepComb_re (w : List (Fin m)) :
    REPred (fun p : List (Fin n) × List (Fin n) => FinSepM [lawW w] (query p.1) (query p.2)) := by
  have hre := re_of_primrec_exists (checkComb (n := n) w) (checkComb_primrec w)
    (fun p s => checkComb_iff w p.1 p.2 s)
  have heq : (fun p : List (Fin n) × List (Fin n) =>
      ∃ s, FinSepWithin [lawW w] (query p.1) (query p.2) s) =
      (fun p => FinSepM [lawW w] (query p.1) (query p.2)) :=
    funext fun p => propext (finSepM_iff_within [lawW w] (query p.1) (query p.2)).symm
  rwa [heq] at hre

end FinSepRE

/-! ## 3. Equality in `G w n` is recursively enumerable -/

section WordEqRE

variable {m n : ℕ}

/-- One elementary positive-word insertion or deletion of a relator `w(a)`. -/
inductive WordStep (w : List (Fin m)) (n : ℕ) : List (Fin n) → List (Fin n) → Prop
  | ins (p q : List (Fin n)) (a : Fin m → Fin n) :
      WordStep w n (p ++ q) (p ++ w.map a ++ q)
  | del (p q : List (Fin n)) (a : Fin m → Fin n) :
      WordStep w n (p ++ w.map a ++ q) (p ++ q)

theorem wordStep_sound {w : List (Fin m)} {u v : List (Fin n)} (h : WordStep w n u v) :
    word w u = word w v := by
  cases h with
  | ins p q a =>
      simp only [word, List.map_append, List.prod_append, List.map_map]
      have hrel : (w.map ((fun i => (PresentedGroup.of i : G w n)) ∘ a)).prod = 1 :=
        word_rel w a
      rw [hrel, mul_one]
  | del p q a =>
      simp only [word, List.map_append, List.prod_append, List.map_map]
      have hrel : (w.map ((fun i => (PresentedGroup.of i : G w n)) ∘ a)).prod = 1 :=
        word_rel w a
      rw [hrel, mul_one]

theorem eqvGen_append_left {w : List (Fin m)} (p : List (Fin n)) {u v : List (Fin n)}
    (h : EqvGen (WordStep w n) u v) : EqvGen (WordStep w n) (p ++ u) (p ++ v) := by
  induction h with
  | rel _ _ hs =>
      cases hs with
      | ins p' q' a =>
          refine EqvGen.rel _ _ ?_
          simpa [List.append_assoc] using WordStep.ins (p ++ p') q' a
      | del p' q' a =>
          refine EqvGen.rel _ _ ?_
          simpa [List.append_assoc] using WordStep.del (p ++ p') q' a
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem eqvGen_append_right {w : List (Fin m)} (q : List (Fin n)) {u v : List (Fin n)}
    (h : EqvGen (WordStep w n) u v) : EqvGen (WordStep w n) (u ++ q) (v ++ q) := by
  induction h with
  | rel _ _ hs =>
      cases hs with
      | ins p' q' a =>
          refine EqvGen.rel _ _ ?_
          simpa [List.append_assoc] using WordStep.ins p' (q' ++ q) a
      | del p' q' a =>
          refine EqvGen.rel _ _ ?_
          simpa [List.append_assoc] using WordStep.del p' (q' ++ q) a
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

/-- The positive-word quotient by `WordStep w n`. -/
def WQuot (w : List (Fin m)) (n : ℕ) : Type := Quot (WordStep w n)

def wqMul (w : List (Fin m)) (n : ℕ) : WQuot w n → WQuot w n → WQuot w n :=
  Quot.lift₂ (fun u v => Quot.mk _ (u ++ v))
    (fun u _ _ h => Quot.eq.2 (eqvGen_append_left u (EqvGen.rel _ _ h)))
    (fun _ _ v h => Quot.eq.2 (eqvGen_append_right v (EqvGen.rel _ _ h)))

def wqInv (w : List (Fin m)) (n : ℕ) : List (Fin n) → List (Fin n)
  | [] => []
  | i :: u => wqInv w n u ++ List.replicate (w.length - 1) i

theorem wq_inv_left (w : List (Fin m)) (hw : w ≠ []) :
    ∀ u : List (Fin n), EqvGen (WordStep w n) (wqInv w n u ++ u) []
  | [] => EqvGen.refl []
  | i :: u => by
      obtain ⟨k, hk⟩ := length_succ hw
      have hrep : w.map (fun _ => i) = List.replicate (k + 1) i := by
        rw [List.map_const', hk]
      have hstep : WordStep w n (wqInv w n u ++ (List.replicate k i ++ [i]) ++ u)
          (wqInv w n u ++ u) := by
        have e : List.replicate k i ++ [i] = w.map (fun _ => i) := by
          rw [hrep, List.replicate_succ']
        rw [e]
        exact WordStep.del (wqInv w n u) u (fun _ => i)
      have heq : wqInv w n (i :: u) ++ (i :: u) = wqInv w n u ++ (List.replicate k i ++ [i]) ++ u := by
        simp [wqInv, hk, List.append_assoc]
      rw [heq]
      exact EqvGen.trans _ _ _ (EqvGen.rel _ _ hstep) (wq_inv_left w hw u)

/-- Because every generator has finite order `|w|`, `WQuot w n` is a group. -/
@[instance_reducible]
def wqGroup (w : List (Fin m)) (hw : w ≠ []) (n : ℕ) : Group (WQuot w n) where
  mul := wqMul w n
  one := Quot.mk _ []
  inv := Quot.lift (fun u => Quot.mk _ (wqInv w n u)) (by
    intro u v h
    apply Quot.eq.2
    have hright : ∀ t : List (Fin n), EqvGen (WordStep w n) (t ++ wqInv w n t) [] := by
      intro t
      induction t with
      | nil => exact EqvGen.refl []
      | cons i ts ih =>
          obtain ⟨k, hk⟩ := length_succ hw
          have hrep : w.map (fun _ => i) = List.replicate (k + 1) i := by
            rw [List.map_const', hk]
          have e : i :: List.replicate k i = w.map (fun _ => i) := by
            rw [hrep, List.replicate_succ]
          have hmid : EqvGen (WordStep w n) ((i :: ts) ++ wqInv w n (i :: ts))
              ([i] ++ (ts ++ wqInv w n ts) ++ List.replicate k i) := by
            simp [wqInv, hk, List.append_assoc]
            exact EqvGen.refl _
          have hmid2 : EqvGen (WordStep w n)
              ([i] ++ (ts ++ wqInv w n ts) ++ List.replicate k i)
              ([i] ++ [] ++ List.replicate k i) :=
            eqvGen_append_right _ (eqvGen_append_left [i] ih)
          have hlast : WordStep w n ([] ++ w.map (fun _ => i) ++ []) ([] ++ []) :=
            WordStep.del [] [] (fun _ => i)
          have hlast' : EqvGen (WordStep w n) ([i] ++ [] ++ List.replicate k i) [] := by
            simpa [e] using EqvGen.rel _ _ hlast
          exact EqvGen.trans _ _ _ hmid (EqvGen.trans _ _ _ hmid2 hlast')
    have h1 : EqvGen (WordStep w n) (wqInv w n u) (wqInv w n u ++ (v ++ wqInv w n v)) := by
      simpa [List.append_nil] using eqvGen_append_left (wqInv w n u) (EqvGen.symm _ _ (hright v))
    have h2 : EqvGen (WordStep w n) (wqInv w n u ++ (v ++ wqInv w n v))
        (wqInv w n u ++ (u ++ wqInv w n v)) :=
      eqvGen_append_left _ (eqvGen_append_right _ (EqvGen.symm _ _ (EqvGen.rel _ _ h)))
    have h3 : EqvGen (WordStep w n) ((wqInv w n u ++ u) ++ wqInv w n v) ([] ++ wqInv w n v) :=
      eqvGen_append_right _ (wq_inv_left w hw u)
    exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ h2
      (by simpa [List.append_assoc] using h3)))
  mul_assoc a b c := by
    induction a using Quot.ind
    induction b using Quot.ind
    induction c using Quot.ind
    exact congrArg (Quot.mk _) (List.append_assoc _ _ _)
  one_mul a := by
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (List.nil_append _)
  mul_one a := by
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (List.append_nil _)
  inv_mul_cancel a := by
    induction a using Quot.ind with
    | _ u => exact Quot.eq.2 (wq_inv_left w hw u)

/-- Word equality in `G_w(n)` equals positive-word relator equivalence. -/
theorem word_eq_iff_eqvGen (w : List (Fin m)) (hw : w ≠ []) (u v : List (Fin n)) :
    word w u = word w v ↔ EqvGen (WordStep w n) u v := by
  constructor
  · intro heq
    let _ : Group (WQuot w n) := wqGroup w hw n
    let mkQ : List (Fin n) → WQuot w n := Quot.mk (WordStep w n)
    have hprod : ∀ l : List (Fin n), (l.map fun i => mkQ [i]).prod = mkQ l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
          rw [List.map_cons, List.prod_cons, ih]
          rfl
    let φ : G w n →* WQuot w n :=
      PresentedGroup.toGroup (f := fun i : Fin n => mkQ [i]) (by
        rintro _ ⟨a, rfl⟩
        rw [map_list_prod, List.map_map]
        have hmap : (w.map ((FreeGroup.lift fun i : Fin n => mkQ [i]) ∘
            fun i => FreeGroup.of (a i))) = (w.map a).map (fun i => mkQ [i]) := by
          rw [List.map_map]
          refine List.map_congr_left fun i _ => ?_
          simp [FreeGroup.lift_apply_of]
        rw [hmap, hprod]
        exact Quot.eq.2 (EqvGen.rel _ _ (by simpa using WordStep.del ([] : List (Fin n)) [] a)))
    have hφ_word : ∀ l : List (Fin n), φ (word w l) = mkQ l := by
      intro l
      induction l with
      | nil => exact map_one φ
      | cons x xs ih =>
          have : word w (x :: xs) = PresentedGroup.of x * word w xs := by simp [word]
          rw [this, map_mul, ih, PresentedGroup.toGroup.of]
          rfl
    have hq := congrArg φ heq
    rw [hφ_word u, hφ_word v] at hq
    exact Quot.eq.1 hq
  · intro h
    induction h with
    | rel _ _ hs => exact wordStep_sound hs
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Relator words encoded over `List ℕ` (entries `< n`), avoiding any `Fin 0` default issue. -/
def relWordsNat (w : List (Fin m)) (n : ℕ) : List (List ℕ) :=
  (allOver (List.range n) m).map fun tup => w.map fun i => tup.getD i.val 0

/-- Check whether `y` is obtained from `x` by inserting one relator `r ∈ relWordsNat w n` at some
split position `i ≤ x.length`. -/
def isInsStep (w : List (Fin m)) (n : ℕ) (x y : List ℕ) : Bool :=
  (List.range (x.length + 1)).any fun i =>
    (relWordsNat w n).any fun r => decide (y = x.take i ++ r ++ x.drop i)

/-- Check whether `(x, y)` is a single insertion or deletion of a relator `w(a)`. -/
def isWordStepB (w : List (Fin m)) (n : ℕ) (x y : List ℕ) : Bool :=
  isInsStep w n x y || isInsStep w n y x

/-- Check a chain of words `[c₀, c₁, …, c_t]` connecting `u` to `v` by relator steps. -/
def validChainB (w : List (Fin m)) (n : ℕ) : List ℕ → List ℕ → List (List ℕ) → Bool
  | u, v, [] => decide (u = v)
  | u, v, c :: cs => isWordStepB w n u c && validChainB w n c v cs

theorem mem_relWordsNat_iff (w : List (Fin m)) (n : ℕ) (r : List ℕ) :
    r ∈ relWordsNat w n ↔ ∃ a : Fin m → Fin n, r = (w.map a).map Fin.val := by
  simp only [relWordsNat, List.mem_map, mem_allOver]
  constructor
  · rintro ⟨tup, ⟨hlen, hmem⟩, rfl⟩
    let a : Fin m → Fin n := fun i =>
      ⟨tup.getD i.val 0, by
        have hi : i.val < tup.length := by rw [hlen]; exact i.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.mem_range.1 (hmem _ (List.getElem_mem hi))⟩
    refine ⟨a, ?_⟩
    simp [a, List.map_map]
  · rintro ⟨a, rfl⟩
    refine ⟨List.ofFn fun i : Fin m => (a i).val, ⟨by simp, ?_⟩, ?_⟩
    · intro x hx
      simp only [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact List.mem_range.2 (a i).2
    · rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      exact getD_ofFn (fun j : Fin m => (a j).val) 0 i.val i.2

theorem isInsStep_iff (w : List (Fin m)) (u v : List (Fin n)) :
    isInsStep w n (u.map Fin.val) (v.map Fin.val) = true ↔
      ∃ (p q : List (Fin n)) (a : Fin m → Fin n), u = p ++ q ∧ v = p ++ w.map a ++ q := by
  simp only [isInsStep, List.any_eq_true, List.mem_range, decide_eq_true_eq, List.length_map]
  constructor
  · rintro ⟨i, hi, r, hr, heq⟩
    obtain ⟨a, rfl⟩ := (mem_relWordsNat_iff w n r).1 hr
    refine ⟨u.take i, u.drop i, a, (List.take_append_drop i u).symm, ?_⟩
    apply List.map_injective_iff.2 Fin.val_injective
    simpa [List.map_append, List.map_take, List.map_drop, List.append_assoc] using heq
  · rintro ⟨p, q, a, rfl, rfl⟩
    refine ⟨p.length, by simp; omega, (w.map a).map Fin.val, (mem_relWordsNat_iff w n _).2 ⟨a, rfl⟩, ?_⟩
    simp [List.map_append, List.append_assoc]

/-- If `x` has all entries `< n` and `isWordStepB w n x y = true`, then `y` also has entries `< n`. -/
theorem step_lt_of_lt (w : List (Fin m)) {x y : List ℕ}
    (hx : ∀ k ∈ x, k < n) (h : isWordStepB w n x y = true) : ∀ k ∈ y, k < n := by
  simp only [isWordStepB, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [isInsStep, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨i, -, r, hr, rfl⟩ := h
    obtain ⟨a, rfl⟩ := (mem_relWordsNat_iff w n r).1 hr
    intro k hk
    simp only [List.mem_append, List.mem_map] at hk
    rcases hk with (hk | ⟨j, ⟨_, -, rfl⟩, rfl⟩) | hk
    · exact hx k (List.mem_of_mem_take hk)
    · exact (a _).2
    · exact hx k (List.mem_of_mem_drop hk)
  · simp only [isInsStep, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨i, -, r, hr, heq⟩ := h
    intro k hk
    have hk' : k ∈ y.take i ++ r ++ y.drop i := by
      have h1 : k ∈ y.take i ++ y.drop i := by rwa [List.take_append_drop]
      simp only [List.mem_append] at h1 ⊢
      rcases h1 with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h1
    rw [← heq] at hk'
    exact hx k hk'

/-- Lift a `List ℕ` with entries `< n` back to `List (Fin n)`. -/
def toFinList : ∀ (l : List ℕ), (∀ k ∈ l, k < n) → List (Fin n)
  | [], _ => []
  | k :: ks, h => ⟨k, h k List.mem_cons_self⟩ :: toFinList ks (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem map_val_toFinList : ∀ (l : List ℕ) (h : ∀ k ∈ l, k < n), (toFinList l h).map Fin.val = l
  | [], _ => rfl
  | k :: ks, h => by simp [toFinList, map_val_toFinList ks]

theorem validChainB_sound (w : List (Fin m)) :
    ∀ (cs : List (List ℕ)) (u v : List (Fin n)),
      validChainB w n (u.map Fin.val) (v.map Fin.val) cs = true →
      EqvGen (WordStep w n) u v
  | [], u, v, h => by
      simp only [validChainB, decide_eq_true_eq] at h
      exact (List.map_injective_iff.2 Fin.val_injective h) ▸ EqvGen.refl _
  | c :: cs, u, v, h => by
      simp only [validChainB, Bool.and_eq_true] at h
      have hc : ∀ k ∈ c, k < n := step_lt_of_lt w (fun k hk => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk; exact j.2) h.1
      let c' : List (Fin n) := toFinList c hc
      have hce : c'.map Fin.val = c := map_val_toFinList c hc
      have hstep : EqvGen (WordStep w n) u c' := by
        rw [← hce] at h
        simp only [isWordStepB, Bool.or_eq_true] at h
        rcases h.1 with hs | hs
        · obtain ⟨p, q, a, hu, hc'⟩ := (isInsStep_iff w u c').1 hs
          rw [hu, hc']
          exact EqvGen.rel _ _ (WordStep.ins p q a)
        · obtain ⟨p, q, a, hc', hu⟩ := (isInsStep_iff w c' u).1 hs
          rw [hu, hc']
          exact EqvGen.rel _ _ (WordStep.del p q a)
      have hrest : EqvGen (WordStep w n) c' v :=
        validChainB_sound w cs c' v (hce.symm ▸ h.2)
      exact EqvGen.trans _ _ _ hstep hrest

theorem validChainB_complete (w : List (Fin m)) {u v : List (Fin n)}
    (h : EqvGen (WordStep w n) u v) :
    ∃ cs : List (List ℕ), validChainB w n (u.map Fin.val) (v.map Fin.val) cs = true := by
  induction h with
  | rel x y hs =>
      refine ⟨[y.map Fin.val], ?_⟩
      simp only [validChainB, Bool.and_eq_true, decide_true, and_true, isWordStepB,
        Bool.or_eq_true]
      cases hs with
      | ins p q a => exact Or.inl ((isInsStep_iff w _ _).2 ⟨p, q, a, rfl, rfl⟩)
      | del p q a => exact Or.inr ((isInsStep_iff w _ _).2 ⟨p, q, a, rfl, rfl⟩)
  | refl => exact ⟨[], by simp [validChainB]⟩
  | symm x y _ ih =>
      -- Reverse the chain.
      obtain ⟨cs, hcs⟩ := ih
      have hrev : ∀ (cs : List (List ℕ)) (a b : List ℕ),
          validChainB w n a b cs = true → ∃ cs', validChainB w n b a cs' = true := by
        intro cs
        induction cs with
        | nil =>
            intro a b h
            simp only [validChainB, decide_eq_true_eq] at h
            exact ⟨[], by simp [validChainB, h]⟩
        | cons c rest ihr =>
            intro a b h
            simp only [validChainB, Bool.and_eq_true] at h
            obtain ⟨cs', hcs'⟩ := ihr c b h.2
            have hsym : isWordStepB w n c a = true := by
              simp only [isWordStepB, Bool.or_eq_true] at h ⊢
              exact h.1.symm
            -- append `[a]` at the end of `cs'`
            have happ : ∀ (l : List (List ℕ)) (x y z : List ℕ),
                validChainB w n x y l = true → isWordStepB w n y z = true →
                validChainB w n x z (l ++ [z]) = true := by
              intro l
              induction l with
              | nil =>
                  intro x y z h1 h2
                  simp only [validChainB, decide_eq_true_eq] at h1
                  subst h1
                  simp [validChainB, h2]
              | cons d ds ihd =>
                  intro x y z h1 h2
                  simp only [validChainB, Bool.and_eq_true] at h1
                  simp only [List.cons_append, validChainB, Bool.and_eq_true]
                  exact ⟨h1.1, ihd d y z h1.2 h2⟩
            exact ⟨cs' ++ [a], happ cs' b c a hcs' hsym⟩
      exact hrev cs _ _ hcs
  | trans x y z _ _ ih1 ih2 =>
      obtain ⟨cs1, h1⟩ := ih1
      obtain ⟨cs2, h2⟩ := ih2
      have hcat : ∀ (l1 l2 : List (List ℕ)) (a b c : List ℕ),
          validChainB w n a b l1 = true → validChainB w n b c l2 = true →
          validChainB w n a c (l1 ++ l2) = true := by
        intro l1
        induction l1 with
        | nil =>
            intro l2 a b c h1 h2
            simp only [validChainB, decide_eq_true_eq] at h1
            subst h1
            simpa using h2
        | cons d ds ihd =>
            intro l2 a b c h1 h2
            simp only [validChainB, Bool.and_eq_true] at h1
            simp only [List.cons_append, validChainB, Bool.and_eq_true]
            exact ⟨h1.1, ihd l2 d b c h1.2 h2⟩
      exact ⟨cs1 ++ cs2, hcat cs1 cs2 _ _ _ h1 h2⟩

/-- `Primrec` for `List.take` and `List.drop` via `List.range` + `List.getD`. -/
private theorem list_take_primrec : Primrec₂ (fun (i : ℕ) (l : List ℕ) => l.take i) := by
  have h : (fun p : ℕ × List ℕ => p.2.take p.1) =
      fun p => (List.range (min p.1 p.2.length)).map (fun k => p.2.getD k 0) := by
    funext ⟨i, l⟩
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    simp only [List.length_take] at hk1
    have hlt : k < l.length := lt_of_lt_of_le hk1 (Nat.min_le_right _ _)
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  change Primrec (fun p : ℕ × List ℕ => p.2.take p.1)
  rw [h]
  exact Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_min.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private theorem list_drop_primrec : Primrec₂ (fun (i : ℕ) (l : List ℕ) => l.drop i) := by
  have h : (fun p : ℕ × List ℕ => p.2.drop p.1) =
      fun p => (List.range (p.2.length - p.1)).map (fun k => p.2.getD (p.1 + k) 0) := by
    funext ⟨i, l⟩
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
    simp only [List.length_drop] at hk1
    have hlt : i + k < l.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  change Primrec (fun p : ℕ × List ℕ => p.2.drop p.1)
  rw [h]
  exact Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem isInsStep_primrec (w : List (Fin m)) (n : ℕ) :
    Primrec (fun p : List ℕ × List ℕ => isInsStep w n p.1 p.2) := by
  unfold isInsStep
  refine list_any_primrec (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))) ?_
  refine list_any_primrec (Primrec.const (relWordsNat w n)) ?_
  have hx : Primrec (fun q : ((List ℕ × List ℕ) × ℕ) × List ℕ => q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hy : Primrec (fun q : ((List ℕ × List ℕ) × ℕ) × List ℕ => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun q : ((List ℕ × List ℕ) × ℕ) × List ℕ => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun q : ((List ℕ × List ℕ) × ℕ) × List ℕ => q.2) := Primrec.snd
  exact Primrec.beq.comp hy
    (Primrec.list_append.comp
      (Primrec.list_append.comp (list_take_primrec.comp hi hx) hr)
      (list_drop_primrec.comp hi hx))

theorem isWordStepB_primrec (w : List (Fin m)) (n : ℕ) :
    Primrec (fun p : List ℕ × List ℕ => isWordStepB w n p.1 p.2) :=
  Primrec.or.comp (isInsStep_primrec w n)
    ((isInsStep_primrec w n).comp (Primrec.pair Primrec.snd Primrec.fst))

/-- Check a chain encoded as `code : ℕ` via `Encodable.decode (List (List ℕ))`. -/
def checkChainCode (w : List (Fin m)) (p : (List (Fin n) × List (Fin n)) × ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := List (List ℕ)) p.2) false
    (fun cs => validChainB w n (p.1.1.map Fin.val) (p.1.2.map Fin.val) cs)

theorem validChainB_primrec (w : List (Fin m)) (n : ℕ) :
    Primrec (fun p : (List ℕ × List ℕ) × List (List ℕ) => validChainB w n p.1.1 p.1.2 p.2) := by
  let step : ((List ℕ × List ℕ) × List (List ℕ)) → (List ℕ × Bool) × List ℕ → List ℕ × Bool :=
    fun _ q => (q.2, q.1.2 && isWordStepB w n q.1.1 q.2)
  have h : (fun p : (List ℕ × List ℕ) × List (List ℕ) => validChainB w n p.1.1 p.1.2 p.2) =
      fun p =>
        let st := p.2.foldl (fun acc c => step p (acc, c)) (p.1.1, true)
        st.2 && decide (st.1 = p.1.2) := by
    funext ⟨⟨u, v⟩, cs⟩
    have hfold : ∀ (cs : List (List ℕ)) (u : List ℕ) (b : Bool),
        ((cs.foldl (fun acc c => (c, acc.2 && isWordStepB w n acc.1 c)) (u, b)).2 &&
        decide ((cs.foldl (fun acc c => (c, acc.2 && isWordStepB w n acc.1 c)) (u, b)).1 = v)) =
        (b && validChainB w n u v cs) := by
      intro cs
      induction cs with
      | nil => intro u b; rfl
      | cons c rest ih =>
          intro u b
          exact (ih c (b && isWordStepB w n u c)).trans (Bool.and_assoc _ _ _)
    simpa [step] using (hfold cs u true).symm
  rw [h]
  have hstep : Primrec₂ step :=
    Primrec.pair (Primrec.snd.comp Primrec.snd)
      (Primrec.and.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        ((isWordStepB_primrec w n).comp
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.snd.comp Primrec.snd))))
  have hfold_p : Primrec (fun p : (List ℕ × List ℕ) × List (List ℕ) =>
      p.2.foldl (fun acc c => step p (acc, c)) (p.1.1, true)) :=
    Primrec.list_foldl Primrec.snd
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const true)) hstep
  exact Primrec.and.comp (Primrec.snd.comp hfold_p)
    (Primrec.beq.comp (Primrec.fst.comp hfold_p) (Primrec.snd.comp Primrec.fst))

theorem checkChainCode_primrec (w : List (Fin m)) :
    Primrec (checkChainCode (n := n) w) := by
  unfold checkChainCode
  have hdec : Primrec (fun p : (List (Fin n) × List (Fin n)) × ℕ =>
      Encodable.decode (α := List (List ℕ)) p.2) :=
    Primrec.decode.comp Primrec.snd
  have hu : Primrec (fun p : (List (Fin n) × List (Fin n)) × ℕ => p.1.1.map Fin.val) :=
    Primrec.list_map (Primrec.fst.comp Primrec.fst) (Primrec.fin_val.comp Primrec.snd)
  have hv : Primrec (fun p : (List (Fin n) × List (Fin n)) × ℕ => p.1.2.map Fin.val) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst) (Primrec.fin_val.comp Primrec.snd)
  let hbody : ((List (Fin n) × List (Fin n)) × ℕ) → List (List ℕ) → Bool :=
    fun p cs => validChainB w n (p.1.1.map Fin.val) (p.1.2.map Fin.val) cs
  have hhbody : Primrec₂ hbody :=
    (validChainB_primrec w n).comp
      (Primrec.pair (Primrec.pair (hu.comp Primrec.fst) (hv.comp Primrec.fst)) Primrec.snd)
  exact (Primrec.option_casesOn hdec (Primrec.const false) hhbody).of_eq fun _ => rfl

/-- Ordinary word equality in `G_w(n)` is r.e. for every fixed `w ≠ []`, `n`. -/
theorem wordEq_re (w : List (Fin m)) (hw : w ≠ []) :
    REPred (fun p : List (Fin n) × List (Fin n) => word w p.1 = word w p.2) := by
  have hre := re_of_primrec_exists (checkChainCode (n := n) w) (checkChainCode_primrec w)
    (fun p s => Iff.rfl)
  have heq : (fun p : List (Fin n) × List (Fin n) => ∃ s, checkChainCode w (p, s) = true) =
      (fun p => word w p.1 = word w p.2) := by
    funext ⟨u, v⟩
    apply propext
    rw [word_eq_iff_eqvGen w hw]
    constructor
    · rintro ⟨s, hs⟩
      simp only [checkChainCode, Denumerable.decode_eq_ofNat] at hs
      exact validChainB_sound w (Denumerable.ofNat (List (List ℕ)) s) u v hs
    · intro h
      obtain ⟨cs, hcs⟩ := validChainB_complete w h
      refine ⟨Encodable.encode cs, ?_⟩
      simp [checkChainCode, hcs]
  rwa [heq] at hre

/-- Ordinary derivability on right-comb queries is r.e. -/
theorem derivesComb_re (w : List (Fin m)) (hw : w ≠ []) :
    REPred (fun p : List (Fin n) × List (Fin n) => Derives [lawW w] (query p.1) (query p.2)) := by
  have heq : (fun p : List (Fin n) × List (Fin n) => Derives [lawW w] (query p.1) (query p.2)) =
      (fun p => word w p.1 = word w p.2) :=
    funext fun p => propext (derives_iff w hw p.1 p.2)
  rw [heq]
  exact wordEq_re w hw

end WordEqRE

/-! ## 4. Decidability from residual finiteness, and words that finite quotients do not see -/

/-- Dovetailing: if `G_w(n)` is residually finite, finite separation on right-comb queries
is computable (and so is ordinary derivability). -/
theorem computable_of_resFin {m n : ℕ} (w : List (Fin m)) (hw : w ≠ []) (hR : ResFin (G w n)) :
    ComputablePred (fun p : List (Fin n) × List (Fin n) =>
      FinSepM [lawW w] (query p.1) (query p.2)) := by
  classical
  refine ComputablePred.computable_iff_re_compl_re.mpr ⟨finSepComb_re w, ?_⟩
  have heq : (fun p : List (Fin n) × List (Fin n) =>
      ¬ FinSepM [lawW w] (query p.1) (query p.2)) =
      (fun p => word w p.1 = word w p.2) := by
    funext ⟨u, v⟩
    apply propext
    constructor
    · intro hns
      exact (derives_iff w hw u v).1 ((finite_theory_iff_resFin w hw).2 hR u v hns)
    · intro heq hsep
      obtain ⟨Q, _, _, φ, hφ⟩ := (finSep_iff w hw u v).1 hsep
      exact hφ (congrArg φ heq)
  rw [heq]
  exact wordEq_re w hw

/-- If finite separation of right-comb queries over
`n` letters is not computable for the law of `w`, then `G w n` is not residually finite, and some
positive word `hw : List (Fin n)` is a nontrivial element that is trivial in every finite quotient.
-/
theorem exists_invisible_word_of_not_computable {m n : ℕ} (w : List (Fin m)) (hw : w ≠ [])
    (hnc : ¬ ComputablePred (fun p : List (Fin n) × List (Fin n) =>
      FinSepM [lawW w] (query p.1) (query p.2))) :
    ∃ hword : List (Fin n), word w hword ≠ 1 ∧ word w hword ∈ FinResidual (G w n) := by
  have hnotRF : ¬ ResFin (G w n) := fun hR => hnc (computable_of_resFin w hw hR)
  have hex : ∃ g : G w n, g ∈ FinResidual (G w n) ∧ g ≠ 1 := by
    by_contra h
    push Not at h
    exact hnotRF ((resFin_iff_finResidual_trivial (G w n)).2 h)
  obtain ⟨g, hres, hne⟩ := hex
  obtain ⟨hword, rfl⟩ := word_surjective w hw g
  exact ⟨hword, hne, hres⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Enumeration
