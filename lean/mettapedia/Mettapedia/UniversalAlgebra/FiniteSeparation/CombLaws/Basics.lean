module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Computability.Halting
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.FinCases

/-!
# Right-comb laws: finite separation is a profinite word problem

Fix a nonempty word `w = w₁ ⋯ wₖ` over `m` letters. The single law

  `L_w :  x = (⋯((x ⋆ y_{w₁}) ⋆ y_{w₂}) ⋯) ⋆ y_{wₖ}`

is a one-hole law. For right-comb queries `x · v = (⋯(x ⋆ y_{v₁}) ⋯) ⋆ y_{vₗ}` over `n` letters,
with the group

  `G_w(n) = ⟨y₁, …, yₙ | w(ā) for every tuple ā of generators⟩`,

we prove:

* `derives_iff`: `L_w ⊢ x·v = x·v'` iff `v = v'` in `G_w(n)`;
* `finSep_iff`: a finite model of `L_w` separates `x·v` from `x·v'` iff a finite quotient of
  `G_w(n)` separates `v` from `v'`;
* `finite_theory_iff_resFin`: on these identities, the finite theory of `L_w` equals its theory
  iff `G_w(n)` is residually finite;
* `models_rotate`: every rotation of `L_w` holds in every model of `L_w`, so the law and
  its rotations give all identities of the finite models exactly if the law alone does;
* `resFin_of_rotations_complete`: in that case every `G_w(n)` is residually finite;
* `computable_iff`: finite separation of right-comb queries for `L_w` is decidable iff the
  profinite word problem of `G_w(n)` is;
* `sq_law_derives`, `sq_law_separates`: both directions on `x = (x ⋆ y) ⋆ y`.

If some `G_w(n)` has an
undecidable profinite word problem, finite separation for the single law `L_w` is undecidable
(the two problems are the same set of pairs, by `finSep_iff`).

Variable `0` is `x`; letter `i` is variable `i + 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws

open Magma

variable {m n : ℕ}

/-- `t · [u₁, …, uₖ] = (⋯((t ⋆ u₁) ⋆ u₂) ⋯) ⋆ uₖ`. -/
def comb (t : MagmaTerm) (us : List MagmaTerm) : MagmaTerm := us.foldl MagmaTerm.ap t

/-- The variable of letter `i`. -/
def yv {k : ℕ} (i : Fin k) : MagmaTerm := .var (i.val + 1)

/-- The law `L_w : x = x · w(y)`. -/
def lawW (w : List (Fin m)) : MagmaTerm × MagmaTerm := (.var 0, comb (.var 0) (w.map yv))

/-- The right-comb query `x · v`. -/
def query (v : List (Fin n)) : MagmaTerm := comb (.var 0) (v.map yv)

/-- The relators of `G_w(n)`: `w(ā)` for every tuple `ā` of generators. -/
def rels (w : List (Fin m)) (n : ℕ) : Set (FreeGroup (Fin n)) :=
  Set.range fun a : Fin m → Fin n => (w.map fun i => FreeGroup.of (a i)).prod

/-- The group `G_w(n)`. -/
abbrev G (w : List (Fin m)) (n : ℕ) := PresentedGroup (rels w n)

/-- The element of `G_w(n)` spelled by a word. -/
def word (w : List (Fin m)) (v : List (Fin n)) : G w n :=
  (v.map fun i => (PresentedGroup.of i : G w n)).prod

/-- Residual finiteness: every nontrivial element survives in some finite quotient. -/
def ResFin (H : Type) [Group H] : Prop :=
  ∀ g : H, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : H →* Q), φ g ≠ 1

theorem eval_comb {M : Type} {k : ℕ} (op : M → M → M) (γ : ℕ → M) (l : List (Fin k)) :
    (comb (.var 0) (l.map yv)).eval op γ = (l.map fun i => γ (i.val + 1)).foldl op (γ 0) := by
  unfold comb
  rw [eval_foldl, List.map_map]
  rfl

/-- Relators vanish in `G_w(n)`. -/
theorem word_rel (w : List (Fin m)) (a : Fin m → Fin n) :
    (w.map fun i => (PresentedGroup.of (a i) : G w n)).prod = 1 := by
  have h : (w.map fun i => (PresentedGroup.of (a i) : G w n)) =
      (w.map fun i => FreeGroup.of (a i)).map (PresentedGroup.mk (rels w n)) := by
    rw [List.map_map]
    rfl
  rw [h, ← map_list_prod]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

/-! ## From a group to a model: `Q × Fin n`, `(q, i) ⋆ (q', j) = (q · f j, i)` -/

/-- The magma on `Q × Fin n` acting by the generator images `f`. -/
def opQ {Q : Type} [Group Q] (f : Fin n → Q) (a b : Q × Fin n) : Q × Fin n := (a.1 * f b.2, a.2)

theorem foldl_opQ {Q : Type} [Group Q] (f : Fin n → Q) :
    ∀ (l : List (Q × Fin n)) (a : Q × Fin n),
      l.foldl (opQ f) a = (a.1 * (l.map fun b => f b.2).prod, a.2)
  | [], a => by simp
  | b :: l, a => by
      rw [List.foldl_cons, foldl_opQ f l]
      simp [opQ, mul_assoc]

/-- If the generator images satisfy every relator, the magma is a model of `L_w`. -/
theorem opQ_models {Q : Type} [Group Q] (w : List (Fin m)) (φ : G w n →* Q) :
    MModels (opQ fun j => φ (PresentedGroup.of j)) [lawW w] := by
  intro r hr γ
  rw [List.mem_singleton] at hr
  subst hr
  show γ 0 = (comb (.var 0) (w.map yv)).eval _ γ
  rw [eval_comb, foldl_opQ, List.map_map]
  have h1 : (w.map ((fun b : Q × Fin n => φ (PresentedGroup.of b.2)) ∘ fun i => γ (i.val + 1))) =
      (w.map fun i => (PresentedGroup.of ((γ (i.val + 1)).2) : G w n)).map φ := by
    rw [List.map_map]
    rfl
  rw [h1, ← map_list_prod, word_rel w (fun i => (γ (i.val + 1)).2), map_one, mul_one]

/-- The assignment `x ↦ i0`, `y_j ↦ j` (second coordinates). -/
def asg (i0 : Fin n) (k : ℕ) : Fin n := if h : k - 1 < n ∧ k ≠ 0 then ⟨k - 1, h.1⟩ else i0

/-- In that model, the query `x · v` evaluates to the image of `v`. -/
theorem opQ_query {Q : Type} [Group Q] (w : List (Fin m)) (φ : G w n →* Q) (i0 : Fin n)
    (v : List (Fin n)) :
    (query v).eval (opQ fun j => φ (PresentedGroup.of j)) (fun k => ((1 : Q), asg i0 k)) =
      (φ (word w v), i0) := by
  unfold query
  rw [eval_comb, foldl_opQ, List.map_map]
  refine Prod.ext ?_ ?_
  · simp only [one_mul, word, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp [asg]
  · simp [asg]

/-! ## From a model to a group: right translations are permutations -/

section Model

variable {M : Type} (op : M → M → M) {w : List (Fin m)}

theorem foldl_const (b : M) :
    ∀ (l : List (Fin m)) (x : M), (l.map fun _ => b).foldl op x = (fun a => op a b)^[l.length] x
  | [], x => rfl
  | _ :: l, x => by
      rw [List.map_cons, List.foldl_cons, foldl_const b l, List.length_cons,
        Function.iterate_succ_apply]

/-- Right translation by `b`, iterated `|w|` times, is the identity (the law with every letter
equal to `b`). -/
theorem iterate_eq_id (hM : MModels op [lawW w]) (b x : M) :
    (fun a => op a b)^[w.length] x = x := by
  have := hM (lawW w) (List.mem_singleton.2 rfl) (fun k => if k = 0 then x else b)
  simp only [lawW, MagmaTerm.eval, ↓reduceIte] at this
  rw [eval_comb] at this
  simp only [Nat.add_one_ne_zero, ↓reduceIte] at this
  rw [foldl_const] at this
  exact this.symm

theorem length_succ (hw : w ≠ []) : ∃ k, w.length = k + 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a l => exact ⟨l.length, rfl⟩

/-- Right translation by `b` as a permutation. -/
def rho (hw : w ≠ []) (hM : MModels op [lawW w]) (b : M) : Equiv.Perm M where
  toFun a := op a b
  invFun a := (fun a => op a b)^[w.length - 1] a
  left_inv a := by
    obtain ⟨k, hk⟩ := length_succ hw
    have := iterate_eq_id op hM b a
    rw [hk, Function.iterate_succ_apply] at this
    simpa [hk] using this
  right_inv a := by
    obtain ⟨k, hk⟩ := length_succ hw
    have := iterate_eq_id op hM b a
    rw [hk, Function.iterate_succ_apply'] at this
    simpa [hk] using this

theorem rho_apply (hw : w ≠ []) (hM : MModels op [lawW w]) (a b : M) :
    rho op hw hM b a = op a b := rfl

/-- The product of inverse translations along a list, inverted, is the left fold. -/
theorem prod_inv_apply (hw : w ≠ []) (hM : MModels op [lawW w]) :
    ∀ (l : List M) (x : M), ((l.map fun b => (rho op hw hM b)⁻¹).prod)⁻¹ x = l.foldl op x
  | [], x => by simp
  | b :: l, x => by
      rw [List.map_cons, List.prod_cons, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
        rho_apply, prod_inv_apply hw hM l (op x b), List.foldl_cons]

/-- The permutation spelled by a word over any alphabet `Fin k`, letters read through `γ`. -/
def pw (hw : w ≠ []) (hM : MModels op [lawW w]) (γ : ℕ → M) {k : ℕ} (l : List (Fin k)) :
    Equiv.Perm M :=
  (l.map fun i => (rho op hw hM (γ (i.val + 1)))⁻¹).prod

theorem pw_inv_apply (hw : w ≠ []) (hM : MModels op [lawW w]) (γ : ℕ → M) {k : ℕ}
    (l : List (Fin k)) (x : M) :
    (pw op hw hM γ l)⁻¹ x = (l.map fun i => γ (i.val + 1)).foldl op x := by
  rw [pw, ← prod_inv_apply op hw hM, List.map_map]
  rfl

/-- The law itself: the permutation spelled by `w` is the identity, for every assignment. -/
theorem pw_law (hw : w ≠ []) (hM : MModels op [lawW w]) (γ : ℕ → M) : pw op hw hM γ w = 1 := by
  refine inv_eq_one.1 (Equiv.ext fun x => ?_)
  rw [pw_inv_apply]
  have := hM (lawW w) (List.mem_singleton.2 rfl) (fun k => if k = 0 then x else γ k)
  simp only [lawW, MagmaTerm.eval, ↓reduceIte] at this
  rw [eval_comb] at this
  simp only [Nat.add_one_ne_zero, ↓reduceIte] at this
  exact this.symm

/-- The homomorphism `G_w(n) → Perm M`: letter `j` acts as the inverse of right translation by
the value of `y_j`. -/
def toPerm (hw : w ≠ []) (hM : MModels op [lawW w]) (γ : ℕ → M) : G w n →* Equiv.Perm M :=
  PresentedGroup.toGroup (f := fun j : Fin n => (rho op hw hM (γ (j.val + 1)))⁻¹) (by
    rintro _ ⟨a, rfl⟩
    rw [map_list_prod, List.map_map]
    let δ : ℕ → M := fun k => if h : k - 1 < m then γ ((a ⟨k - 1, h⟩).val + 1) else γ 0
    have h := pw_law op hw hM δ
    rw [pw] at h
    rw [← h]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [δ, FreeGroup.lift_apply_of, i.isLt])

theorem toPerm_word (hw : w ≠ []) (hM : MModels op [lawW w]) (γ : ℕ → M) (v : List (Fin n)) :
    toPerm op hw hM γ (word w v) = pw op hw hM γ v := by
  rw [word, map_list_prod, List.map_map, pw]
  congr 1

/-- In any model, the query evaluates through the permutation group. -/
theorem eval_query (hw : w ≠ []) (hM : MModels op [lawW w]) (γ : ℕ → M) (v : List (Fin n)) :
    (query v).eval op γ = (toPerm op hw hM γ (word w v))⁻¹ (γ 0) := by
  rw [toPerm_word, pw_inv_apply, query, eval_comb]

/-- Rotations are consequences. Every model of `L_w` satisfies `L_{rotate w}`. -/
theorem models_rotate (hw : w ≠ []) (hM : MModels op [lawW w]) (j : ℕ) :
    MModels op [lawW (w.rotate j)] := by
  intro r hr γ
  rw [List.mem_singleton] at hr
  subst hr
  show γ 0 = (comb (.var 0) ((w.rotate j).map yv)).eval op γ
  rw [eval_comb, ← pw_inv_apply op hw hM γ]
  have hlaw := pw_law op hw hM γ
  rw [List.rotate_eq_drop_append_take_mod]
  set i := j % w.length
  have happ : ∀ l1 l2 : List (Fin m),
      pw op hw hM γ (l1 ++ l2) = pw op hw hM γ l1 * pw op hw hM γ l2 := by
    intro l1 l2
    rw [pw, pw, pw, List.map_append, List.prod_append]
  have hsplit := happ (w.take i) (w.drop i)
  rw [List.take_append_drop] at hsplit
  rw [hsplit] at hlaw
  rw [happ, eq_inv_of_mul_eq_one_left hlaw, mul_inv_cancel, inv_one]
  rfl

end Model

/-! ## The theorems -/

theorem nil_of_fin_zero (v : List (Fin 0)) : v = [] := by
  cases v with
  | nil => rfl
  | cons i _ => exact i.elim0

/-- Derivability is the word problem of `G_w(n)`. -/
theorem derives_iff (w : List (Fin m)) (hw : w ≠ []) (v v' : List (Fin n)) :
    Derives [lawW w] (query v) (query v') ↔ word w v = word w v' := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [nil_of_fin_zero v, nil_of_fin_zero v']
    · have := sound h _ (opQ_models w (MonoidHom.id (G w n)))
        (fun k => ((1 : G w n), asg ⟨0, hn⟩ k))
      rw [opQ_query w (MonoidHom.id _) ⟨0, hn⟩, opQ_query w (MonoidHom.id _) ⟨0, hn⟩] at this
      exact (Prod.ext_iff.1 this).1
  · intro h
    refine (derives_iff_valid _ _ _).2 fun M op hM γ => ?_
    rw [eval_query op hw hM, eval_query op hw hM, h]

/-- Finite separation is the profinite word problem of `G_w(n)`. -/
theorem finSep_iff (w : List (Fin m)) (hw : w ≠ []) (v v' : List (Fin n)) :
    FinSepM [lawW w] (query v) (query v') ↔
      ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G w n →* Q), φ (word w v) ≠ φ (word w v') := by
  constructor
  · rintro ⟨M, hfin, op, hM, γ, hne⟩
    refine ⟨Equiv.Perm M, inferInstance, inferInstance, toPerm op hw hM γ, fun h => hne ?_⟩
    rw [eval_query op hw hM, eval_query op hw hM, h]
  · rintro ⟨Q, _, _, φ, hne⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by rw [nil_of_fin_zero v, nil_of_fin_zero v']) hne
    · refine ⟨Q × Fin n, inferInstance, _, opQ_models w φ, fun k => ((1 : Q), asg ⟨0, hn⟩ k),
        fun h => hne ?_⟩
      rw [opQ_query w φ ⟨0, hn⟩, opQ_query w φ ⟨0, hn⟩] at h
      exact (Prod.ext_iff.1 h).1

/-- Every element of `G_w(n)` is spelled by a word: each generator has finite order `|w|`. -/
theorem word_surjective (w : List (Fin m)) (hw : w ≠ []) (g : G w n) :
    ∃ u : List (Fin n), word w u = g := by
  obtain ⟨k, hk⟩ := length_succ hw
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ g
  induction z using FreeGroup.induction_on with
  | one => exact ⟨[], by simp [word]⟩
  | of x => exact ⟨[x], by simp [word, PresentedGroup.of]⟩
  | inv_of x _ =>
      refine ⟨List.replicate k x, ?_⟩
      have hpow : (PresentedGroup.of x : G w n) ^ (k + 1) = 1 := by
        have := word_rel (n := n) w (fun _ => x)
        rw [List.map_const', List.prod_replicate, hk] at this
        exact this
      rw [pow_succ] at hpow
      rw [word, List.map_replicate, List.prod_replicate, eq_inv_of_mul_eq_one_left hpow, map_inv]
      rfl
  | mul x y hx hy =>
      obtain ⟨u1, h1⟩ := hx
      obtain ⟨u2, h2⟩ := hy
      exact ⟨u1 ++ u2, by rw [word, List.map_append, List.prod_append, ← word, ← word, h1, h2,
        map_mul]⟩

/-- On right-comb identities, the finite theory of `L_w` is its equational theory iff `G_w(n)` is
residually finite. -/
theorem finite_theory_iff_resFin (w : List (Fin m)) (hw : w ≠ []) :
    (∀ v v' : List (Fin n), ¬ FinSepM [lawW w] (query v) (query v') →
        Derives [lawW w] (query v) (query v')) ↔ ResFin (G w n) := by
  constructor
  · intro hC g hg
    obtain ⟨u, rfl⟩ := word_surjective w hw g
    by_contra hno
    have hns : ¬ FinSepM [lawW w] (query u) (query ([] : List (Fin n))) := by
      rw [finSep_iff w hw]
      rintro ⟨Q, _, _, φ, hφ⟩
      exact hno ⟨Q, inferInstance, inferInstance, φ, by simpa [word] using hφ⟩
    have := (derives_iff w hw u ([] : List (Fin n))).1 (hC u [] hns)
    exact hg (by simpa [word] using this)
  · intro hR v v' hns
    rw [derives_iff w hw]
    by_contra hne
    obtain ⟨Q, _, _, φ, hφ⟩ := hR (word w v * (word w v')⁻¹) (fun h => hne (mul_inv_eq_one.1 h))
    exact hns ((finSep_iff w hw v v').2
      ⟨Q, inferInstance, inferInstance, φ, fun h => hφ (by rw [map_mul, map_inv, h, mul_inv_cancel])⟩)

/-- Laws that hold in every model of `E` can be dropped from a derivation. -/
theorem derives_of_consequences {E R : List (MagmaTerm × MagmaTerm)}
    (hR : ∀ r ∈ R, ∀ (M : Type) (op : M → M → M), MModels op E → ∀ γ : ℕ → M,
      r.1.eval op γ = r.2.eval op γ)
    {s t : MagmaTerm} (h : Derives (E ++ R) s t) : Derives E s t := by
  refine (derives_iff_valid _ _ _).2 fun M op hM γ => sound h op ?_ γ
  intro r hr
  rcases List.mem_append.1 hr with h1 | h2
  · exact hM r h1
  · exact hR r h2 M op hM

/-- The rotations of `L_w`. -/
def rotW (w : List (Fin m)) : List (MagmaTerm × MagmaTerm) := (List.range w.length).map fun j => lawW (w.rotate j)

/-- If `L_w` and its rotations give all identities of the finite models of `L_w`, then every
`G_w(n)` is residually finite. -/
theorem resFin_of_rotations_complete (w : List (Fin m)) (hw : w ≠ [])
    (hC1 : ∀ s t : MagmaTerm, ¬ FinSepM [lawW w] s t → Derives ([lawW w] ++ rotW w) s t) :
    ResFin (G w n) := by
  refine (finite_theory_iff_resFin w hw).1 fun v v' hns =>
    derives_of_consequences (fun r hr M op hM γ => ?_) (hC1 _ _ hns)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
  exact models_rotate op hw hM j _ (List.mem_singleton.2 rfl) γ

/-- Decidability transfers. Finite separation of right-comb queries for the single law `L_w`
is decidable iff the profinite word problem of `G_w(n)` is (the two predicates are equal). -/
theorem computable_iff (w : List (Fin m)) (hw : w ≠ []) :
    ComputablePred (fun p : List (Fin n) × List (Fin n) =>
        FinSepM [lawW w] (query p.1) (query p.2)) ↔
      ComputablePred (fun p : List (Fin n) × List (Fin n) =>
        ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G w n →* Q),
          φ (word w p.1) ≠ φ (word w p.2)) := by
  have : (fun p : List (Fin n) × List (Fin n) => FinSepM [lawW w] (query p.1) (query p.2)) =
      (fun p => ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G w n →* Q),
          φ (word w p.1) ≠ φ (word w p.2)) :=
    funext fun p => propext (finSep_iff w hw p.1 p.2)
  rw [this]

/-! ## The law `x = (x ⋆ y) ⋆ y` (`w = y₁ y₁`): both directions exercised -/

/-- The law itself, recovered from the group side: `y₁ y₁ = 1` in `G_w(1)`. -/
theorem sq_law_derives :
    Derives [lawW [(0 : Fin 1), 0]] (query [(0 : Fin 1), 0]) (query ([] : List (Fin 1))) := by
  rw [derives_iff _ (List.cons_ne_nil _ _)]
  have := word_rel (n := 1) [(0 : Fin 1), 0] (fun _ => 0)
  simpa [word] using this

/-- The generator images in `S₃`: two transpositions. -/
def sqGen : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]

/-- The homomorphism `G_{y₁y₁}(2) → S₃`. -/
def sqHom : G [(0 : Fin 1), 0] 2 →* Equiv.Perm (Fin 3) :=
  PresentedGroup.toGroup (f := sqGen) (by
    rintro _ ⟨a, rfl⟩
    have h : ∀ j : Fin 2, sqGen j * sqGen j = 1 := by decide
    simpa [FreeGroup.lift_apply_of] using h (a 0))

/-- A finite model of `x = (x ⋆ y) ⋆ y` separates `x ⋆ y₁ ⋆ y₂` from `x ⋆ y₂ ⋆ y₁`
(through `S₃`; the model is `S₃ × Fin 2`). -/
theorem sq_law_separates :
    FinSepM [lawW [(0 : Fin 1), 0]] (query [(0 : Fin 2), 1]) (query [(1 : Fin 2), 0]) := by
  rw [finSep_iff _ (List.cons_ne_nil _ _)]
  refine ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, sqHom, ?_⟩
  have h : sqGen 0 * sqGen 1 ≠ sqGen 1 * sqGen 0 := by decide
  simpa [word, sqHom, PresentedGroup.toGroup.of] using h

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws
