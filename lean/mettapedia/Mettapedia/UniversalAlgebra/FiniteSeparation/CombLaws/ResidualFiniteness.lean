module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.PowerLaws
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Substitution

/-!
# The converse: residual finiteness gives the finite theory on every identity

For a right-comb law `L_w` (`w ≠ []`):

* `finSepM_of_not_derives_of_resFin`: if every `G_w(N)` is residually finite, then any two terms that are not derivably
  equal are separated by a finite model of `L_w` — on **all** identities, not only right combs;
* `finite_theory_iff_all_resFin`: **the finite theory of `L_w` is its equational theory iff every
  `G_w(N)` is residually finite.** By `models_rotate` the rotations of `L_w` add nothing to this.

Proof of `finSepM_of_not_derives_of_resFin`, by induction on depth. Terms with different head variables are separated
by the left projection. Otherwise a finite product of models separates every non-derivable pair
of argument subterms (induction). Index the argument values by generators of `G_w(N)`; if the two
spine words were equal in `G_w(N)`, `derives_iff`, substitution and congruence would
derive `s ≈ t`. So they differ, residual finiteness separates them in a finite quotient `Q`, and
the twisted product `M × Q`, `(a, q) ⋆ (b, q') = (a ⋆ b, q · π(b))`, separates `s` from `t`.

Corollary `resFin_powerLaw`: free products of copies of `ℤ/k` (the groups `G_{yᵏ}(N)`) are
residually finite, derived from `CombLaws.PowerLaws`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws

open Magma Encodings.BinaryConstantFree
open CombLaws.InvolutiveLaw (depth)

variable {m : ℕ}

/-! ## Right-comb decomposition of terms -/

/-- The head variable. -/
def head : MagmaTerm → ℕ
  | .var n => n
  | .ap a _ => head a

/-- The right factors along the spine. -/
def args : MagmaTerm → List MagmaTerm
  | .var _ => []
  | .ap a b => args a ++ [b]

theorem foldl_head_args : ∀ t : MagmaTerm, (args t).foldl MagmaTerm.ap (.var (head t)) = t
  | .var _ => rfl
  | .ap a b => by rw [args, head, List.foldl_append, foldl_head_args a]; rfl

theorem depth_lt_of_mem_args : ∀ {t u : MagmaTerm}, u ∈ args t → depth u < depth t
  | .var _, _, h => by simp [args] at h
  | .ap a b, u, h => by
      rw [args, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · have := depth_lt_of_mem_args h
        simp only [depth]
        omega
      · simp only [depth]
        omega

theorem derives_foldl {E : List (MagmaTerm × MagmaTerm)} {l l' : List MagmaTerm} (hl : List.Forall₂ (Derives E) l l') :
    ∀ {h h' : MagmaTerm}, Derives E h h' → Derives E (l.foldl MagmaTerm.ap h) (l'.foldl MagmaTerm.ap h') := by
  induction hl with
  | nil => intro h h' hh; exact hh
  | cons hx _ ih => intro h h' hh; exact ih (Derives.cong hh hx)

theorem forall₂_map_self {α β : Type} {R : α → β → Prop} {f : α → β} :
    ∀ {l : List α}, (∀ u ∈ l, R u (f u)) → List.Forall₂ R l (l.map f)
  | [], _ => List.Forall₂.nil
  | u :: _, h => List.Forall₂.cons (h u List.mem_cons_self)
      (forall₂_map_self fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem subst_foldl (σ : ℕ → MagmaTerm) : ∀ (l : List MagmaTerm) (h : MagmaTerm),
    (l.foldl MagmaTerm.ap h).subst σ = (l.map fun u => u.subst σ).foldl MagmaTerm.ap (h.subst σ)
  | [], _ => rfl
  | u :: l, h => by
      rw [List.foldl_cons, subst_foldl σ l, List.map_cons, List.foldl_cons]
      rfl

/-! ## Models: left projection, products, twisted products -/

theorem eval_left {M : Type} (γ : ℕ → M) : ∀ t : MagmaTerm, t.eval (fun a _ => a) γ = γ (head t)
  | .var _ => rfl
  | .ap a _ => eval_left γ a

theorem foldl_left {α M : Type} (x : M) : ∀ l : List α, l.foldl (fun a _ => a) x = x
  | [] => rfl
  | _ :: l => foldl_left x l

/-- Different head variables are separated by the left projection on `Bool`. -/
theorem sep_heads {w : List (Fin m)} {s t : MagmaTerm} (h : head s ≠ head t) : FinSepM [lawW w] s t := by
  refine ⟨Bool, inferInstance, fun a _ => a, ?_, fun n => decide (n = head s), ?_⟩
  · intro r hr γ
    rw [List.mem_singleton] at hr
    subst hr
    show γ 0 = (comb (.var 0) (w.map yv)).eval _ γ
    rw [eval_comb, foldl_left]
  · rw [eval_left, eval_left]
    simp [Ne.symm h]

def prodOp {M₁ M₂ : Type} (op₁ : M₁ → M₁ → M₁) (op₂ : M₂ → M₂ → M₂) (a b : M₁ × M₂) : M₁ × M₂ :=
  (op₁ a.1 b.1, op₂ a.2 b.2)

theorem eval_prod {M₁ M₂ : Type} (op₁ : M₁ → M₁ → M₁) (op₂ : M₂ → M₂ → M₂) (γ : ℕ → M₁ × M₂) :
    ∀ t : MagmaTerm, t.eval (prodOp op₁ op₂) γ =
      (t.eval op₁ fun n => (γ n).1, t.eval op₂ fun n => (γ n).2)
  | .var _ => rfl
  | .ap a b => by
      simp only [MagmaTerm.eval, eval_prod op₁ op₂ γ a, eval_prod op₁ op₂ γ b, prodOp]

theorem models_prod {E : List (MagmaTerm × MagmaTerm)} {M₁ M₂ : Type} {op₁ : M₁ → M₁ → M₁}
    {op₂ : M₂ → M₂ → M₂} (h₁ : MModels op₁ E) (h₂ : MModels op₂ E) :
    MModels (prodOp op₁ op₂) E := by
  intro r hr γ
  rw [eval_prod, eval_prod, h₁ r hr, h₂ r hr]

/-- One finite model separates every non-derivable pair of a finite list, if each such pair is
separated by some finite model. -/
theorem sep_list (E : List (MagmaTerm × MagmaTerm)) : ∀ P : List (MagmaTerm × MagmaTerm),
    (∀ p ∈ P, ¬ Derives E p.1 p.2 → FinSepM E p.1 p.2) →
    ∃ (M : Type) (_ : Finite M) (op : M → M → M), MModels op E ∧
      ∃ γ : ℕ → M, ∀ p ∈ P, ¬ Derives E p.1 p.2 → p.1.eval op γ ≠ p.2.eval op γ
  | [], _ => ⟨Unit, inferInstance, fun _ _ => (), fun _ _ _ => rfl, fun _ => (), by simp⟩
  | p :: P, h => by
      obtain ⟨M, hMf, op, hop, γ, hγ⟩ := sep_list E P (fun q hq => h q (List.mem_cons_of_mem _ hq))
      by_cases hp : Derives E p.1 p.2
      · refine ⟨M, hMf, op, hop, γ, fun q hq hnd => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd hp hnd
        · exact hγ q hq hnd
      · obtain ⟨M', hMf', op', hop', γ', hne'⟩ := h p List.mem_cons_self hp
        refine ⟨M × M', inferInstance, prodOp op op', models_prod hop hop', fun n => (γ n, γ' n),
          fun q hq hnd heq => ?_⟩
        rw [eval_prod, eval_prod] at heq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hne' (congrArg Prod.snd heq)
        · exact hγ q hq hnd (congrArg Prod.fst heq)

/-- The twisted product: the second coordinate records the right factors through `f`. -/
def twistOp {M Q : Type} [Group Q] (op : M → M → M) (f : M → Q) (a b : M × Q) : M × Q :=
  (op a.1 b.1, a.2 * f b.1)

theorem foldl_twist {M Q : Type} [Group Q] (op : M → M → M) (f : M → Q) :
    ∀ (l : List (M × Q)) (a : M × Q), l.foldl (twistOp op f) a =
      ((l.map Prod.fst).foldl op a.1, a.2 * (l.map fun b => f b.1).prod)
  | [], a => by simp
  | b :: l, a => by
      rw [List.foldl_cons, foldl_twist op f l]
      simp [twistOp, mul_assoc]

theorem eval_twist_fst {M Q : Type} [Group Q] (op : M → M → M) (f : M → Q) (γ : ℕ → M × Q) :
    ∀ t : MagmaTerm, (t.eval (twistOp op f) γ).1 = t.eval op fun n => (γ n).1
  | .var _ => rfl
  | .ap a b => by
      simp only [MagmaTerm.eval, twistOp, eval_twist_fst op f γ a, eval_twist_fst op f γ b]

theorem twist_models {M Q : Type} [Group Q] {w : List (Fin m)} {N : ℕ} {op : M → M → M}
    (hop : MModels op [lawW w]) (φ : G w N →* Q) (c : M → Fin N) :
    MModels (twistOp op fun x => φ (PresentedGroup.of (c x))) [lawW w] := by
  intro r hr γ
  rw [List.mem_singleton] at hr
  subst hr
  show γ 0 = (comb (.var 0) (w.map yv)).eval _ γ
  rw [eval_comb, foldl_twist]
  refine Prod.ext ?_ ?_
  · have := hop (lawW w) (List.mem_singleton.2 rfl) (fun n => (γ n).1)
    rw [show (lawW w).2 = comb (.var 0) (w.map yv) from rfl, eval_comb] at this
    rw [List.map_map]
    exact this
  · have h1 : (w.map fun i => (γ (i.val + 1))).map (fun b => φ (PresentedGroup.of (c b.1))) =
        (w.map fun i => (PresentedGroup.of (c (γ (i.val + 1)).1) : G w N)).map φ := by
      rw [List.map_map, List.map_map]
      rfl
    show (γ 0).2 = (γ 0).2 * _
    rw [h1, ← map_list_prod, word_rel w (fun i => c (γ (i.val + 1)).1), map_one, mul_one]

/-! ## The converse -/

/-- Residual finiteness of every `G_w(N)` gives finite separation of every non-derivable
pair. -/
theorem finSepM_of_not_derives_of_resFin (w : List (Fin m)) (hw : w ≠ []) (hR : ∀ N, ResFin (G w N)) :
    ∀ (d : ℕ) (s t : MagmaTerm), depth s ≤ d → depth t ≤ d → ¬ Derives [lawW w] s t →
      FinSepM [lawW w] s t := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s t hs ht hnd
  by_cases hh : head s = head t
  swap
  · exact sep_heads hh
  -- the argument subterms, and one model separating all their non-derivable pairs
  let U := args s ++ args t
  have hU : ∀ u ∈ U, depth u < d := by
    intro u hu
    rcases List.mem_append.1 hu with h | h
    · exact lt_of_lt_of_le (depth_lt_of_mem_args h) hs
    · exact lt_of_lt_of_le (depth_lt_of_mem_args h) ht
  let P : List (MagmaTerm × MagmaTerm) := U.flatMap fun u => U.map fun u' => (u, u')
  have hP : ∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U := by
    intro p hp
    obtain ⟨u, hu, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hp
    exact ⟨hu, hu'⟩
  obtain ⟨M, hMf, op, hop, γ, hγ⟩ := sep_list [lawW w] P (fun p hp hnd' =>
    ih (max (depth p.1) (depth p.2)) (max_lt (hU _ (hP p hp).1) (hU _ (hP p hp).2)) p.1 p.2
      (le_max_left _ _) (le_max_right _ _) hnd')
  have hval : ∀ u ∈ U, ∀ u' ∈ U, u.eval op γ = u'.eval op γ → Derives [lawW w] u u' := by
    intro u hu u' hu' he
    by_contra hn
    exact hγ (u, u') (List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨u', hu', rfl⟩⟩) hn he
  -- some argument exists (else `s = t`)
  have hUne : U ≠ [] := by
    intro hnil
    have hs0 : args s = [] := (List.append_eq_nil_iff.1 hnil).1
    have ht0 : args t = [] := (List.append_eq_nil_iff.1 hnil).2
    apply hnd
    rw [← foldl_head_args s, ← foldl_head_args t, hs0, ht0, hh]
    exact Derives.refl _
  let N := U.length
  have hN : 0 < N := List.length_pos_of_ne_nil hUne
  -- index of a value: some position of `U` with that value
  classical
  let c : M → Fin N := fun x =>
    if h : ∃ j : Fin N, (U.get j).eval op γ = x then Classical.choose h else ⟨0, hN⟩
  have hc : ∀ u ∈ U, (U.get (c (u.eval op γ))).eval op γ = u.eval op γ := by
    intro u hu
    obtain ⟨j, hj⟩ := List.get_of_mem hu
    have hex : ∃ j : Fin N, (U.get j).eval op γ = u.eval op γ := ⟨j, by rw [hj]⟩
    simp only [c, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hcU : ∀ j : Fin N, U.get j ∈ U := fun j => List.get_mem U j
  -- the spine words
  let ws : List (Fin N) := (args s).map fun u => c (u.eval op γ)
  let wt : List (Fin N) := (args t).map fun u => c (u.eval op γ)
  have hne : word w ws ≠ word w wt := by
    intro heq
    apply hnd
    have hd := (derives_iff w hw ws wt).2 heq
    let σ : ℕ → MagmaTerm := fun n => if n = 0 then .var (head s) else
      if h : n - 1 < N then U.get ⟨n - 1, h⟩ else .var 0
    have hq : ∀ v : List (Fin N),
        (query v).subst σ = (v.map fun j => U.get j).foldl MagmaTerm.ap (.var (head s)) := by
      intro v
      rw [query, comb, subst_foldl, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp [σ, yv, MagmaTerm.subst, j.isLt]
    have hsub := derives_subst_all hd σ
    rw [hq, hq] at hsub
    have side : ∀ (x : MagmaTerm) (hx : args x ⊆ U),
        List.Forall₂ (Derives [lawW w]) (args x)
          ((args x).map fun u => U.get (c (u.eval op γ))) := by
      intro x hx
      exact forall₂_map_self fun u hu =>
        hval u (hx hu) _ (hcU _) (hc u (hx hu)).symm
    have es := derives_foldl (side s fun u hu => List.mem_append_left _ hu)
      (Derives.refl (.var (head s)))
    have et := derives_foldl (side t fun u hu => List.mem_append_right _ hu)
      (Derives.refl (.var (head t)))
    rw [foldl_head_args] at es et
    rw [← hh] at et
    simp only [ws, wt, List.map_map] at hsub
    exact Derives.trans es (Derives.trans hsub (Derives.symm et))
  -- separate the spine words in a finite quotient
  obtain ⟨Q, hQg, hQf, φ, hφ⟩ := hR N (word w ws * (word w wt)⁻¹)
    (fun h1 => hne (mul_inv_eq_one.1 h1))
  have hφ' : φ (word w ws) ≠ φ (word w wt) := fun h1 =>
    hφ (by rw [map_mul, map_inv, h1, mul_inv_cancel])
  -- the twisted product separates `s` from `t`
  refine ⟨M × Q, inferInstance, twistOp op fun x => φ (PresentedGroup.of (c x)),
    twist_models hop φ c, fun n => (γ n, 1), fun heq => hφ' ?_⟩
  have snd : ∀ x : MagmaTerm, (x.eval (twistOp op fun x => φ (PresentedGroup.of (c x)))
      fun n => (γ n, 1)).2 = φ (word w ((args x).map fun u => c (u.eval op γ))) := by
    intro x
    conv_lhs => rw [← foldl_head_args x]
    rw [eval_foldl, foldl_twist, word, map_list_prod]
    simp only [MagmaTerm.eval, one_mul, List.map_map]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    simp [Function.comp, eval_twist_fst]
  have := congrArg Prod.snd heq
  rwa [snd s, snd t] at this

/-- The finite theory of `L_w` is its equational theory iff every `G_w(N)` is residually
finite. -/
theorem finite_theory_iff_all_resFin (w : List (Fin m)) (hw : w ≠ []) :
    (∀ s t : MagmaTerm, ¬ FinSepM [lawW w] s t → Derives [lawW w] s t) ↔ ∀ N, ResFin (G w N) := by
  constructor
  · intro h N
    exact (finite_theory_iff_resFin w hw).1 fun v v' hns => h _ _ hns
  · intro hR s t hns
    by_contra hnd
    exact hns (finSepM_of_not_derives_of_resFin w hw hR (max (depth s) (depth t)) s t (le_max_left _ _)
      (le_max_right _ _) hnd)

/-- Corollary: free products of copies of `ℤ/k` are residually finite, from the decided power
laws (`G_{yᵏ}(N) = ⟨y₁, …, y_N | yᵢᵏ⟩`). -/
theorem resFin_powerLaw {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ResFin (G (List.replicate k (0 : Fin 1)) N) := by
  have hw : List.replicate k (0 : Fin 1) ≠ [] := by
    cases k with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  refine (finite_theory_iff_all_resFin _ hw).1 (fun s t hns => ?_) N
  by_contra hnd
  exact hns ((CombLaws.PowerLaws.finSep_iff_not_derives hk s t).2 hnd)

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws
