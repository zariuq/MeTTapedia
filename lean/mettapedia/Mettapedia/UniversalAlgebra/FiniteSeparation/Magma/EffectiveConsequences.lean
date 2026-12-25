module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Terms
public import Mathlib.Computability.Halting
public import Mathlib.Computability.RE
public import Mathlib.Data.Fintype.Pi

/-!
# Consequences of undecidable finite separation

Let `P e ↔ ∃ n, Q e n` where `Q e n` says "a separator with at most `n + 1` elements
exists". The abstract part (sections 1–2) assumes only that `Q` is a computable predicate of
`(e, n)` and that `P` is not computable, and proves:

* `re_of_exists`: `P` is r.e. (search over `n`);
* `compl_not_re`: the complement of `P` is not r.e.;
* `no_complete_negative_system`: there is no computable certificate relation `C` with
  `¬ P e ↔ ∃ c, C e c` (no uniformly effective complete negative proof system);
* `no_computable_bound`: no computable `b` makes `Q e (b e)` hold whenever `P e` holds,
  i.e. no computable bound on the size of a least separator.

Section 3: any finite separator is isomorphic to one whose carrier is `Fin (n + 1)`
(`finSepM_iff_within`). So the abstract part applies to a family of pairs of terms as soon as
checking all tables with `n + 1` elements is computable in `(e, n)`. This is proved for the
families used here in `Encodings.BoundedChecking`, `SingleLaw.Effective` and
`ConvergentRules.SingleRuleUndecidable`.

What this does **not** show: that no particular presentation admits a complete method, or
that a prover fails on a given input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.EffectiveConsequences

variable {Q : ℕ → ℕ → Prop}

/-! ## 1. Abstract search -/

/-- A search over a computable bounded check is r.e. -/
theorem re_of_exists (hQ : ComputablePred (fun p : ℕ × ℕ => Q p.1 p.2)) :
    REPred (fun e => ∃ n, Q e n) := by
  obtain ⟨hdec, hc⟩ := hQ
  let p : ℕ → ℕ →. Bool := fun e n => Part.some (@decide (Q e n) (hdec (e, n)))
  have hp : Partrec₂ p := hc.partrec
  have hre := Partrec.dom_re (Partrec.rfind hp)
  have heq : (fun e => (Nat.rfind (p e)).Dom) = (fun e => ∃ n, Q e n) := by
    funext e
    apply propext
    rw [Nat.rfind_dom]
    constructor
    · rintro ⟨n, hn, -⟩
      refine ⟨n, ?_⟩
      have := Part.mem_some_iff.mp hn
      exact @of_decide_eq_true _ (hdec (e, n)) this.symm
    · rintro ⟨n, hn⟩
      refine ⟨n, Part.mem_some_iff.mpr (@decide_eq_true _ (hdec (e, n)) hn).symm, fun _ => trivial⟩
  rwa [heq] at hre

/-- If the bounded check is computable and the search is not, the complement is not r.e. -/
theorem compl_not_re (hQ : ComputablePred (fun p : ℕ × ℕ => Q p.1 p.2))
    (hnot : ¬ ComputablePred (fun e => ∃ n, Q e n)) : ¬ REPred (fun e => ¬ ∃ n, Q e n) := by
  intro hc
  apply hnot
  classical
  exact ComputablePred.computable_iff_re_compl_re.mpr ⟨re_of_exists hQ, hc⟩

/-- No uniformly effective complete negative proof system: no computable relation `C` whose
certificates exist exactly for the negative instances. -/
theorem no_complete_negative_system (hQ : ComputablePred (fun p : ℕ × ℕ => Q p.1 p.2))
    (hnot : ¬ ComputablePred (fun e => ∃ n, Q e n)) :
    ¬ ∃ C : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => C p.1 p.2) ∧
      ∀ e, (¬ ∃ n, Q e n) ↔ ∃ c, C e c := by
  rintro ⟨C, hC, hiff⟩
  apply compl_not_re hQ hnot
  have h := re_of_exists hC
  have heq : (fun e => ∃ c, C e c) = (fun e => ¬ ∃ n, Q e n) :=
    funext fun e => propext (hiff e).symm
  rwa [heq] at h

/-- No computable bound on the size of a least separator. -/
theorem no_computable_bound (hQ : ComputablePred (fun p : ℕ × ℕ => Q p.1 p.2))
    (hnot : ¬ ComputablePred (fun e => ∃ n, Q e n)) :
    ¬ ∃ b : ℕ → ℕ, Computable b ∧ ∀ e, (∃ n, Q e n) → Q e (b e) := by
  rintro ⟨b, hb, hbound⟩
  apply hnot
  obtain ⟨hdec, hc⟩ := hQ
  refine ⟨fun e => haveI : Decidable (Q e (b e)) := hdec (e, b e)
    decidable_of_iff (Q e (b e)) ⟨fun h => ⟨_, h⟩, hbound e⟩, ?_⟩
  refine (hc.comp (Computable.pair Computable.id hb)).of_eq fun e => ?_
  exact decide_eq_decide.mpr ⟨fun h => ⟨_, h⟩, hbound e⟩

/-! ## 2. Models on `Fin (n + 1)` -/

/-- A separator on the carrier `Fin (n + 1)`. -/
def FinSepWithin (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) (n : ℕ) : Prop :=
  ∃ op : Fin (n + 1) → Fin (n + 1) → Fin (n + 1), MModels op E ∧
    ∃ γ : ℕ → Fin (n + 1), s.eval op γ ≠ t.eval op γ

theorem eval_transport {M M' : Type} (e : M ≃ M') (op : M → M → M) (γ : ℕ → M) :
    ∀ u : MagmaTerm, u.eval (fun x y => e (op (e.symm x) (e.symm y))) (fun n => e (γ n)) =
      e (u.eval op γ)
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.eval, eval_transport e op γ a, eval_transport e op γ b,
      Equiv.symm_apply_apply]

/-- Relabeling. A finite separator exists iff one exists on some `Fin (n + 1)`. -/
theorem finSepM_iff_within (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    FinSepM E s t ↔ ∃ n, FinSepWithin E s t n := by
  constructor
  · rintro ⟨M, hM, op, hE, γ, hne⟩
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin M
    have hk : 0 < k := Fin.pos_iff_nonempty.mpr ⟨e (γ 0)⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine ⟨n, fun x y => e (op (e.symm x) (e.symm y)), ?_, fun m => e (γ m), ?_⟩
    · intro r hr δ
      have h1 := eval_transport e op (fun m => e.symm (δ m)) r.1
      have h2 := eval_transport e op (fun m => e.symm (δ m)) r.2
      simp only [Equiv.apply_symm_apply] at h1 h2
      rw [h1, h2, hE r hr]
    · rw [eval_transport, eval_transport]
      exact fun h => hne (e.injective h)
  · rintro ⟨n, op, hE, γ, hne⟩
    exact ⟨Fin (n + 1), inferInstance, op, hE, γ, hne⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.EffectiveConsequences
