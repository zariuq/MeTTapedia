module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Computability.Halting
public import Mathlib.Computability.RE
public import Mathlib.Computability.TuringMachine.Config
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.FinCases

/-!
# A fixed convergent rewrite system with undecidable finite separation

Main theorem: `fixed_system_undecidable`.

There is a fixed finite rewrite system `RS` (38 rules over a finite signature) that terminates
and is confluent, on ground terms and on terms with variables, and a fixed ground term `C`,
such that for every `e : ℕ` the terms `N(C, halt, [e], hnil)` and `acc` are distinct normal
forms (so they are not equal modulo `RS`), while the predicate "some finite model of `RS`
keeps them apart" is not computable in `e`.

Universality comes from Mathlib's continuation machine `Turing.ToPartrec`
and its universal code; the recursive inseparability of `{e | U e = 0}` and `{e | U e = 1}`
is proved below by diagonalisation.

Outline.
1. Ground term rewriting, a convergence criterion (positive weights, weight-decreasing rules,
   at most one result at a root, inert symbols below the root of every left side), algebras,
   models, finite separation.
2. The system: the rules of `Turing.ToPartrec.stepNormal` and `stepRet`, made reversible by a
   history argument, plus `R(halt, [0], H) = acc`; every identity is guarded by a fresh pair
   `f ρ`, `g ρ` and oriented from heavier to lighter, with `g ρ (f ρ x) → x`.
3. The same criterion for terms with variables.
4. Machine steps simulate Mathlib's machine.
5. Machine steps are deterministic and reversible; a halting run reaches finitely many
   configurations.
6. If the run on `e` halts with output 1, the subterms of its configurations form a finite
   model that separates the two terms. In every finite model, `g ρ ∘ f ρ = id` makes `f ρ`
   bijective, so every unguarded identity holds and a run with output 0 identifies them.
7. The main theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.FixedRewriteSystem

section

open Relation

structure Sig where
  S : Type
  ar : S → ℕ

variable {σ : Sig}

inductive GT (σ : Sig) : Type
  | app (s : σ.S) (args : Fin (σ.ar s) → GT σ) : GT σ

inductive Pat (σ : Sig) : Type
  | var (n : ℕ) : Pat σ
  | app (s : σ.S) (args : Fin (σ.ar s) → Pat σ) : Pat σ

def Pat.subst (θ : ℕ → GT σ) : Pat σ → GT σ
  | .var n => θ n
  | .app s args => .app s (fun i => (args i).subst θ)

structure Rule (σ : Sig) where
  lhs : Pat σ
  rhs : Pat σ

/-- Ground instance of a rule at the root. -/
def RootStep (R : List (Rule σ)) (u v : GT σ) : Prop :=
  ∃ ρ ∈ R, ∃ θ : ℕ → GT σ, u = ρ.lhs.subst θ ∧ v = ρ.rhs.subst θ

inductive Ctx (σ : Sig) : Type
  | hole : Ctx σ
  | app (s : σ.S) (args : Fin (σ.ar s) → GT σ) (i : Fin (σ.ar s)) (K : Ctx σ) : Ctx σ

def Ctx.fill : Ctx σ → GT σ → GT σ
  | .hole, t => t
  | .app s args i K, t => .app s (Function.update args i (K.fill t))

def Ctx.comp : Ctx σ → Ctx σ → Ctx σ
  | .hole, K' => K'
  | .app s args i K, K' => .app s args i (K.comp K')

theorem Ctx.fill_comp (K K' : Ctx σ) (t : GT σ) : (K.comp K').fill t = K.fill (K'.fill t) := by
  induction K with
  | hole => rfl
  | app s args i K ih => simp [Ctx.comp, Ctx.fill, ih]

/-- One rewrite step. -/
def Step (R : List (Rule σ)) (t t' : GT σ) : Prop :=
  ∃ (K : Ctx σ) (u v : GT σ), RootStep R u v ∧ t = K.fill u ∧ t' = K.fill v

def NF (R : List (Rule σ)) (t : GT σ) : Prop := ∀ t', ¬ Step R t t'

theorem step_root {R : List (Rule σ)} {u v : GT σ} (h : RootStep R u v) : Step R u v :=
  ⟨.hole, u, v, h, rfl, rfl⟩

theorem step_fill {R : List (Rule σ)} (K : Ctx σ) {t t' : GT σ} (h : Step R t t') :
    Step R (K.fill t) (K.fill t') := by
  obtain ⟨K', u, v, huv, rfl, rfl⟩ := h
  exact ⟨K.comp K', u, v, huv, (Ctx.fill_comp K K' u).symm, (Ctx.fill_comp K K' v).symm⟩

theorem steps_fill {R : List (Rule σ)} (K : Ctx σ) {t t' : GT σ} (h : ReflTransGen (Step R) t t') :
    ReflTransGen (Step R) (K.fill t) (K.fill t') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (step_fill K hs)

/-- Rewriting the arguments of an application one position at a time. -/
theorem steps_app {R : List (Rule σ)} (s : σ.S) {args args' : Fin (σ.ar s) → GT σ}
    (h : ∀ i, ReflTransGen (Step R) (args i) (args' i)) :
    ReflTransGen (Step R) (.app s args) (.app s args') := by
  let a : ℕ → Fin (σ.ar s) → GT σ := fun j i => if (i : ℕ) < j then args' i else args i
  have key : ∀ j, ReflTransGen (Step R) (.app s args) (.app s (a j)) := by
    intro j
    induction j with
    | zero =>
        have : a 0 = args := by funext i; simp [a]
        rw [this]
    | succ j ih =>
        refine ih.trans ?_
        by_cases hj : j < σ.ar s
        · let jj : Fin (σ.ar s) := ⟨j, hj⟩
          have e1 : (Ctx.app s (a j) jj .hole).fill (args jj) = .app s (a j) := by
            simp only [Ctx.fill]
            congr 1
            funext i
            by_cases hi : i = jj
            · subst hi; simp [a, jj]
            · simp [Function.update_of_ne hi]
          have e2 : (Ctx.app s (a j) jj .hole).fill (args' jj) = .app s (a (j + 1)) := by
            simp only [Ctx.fill]
            congr 1
            funext i
            by_cases hi : i = jj
            · subst hi; simp [a, jj]
            · have hne : (i : ℕ) ≠ j := fun h' => hi (Fin.ext h')
              simp only [Function.update_of_ne hi, a]
              by_cases hlt : (i : ℕ) < j
              · simp [hlt, Nat.lt_succ_of_lt hlt]
              · have : ¬ (i : ℕ) < j + 1 := by omega
                simp [hlt, this]
          rw [← e1, ← e2]
          exact steps_fill _ (h jj)
        · have : a (j + 1) = a j := by
            funext i
            have hi : (i : ℕ) < j := lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hj)
            simp [a, hi, Nat.lt_succ_of_lt hi]
          rw [this]
  have hfin : a (σ.ar s) = args' := by funext i; simp [a, i.isLt]
  simpa [hfin] using key (σ.ar s)

/-- A step from an application happens at the root or inside one argument. -/
theorem step_app_cases {R : List (Rule σ)} {s : σ.S} {args : Fin (σ.ar s) → GT σ} {t' : GT σ}
    (h : Step R (.app s args) t') :
    RootStep R (.app s args) t' ∨ ∃ i u, Step R (args i) u ∧ t' = .app s (Function.update args i u) := by
  obtain ⟨K, u, v, huv, hK, rfl⟩ := h
  cases K with
  | hole => left; simp only [Ctx.fill] at hK ⊢; rw [hK]; exact huv
  | app s' args' i K =>
      right
      simp only [Ctx.fill, GT.app.injEq] at hK
      obtain ⟨rfl, hargs⟩ := hK
      simp only [heq_eq_eq] at hargs
      subst hargs
      refine ⟨i, K.fill v, ⟨K, u, v, huv, by simp, rfl⟩, ?_⟩
      simp [Ctx.fill]

/-! ### Weights and termination -/

section Weight

variable (w : σ.S → ℕ)

def GT.weight : GT σ → ℕ
  | .app s args => w s + ∑ i, (args i).weight

theorem weight_arg_lt (hw : ∀ s, 1 ≤ w s) (s : σ.S) (args : Fin (σ.ar s) → GT σ) (i : Fin (σ.ar s)) :
    (args i).weight w < (GT.app s args).weight w := by
  have := Finset.single_le_sum (f := fun j => (args j).weight w) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  simp only [GT.weight]
  have := hw s
  omega

theorem weight_update_lt (s : σ.S) (args : Fin (σ.ar s) → GT σ) (i : Fin (σ.ar s)) {u v : GT σ}
    (h : u.weight w < v.weight w) :
    (GT.app s (Function.update args i u)).weight w < (GT.app s (Function.update args i v)).weight w := by
  simp only [GT.weight]
  have : ∑ j, (Function.update args i u j).weight w < ∑ j, (Function.update args i v j).weight w := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst hj; simp [h.le]
      · simp [Function.update_of_ne hj]
    · exact ⟨i, Finset.mem_univ _, by simpa using h⟩
  omega

theorem weight_fill_lt (K : Ctx σ) {u v : GT σ} (h : u.weight w < v.weight w) :
    (K.fill u).weight w < (K.fill v).weight w := by
  induction K with
  | hole => exact h
  | app s args i K ih => exact weight_update_lt w s args i ih

theorem weight_app_le (s : σ.S) {args args' : Fin (σ.ar s) → GT σ}
    (h : ∀ i, (args' i).weight w ≤ (args i).weight w) :
    (GT.app s args').weight w ≤ (GT.app s args).weight w := by
  simp only [GT.weight]
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  omega

end Weight

/-! ### The convergence criterion -/

def Pat.head : Pat σ → Option σ.S
  | .var _ => none
  | .app s _ => some s

/-- A symbol is inert if it heads no left side. -/
def Inert (R : List (Rule σ)) (s : σ.S) : Prop := ∀ ρ ∈ R, ρ.lhs.head ≠ some s

/-- Every application node of the pattern carries an inert symbol. -/
def InertP (R : List (Rule σ)) : Pat σ → Prop
  | .var _ => True
  | .app s ps => Inert R s ∧ ∀ i, InertP R (ps i)

structure Criterion (R : List (Rule σ)) (w : σ.S → ℕ) : Prop where
  pos : ∀ s, 1 ≤ w s
  dec : ∀ ρ ∈ R, ∀ θ, (ρ.rhs.subst θ).weight w < (ρ.lhs.subst θ).weight w
  func : ∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ θ θ', ρ.lhs.subst θ = ρ'.lhs.subst θ' →
    ρ.rhs.subst θ = ρ'.rhs.subst θ'
  shape : ∀ ρ ∈ R, ∃ s ps, ρ.lhs = .app s ps ∧ ∀ i, InertP R (ps i)

section Convergence

variable {R : List (Rule σ)} {w : σ.S → ℕ}

attribute [local instance] Classical.propDecidable

theorem rootStep_weight_lt (hC : Criterion R w) {u v : GT σ} (h : RootStep R u v) : v.weight w < u.weight w := by
  obtain ⟨ρ, hρ, θ, rfl, rfl⟩ := h
  exact hC.dec ρ hρ θ

theorem step_weight_lt (hC : Criterion R w) {t t' : GT σ} (h : Step R t t') : t'.weight w < t.weight w := by
  obtain ⟨K, u, v, huv, rfl, rfl⟩ := h
  exact weight_fill_lt w K (rootStep_weight_lt hC huv)

theorem steps_weight_le (hC : Criterion R w) {t t' : GT σ} (h : ReflTransGen (Step R) t t') : t'.weight w ≤ t.weight w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (step_weight_lt hC hs).le.trans ih

theorem terminating (hC : Criterion R w) : WellFounded (flip (Step R)) := by
  refine Subrelation.wf (r := InvImage (· < ·) (GT.weight w)) ?_ (InvImage.wf _ wellFounded_lt)
  intro a b h
  exact step_weight_lt hC h

theorem rootStep_func (hC : Criterion R w) {u v v' : GT σ} (h : RootStep R u v) (h' : RootStep R u v') : v = v' := by
  obtain ⟨ρ, hρ, θ, rfl, rfl⟩ := h
  obtain ⟨ρ', hρ', θ', heq, rfl⟩ := h'
  exact hC.func ρ hρ ρ' hρ' θ θ' heq

/-- The motive of the normal-form recursion: a reduct with bounded weight. -/
abbrev NFMotive (R : List (Rule σ)) (w : σ.S → ℕ) (t : GT σ) : Type :=
  {u : GT σ // u.weight w ≤ t.weight w ∧ ReflTransGen (Step R) t u}

/-- One unfolding of the innermost normal form: normalise the arguments, then rewrite at the
root if possible and normalise the result. -/
noncomputable def nfStep (hC : Criterion R w) (t : GT σ)
    (rec : ∀ t' : GT σ, InvImage (· < ·) (GT.weight w) t' t → NFMotive R w t') : NFMotive R w t :=
  match t, rec with
  | .app s args, rec =>
      let us : Fin (σ.ar s) → GT σ := fun i => (rec (args i) (weight_arg_lt w hC.pos s args i)).1
      have hus : (GT.app s us).weight w ≤ (GT.app s args).weight w :=
        weight_app_le w s (fun i => (rec (args i) (weight_arg_lt w hC.pos s args i)).2.1)
      have hst : ReflTransGen (Step R) (GT.app s args) (GT.app s us) :=
        steps_app s (fun i => (rec (args i) (weight_arg_lt w hC.pos s args i)).2.2)
      if h : ∃ v, RootStep R (.app s us) v then
        have hv : (Classical.choose h).weight w < (GT.app s us).weight w :=
          rootStep_weight_lt hC (Classical.choose_spec h)
        let r := rec (Classical.choose h) (lt_of_lt_of_le hv hus)
        ⟨r.1, (r.2.1.trans hv.le).trans hus,
          (hst.tail (step_root (Classical.choose_spec h))).trans r.2.2⟩
      else ⟨.app s us, hus, hst⟩

/-- The innermost normal form, with its weight bound and reachability. -/
noncomputable def nfS (hC : Criterion R w) (t : GT σ) : NFMotive R w t :=
  (InvImage.wf (GT.weight w) wellFounded_lt).fix (nfStep hC) t

noncomputable def nf (hC : Criterion R w) (t : GT σ) : GT σ := (nfS hC t).1

theorem nf_eq (hC : Criterion R w) (s : σ.S) (args : Fin (σ.ar s) → GT σ) :
    nf hC (.app s args) =
      if h : ∃ v, RootStep R (.app s (fun i => nf hC (args i))) v then nf hC (Classical.choose h)
      else .app s (fun i => nf hC (args i)) := by
  unfold nf nfS
  rw [WellFounded.fix_eq]
  simp only [nfStep]
  split_ifs <;> rfl

theorem steps_nf (hC : Criterion R w) (t : GT σ) : ReflTransGen (Step R) t (nf hC t) :=
  (nfS hC t).2.2

theorem nf_weight_le (hC : Criterion R w) (t : GT σ) : (nf hC t).weight w ≤ t.weight w :=
  (nfS hC t).2.1

theorem NF_arg {s : σ.S} {args : Fin (σ.ar s) → GT σ} (h : NF R (.app s args)) (i : Fin (σ.ar s)) :
    NF R (args i) := by
  intro u hu
  apply h (.app s (Function.update args i u))
  have := step_fill (Ctx.app s args i .hole) hu
  simpa [Ctx.fill] using this

theorem NF_app {s : σ.S} {args : Fin (σ.ar s) → GT σ} (hargs : ∀ i, NF R (args i))
    (hroot : ∀ v, ¬ RootStep R (.app s args) v) : NF R (.app s args) := by
  intro t' ht'
  rcases step_app_cases ht' with h | ⟨i, u, hu, -⟩
  · exact hroot _ h
  · exact hargs i u hu

/-- The normal form is normal. -/
theorem nf_normal (hC : Criterion R w) (t : GT σ) : NF R (nf hC t) := by
  induction h : t.weight w using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    obtain ⟨s, args⟩ := t
    rw [nf_eq]
    split_ifs with hr
    · have h1 : (Classical.choose hr).weight w < (GT.app s (fun i => nf hC (args i))).weight w :=
        rootStep_weight_lt hC (Classical.choose_spec hr)
      have h2 : (GT.app s (fun i => nf hC (args i))).weight w ≤ (GT.app s args).weight w :=
        weight_app_le w s (fun i => nf_weight_le hC (args i))
      exact ih _ (h ▸ lt_of_lt_of_le h1 h2) _ rfl
    · refine NF_app (fun i => ih _ (h ▸ weight_arg_lt w hC.pos s args i) _ rfl) ?_
      intro v hv
      exact hr ⟨v, hv⟩

/-- A normal term is its own normal form. -/
theorem nf_of_NF (hC : Criterion R w) (t : GT σ) (ht : NF R t) : nf hC t = t := by
  induction h : t.weight w using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    obtain ⟨s, args⟩ := t
    have hargs : (fun i => nf hC (args i)) = args :=
      funext fun i => ih _ (h ▸ weight_arg_lt w hC.pos s args i) _ (NF_arg ht i) rfl
    rw [nf_eq]
    simp only [hargs]
    rw [dite_eq_right]
    rintro ⟨v, hv⟩
    exact ht v (step_root hv)

theorem nf_nf (hC : Criterion R w) (t : GT σ) : nf hC (nf hC t) = nf hC t :=
  nf_of_NF hC _ (nf_normal hC t)

/-- Compositionality: the normal form only depends on the normal forms of the arguments. -/
theorem nf_congr (hC : Criterion R w) (s : σ.S) (args : Fin (σ.ar s) → GT σ) :
    nf hC (.app s args) = nf hC (.app s (fun i => nf hC (args i))) := by
  conv_rhs => rw [nf_eq]
  rw [nf_eq]
  simp only [nf_nf]

theorem nf_subst (hC : Criterion R w) (θ : ℕ → GT σ) (p : Pat σ) :
    nf hC (p.subst θ) = nf hC (p.subst (fun x => nf hC (θ x))) := by
  induction p with
  | var x => simp [Pat.subst, nf_nf]
  | app s ps ih =>
      simp only [Pat.subst]
      rw [nf_congr hC s, nf_congr hC s (fun i => (ps i).subst _)]
      congr 2
      funext i
      exact ih i

theorem rootStep_head {u v : GT σ} (hC : Criterion R w) (h : RootStep R u v) :
    ∃ ρ ∈ R, ∃ s ps, ρ.lhs = .app s ps ∧ ∃ args, u = .app s args := by
  obtain ⟨ρ, hρ, θ, rfl, -⟩ := h
  obtain ⟨s, ps, hl, -⟩ := hC.shape ρ hρ
  refine ⟨ρ, hρ, s, ps, hl, fun i => (ps i).subst θ, ?_⟩
  rw [hl]; rfl

/-- Instances of patterns built from inert symbols, at normal arguments, are normal. -/
theorem normal_subst_inert (hC : Criterion R w) {θ : ℕ → GT σ} (hθ : ∀ x, NF R (θ x)) :
    ∀ p : Pat σ, InertP R p → NF R (p.subst θ)
  | .var x, _ => hθ x
  | .app s ps, ⟨hs, hps⟩ => by
      simp only [Pat.subst]
      refine NF_app (fun i => normal_subst_inert hC hθ (ps i) (hps i)) ?_
      intro v hv
      obtain ⟨ρ, hρ, s', ps', hl, args, hu⟩ := rootStep_head hC hv
      simp only [GT.app.injEq] at hu
      obtain ⟨rfl, -⟩ := hu
      exact hs ρ hρ (by rw [hl]; rfl)

theorem nf_of_root (hC : Criterion R w) {s : σ.S} {args : Fin (σ.ar s) → GT σ} {v : GT σ}
    (hargs : ∀ i, NF R (args i)) (hv : RootStep R (.app s args) v) :
    nf hC (.app s args) = nf hC v := by
  have h' : (fun i => nf hC (args i)) = args := funext fun i => nf_of_NF hC _ (hargs i)
  rw [nf_eq]
  simp only [h']
  rw [dite_eq_left ⟨v, hv⟩]
  congr 1
  exact rootStep_func hC (Classical.choose_spec (⟨v, hv⟩ : ∃ v, RootStep R (.app s args) v)) hv

/-- Rewriting at the root preserves the normal form. -/
theorem nf_rootStep (hC : Criterion R w) {u v : GT σ} (h : RootStep R u v) : nf hC u = nf hC v := by
  obtain ⟨ρ, hρ, θ, rfl, rfl⟩ := h
  obtain ⟨s, ps, hl, hps⟩ := hC.shape ρ hρ
  rw [nf_subst hC θ ρ.lhs, nf_subst hC θ ρ.rhs]
  have hθ : ∀ x, NF R (nf hC (θ x)) := fun x => nf_normal hC _
  rw [hl]
  simp only [Pat.subst]
  refine nf_of_root hC (fun i => normal_subst_inert hC hθ (ps i) (hps i)) ?_
  refine ⟨ρ, hρ, fun x => nf hC (θ x), ?_, rfl⟩
  rw [hl]; rfl

/-- Rewriting anywhere preserves the normal form. -/
theorem nf_step (hC : Criterion R w) {t t' : GT σ} (h : Step R t t') : nf hC t = nf hC t' := by
  obtain ⟨K, u, v, huv, rfl, rfl⟩ := h
  induction K with
  | hole => exact nf_rootStep hC huv
  | app s args i K ih =>
      simp only [Ctx.fill]
      rw [nf_congr hC s, nf_congr hC s (Function.update args i (K.fill v))]
      congr 2
      funext j
      by_cases hj : j = i
      · subst hj; simp [ih]
      · simp [Function.update_of_ne hj]

theorem nf_steps (hC : Criterion R w) {t t' : GT σ} (h : ReflTransGen (Step R) t t') :
    nf hC t = nf hC t' := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (nf_step hC hs)

/-- Convergence criterion: termination and confluence. -/
theorem convergent_of (hC : Criterion R w) :
    WellFounded (flip (Step R)) ∧
      ∀ {a b c : GT σ}, ReflTransGen (Step R) a b → ReflTransGen (Step R) a c →
        Join (ReflTransGen (Step R)) b c := by
  refine ⟨terminating hC, fun hab hac => ⟨nf hC _, steps_nf hC _, ?_⟩⟩
  rw [← nf_steps hC hab, nf_steps hC hac]
  exact steps_nf hC _

/-- Two normal forms that are equal modulo the rules are identical. -/
theorem NF_eqvGen (hC : Criterion R w) {a b : GT σ} (ha : NF R a) (hb : NF R b)
    (h : EqvGen (Step R) a b) : a = b := by
  have key : ∀ x y, EqvGen (Step R) x y → nf hC x = nf hC y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact nf_step hC hxy
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  have key := key a b h
  rwa [nf_of_NF hC a ha, nf_of_NF hC b hb] at key

end Convergence

/-! ### Algebras, models, finite separation -/

/-- An algebra for the signature on a carrier `D`. -/
structure Alg (σ : Sig) (D : Type) where
  fn : (s : σ.S) → (Fin (σ.ar s) → D) → D

def Alg.evalG {D : Type} (I : Alg σ D) : GT σ → D
  | .app s args => I.fn s (fun i => I.evalG (args i))

def Alg.evalP {D : Type} (I : Alg σ D) (α : ℕ → D) : Pat σ → D
  | .var x => α x
  | .app s ps => I.fn s (fun i => I.evalP α (ps i))

theorem Alg.evalG_subst {D : Type} (I : Alg σ D) (θ : ℕ → GT σ) (p : Pat σ) :
    I.evalG (p.subst θ) = I.evalP (fun x => I.evalG (θ x)) p := by
  induction p with
  | var x => rfl
  | app s ps ih => simp only [Pat.subst, Alg.evalG, Alg.evalP, ih]

/-- `I` satisfies every rule as an identity (all assignments). -/
def Models {D : Type} (R : List (Rule σ)) (I : Alg σ D) : Prop :=
  ∀ ρ ∈ R, ∀ α : ℕ → D, I.evalP α ρ.lhs = I.evalP α ρ.rhs

/-- Some finite model of `R` keeps `s` and `t` apart. -/
def FinSep (R : List (Rule σ)) (s t : GT σ) : Prop :=
  ∃ (D : Type) (_ : Finite D) (I : Alg σ D), Models R I ∧ I.evalG s ≠ I.evalG t

/-- A rewrite system is convergent if rewriting terminates and is confluent. -/
def Convergent (R : List (Rule σ)) : Prop :=
  WellFounded (flip (Step R)) ∧
    ∀ {a b c : GT σ}, ReflTransGen (Step R) a b → ReflTransGen (Step R) a c →
      Join (ReflTransGen (Step R)) b c

end

/-!
## 2. The fixed rewrite system

Signature: numerals (`z`, `suc`), lists (`nil`, `cons`), the codes and continuations of
Mathlib's universal machine `Turing.ToPartrec`, configurations `N(code, cont, list, hist)`
and `R(cont, list, hist)`, history nodes, the constant `acc`, and guard symbols `f ρ`, `g ρ`.

The 18 machine rules follow `Turing.ToPartrec.stepNormal` and `stepRet` clause by clause.
Each rule records its left side's variables in a history node `h ρ`, so a step can be
undone. Rule 18 is `R(halt, [0], H) = acc`. Every identity is guarded (each variable
wrapped in `f ρ`) and oriented from the heavier side to the lighter side; together with
`g ρ (f ρ x) → x` this gives the fixed system `RS` (38 rules).
-/

section

open Relation

inductive MSym
  | z | suc | nil | cons
  | zero' | succ | tail | ccons | ccomp | ccase | cfix
  | khalt | kcons1 | kcons2 | kcomp | kfix
  | N | R | hnil | acc
  | h (ρ : Fin 18) | f (ρ : Fin 19) | g (ρ : Fin 19)
  deriving DecidableEq

@[reducible] def MSym.ar : MSym → ℕ
  | .z => 0 | .suc => 1 | .nil => 0 | .cons => 2
  | .zero' => 0 | .succ => 0 | .tail => 0 | .ccons => 2 | .ccomp => 2 | .ccase => 2 | .cfix => 1
  | .khalt => 0 | .kcons1 => 3 | .kcons2 => 2 | .kcomp => 2 | .kfix => 2
  | .N => 4 | .R => 3 | .hnil => 0 | .acc => 0
  | .h _ => 8 | .f _ => 1 | .g _ => 1

abbrev msig : Sig := ⟨MSym, MSym.ar⟩
abbrev PT := Pat msig
abbrev T := GT msig

/-! ### Pattern builders -/

def V (i : ℕ) : PT := .var i
def pz : PT := .app .z ![]
def psu (a : PT) : PT := .app .suc ![a]
def pnil : PT := .app .nil ![]
def pcons (a b : PT) : PT := .app .cons ![a, b]
def pzero' : PT := .app .zero' ![]
def psucc : PT := .app .succ ![]
def ptail : PT := .app .tail ![]
def pccons (a b : PT) : PT := .app .ccons ![a, b]
def pccomp (a b : PT) : PT := .app .ccomp ![a, b]
def pccase (a b : PT) : PT := .app .ccase ![a, b]
def pcfix (a : PT) : PT := .app .cfix ![a]
def pkhalt : PT := .app .khalt ![]
def pkcons1 (a b c : PT) : PT := .app .kcons1 ![a, b, c]
def pkcons2 (a b : PT) : PT := .app .kcons2 ![a, b]
def pkcomp (a b : PT) : PT := .app .kcomp ![a, b]
def pkfix (a b : PT) : PT := .app .kfix ![a, b]
def pN (c k v hh : PT) : PT := .app .N ![c, k, v, hh]
def pR (k v hh : PT) : PT := .app .R ![k, v, hh]
def phnil : PT := .app .hnil ![]
def pacc : PT := .app .acc ![]

/-! ### The machine rules (variables: 0 f, 1 g/fs, 2 k, 3 v, 4 x, 5 y, 6 as/ns, 7 history) -/

/-- Left sides, one per clause of `stepNormal`/`stepRet`. -/
def mL : Fin 18 → PT := ![
  pN pzero' (V 2) (V 3) (V 7),
  pN psucc (V 2) pnil (V 7),
  pN psucc (V 2) (pcons (V 4) (V 3)) (V 7),
  pN ptail (V 2) pnil (V 7),
  pN ptail (V 2) (pcons (V 4) (V 3)) (V 7),
  pN (pccons (V 0) (V 1)) (V 2) (V 3) (V 7),
  pN (pccomp (V 0) (V 1)) (V 2) (V 3) (V 7),
  pN (pccase (V 0) (V 1)) (V 2) pnil (V 7),
  pN (pccase (V 0) (V 1)) (V 2) (pcons pz (V 3)) (V 7),
  pN (pccase (V 0) (V 1)) (V 2) (pcons (psu (V 5)) (V 3)) (V 7),
  pN (pcfix (V 0)) (V 2) (V 3) (V 7),
  pR (pkcons1 (V 1) (V 6) (V 2)) (V 3) (V 7),
  pR (pkcons2 pnil (V 2)) (V 3) (V 7),
  pR (pkcons2 (pcons (V 4) (V 6)) (V 2)) (V 3) (V 7),
  pR (pkcomp (V 0) (V 2)) (V 3) (V 7),
  pR (pkfix (V 0) (V 2)) pnil (V 7),
  pR (pkfix (V 0) (V 2)) (pcons pz (V 3)) (V 7),
  pR (pkfix (V 0) (V 2)) (pcons (psu (V 5)) (V 3)) (V 7)]

/-- Right sides, with the history argument as a parameter. -/
def mRb : Fin 18 → PT → PT := ![
  fun H => pR (V 2) (pcons pz (V 3)) H,
  fun H => pR (V 2) (pcons (psu pz) pnil) H,
  fun H => pR (V 2) (pcons (psu (V 4)) pnil) H,
  fun H => pR (V 2) pnil H,
  fun H => pR (V 2) (V 3) H,
  fun H => pN (V 0) (pkcons1 (V 1) (V 3) (V 2)) (V 3) H,
  fun H => pN (V 1) (pkcomp (V 0) (V 2)) (V 3) H,
  fun H => pN (V 0) (V 2) pnil H,
  fun H => pN (V 0) (V 2) (V 3) H,
  fun H => pN (V 1) (V 2) (pcons (V 5) (V 3)) H,
  fun H => pN (V 0) (pkfix (V 0) (V 2)) (V 3) H,
  fun H => pN (V 1) (pkcons2 (V 3) (V 2)) (V 6) H,
  fun H => pR (V 2) (pcons pz (V 3)) H,
  fun H => pR (V 2) (pcons (V 4) (V 3)) H,
  fun H => pN (V 0) (V 2) (V 3) H,
  fun H => pR (V 2) pnil H,
  fun H => pR (V 2) (V 3) H,
  fun H => pN (V 0) (pkfix (V 0) (V 2)) (V 3) H]

/-! ### Occurrences, weights of patterns -/

def Pat.occ {σ : Sig} (x : ℕ) : Pat σ → ℕ
  | .var y => if y = x then 1 else 0
  | .app _ ps => (List.ofFn fun i => (ps i).occ x).sum

/-- History node of rule `ρ`: all variables of its left side, `hnil` elsewhere. -/
def hist (ρ : Fin 18) : PT := .app (.h ρ) (fun i : Fin 8 => if (mL ρ).occ i ≠ 0 then V i else phnil)

def mR (ρ : Fin 18) : PT := mRb ρ (hist ρ)

/-- Guarding: wrap every variable in `f ρ`. -/
def guardP (ρ : Fin 19) : PT → PT
  | .var x => .app (.f ρ) ![.var x]
  | .app s ps => .app s (fun i => guardP ρ (ps i))

def bigP (ρ : Fin 19) : PT :=
  if hρ : ρ.val < 18 then mR ⟨ρ.val, hρ⟩ else pR pkhalt (pcons pz pnil) (V 7)

def smallP (ρ : Fin 19) : PT :=
  if hρ : ρ.val < 18 then mL ⟨ρ.val, hρ⟩ else pacc

def gRule (ρ : Fin 19) : Rule msig := ⟨guardP ρ (bigP ρ), guardP ρ (smallP ρ)⟩
def fRule (ρ : Fin 19) : Rule msig := ⟨.app (.g ρ) ![.app (.f ρ) ![V 0]], V 0⟩

/-- The fixed rewrite system: 19 guarded identities and 19 guard-removal rules. -/
def RS : List (Rule msig) := (List.finRange 19).map gRule ++ (List.finRange 19).map fRule

theorem RS_length : RS.length = 38 := by simp [RS]

/-- Symbol weights: history nodes weigh 20, everything else 1. -/
def wt : MSym → ℕ
  | .h _ => 20
  | _ => 1

/-! ### Generic pattern facts used by the checks -/

section PatFacts

variable {σ : Sig}

def Pat.cw (w : σ.S → ℕ) : Pat σ → ℕ
  | .var _ => 0
  | .app s ps => w s + (List.ofFn fun i => (ps i).cw w).sum

def Pat.vsum (g : ℕ → ℕ) : Pat σ → ℕ
  | .var x => g x
  | .app _ ps => (List.ofFn fun i => (ps i).vsum g).sum

def Pat.varsLtB (M : ℕ) : Pat σ → Bool
  | .var x => decide (x < M)
  | .app _ ps => (List.ofFn fun i => (ps i).varsLtB M).all id

theorem weight_subst (w : σ.S → ℕ) (θ : ℕ → GT σ) (p : Pat σ) :
    (p.subst θ).weight w = p.cw w + p.vsum (fun x => (θ x).weight w) := by
  induction p with
  | var x => simp [Pat.subst, Pat.cw, Pat.vsum]
  | app s ps ih =>
      simp only [Pat.subst, GT.weight, Pat.cw, Pat.vsum, List.sum_ofFn, ih,
        Finset.sum_add_distrib]
      omega

theorem vsum_eq_sum (g : ℕ → ℕ) (M : ℕ) : ∀ p : Pat σ, p.varsLtB M = true →
    p.vsum g = ∑ x ∈ Finset.range M, p.occ x * g x
  | .var y, h => by
      simp only [Pat.varsLtB, decide_eq_true_eq] at h
      simp only [Pat.vsum, Pat.occ]
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hy; exact absurd (Finset.mem_range.mpr h) hy
  | .app s ps, h => by
      simp only [Pat.varsLtB, List.all_eq_true, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, id_eq] at h
      simp only [Pat.vsum, Pat.occ, List.sum_ofFn]
      rw [Finset.sum_congr rfl (fun i _ => vsum_eq_sum g M (ps i) (h i)), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]

theorem subst_weight_lt (w : σ.S → ℕ) (M : ℕ) (p q : Pat σ) (hp : p.varsLtB M = true)
    (hq : q.varsLtB M = true) (hcw : q.cw w < p.cw w) (hocc : ∀ x < M, q.occ x ≤ p.occ x)
    (θ : ℕ → GT σ) : (q.subst θ).weight w < (p.subst θ).weight w := by
  rw [weight_subst, weight_subst, vsum_eq_sum _ M p hp, vsum_eq_sum _ M q hq]
  have : ∑ x ∈ Finset.range M, q.occ x * (θ x).weight w ≤
      ∑ x ∈ Finset.range M, p.occ x * (θ x).weight w :=
    Finset.sum_le_sum fun x hx => Nat.mul_le_mul_right _ (hocc x (Finset.mem_range.mp hx))
  omega

/-- Two patterns clash if they carry different symbols at some common position. -/
def clash [DecidableEq σ.S] : Pat σ → Pat σ → Bool
  | .app s ps, .app s' qs =>
      if h : s = s' then (List.ofFn fun i => clash (ps i) (qs (h ▸ i))).any id else true
  | _, _ => false

theorem clash_sound [DecidableEq σ.S] : ∀ (p q : Pat σ) (θ θ' : ℕ → GT σ),
    clash p q = true → p.subst θ ≠ q.subst θ'
  | .app s ps, .app s' qs, θ, θ', h => by
      unfold clash at h
      split_ifs at h with hs
      · subst hs
        simp only [List.any_eq_true, List.mem_ofFn, id_eq] at h
        obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h
        intro heq
        simp only [Pat.subst, GT.app.injEq, heq_eq_eq, true_and] at heq
        exact clash_sound (ps i) (qs i) θ θ' hi (congrFun heq i)
      · intro heq
        simp only [Pat.subst, GT.app.injEq] at heq
        exact hs heq.1
  | .var _, _, _, _, h => by simp [clash] at h
  | .app _ _, .var _, _, _, h => by simp [clash] at h

theorem subst_eq_vars (θ θ' : ℕ → GT σ) : ∀ p : Pat σ, p.subst θ = p.subst θ' →
    ∀ x, p.occ x ≠ 0 → θ x = θ' x
  | .var y, h, x, hx => by
      simp only [Pat.occ] at hx
      split_ifs at hx with hy
      · subst hy; exact h
      · exact absurd rfl hx
  | .app s ps, h, x, hx => by
      simp only [Pat.occ] at hx
      obtain ⟨n, hn, hn0⟩ : ∃ n ∈ List.ofFn (fun i => (ps i).occ x), n ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hx (List.sum_eq_zero hc)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
      simp only [Pat.subst, GT.app.injEq, heq_eq_eq, true_and] at h
      exact subst_eq_vars θ θ' (ps i) (congrFun h i) x hn0

theorem subst_congr_occ (θ θ' : ℕ → GT σ) : ∀ q : Pat σ,
    (∀ x, q.occ x ≠ 0 → θ x = θ' x) → q.subst θ = q.subst θ'
  | .var y, h => by simpa [Pat.subst, Pat.occ] using h y
  | .app s ps, h => by
      simp only [Pat.subst]
      congr 1
      funext i
      refine subst_congr_occ θ θ' (ps i) (fun x hx => h x ?_)
      simp only [Pat.occ]
      intro h0
      have := (List.sum_eq_zero_iff.mp h0) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      exact hx this

end PatFacts

/-! ### The convergence criterion for `RS` -/

def isBad : MSym → Bool
  | .N => true
  | .R => true
  | .g _ => true
  | _ => false

def noBad : PT → Bool
  | .var _ => true
  | .app s ps => !isBad s && (List.ofFn fun i => noBad (ps i)).all id

def shapeOK : PT → Bool
  | .var _ => false
  | .app _ ps => (List.ofFn fun i => noBad (ps i)).all id

theorem check_cw : ∀ ρ : Fin 19, (gRule ρ).rhs.cw wt < (gRule ρ).lhs.cw wt := by decide
theorem check_occ : ∀ ρ : Fin 19, ∀ x : Fin 8, (gRule ρ).rhs.occ x ≤ (gRule ρ).lhs.occ x := by decide
theorem check_vars : ∀ ρ : Fin 19, (gRule ρ).lhs.varsLtB 8 = true ∧ (gRule ρ).rhs.varsLtB 8 = true := by
  decide
theorem check_clash_gg : ∀ a b : Fin 19, a ≠ b → clash (gRule a).lhs (gRule b).lhs = true := by decide
theorem check_clash_gf : ∀ a b : Fin 19, clash (gRule a).lhs (fRule b).lhs = true := by decide
theorem check_clash_ff : ∀ a b : Fin 19, a ≠ b → clash (fRule a).lhs (fRule b).lhs = true := by decide
theorem check_shape_g : ∀ ρ : Fin 19, shapeOK (gRule ρ).lhs = true := by decide
theorem check_head_g : ∀ ρ : Fin 19, (gRule ρ).lhs.head = some .N ∨ (gRule ρ).lhs.head = some .R := by
  decide

theorem check_cw_f : ∀ ρ : Fin 19, (fRule ρ).rhs.cw wt < (fRule ρ).lhs.cw wt := by decide
theorem check_occ_f : ∀ ρ : Fin 19, ∀ x : Fin 8, (fRule ρ).rhs.occ x ≤ (fRule ρ).lhs.occ x := by decide
theorem check_vars_f : ∀ ρ : Fin 19, (fRule ρ).lhs.varsLtB 8 = true ∧ (fRule ρ).rhs.varsLtB 8 = true := by
  decide
theorem check_clash_fg : ∀ a b : Fin 19, clash (fRule a).lhs (gRule b).lhs = true := by decide
theorem check_shape_f : ∀ ρ : Fin 19, shapeOK (fRule ρ).lhs = true := by decide

theorem occ_eq_zero_of_varsLt {σ : Sig} (M : ℕ) : ∀ (p : Pat σ), p.varsLtB M = true →
    ∀ x, M ≤ x → p.occ x = 0
  | .var y, h, x, hx => by
      simp only [Pat.varsLtB, decide_eq_true_eq] at h
      simp only [Pat.occ]
      split_ifs with hy <;> omega
  | .app s ps, h, x, hx => by
      simp only [Pat.varsLtB, List.all_eq_true, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, id_eq] at h
      simp only [Pat.occ]
      apply List.sum_eq_zero
      intro n hn
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
      exact occ_eq_zero_of_varsLt M (ps i) (h i) x hx

theorem mem_RS {ρ : Rule msig} : ρ ∈ RS ↔ (∃ a, ρ = gRule a) ∨ (∃ a, ρ = fRule a) := by
  simp only [RS, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a, rfl⟩

/-- Facts about one rule, collected from the checks. -/
theorem rule_facts {ρ : Rule msig} (hρ : ρ ∈ RS) :
    ρ.lhs.varsLtB 8 = true ∧ ρ.rhs.varsLtB 8 = true ∧ ρ.rhs.cw wt < ρ.lhs.cw wt ∧
      (∀ x < 8, ρ.rhs.occ x ≤ ρ.lhs.occ x) ∧ shapeOK ρ.lhs = true := by
  rcases mem_RS.mp hρ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨(check_vars a).1, (check_vars a).2, check_cw a, fun x hx => check_occ a ⟨x, hx⟩,
      check_shape_g a⟩
  · exact ⟨(check_vars_f a).1, (check_vars_f a).2, check_cw_f a,
      fun x hx => check_occ_f a ⟨x, hx⟩, check_shape_f a⟩

theorem rhs_vars_sub {ρ : Rule msig} (hρ : ρ ∈ RS) (x : ℕ) (hx : ρ.rhs.occ x ≠ 0) :
    ρ.lhs.occ x ≠ 0 := by
  obtain ⟨hl, hr, -, hocc, -⟩ := rule_facts hρ
  by_cases h8 : x < 8
  · exact fun h0 => hx (Nat.le_zero.mp (h0 ▸ hocc x h8))
  · exact absurd (occ_eq_zero_of_varsLt 8 _ hr x (by omega)) hx

theorem lhs_head {ρ : Rule msig} (hρ : ρ ∈ RS) :
    ρ.lhs.head = some .N ∨ ρ.lhs.head = some .R ∨ ∃ a, ρ.lhs.head = some (.g a) := by
  rcases mem_RS.mp hρ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rcases check_head_g a with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, rfl⟩)

theorem inert_of_not_bad {s : MSym} (hs : isBad s = false) : Inert RS s := by
  intro ρ hρ heq
  rcases lhs_head hρ with h | h | ⟨a, h⟩ <;> rw [h] at heq <;> cases heq <;> simp [isBad] at hs

theorem inertP_of_noBad : ∀ p : PT, noBad p = true → InertP RS p
  | .var _, _ => trivial
  | .app s ps, h => by
      simp only [noBad, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at h
      exact ⟨inert_of_not_bad h.1, fun i => inertP_of_noBad (ps i) (h.2 i)⟩

/-- The fixed system satisfies the convergence criterion. -/
theorem RS_criterion : Criterion RS wt where
  pos := by intro s; cases s <;> simp [wt]
  dec := by
    intro ρ hρ θ
    obtain ⟨hl, hr, hcw, hocc, -⟩ := rule_facts hρ
    exact subst_weight_lt wt 8 ρ.lhs ρ.rhs hl hr hcw hocc θ
  func := by
    intro ρ hρ ρ' hρ' θ θ' heq
    have same : ∀ {τ : Rule msig}, τ ∈ RS → τ.lhs.subst θ = τ.lhs.subst θ' →
        τ.rhs.subst θ = τ.rhs.subst θ' := by
      intro τ hτ h
      exact subst_congr_occ θ θ' τ.rhs (fun x hx =>
        subst_eq_vars θ θ' τ.lhs h x (rhs_vars_sub hτ x hx))
    rcases mem_RS.mp hρ with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases mem_RS.mp hρ' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · by_cases hab : a = b
      · subst hab; exact same hρ heq
      · exact absurd heq (clash_sound _ _ θ θ' (check_clash_gg a b hab))
    · exact absurd heq (clash_sound _ _ θ θ' (check_clash_gf a b))
    · exact absurd heq (clash_sound _ _ θ θ' (check_clash_fg a b))
    · by_cases hab : a = b
      · subst hab; exact same hρ heq
      · exact absurd heq (clash_sound _ _ θ θ' (check_clash_ff a b hab))
  shape := by
    intro ρ hρ
    have hs := (rule_facts hρ).2.2.2.2
    obtain ⟨_ | ⟨s, ps⟩⟩ := ρ
    · simp [shapeOK] at hs
    · refine ⟨s, ps, rfl, fun i => inertP_of_noBad (ps i) ?_⟩
      simp only [shapeOK, List.all_eq_true, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, id_eq] at hs
      exact hs i

/-- `RS` is convergent: terminating and confluent. -/
theorem RS_convergent : Convergent RS := convergent_of RS_criterion

/-! ### Terms without guard symbols are normal forms -/

def isGuard : MSym → Bool
  | .f _ => true
  | .g _ => true
  | _ => false

def GT.hasGuard : T → Prop
  | .app s args => isGuard s = true ∨ ∃ i, (args i).hasGuard

def Pat.hasGuardB : PT → Bool
  | .var _ => false
  | .app s ps => isGuard s || (List.ofFn fun i => (ps i).hasGuardB).any id

theorem hasGuard_subst (θ : ℕ → T) : ∀ p : PT, p.hasGuardB = true → (p.subst θ).hasGuard
  | .var _, h => by simp [Pat.hasGuardB] at h
  | .app s ps, h => by
      simp only [Pat.hasGuardB, Bool.or_eq_true, List.any_eq_true, List.mem_ofFn, id_eq] at h
      simp only [Pat.subst, GT.hasGuard]
      rcases h with h | ⟨_, ⟨i, rfl⟩, hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, hasGuard_subst θ (ps i) hi⟩

theorem hasGuard_fill (K : Ctx msig) {u : T} (h : u.hasGuard) : (K.fill u).hasGuard := by
  induction K with
  | hole => exact h
  | app s args i K ih =>
      simp only [Ctx.fill, GT.hasGuard]
      exact Or.inr ⟨i, by simp [ih]⟩

theorem check_lhs_guard : (∀ ρ : Fin 19, (gRule ρ).lhs.hasGuardB = true) ∧
    (∀ ρ : Fin 19, (fRule ρ).lhs.hasGuardB = true) := by decide

theorem NF_of_noGuard {t : T} (ht : ¬ t.hasGuard) : NF RS t := by
  rintro t' ⟨K, u, v, ⟨ρ, hρ, θ, rfl, -⟩, rfl, -⟩
  apply ht
  apply hasGuard_fill
  apply hasGuard_subst
  rcases mem_RS.mp hρ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact check_lhs_guard.1 a
  · exact check_lhs_guard.2 a

end

/-!
## 3. Convergence on terms with variables

Rewriting never instantiates the variables of the term being rewritten, so terms with
variables over `σ` are the ground terms over `σ` extended by one constant per variable
(`Sig.withVars`), and a rule acts on them through `Rule.lift`. The convergence criterion
transfers to the lifted system, so `RS` is convergent on terms with variables as well.
-/

section

open Relation

/-- The signature of terms with variables: one extra constant for each variable. -/
abbrev Sig.withVars (σ : Sig) : Sig := ⟨σ.S ⊕ ℕ, Sum.elim σ.ar (fun _ => 0)⟩

section Lift

variable {σ : Sig}

/-- A pattern over `σ` as a pattern over `σ.withVars`. -/
def Pat.lift : Pat σ → Pat σ.withVars
  | .var x => .var x
  | .app s ps => .app (.inl s) (fun i => (ps i).lift)

/-- A rule over `σ` acting on terms with variables. -/
def Rule.lift (ρ : Rule σ) : Rule σ.withVars := ⟨ρ.lhs.lift, ρ.rhs.lift⟩

theorem lift_cw (w : σ.S → ℕ) : ∀ p : Pat σ, p.lift.cw (Sum.elim w fun _ => 1) = p.cw w
  | .var _ => rfl
  | .app s ps => by
      simp only [Pat.lift, Pat.cw, Sum.elim_inl, lift_cw w]

theorem lift_occ (x : ℕ) : ∀ p : Pat σ, p.lift.occ x = p.occ x
  | .var _ => rfl
  | .app s ps => by simp only [Pat.lift, Pat.occ, lift_occ x]; rfl

theorem lift_varsLt (M : ℕ) : ∀ p : Pat σ, p.lift.varsLtB M = p.varsLtB M
  | .var _ => rfl
  | .app s ps => by simp only [Pat.lift, Pat.varsLtB, lift_varsLt M]; rfl

theorem lift_head : ∀ p : Pat σ, p.lift.head = p.head.map Sum.inl
  | .var _ => rfl
  | .app _ _ => rfl

theorem clash_lift_sound [DecidableEq σ.S] : ∀ (p q : Pat σ) (θ θ' : ℕ → GT σ.withVars),
    clash p q = true → p.lift.subst θ ≠ q.lift.subst θ'
  | .app s ps, .app s' qs, θ, θ', h => by
      unfold clash at h
      split_ifs at h with hs
      · subst hs
        simp only [List.any_eq_true, List.mem_ofFn, id_eq] at h
        obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h
        intro heq
        simp only [Pat.lift, Pat.subst, GT.app.injEq, heq_eq_eq, true_and] at heq
        exact clash_lift_sound (ps i) (qs i) θ θ' hi (congrFun heq i)
      · intro heq
        simp only [Pat.lift, Pat.subst, GT.app.injEq, Sum.inl.injEq] at heq
        exact hs heq.1
  | .var _, _, _, _, h => by simp [clash] at h
  | .app _ _, .var _, _, _, h => by simp [clash] at h

theorem inert_lift {R : List (Rule σ)} {s : σ.S} (h : Inert R s) :
    Inert (R.map Rule.lift) (.inl s) := by
  intro ρ hρ heq
  obtain ⟨ρ₀, hρ₀, rfl⟩ := List.mem_map.mp hρ
  apply h ρ₀ hρ₀
  change ρ₀.lhs.lift.head = _ at heq
  rw [lift_head] at heq
  cases hh : ρ₀.lhs.head with
  | none => rw [hh] at heq; simp at heq
  | some t =>
      rw [hh] at heq
      simp only [Option.map_some, Option.some.injEq, Sum.inl.injEq] at heq
      rw [heq]

theorem inertP_lift {R : List (Rule σ)} : ∀ {p : Pat σ}, InertP R p → InertP (R.map Rule.lift) p.lift
  | .var _, _ => trivial
  | .app _ ps, h => by
      simp only [Pat.lift, InertP] at h ⊢
      exact ⟨inert_lift h.1, fun i => inertP_lift (h.2 i)⟩

end Lift

/-! ### `RS` on terms with variables -/

theorem RS_clash {ρ ρ' : Rule msig} (hρ : ρ ∈ RS) (hρ' : ρ' ∈ RS) (hne : ρ ≠ ρ') :
    clash ρ.lhs ρ'.lhs = true := by
  rcases mem_RS.mp hρ with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases mem_RS.mp hρ' with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact check_clash_gg a b (fun h => hne (congrArg _ h))
  · exact check_clash_gf a b
  · exact check_clash_fg a b
  · exact check_clash_ff a b (fun h => hne (congrArg _ h))

/-- Weights on terms with variables: variables weigh 1. -/
def wtV : (Sig.withVars msig).S → ℕ := Sum.elim wt fun _ => 1

theorem lift_cw_wtV (p : PT) : p.lift.cw wtV = p.cw wt := lift_cw (σ := msig) wt p

theorem RS_lift_criterion : Criterion (RS.map Rule.lift) wtV where
  pos := by
    intro s
    cases s with
    | inl s => exact RS_criterion.pos s
    | inr _ => exact le_rfl
  dec := by
    intro ρ hρ θ
    obtain ⟨ρ₀, hρ₀, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨hl, hr, hcw, hocc, -⟩ := rule_facts hρ₀
    refine subst_weight_lt wtV 8 ρ₀.lhs.lift ρ₀.rhs.lift ((lift_varsLt 8 _).trans hl)
      ((lift_varsLt 8 _).trans hr) ?_ ?_ θ
    · rw [lift_cw_wtV, lift_cw_wtV]; exact hcw
    · intro x hx; rw [lift_occ, lift_occ]; exact hocc x hx
  func := by
    intro ρ hρ ρ' hρ' θ θ' heq
    obtain ⟨ρ₀, hρ₀, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨ρ₀', hρ₀', rfl⟩ := List.mem_map.mp hρ'
    by_cases hsame : ρ₀ = ρ₀'
    · subst hsame
      exact subst_congr_occ θ θ' _ (fun x hx => subst_eq_vars θ θ' _ heq x (by
        change ρ₀.lhs.lift.occ x ≠ 0
        change ρ₀.rhs.lift.occ x ≠ 0 at hx
        rw [lift_occ] at hx ⊢
        exact rhs_vars_sub hρ₀ x hx))
    · exact absurd heq (clash_lift_sound _ _ θ θ' (RS_clash hρ₀ hρ₀' hsame))
  shape := by
    intro ρ hρ
    obtain ⟨ρ₀, hρ₀, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨s, ps, hl, hps⟩ := RS_criterion.shape ρ₀ hρ₀
    refine ⟨.inl s, fun i => (ps i).lift, ?_, fun i => inertP_lift (hps i)⟩
    change ρ₀.lhs.lift = _
    rw [hl]
    rfl

/-- `RS` is convergent on terms with variables. -/
theorem RS_lift_convergent : Convergent (RS.map Rule.lift) := convergent_of RS_lift_criterion

end

/-!
## 4. The machine rules simulate Mathlib's universal machine

Codes, continuations and lists of `Turing.ToPartrec` are encoded as ground terms. A machine
step `MStep` is a ground instance of a machine rule `mL ρ → mR ρ`. Every `stepNormal` and
`stepRet` clause is simulated by machine steps (`N_sim`, `R_sim`), so every run of
`Turing.ToPartrec.step` is simulated (`run_sim`).
-/

section

open Relation Turing.ToPartrec StateTransition

set_option warning.simp.otherHead false in
@[scoped simp] theorem subst_vec0 (θ : ℕ → T) :
    (fun i : Fin 0 => ((![] : Fin 0 → PT) i).subst θ) = ![] := by
  funext i; exact Fin.elim0 i
set_option warning.simp.otherHead false in
@[scoped simp] theorem subst_vec1 (θ : ℕ → T) (a : PT) :
    (fun i : Fin 1 => (![a] i).subst θ) = ![a.subst θ] := by
  funext i; fin_cases i; rfl
set_option warning.simp.otherHead false in
@[scoped simp] theorem subst_vec2 (θ : ℕ → T) (a b : PT) :
    (fun i : Fin 2 => (![a, b] i).subst θ) = ![a.subst θ, b.subst θ] := by
  funext i; fin_cases i <;> rfl
set_option warning.simp.otherHead false in
@[scoped simp] theorem subst_vec3 (θ : ℕ → T) (a b c : PT) :
    (fun i : Fin 3 => (![a, b, c] i).subst θ) = ![a.subst θ, b.subst θ, c.subst θ] := by
  funext i; fin_cases i <;> rfl
set_option warning.simp.otherHead false in
@[scoped simp] theorem subst_vec4 (θ : ℕ → T) (a b c d : PT) :
    (fun i : Fin 4 => (![a, b, c, d] i).subst θ) =
      ![a.subst θ, b.subst θ, c.subst θ, d.subst θ] := by
  funext i; fin_cases i <;> rfl

set_option warning.simp.otherHead false in
@[scoped simp] theorem fin1_const (t : T) : (fun _ : Fin 1 => t) = ![t] := by
  funext i; fin_cases i; rfl

/-- A dummy term. -/
def tz : T := .app .z ![]

/-- Substitution given by eight terms. -/
def sub8 (a0 a1 a2 a3 a4 a5 a6 a7 : T) : ℕ → T
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | _ => a0

/-! ### Encodings -/

def enNum : ℕ → T
  | 0 => .app .z ![]
  | n + 1 => .app .suc ![enNum n]

def enList : List ℕ → T
  | [] => .app .nil ![]
  | x :: v => .app .cons ![enNum x, enList v]

def enCode : Code → T
  | .zero' => .app .zero' ![]
  | .succ => .app .succ ![]
  | .tail => .app .tail ![]
  | .cons f fs => .app .ccons ![enCode f, enCode fs]
  | .comp f g => .app .ccomp ![enCode f, enCode g]
  | .case f g => .app .ccase ![enCode f, enCode g]
  | .fix f => .app .cfix ![enCode f]

def enCont : Cont → T
  | .halt => .app .khalt ![]
  | .cons₁ fs as k => .app .kcons1 ![enCode fs, enList as, enCont k]
  | .cons₂ ns k => .app .kcons2 ![enList ns, enCont k]
  | .comp f k => .app .kcomp ![enCode f, enCont k]
  | .fix f k => .app .kfix ![enCode f, enCont k]

/-- Configuration in normal mode. -/
def cN (c : Code) (k : Cont) (v : List ℕ) (H : T) : T := .app .N ![enCode c, enCont k, enList v, H]
/-- Configuration in return mode. -/
def cR (k : Cont) (v : List ℕ) (H : T) : T := .app .R ![enCont k, enList v, H]

/-- The term of a Mathlib configuration (with a history). -/
def cfgT : Cfg → T → T
  | .ret k v, H => cR k v H
  | .halt v, H => cR .halt v H

/-! ### Machine steps -/

/-- A machine step: a ground instance of a machine rule. -/
def MStep (c c' : T) : Prop := ∃ (ρ : Fin 18) (θ : ℕ → T), c = (mL ρ).subst θ ∧ c' = (mR ρ).subst θ

abbrev MRun := ReflTransGen MStep

theorem mstep_of (ρ : Fin 18) (θ : ℕ → T) {c c' : T} (h1 : (mL ρ).subst θ = c)
    (h2 : (mR ρ).subst θ = c') : MStep c c' := ⟨ρ, θ, h1.symm, h2.symm⟩

local macro "rule_inst" : tactic =>
  `(tactic| simp [mL, mR, mRb, pN, pR, pzero', psucc, ptail, pccons, pccomp, pccase, pcfix,
      pkhalt, pkcons1, pkcons2, pkcomp, pkfix, pcons, pnil, pz, psu, V, Pat.subst, sub8, cN, cR,
      enCode, enCont, enList, enNum])

theorem N_sim : ∀ (c : Code) (k : Cont) (v : List ℕ) (H : T),
    ∃ H', MRun (cN c k v H) (cfgT (stepNormal c k v) H')
  | .zero', k, v, H =>
      ⟨(hist 0).subst (sub8 tz tz (enCont k) (enList v) tz tz tz H), ReflTransGen.single
        (mstep_of 0 (sub8 tz tz (enCont k) (enList v) tz tz tz H) (by rule_inst)
          (by simp only [stepNormal, cfgT]; rule_inst))⟩
  | .succ, k, [], H =>
      ⟨(hist 1).subst (sub8 tz tz (enCont k) tz tz tz tz H), ReflTransGen.single
        (mstep_of 1 (sub8 tz tz (enCont k) tz tz tz tz H) (by rule_inst)
          (by simp only [stepNormal, cfgT, List.headI]; rule_inst))⟩
  | .succ, k, x :: v, H =>
      ⟨(hist 2).subst (sub8 tz tz (enCont k) (enList v) (enNum x) tz tz H), ReflTransGen.single
        (mstep_of 2 (sub8 tz tz (enCont k) (enList v) (enNum x) tz tz H) (by rule_inst)
          (by simp only [stepNormal, cfgT, List.headI]; rule_inst))⟩
  | .tail, k, [], H =>
      ⟨(hist 3).subst (sub8 tz tz (enCont k) tz tz tz tz H), ReflTransGen.single
        (mstep_of 3 (sub8 tz tz (enCont k) tz tz tz tz H) (by rule_inst)
          (by simp only [stepNormal, cfgT, List.tail]; rule_inst))⟩
  | .tail, k, x :: v, H =>
      ⟨(hist 4).subst (sub8 tz tz (enCont k) (enList v) (enNum x) tz tz H), ReflTransGen.single
        (mstep_of 4 (sub8 tz tz (enCont k) (enList v) (enNum x) tz tz H) (by rule_inst)
          (by simp only [stepNormal, cfgT, List.tail]; rule_inst))⟩
  | .cons f fs, k, v, H => by
      obtain ⟨H'', h⟩ := N_sim f (.cons₁ fs v k) v
        ((hist 5).subst (sub8 (enCode f) (enCode fs) (enCont k) (enList v) tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 5
        (sub8 (enCode f) (enCode fs) (enCont k) (enList v) tz tz tz H)
        (c' := cN f (.cons₁ fs v k) v
          ((hist 5).subst (sub8 (enCode f) (enCode fs) (enCont k) (enList v) tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepNormal] using h
  | .comp f g, k, v, H => by
      obtain ⟨H'', h⟩ := N_sim g (.comp f k) v
        ((hist 6).subst (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 6
        (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz tz tz H)
        (c' := cN g (.comp f k) v
          ((hist 6).subst (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepNormal] using h
  | .case f g, k, [], H => by
      obtain ⟨H'', h⟩ := N_sim f k []
        ((hist 7).subst (sub8 (enCode f) (enCode g) (enCont k) tz tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 7
        (sub8 (enCode f) (enCode g) (enCont k) tz tz tz tz H)
        (c' := cN f k [] ((hist 7).subst (sub8 (enCode f) (enCode g) (enCont k) tz tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepNormal] using h
  | .case f g, k, 0 :: v, H => by
      obtain ⟨H'', h⟩ := N_sim f k v
        ((hist 8).subst (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 8
        (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz tz tz H)
        (c' := cN f k v ((hist 8).subst (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepNormal] using h
  | .case f g, k, (y + 1) :: v, H => by
      obtain ⟨H'', h⟩ := N_sim g k (y :: v)
        ((hist 9).subst (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz (enNum y) tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 9
        (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz (enNum y) tz H)
        (c' := cN g k (y :: v)
          ((hist 9).subst (sub8 (enCode f) (enCode g) (enCont k) (enList v) tz (enNum y) tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepNormal] using h
  | .fix f, k, v, H => by
      obtain ⟨H'', h⟩ := N_sim f (.fix f k) v
        ((hist 10).subst (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 10
        (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H)
        (c' := cN f (.fix f k) v ((hist 10).subst (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepNormal] using h

theorem R_sim : ∀ (k : Cont) (v : List ℕ) (H : T), ∃ H', MRun (cR k v H) (cfgT (stepRet k v) H')
  | .halt, v, H => ⟨H, by simp [stepRet, cfgT]; exact ReflTransGen.refl⟩
  | .cons₁ fs as k, v, H => by
      obtain ⟨H'', h⟩ := N_sim fs (.cons₂ v k) as
        ((hist 11).subst (sub8 tz (enCode fs) (enCont k) (enList v) tz tz (enList as) H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 11
        (sub8 tz (enCode fs) (enCont k) (enList v) tz tz (enList as) H)
        (c' := cN fs (.cons₂ v k) as
          ((hist 11).subst (sub8 tz (enCode fs) (enCont k) (enList v) tz tz (enList as) H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepRet] using h
  | .cons₂ [] k, v, H => by
      obtain ⟨H'', h⟩ := R_sim k (0 :: v)
        ((hist 12).subst (sub8 tz tz (enCont k) (enList v) tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 12
        (sub8 tz tz (enCont k) (enList v) tz tz tz H)
        (c' := cR k (0 :: v) ((hist 12).subst (sub8 tz tz (enCont k) (enList v) tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepRet] using h
  | .cons₂ (x :: ns) k, v, H => by
      obtain ⟨H'', h⟩ := R_sim k (x :: v)
        ((hist 13).subst (sub8 tz tz (enCont k) (enList v) (enNum x) tz (enList ns) H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 13
        (sub8 tz tz (enCont k) (enList v) (enNum x) tz (enList ns) H)
        (c' := cR k (x :: v)
          ((hist 13).subst (sub8 tz tz (enCont k) (enList v) (enNum x) tz (enList ns) H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepRet] using h
  | .comp f k, v, H => by
      obtain ⟨H'', h⟩ := N_sim f k v
        ((hist 14).subst (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 14
        (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H)
        (c' := cN f k v ((hist 14).subst (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepRet] using h
  | .fix f k, [], H => by
      obtain ⟨H'', h⟩ := R_sim k []
        ((hist 15).subst (sub8 (enCode f) tz (enCont k) tz tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 15
        (sub8 (enCode f) tz (enCont k) tz tz tz tz H)
        (c' := cR k [] ((hist 15).subst (sub8 (enCode f) tz (enCont k) tz tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepRet] using h
  | .fix f k, 0 :: v, H => by
      obtain ⟨H'', h⟩ := R_sim k v
        ((hist 16).subst (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 16
        (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H)
        (c' := cR k v ((hist 16).subst (sub8 (enCode f) tz (enCont k) (enList v) tz tz tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepRet] using h
  | .fix f k, (y + 1) :: v, H => by
      obtain ⟨H'', h⟩ := N_sim f (.fix f k) v
        ((hist 17).subst (sub8 (enCode f) tz (enCont k) (enList v) tz (enNum y) tz H))
      refine ⟨H'', (ReflTransGen.single (mstep_of 17
        (sub8 (enCode f) tz (enCont k) (enList v) tz (enNum y) tz H)
        (c' := cN f (.fix f k) v
          ((hist 17).subst (sub8 (enCode f) tz (enCont k) (enList v) tz (enNum y) tz H)))
        (by rule_inst) (by rule_inst))).trans ?_⟩
      simpa [stepRet] using h

/-- Runs of Mathlib's machine are simulated by machine steps. -/
theorem run_sim {a b : Cfg} (h : Reaches step a b) : ∀ H, ∃ H', MRun (cfgT a H) (cfgT b H') := by
  induction h with
  | refl => exact fun H => ⟨H, ReflTransGen.refl⟩
  | tail _ hbc ih =>
      intro H
      obtain ⟨H₁, h₁⟩ := ih H
      rename_i b c _
      cases b with
      | halt w => simp [step] at hbc
      | ret k v =>
          simp only [step, Option.mem_def, Option.some.injEq] at hbc
          subst hbc
          obtain ⟨H₂, h₂⟩ := R_sim k v H₁
          exact ⟨H₂, h₁.trans h₂⟩

theorem halt_sim (c : Code) (v w : List ℕ) (H : T)
    (h : Cfg.halt w ∈ eval step (stepNormal c Cont.halt v)) :
    ∃ H', MRun (cN c .halt v H) (cR .halt w H') := by
  obtain ⟨H₁, h₁⟩ := N_sim c .halt v H
  obtain ⟨H₂, h₂⟩ := run_sim (mem_eval.mp h).1 H₁
  exact ⟨H₂, h₁.trans h₂⟩

/-! ### The universal function and its code -/

/-- `U e`: the `e`-th partial recursive function applied to `e`. -/
def U (e : ℕ) : Part ℕ := Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) e

theorem U_partrec : Partrec U :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) Computable.id

theorem exists_cU : ∃ c : Code, ∀ e, c.eval [e] = (fun n => [n]) <$> U e := by
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr U_partrec)
  exact ⟨c, fun e => hc ⟨[e], rfl⟩⟩

theorem halts_of_U {c : Code} (hc : ∀ e, c.eval [e] = (fun n => [n]) <$> U e) {e n : ℕ}
    (h : n ∈ U e) : Cfg.halt [n] ∈ eval step (stepNormal c Cont.halt [e]) := by
  rw [stepNormal_eval, hc]
  exact Part.mem_map _ (Part.mem_map _ h)

/-- `{e | U e = 0}` and `{e | U e = 1}` are recursively inseparable. -/
theorem U_inseparable :
    ¬ ∃ S : ℕ → Prop, ComputablePred S ∧ (∀ e, 0 ∈ U e → S e) ∧ (∀ e, 1 ∈ U e → ¬ S e) := by
  rintro ⟨S, hS, hA, hB⟩
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hS
  let h : ℕ → ℕ := fun x => if f x = true then 1 else 0
  have hh : Computable h :=
    Computable.cond hf (Computable.const 1) (Computable.const 0) |>.of_eq (fun x => by
      simp only [h]; cases f x <;> rfl)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hh.partrec)
  let e₀ := Encodable.encode c
  have hU : U e₀ = c.eval e₀ := by simp [U, e₀, Denumerable.ofNat_encode]
  have hval : h e₀ ∈ U e₀ := by rw [hU, hc]; exact Part.mem_some _
  by_cases hfe : f e₀ = true
  · exact hB e₀ (by simpa [h, hfe] using hval) hfe
  · exact hfe (hA e₀ (by simpa [h, hfe] using hval))

end

/-!
## 5. Determinism, reversibility, finiteness of halting runs

Machine steps are deterministic (`mstep_det`) and reversible (`mstep_rev`): the history
node of a result determines the rule and the left-side instance. Initial configurations
(history `hnil`) have no predecessor, halting configurations `R(halt, w, H)` no successor.
A run that reaches a halting configuration has finitely many reachable configurations.
-/

section

open Relation Turing.ToPartrec StateTransition

theorem check_mL_clash : ∀ a b : Fin 18, a ≠ b → clash (mL a) (mL b) = true := by decide
theorem check_mR_clash : ∀ a b : Fin 18, a ≠ b → clash (mR a) (mR b) = true := by decide
theorem check_m_vars : ∀ a : Fin 18, (mL a).varsLtB 8 = true ∧ (mR a).varsLtB 8 = true := by
  decide
theorem check_m_occ : ∀ a : Fin 18, ∀ x : Fin 8, ((mL a).occ x ≠ 0 ↔ (mR a).occ x ≠ 0) := by
  decide
theorem check_init : ∀ a : Fin 18, clash (mR a) (pN (V 0) (V 1) (V 2) phnil) = true := by decide
theorem check_halt : ∀ a : Fin 18, clash (mL a) (pR pkhalt (V 3) (V 7)) = true := by decide

theorem mvars (a : Fin 18) (x : ℕ) : (mL a).occ x ≠ 0 ↔ (mR a).occ x ≠ 0 := by
  by_cases hx : x < 8
  · exact check_m_occ a ⟨x, hx⟩
  · rw [occ_eq_zero_of_varsLt 8 _ (check_m_vars a).1 x (by omega),
      occ_eq_zero_of_varsLt 8 _ (check_m_vars a).2 x (by omega)]

/-- Machine steps are deterministic. -/
theorem mstep_det {c c₁ c₂ : T} (h₁ : MStep c c₁) (h₂ : MStep c c₂) : c₁ = c₂ := by
  obtain ⟨a, θ, rfl, rfl⟩ := h₁
  obtain ⟨b, θ', heq, rfl⟩ := h₂
  by_cases hab : a = b
  · subst hab
    exact subst_congr_occ θ θ' (mR a)
      (fun x hx => subst_eq_vars θ θ' (mL a) heq x ((mvars a x).mpr hx))
  · exact absurd heq (clash_sound _ _ θ θ' (check_mL_clash a b hab))

/-- Machine steps are reversible: the result determines the configuration it came from. -/
theorem mstep_rev {c₁ c₂ c : T} (h₁ : MStep c₁ c) (h₂ : MStep c₂ c) : c₁ = c₂ := by
  obtain ⟨a, θ, rfl, rfl⟩ := h₁
  obtain ⟨b, θ', rfl, heq⟩ := h₂
  by_cases hab : a = b
  · subst hab
    exact subst_congr_occ θ θ' (mL a)
      (fun x hx => subst_eq_vars θ θ' (mR a) heq x ((mvars a x).mp hx))
  · exact absurd heq (clash_sound _ _ θ θ' (check_mR_clash a b hab))

/-- The empty history. -/
def hnilT : T := .app .hnil ![]

theorem no_pred_init (c : T) (cd : Code) (k : Cont) (v : List ℕ) : ¬ MStep c (cN cd k v hnilT) := by
  rintro ⟨a, θ, -, heq⟩
  have h2 : cN cd k v hnilT =
      (pN (V 0) (V 1) (V 2) phnil).subst (sub8 (enCode cd) (enCont k) (enList v) tz tz tz tz tz) := by
    simp [cN, pN, V, phnil, Pat.subst, sub8, hnilT]
  exact clash_sound _ _ θ _ (check_init a) (heq.symm.trans h2)

theorem no_succ_halt (w : List ℕ) (H c : T) : ¬ MStep (cR .halt w H) c := by
  rintro ⟨a, θ, heq, -⟩
  have h2 : cR .halt w H = (pR pkhalt (V 3) (V 7)).subst (sub8 tz tz tz (enList w) tz tz tz H) := by
    simp [cR, pR, pkhalt, V, Pat.subst, sub8, enCont]
  exact clash_sound _ _ θ _ (check_halt a) (heq.symm.trans h2)

/-- A deterministic run that reaches a terminal state has finitely many reachable states. -/
theorem reach_finite {r : T → T → Prop} (hdet : ∀ a b c, r a b → r a c → b = c) {a z : T}
    (haz : ReflTransGen r a z) (hz : ∀ b, ¬ r z b) : Set.Finite {c | ReflTransGen r a c} := by
  induction haz using ReflTransGen.head_induction_on with
  | refl =>
      refine (Set.finite_singleton z).subset ?_
      intro c hc
      rcases hc.cases_head with h | ⟨b, hb, -⟩
      · exact h.symm
      · exact absurd hb (hz b)
  | @head x y hxy _ ih =>
      refine (ih.insert x).subset ?_
      intro c hc
      rcases hc.cases_head with h | ⟨b', hb', hb'c⟩
      · exact Or.inl h.symm
      · right
        rw [hdet _ _ _ hb' hxy] at hb'c
        exact hb'c

/-! ### Subterms -/

inductive SubT : T → T → Prop
  | refl (t : T) : SubT t t
  | arg {s : MSym} {args : Fin (MSym.ar s) → T} (i : Fin (MSym.ar s)) {u : T} :
      SubT u (args i) → SubT u (.app s args)

theorem subT_finite : ∀ t : T, Set.Finite {u | SubT u t}
  | .app s args => by
      refine ((Set.finite_singleton (GT.app s args)).union
        (Set.finite_iUnion fun i => subT_finite (args i))).subset ?_
      intro u hu
      cases hu with
      | refl => exact Or.inl rfl
      | arg i h => exact Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)

theorem subT_trans {a b c : T} (hab : SubT a b) (hbc : SubT b c) : SubT a c := by
  induction hbc with
  | refl => exact hab
  | arg i _ ih => exact .arg i (ih hab)

theorem subT_arg {s : MSym} {args : Fin (MSym.ar s) → T} (i : Fin (MSym.ar s)) :
    SubT (args i) (.app s args) := .arg i (.refl _)

end

/-!
## 6. The finite model of a rejecting run, and the Dedekind argument

For a run that halts with output 1, the carrier is `{⊥}` together with the subterms of the
reachable configurations. Configuration symbols map to a single point `RUN` when the
configuration is reachable, data symbols map a term to itself when it is such a subterm,
everything else goes to `⊥`; guards are the identity and `acc` is `⊥`. Determinism and
reversibility make every machine identity hold. Conversely, in any finite model the
guards are bijections (Dedekind), so every machine identity holds and a run ending with
output 0 identifies the initial configuration with `acc`.
-/

section

open Relation Turing.ToPartrec StateTransition

attribute [local instance] Classical.propDecidable

section RunModel

variable (c₀ : T) (Reach : Set T)

/-- Subterms of reachable configurations. -/
def SR : Set T := {u | ∃ c ∈ Reach, SubT u c}

theorem SR_sub {u v : T} (hu : u ∈ SR Reach) (hv : SubT v u) : v ∈ SR Reach := by
  obtain ⟨c, hc, huc⟩ := hu
  exact ⟨c, hc, subT_trans hv huc⟩

/-- The interpretation, at the level of `Option T` (`none` is `⊥`). -/
noncomputable def runFn (s : MSym) (args : Fin (MSym.ar s) → Option T) : Option T :=
  match s, args with
  | .f _, args => args ⟨0, Nat.one_pos⟩
  | .g _, args => args ⟨0, Nat.one_pos⟩
  | .acc, _ => none
  | s, args =>
      if h : ∀ i, (args i).isSome then
        if s = .N ∨ s = .R then
          (if GT.app s (fun i => (args i).get (h i)) ∈ Reach then some c₀ else none)
        else
          (if GT.app s (fun i => (args i).get (h i)) ∈ SR Reach then
            some (GT.app s (fun i => (args i).get (h i))) else none)
      else none

noncomputable def evalO (α : ℕ → Option T) : PT → Option T
  | .var x => α x
  | .app s ps => runFn c₀ Reach s (fun i => evalO α (ps i))

noncomputable def evalGO : T → Option T
  | .app s args => runFn c₀ Reach s (fun i => evalGO (args i))

/-- Symbols other than guards and `acc`. -/
def plainB : MSym → Bool
  | .f _ => false
  | .g _ => false
  | .acc => false
  | _ => true

def isNRB : MSym → Bool
  | .N => true
  | .R => true
  | _ => false

theorem runFn_plain {s : MSym} (hs : plainB s = true) (args : Fin (MSym.ar s) → Option T) :
    runFn c₀ Reach s args =
      if h : ∀ i, (args i).isSome then
        if s = .N ∨ s = .R then
          (if GT.app s (fun i => (args i).get (h i)) ∈ Reach then some c₀ else none)
        else
          (if GT.app s (fun i => (args i).get (h i)) ∈ SR Reach then
            some (GT.app s (fun i => (args i).get (h i))) else none)
      else none := by
  cases s <;> simp_all [runFn, plainB]

/-- Data patterns: plain symbols, no configuration symbols. -/
def dataB : PT → Bool
  | .var _ => true
  | .app s ps => plainB s && !isNRB s && (List.ofFn fun i => dataB (ps i)).all id

/-- Configuration patterns: a configuration symbol over data patterns. -/
def cfgB : PT → Bool
  | .var _ => false
  | .app s ps => isNRB s && (List.ofFn fun i => dataB (ps i)).all id

theorem isNRB_iff {s : MSym} : isNRB s = true ↔ (s = .N ∨ s = .R) := by
  cases s <;> simp [isNRB]

theorem plain_of_NR {s : MSym} (h : isNRB s = true) : plainB s = true := by
  cases s <;> simp_all [isNRB, plainB]

/-- Realisation of data patterns at an assignment into subterms of reachable configurations. -/
theorem evalO_data (θ : ℕ → T) (hθ : ∀ x, θ x ∈ SR Reach) :
    ∀ p : PT, dataB p = true →
      evalO c₀ Reach (fun x => some (θ x)) p = if p.subst θ ∈ SR Reach then some (p.subst θ) else none
  | .var x, _ => by simp [evalO, Pat.subst, hθ x]
  | .app s ps, h => by
      simp only [dataB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at h
      obtain ⟨⟨hpl, hnr⟩, hps⟩ := h
      have ih := fun i => evalO_data θ hθ (ps i) (hps i)
      simp only [evalO, Pat.subst]
      rw [runFn_plain c₀ Reach hpl]
      have hnot : ¬ (s = .N ∨ s = .R) := fun h => by rw [← isNRB_iff] at h; simp_all
      by_cases hall : ∀ i, (ps i).subst θ ∈ SR Reach
      · have hsome : ∀ i, (evalO c₀ Reach (fun x => some (θ x)) (ps i)).isSome := by
          intro i; rw [ih i, ite_eq_left (hall i)]; rfl
        rw [dite_eq_left hsome, ite_eq_right hnot]
        have hget : (fun i => (evalO c₀ Reach (fun x => some (θ x)) (ps i)).get (hsome i)) =
            fun i => (ps i).subst θ := by
          funext i; simp [ih i, hall i]
        simp only [hget]
        by_cases hm : GT.app s (fun i => (ps i).subst θ) ∈ SR Reach <;> simp [hm]
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hnone : ¬ ∀ i, (evalO c₀ Reach (fun x => some (θ x)) (ps i)).isSome := by
          intro h'; have := h' i; rw [ih i, ite_eq_right hi] at this; simp at this
        rw [dite_eq_right hnone]
        have : GT.app s (fun i => (ps i).subst θ) ∉ SR Reach := fun hm =>
          hi (SR_sub Reach hm (subT_arg (args := fun i => (ps i).subst θ) i))
        simp [this]

/-- Realisation of configuration patterns. -/
theorem evalO_cfg (θ : ℕ → T) (hθ : ∀ x, θ x ∈ SR Reach) (p : PT) (hp : cfgB p = true) :
    evalO c₀ Reach (fun x => some (θ x)) p = if p.subst θ ∈ Reach then some c₀ else none := by
  obtain _ | ⟨s, ps⟩ := p
  · simp [cfgB] at hp
  simp only [cfgB, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, id_eq] at hp
  obtain ⟨hnr, hps⟩ := hp
  have ih := fun i => evalO_data c₀ Reach θ hθ (ps i) (hps i)
  simp only [evalO, Pat.subst]
  rw [runFn_plain c₀ Reach (plain_of_NR hnr)]
  have hyes : s = .N ∨ s = .R := isNRB_iff.mp hnr
  by_cases hall : ∀ i, (ps i).subst θ ∈ SR Reach
  · have hsome : ∀ i, (evalO c₀ Reach (fun x => some (θ x)) (ps i)).isSome := by
      intro i; rw [ih i, ite_eq_left (hall i)]; rfl
    rw [dite_eq_left hsome, ite_eq_left hyes]
    have hget : (fun i => (evalO c₀ Reach (fun x => some (θ x)) (ps i)).get (hsome i)) =
        fun i => (ps i).subst θ := by
      funext i; simp [ih i, hall i]
    simp only [hget]
    by_cases hm : GT.app s (fun i => (ps i).subst θ) ∈ Reach <;> simp [hm]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hnone : ¬ ∀ i, (evalO c₀ Reach (fun x => some (θ x)) (ps i)).isSome := by
      intro h'; have := h' i; rw [ih i, ite_eq_right hi] at this; simp at this
    rw [dite_eq_right hnone]
    have : GT.app s (fun i => (ps i).subst θ) ∉ Reach := fun hm =>
      hi ⟨_, hm, subT_arg (args := fun i => (ps i).subst θ) i⟩
    simp [this]

/-- Strictness: a variable at `⊥` makes a plain pattern `⊥`. -/
def strictB : PT → Bool
  | .var _ => true
  | .app s ps => plainB s && (List.ofFn fun i => strictB (ps i)).all id

theorem evalO_strict (α : ℕ → Option T) : ∀ p : PT, strictB p = true →
    ∀ x, p.occ x ≠ 0 → α x = none → evalO c₀ Reach α p = none
  | .var y, _, x, hx, hα => by
      simp only [Pat.occ] at hx
      split_ifs at hx with hy
      · subst hy; simpa [evalO] using hα
      · exact absurd rfl hx
  | .app s ps, h, x, hx, hα => by
      simp only [strictB, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, id_eq] at h
      simp only [Pat.occ] at hx
      obtain ⟨n, hn, hn0⟩ : ∃ n ∈ List.ofFn (fun i => (ps i).occ x), n ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hx (List.sum_eq_zero hc)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
      simp only [evalO]
      rw [runFn_plain c₀ Reach h.1]
      rw [dite_eq_right]
      intro h'
      have := h' i
      rw [evalO_strict α (ps i) (h.2 i) x hn0 hα] at this
      simp at this

/-- Evaluation depends only on the variables that occur. -/
theorem evalO_congr (α β : ℕ → Option T) : ∀ p : PT, (∀ x, p.occ x ≠ 0 → α x = β x) →
    evalO c₀ Reach α p = evalO c₀ Reach β p
  | .var y, h => by simpa [evalO, Pat.occ] using h y
  | .app s ps, h => by
      simp only [evalO]
      congr 1
      funext i
      refine evalO_congr α β (ps i) (fun x hx => h x ?_)
      simp only [Pat.occ]
      intro h0
      exact hx ((List.sum_eq_zero_iff.mp h0) _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

end RunModel

section RunAlg

variable (c₀ : T) (Reach : Set T)

def DomSet : Set (Option T) := insert none (Option.some '' SR Reach)

abbrev Dom := {o : Option T // o ∈ DomSet Reach}

theorem mem_SR_of_mem {c : T} (h : c ∈ Reach) : c ∈ SR Reach := ⟨c, h, .refl _⟩

theorem runFn_mem (hc₀ : c₀ ∈ SR Reach) (s : MSym) (args : Fin (MSym.ar s) → Option T)
    (hargs : ∀ i, args i ∈ DomSet Reach) : runFn c₀ Reach s args ∈ DomSet Reach := by
  by_cases hp : plainB s = true
  · rw [runFn_plain c₀ Reach hp]
    split_ifs with h1 h2 h3 h4
    · exact Or.inr ⟨c₀, hc₀, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, h4, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
  · cases s <;> simp [plainB] at hp <;> simp [runFn, DomSet]
    all_goals simpa [DomSet] using hargs ⟨0, Nat.one_pos⟩

/-- The finite model of a run. -/
noncomputable def runAlg (hc₀ : c₀ ∈ SR Reach) : Alg msig (Dom Reach) :=
  ⟨fun s args => ⟨runFn c₀ Reach s (fun i => (args i).1),
    runFn_mem c₀ Reach hc₀ s _ (fun i => (args i).2)⟩⟩

theorem runAlg_evalP (hc₀ : c₀ ∈ SR Reach) (α : ℕ → Dom Reach) (p : PT) :
    ((runAlg c₀ Reach hc₀).evalP α p).1 = evalO c₀ Reach (fun x => (α x).1) p := by
  induction p with
  | var x => rfl
  | app s ps ih =>
      simp only [Alg.evalP, evalO, ← ih]
      rfl

theorem runAlg_evalG (hc₀ : c₀ ∈ SR Reach) (t : T) :
    ((runAlg c₀ Reach hc₀).evalG t).1 = evalGO c₀ Reach t := by
  induction t with
  | app s args ih =>
      simp only [Alg.evalG, evalGO, ← ih]
      rfl

theorem SR_finite (hR : Reach.Finite) : (SR Reach).Finite := by
  have : SR Reach = ⋃ c ∈ Reach, {u | SubT u c} := by ext u; simp [SR]
  rw [this]
  exact hR.biUnion fun c _ => subT_finite c

theorem dom_finite (hR : Reach.Finite) : Finite (Dom Reach) :=
  (((SR_finite Reach hR).image some).insert none).to_subtype

/-- Guards act as the identity. -/
theorem evalO_guard (α : ℕ → Option T) (ρ : Fin 19) : ∀ p : PT,
    evalO c₀ Reach α (guardP ρ p) = evalO c₀ Reach α p
  | .var x => by simp [guardP, evalO, runFn]
  | .app s ps => by
      simp only [guardP, evalO]
      congr 1
      funext i
      exact evalO_guard α ρ (ps i)

theorem check_m_cfg : ∀ a : Fin 18, cfgB (mL a) = true ∧ cfgB (mR a) = true := by decide
theorem check_m_strict : ∀ a : Fin 18, strictB (mL a) = true ∧ strictB (mR a) = true := by decide
theorem check_acc_cfg : cfgB (pR pkhalt (pcons pz pnil) (V 7)) = true ∧
    strictB (pR pkhalt (pcons pz pnil) (V 7)) = true ∧ (pR pkhalt (pcons pz pnil) (V 7)).occ 7 ≠ 0 := by
  decide

/-- Every rule of `RS` holds in the model of a run, provided the run starts at a
configuration without predecessor and never reaches `R(halt, [0], _)`. -/
theorem runAlg_models (hc₀ : c₀ ∈ Reach) (hReach : ∀ c, c ∈ Reach ↔ MRun c₀ c)
    (hnopred : ∀ c, ¬ MStep c c₀) (hnoacc : ∀ H, cR .halt [0] H ∉ Reach) :
    Models RS (runAlg c₀ Reach (mem_SR_of_mem Reach hc₀)) := by
  have hc₀' : c₀ ∈ SR Reach := mem_SR_of_mem Reach hc₀
  intro ρ hρ α
  apply Subtype.ext
  rw [runAlg_evalP, runAlg_evalP]
  set α' : ℕ → Option T := fun x => (α x).1 with hα'
  have hαD : ∀ x, α' x ∈ DomSet Reach := fun x => (α x).2
  -- a total assignment agreeing with α' where it is defined
  let θ : ℕ → T := fun x => (α' x).getD c₀
  have hθSR : ∀ x, θ x ∈ SR Reach := by
    intro x
    rcases hαD x with h | ⟨t, ht, h⟩
    · simp [θ, h, hc₀']
    · simp [θ, ← h, ht]
  have hθ : ∀ x, α' x ≠ none → α' x = some (θ x) := by
    intro x hx
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hx
    simp [θ, ht]
  -- a configuration pattern evaluates to RUN iff its instance is reachable (or to ⊥)
  have key : ∀ p : PT, cfgB p = true → strictB p = true →
      (∀ x, p.occ x ≠ 0 → α' x ≠ none) →
      evalO c₀ Reach α' p = if p.subst θ ∈ Reach then some c₀ else none := by
    intro p hcfg _ hdef
    rw [evalO_congr c₀ Reach α' (fun x => some (θ x)) p (fun x hx => hθ x (hdef x hx))]
    exact evalO_cfg c₀ Reach θ hθSR p hcfg
  rcases mem_RS.mp hρ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp only [gRule, evalO_guard]
    by_cases ha : a.val < 18
    · simp only [bigP, smallP, dite_eq_left ha]
      set b : Fin 18 := ⟨a.val, ha⟩
      obtain ⟨hcL, hcR⟩ := check_m_cfg b
      obtain ⟨hsL, hsR⟩ := check_m_strict b
      by_cases hall : ∀ x, (mL b).occ x ≠ 0 → α' x ≠ none
      · have hallR : ∀ x, (mR b).occ x ≠ 0 → α' x ≠ none :=
          fun x hx => hall x ((mvars b x).mpr hx)
        rw [key _ hcR hsR hallR, key _ hcL hsL hall]
        have hiff : (mR b).subst θ ∈ Reach ↔ (mL b).subst θ ∈ Reach := by
          constructor
          · intro hR
            rcases ((hReach _).mp hR).cases_tail with h | ⟨d, hd, hdc⟩
            · exact absurd (h ▸ (⟨b, θ, rfl, rfl⟩ : MStep ((mL b).subst θ) ((mR b).subst θ)))
                (hnopred _)
            · rw [← mstep_rev hdc ⟨b, θ, rfl, rfl⟩]
              exact (hReach d).mpr hd
          · intro hL
            exact (hReach _).mpr (((hReach _).mp hL).tail ⟨b, θ, rfl, rfl⟩)
        by_cases hm : (mR b).subst θ ∈ Reach
        · simp [hm, hiff.mp hm]
        · simp [hm, (not_congr hiff).mp hm]
      · push Not at hall
        obtain ⟨x, hx, hnone⟩ := hall
        rw [evalO_strict c₀ Reach α' _ hsR x ((mvars b x).mp hx) hnone,
          evalO_strict c₀ Reach α' _ hsL x hx hnone]
    · simp only [bigP, smallP, dite_eq_right ha]
      obtain ⟨hcfg, hstr, hocc⟩ := check_acc_cfg
      have hpacc : evalO c₀ Reach α' pacc = none := by simp [pacc, evalO, runFn]
      rw [hpacc]
      by_cases h7 : α' 7 = none
      · exact evalO_strict c₀ Reach α' _ hstr 7 hocc h7
      · have hdef : ∀ x, (pR pkhalt (pcons pz pnil) (V 7)).occ x ≠ 0 → α' x ≠ none := by
          intro x hx
          have : x = 7 := by
            by_contra hne
            apply hx
            simp [pR, pkhalt, pcons, pz, pnil, V, Pat.occ, List.ofFn_succ, Ne.symm hne]
          subst this; exact h7
        rw [key _ hcfg hstr hdef]
        have : (pR pkhalt (pcons pz pnil) (V 7)).subst θ = cR .halt [0] (θ 7) := by
          simp [pR, pkhalt, pcons, pz, pnil, V, Pat.subst, cR, enCont, enList, enNum]
        rw [this, ite_eq_right (hnoacc _)]
  · simp [fRule, evalO, runFn, V]

end RunAlg

/-! ### The Dedekind argument in an arbitrary finite model -/

section Dedekind

variable {D : Type} (I : Alg msig D)

theorem evalP_V (α : ℕ → D) (x : ℕ) : I.evalP α (V x) = α x := rfl

theorem evalP_f (α : ℕ → D) (a : Fin 19) (p : PT) :
    I.evalP α (.app (.f a) ![p]) = I.fn (.f a) ![I.evalP α p] := by
  simp only [Alg.evalP]; congr 1; funext i; fin_cases i; rfl

theorem evalP_g (α : ℕ → D) (a : Fin 19) (p : PT) :
    I.evalP α (.app (.g a) ![p]) = I.fn (.g a) ![I.evalP α p] := by
  simp only [Alg.evalP]; congr 1; funext i; fin_cases i; rfl

/-- In a finite model of `RS`, every machine identity (and the `acc` identity) holds. -/
theorem dedekind_identity [Finite D] (hI : Models RS I) (a : Fin 19) (α : ℕ → D) :
    I.evalP α (bigP a) = I.evalP α (smallP a) := by
  let fa : D → D := fun d => I.fn (.f a) ![d]
  let ga : D → D := fun d => I.fn (.g a) ![d]
  have hgf : ∀ d, ga (fa d) = d := by
    intro d
    have := hI (fRule a) (mem_RS.mpr (Or.inr ⟨a, rfl⟩)) (fun _ => d)
    simp only [fRule, evalP_g, evalP_f, evalP_V] at this
    exact this
  have hinj : Function.Injective fa := fun x y hxy => by rw [← hgf x, ← hgf y, hxy]
  have hsurj := Finite.injective_iff_surjective.mp hinj
  choose β hβ using fun x => hsurj (α x)
  have hguard : ∀ p : PT, I.evalP β (guardP a p) = I.evalP (fun x => fa (β x)) p := by
    intro p
    induction p with
    | var x =>
        simp only [guardP, Alg.evalP, fa]
        congr 1
        funext i; fin_cases i; rfl
    | app s ps ih => simp only [guardP, Alg.evalP, ih]
  have hrule := hI (gRule a) (mem_RS.mpr (Or.inl ⟨a, rfl⟩)) β
  simp only [gRule, hguard] at hrule
  have hα : (fun x => fa (β x)) = α := funext hβ
  rwa [hα] at hrule

theorem evalG_mstep [Finite D] (hI : Models RS I) {c c' : T} (h : MStep c c') :
    I.evalG c = I.evalG c' := by
  obtain ⟨b, θ, rfl, rfl⟩ := h
  rw [Alg.evalG_subst, Alg.evalG_subst]
  have := dedekind_identity I hI ⟨b.val, by omega⟩ (fun x => I.evalG (θ x))
  simp only [bigP, smallP, show (⟨b.val, by omega⟩ : Fin 19).val < 18 from b.isLt, dite_eq_left] at this
  exact this.symm

theorem evalG_mrun [Finite D] (hI : Models RS I) {c c' : T} (h : MRun c c') :
    I.evalG c = I.evalG c' := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (evalG_mstep I hI hs)

/-- The `acc` term. -/
def accT : T := .app .acc ![]

theorem evalG_acc [Finite D] (hI : Models RS I) (H : T) :
    I.evalG (cR .halt [0] H) = I.evalG accT := by
  have h := dedekind_identity I hI 18 (fun x => I.evalG ((sub8 tz tz tz tz tz tz tz H) x))
  have e1 : cR .halt [0] H = (bigP 18).subst (sub8 tz tz tz tz tz tz tz H) := by
    simp [bigP, pR, pkhalt, pcons, pz, pnil, V, Pat.subst, sub8, cR, enCont, enList, enNum]
  have e2 : accT = (smallP 18).subst (sub8 tz tz tz tz tz tz tz H) := by
    simp [smallP, pacc, Pat.subst, accT]
  rw [e1, e2, Alg.evalG_subst, Alg.evalG_subst]
  exact h

end Dedekind

end

/-!
## 7. The main theorem

For a fixed ground term `C` (the encoding of a code for the universal function `U`):

* if `U e = 0`, every finite model of `RS` identifies `N(C, halt, [e], hnil)` with `acc`;
* if `U e = 1`, the finite model of the run separates them.

Since `{e | U e = 0}` and `{e | U e = 1}` are recursively inseparable, finite separation of
these two normal forms is not decidable.
-/

section

open Relation Turing.ToPartrec StateTransition

attribute [local instance] Classical.propDecidable

/-! ### Data terms -/

/-- Ground data terms: no guards, no `acc`, no configuration symbols. -/
def dataG : T → Bool
  | .app s args => plainB s && !isNRB s && (List.ofFn fun i => dataG (args i)).all id

theorem dataG_app {s : MSym} {args : Fin (MSym.ar s) → T} (hs : plainB s = true)
    (hn : isNRB s = false) (h : ∀ i, dataG (args i) = true) : dataG (.app s args) = true := by
  simp only [dataG, hs, hn, Bool.not_false, Bool.and_self, Bool.true_and, List.all_eq_true,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq]
  exact h

theorem dataG_enNum : ∀ n, dataG (enNum n) = true
  | 0 => by decide
  | n + 1 => dataG_app rfl rfl (fun i => by fin_cases i; exact dataG_enNum n)

theorem dataG_enList : ∀ v, dataG (enList v) = true
  | [] => by decide
  | x :: v => dataG_app rfl rfl (fun i => by
      fin_cases i
      exacts [dataG_enNum x, dataG_enList v])

theorem dataG_enCode : ∀ c, dataG (enCode c) = true
  | .zero' => by decide
  | .succ => by decide
  | .tail => by decide
  | .cons f fs => dataG_app rfl rfl (fun i => by
      fin_cases i
      exacts [dataG_enCode f, dataG_enCode fs])
  | .comp f g => dataG_app rfl rfl (fun i => by
      fin_cases i
      exacts [dataG_enCode f, dataG_enCode g])
  | .case f g => dataG_app rfl rfl (fun i => by
      fin_cases i
      exacts [dataG_enCode f, dataG_enCode g])
  | .fix f => dataG_app rfl rfl (fun i => by fin_cases i; exact dataG_enCode f)

theorem dataG_enCont : ∀ k, dataG (enCont k) = true
  | .halt => by decide
  | .cons₁ fs as k => dataG_app rfl rfl (fun i => by
      fin_cases i
      exacts [dataG_enCode fs, dataG_enList as, dataG_enCont k])
  | .cons₂ ns k => dataG_app rfl rfl (fun i => by
      fin_cases i
      exacts [dataG_enList ns, dataG_enCont k])
  | .comp f k => dataG_app rfl rfl (fun i => by
      fin_cases i
      exacts [dataG_enCode f, dataG_enCont k])
  | .fix f k => dataG_app rfl rfl (fun i => by
      fin_cases i
      exacts [dataG_enCode f, dataG_enCont k])

theorem dataG_hnilT : dataG hnilT = true := by decide

/-- Data terms contain no guard. -/
theorem noGuard_of_data : ∀ u : T, dataG u = true → ¬ u.hasGuard
  | .app s args, h => by
      simp only [dataG, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at h
      obtain ⟨⟨hpl, -⟩, hargs⟩ := h
      simp only [GT.hasGuard, not_or, not_exists]
      refine ⟨?_, fun i => noGuard_of_data (args i) (hargs i)⟩
      cases s <;> simp_all [plainB, isGuard]

/-! ### Evaluation of data and of the initial configuration in the run model -/

section
variable (c₀ : T) (Reach : Set T)

theorem evalGO_data : ∀ u : T, dataG u = true → u ∈ SR Reach → evalGO c₀ Reach u = some u
  | .app s args, h, hu => by
      simp only [dataG, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at h
      obtain ⟨⟨hpl, hnr⟩, hargs⟩ := h
      have ih : ∀ i, evalGO c₀ Reach (args i) = some (args i) := fun i =>
        evalGO_data (args i) (hargs i) (SR_sub Reach hu (subT_arg (args := args) i))
      simp only [evalGO]
      rw [runFn_plain c₀ Reach hpl]
      have hsome : ∀ i, (evalGO c₀ Reach (args i)).isSome := fun i => by rw [ih i]; rfl
      rw [dite_eq_left hsome]
      have hnot : ¬ (s = .N ∨ s = .R) := fun h => by rw [← isNRB_iff] at h; simp_all
      rw [ite_eq_right hnot]
      have hget : (fun i => (evalGO c₀ Reach (args i)).get (hsome i)) = args := by
        funext i; simp [ih i]
      simp only [hget]
      simp [hu]

/-- A reachable configuration over data evaluates to `RUN`. -/
theorem evalGO_cfg {s : MSym} (hs : s = .N ∨ s = .R) (args : Fin (MSym.ar s) → T)
    (hargs : ∀ i, dataG (args i) = true) (hc : GT.app s args ∈ Reach) :
    evalGO c₀ Reach (.app s args) = some c₀ := by
  have hu : GT.app s args ∈ SR Reach := mem_SR_of_mem Reach hc
  have ih : ∀ i, evalGO c₀ Reach (args i) = some (args i) := fun i =>
    evalGO_data c₀ Reach (args i) (hargs i) (SR_sub Reach hu (subT_arg (args := args) i))
  simp only [evalGO]
  rw [runFn_plain c₀ Reach (plain_of_NR (isNRB_iff.mpr hs))]
  have hsome : ∀ i, (evalGO c₀ Reach (args i)).isSome := fun i => by rw [ih i]; rfl
  rw [dite_eq_left hsome, ite_eq_left hs]
  have hget : (fun i => (evalGO c₀ Reach (args i)).get (hsome i)) = args := by
    funext i; simp [ih i]
  simp only [hget]
  simp [hc]

theorem evalGO_acc : evalGO c₀ Reach accT = none := by
  simp [accT, evalGO, runFn]

end

/-! ### Runs -/

/-- In a deterministic system, a start state reaches at most one terminal state. -/
theorem det_terminal {r : T → T → Prop} (hdet : ∀ a b c, r a b → r a c → b = c) {a b c : T}
    (hb : ReflTransGen r a b) (htb : ∀ d, ¬ r b d) (hc : ReflTransGen r a c)
    (htc : ∀ d, ¬ r c d) : b = c := by
  induction hb using ReflTransGen.head_induction_on with
  | refl =>
      rcases hc.cases_head with h | ⟨d, hd, -⟩
      · exact h
      · exact absurd hd (htb d)
  | @head x y hxy _ ih =>
      rcases hc.cases_head with h | ⟨d, hd, hdc⟩
      · subst h; exact absurd hxy (htc y)
      · obtain rfl := hdet _ _ _ hd hxy
        exact ih hdc

theorem cR_halt_ne (H H' : T) : cR .halt [0] H ≠ cR .halt [1] H' := by
  intro h
  simp [cR, enList, enNum, enCont] at h

/-- The model of a run that halts with an output other than `[0]` separates the initial
configuration from `acc`. -/
theorem sep_of_run (cd : Code) (v w : List ℕ) (H' : T)
    (hrun : MRun (cN cd .halt v hnilT) (cR .halt w H'))
    (hne : ∀ H, cR .halt [0] H ≠ cR .halt w H') : FinSep RS (cN cd .halt v hnilT) accT := by
  let c₀ : T := cN cd .halt v hnilT
  let Reach : Set T := {c | MRun c₀ c}
  have hdet : ∀ a b c : T, MStep a b → MStep a c → b = c := fun _ _ _ h1 h2 => mstep_det h1 h2
  have hfin : Reach.Finite := reach_finite hdet hrun (fun b => no_succ_halt w H' b)
  have hc₀ : c₀ ∈ Reach := ReflTransGen.refl
  have hnoacc : ∀ H, cR .halt [0] H ∉ Reach := fun H hH =>
    hne H (det_terminal hdet (hH : MRun c₀ _) (fun d => no_succ_halt [0] H d) hrun
      (fun d => no_succ_halt w H' d))
  have : Finite (Dom Reach) := dom_finite Reach hfin
  refine ⟨Dom Reach, inferInstance, runAlg c₀ Reach (mem_SR_of_mem Reach hc₀),
    runAlg_models c₀ Reach hc₀ (fun c => Iff.rfl) (fun c => no_pred_init c cd .halt v) hnoacc, ?_⟩
  intro heq
  have h1 := congrArg Subtype.val heq
  rw [runAlg_evalG, runAlg_evalG, evalGO_acc] at h1
  have h2 : evalGO c₀ Reach (cN cd .halt v hnilT) = some c₀ :=
    evalGO_cfg c₀ Reach (s := .N) (Or.inl rfl) _ (fun i => by
      fin_cases i
      exacts [dataG_enCode cd, dataG_enCont .halt, dataG_enList v, dataG_hnilT]) hc₀
  rw [h2] at h1
  exact Option.some_ne_none _ h1

/-! ### The main theorem -/

/-- A fixed code for the universal function `U`. -/
noncomputable def cU : Code := Classical.choose exists_cU

theorem cU_spec : ∀ e, cU.eval [e] = (fun n => [n]) <$> U e := Classical.choose_spec exists_cU

/-- The input term `N(C, halt, [e], hnil)`. -/
def inputT (C : T) (e : ℕ) : T := .app .N ![C, enCont .halt, enList [e], hnilT]

theorem not_finSep_of_accept {e : ℕ} (h : 0 ∈ U e) :
    ¬ FinSep RS (inputT (enCode cU) e) accT := by
  rintro ⟨D, hD, I, hI, hne⟩
  obtain ⟨H', hrun⟩ := halt_sim cU [e] [0] hnilT (halts_of_U cU_spec h)
  exact hne ((evalG_mrun I hI hrun).trans (evalG_acc I hI H'))

theorem finSep_of_reject {e : ℕ} (h : 1 ∈ U e) : FinSep RS (inputT (enCode cU) e) accT := by
  obtain ⟨H', hrun⟩ := halt_sim cU [e] [1] hnilT (halts_of_U cU_spec h)
  exact sep_of_run cU [e] [1] H' hrun (fun H => cR_halt_ne H H')

theorem finSep_not_computable :
    ¬ ComputablePred (fun e => FinSep RS (inputT (enCode cU) e) accT) := by
  intro hc
  exact U_inseparable ⟨fun e => ¬ FinSep RS (inputT (enCode cU) e) accT, hc.not,
    fun e h => not_finSep_of_accept h, fun e h hn => hn (finSep_of_reject h)⟩

theorem inputT_NF (e : ℕ) : NF RS (inputT (enCode cU) e) := by
  apply NF_of_noGuard
  simp only [inputT, GT.hasGuard, not_or, not_exists]
  refine ⟨by simp [isGuard], fun i => ?_⟩
  fin_cases i
  exacts [noGuard_of_data _ (dataG_enCode cU), noGuard_of_data _ (dataG_enCont .halt),
    noGuard_of_data _ (dataG_enList [e]), noGuard_of_data _ dataG_hnilT]

/-- Theorem. `RS` is a fixed finite rewrite system (38 rules) that terminates and is
confluent, on ground terms and on terms with variables. For a fixed ground term `C` and every
`e`, the terms `N(C, halt, [e], hnil)` and `acc` are distinct normal forms, hence not equal
modulo `RS`; yet whether some finite model of `RS` separates them is not a computable predicate
of `e`. -/
theorem fixed_system_undecidable :
    RS.length = 38 ∧ Convergent RS ∧ Convergent (RS.map Rule.lift) ∧
    ∃ C : T,
      (∀ e, NF RS (inputT C e) ∧ NF RS accT ∧ inputT C e ≠ accT ∧
        ¬ EqvGen (Step RS) (inputT C e) accT) ∧
      ¬ ComputablePred (fun e => FinSep RS (inputT C e) accT) := by
  have hacc : NF RS accT := NF_of_noGuard (by simp [accT, GT.hasGuard, isGuard])
  have hne : ∀ e, inputT (enCode cU) e ≠ accT := fun e h => by
    simp [inputT, accT] at h
  refine ⟨RS_length, RS_convergent, RS_lift_convergent, enCode cU,
    fun e => ⟨inputT_NF e, hacc, hne e, fun h => hne e (NF_eqvGen RS_criterion (inputT_NF e) hacc h)⟩,
    finSep_not_computable⟩

end

end Mettapedia.UniversalAlgebra.FiniteSeparation.FixedRewriteSystem
