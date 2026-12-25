module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Unfolding
public import Mettapedia.Logic.SaturatedModels.RegularQuotientModel

/-!
# A finished narrowing search covers every solution

The clause check solves the conditions of a clause modulo a convergent set of rules by narrowing. It may
say "holds" only if the search has finished and every solution is an instance of a returned substitution.
This file proves the second half for the search with its two shortcuts, eliminating a variable and pruning.

`Finished rules names out gs θ T`: the search from the goals `gs` with the substitution `θ` so far is
finished, and everything it returns is in `out`. `T` is the set of tracked variables. The rules are the
steps of the search:

* `select` drops, reorders or turns goals round, `normalize` rewrites the sides of goals;
* `eliminate` removes a goal `x = t` and puts `t` for `x`; a variable stays tracked only if `t` consists of
  constructors and variables or its value does not contain `x`;
* `decompose` and the two clashes treat goals with constructors at both roots, `occurs` a goal `x = t` with
  `x` below constructors in `t`;
* `narrow` returns a most general unifier of the goals, if they have one, and continues with every step at a
  position that is not a variable, with every rule. A step may be dropped if it makes the value of a tracked
  variable reducible.

`Finished.covers`: every closed substitution that solves the goals modulo the rules is, modulo the rules and on
`names`, an instance of a returned one. `ClauseCheck.lean` uses this for whole clauses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout.Narrowing

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.Relation

universe u v

variable {σ : LPSignature.{u, u, v, u}}

/-! ## Convergent rules -/

/-- Terminating and confluent on closed terms, no left side is a variable, and every variable of a right side
occurs in the left side. -/
structure Convergent (rules : Set (Equation σ)) : Prop where
  acc : ∀ t : GroundTerm σ, Acc (fun v u => GroundStep rules u v) t
  conf : Confluent (GroundStep rules)
  nonvar : ∀ eq ∈ rules, ∀ x, eq.left ≠ .var x
  vars : ∀ eq ∈ rules, ∀ x ∈ occ eq.right, x ∈ occ eq.left

/-- All values are normal. -/
def Normal (rules : Set (Equation σ)) (g : Grounding σ) : Prop := ∀ x, IsNormal (GroundStep rules) (g x)

variable {rules : Set (Equation σ)}

theorem Convergent.eq_of_normal (hc : Convergent rules) {s t : GroundTerm σ}
    (hs : IsNormal (GroundStep rules) s) (ht : IsNormal (GroundStep rules) t) (h : GroundCongruent rules s t) :
    s = t := by
  by_contra hne
  exact normal_neq_of_confluent hc.conf hs ht hne (Quotient.sound h)

theorem Convergent.exists_normal (hc : Convergent rules) (t : GroundTerm σ) :
    ∃ s, GroundCongruent rules t s ∧ IsNormal (GroundStep rules) s := by
  obtain ⟨s, hs, hn⟩ := exists_normalForm_of_acc (hc.acc t)
  exact ⟨s, GroundSteps.groundCongruent hs, hn⟩

/-! ## Instances -/

theorem ground_subst (g : Grounding σ) (θ : Subst σ) (t : Term σ) :
    g.groundTerm (θ.applyTerm t) = Grounding.groundTerm (fun x => g.groundTerm (θ x)) t := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app f ts ih =>
    simp only [Subst.applyTerm, Grounding.groundTerm]
    congr 1
    funext i
    exact ih i

theorem congr_ground {g g' : Grounding σ} (t : Term σ) (h : ∀ x ∈ occ t, GroundCongruent rules (g x) (g' x)) :
    GroundCongruent rules (g.groundTerm t) (g'.groundTerm t) := by
  induction t with
  | var x => exact h x (by simp [occ])
  | const c => exact .refl _
  | app f ts ih => exact .app f fun i => ih i fun x hx => h x (mem_occ_app i hx)

/-- An instance of a reducible term is reducible. -/
theorem not_normal_of_rewrite {t t' : Term σ} (h : Rewrite rules t t') (g : Grounding σ) :
    ¬ IsNormal (GroundStep rules) (g.groundTerm t) := by
  intro hn
  cases h with
  | rule eq heq θ c =>
    refine hn (g.groundTerm (c.fill (θ.applyTerm eq.right))) ?_
    rw [← groundContext_fill, ← groundContext_fill, ground_subst, ground_subst]
    exact (GroundStep.root heq _).ctx _

/-- The values of the variables of a normal instance are normal. -/
theorem normal_value {g : Grounding σ} (t : Term σ) (h : IsNormal (GroundStep rules) (g.groundTerm t)) :
    ∀ x ∈ occ t, IsNormal (GroundStep rules) (g x) := by
  induction t with
  | var x => intro y hy; simp only [occ, List.mem_singleton] at hy; subst hy; exact h
  | const c => intro y hy; simp [occ] at hy
  | app f ts ih =>
    intro y hy
    simp only [occ, List.mem_flatMap] at hy
    obtain ⟨i, _, hi⟩ := hy
    refine ih i (fun v hv => ?_) y hi
    exact h _ (GroundStep.app_update f (fun j => g.groundTerm (ts j)) i hv)

/-! ## Constructors -/

/-- Constructors over variables: every normal instance of such a term is normal. -/
inductive Stays (rules : Set (Equation σ)) : Term σ → Prop
  | var (x : σ.vars) : Stays rules (.var x)
  | const (c : σ.constants) : IsConstructorConst rules c → Stays rules (.const c)
  | app (f : σ.functionSymbols) (ts : Fin (σ.functionArity f) → Term σ) :
      IsConstructorFunc rules f → (∀ i, Stays rules (ts i)) → Stays rules (.app f ts)

theorem Stays.normal {t : Term σ} (h : Stays rules t) {g : Grounding σ} (hg : Normal rules g) :
    IsNormal (GroundStep rules) (g.groundTerm t) := by
  induction h with
  | var x => exact hg x
  | const c hc => exact constructor_const_isNormal hc
  | app f ts hf _ ih => exact constructor_app_isNormal hf ih

/-- `x` occurs in the term below constructors only. -/
inductive Rigid (rules : Set (Equation σ)) (x : σ.vars) : Term σ → Prop
  | here : Rigid rules x (.var x)
  | app (f : σ.functionSymbols) (ts : Fin (σ.functionArity f) → Term σ) (i : Fin (σ.functionArity f)) :
      IsConstructorFunc rules f → Rigid rules x (ts i) → Rigid rules x (.app f ts)

/-- The normal form of an instance is at least as large as the value of a variable below constructors, and
larger unless the term is the variable. -/
theorem Rigid.size (hc : Convergent rules) {x : σ.vars} {t : Term σ} (h : Rigid rules x t) {g : Grounding σ}
    (hg : Normal rules g) : ∃ s, GroundCongruent rules (g.groundTerm t) s ∧ IsNormal (GroundStep rules) s ∧
      gsize (g x) ≤ gsize s ∧ (t ≠ .var x → gsize (g x) < gsize s) := by
  classical
  induction h with
  | here => exact ⟨g x, .refl _, hg x, le_rfl, fun h => absurd rfl h⟩
  | app f ts i hf _ ih =>
    obtain ⟨s, hs, hn, hle, _⟩ := ih
    have each : ∀ j, ∃ w, GroundCongruent rules (g.groundTerm (ts j)) w ∧ IsNormal (GroundStep rules) w ∧
        (j = i → gsize (g x) ≤ gsize w) := by
      intro j
      by_cases hj : j = i
      · subst hj
        exact ⟨s, hs, hn, fun _ => hle⟩
      · obtain ⟨w, hw, hwn⟩ := hc.exists_normal (g.groundTerm (ts j))
        exact ⟨w, hw, hwn, fun h => absurd h hj⟩
    choose w hw hwn hwi using each
    have hlt : gsize (g x) < gsize (.app f w) := by
      have h1 : gsize (w i) ≤ ∑ j, gsize (w j) :=
        Finset.single_le_sum (f := fun j => gsize (w j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := hwi i rfl
      simp only [gsize]
      omega
    exact ⟨.app f w, .app f hw, constructor_app_isNormal hf hwn, hlt.le, fun _ => hlt⟩

/-! ## An innermost redex lies at a position of the term -/

/-- If a normal substitution makes a term reducible, some instance of a rule with normal values matches at a
position of the term that is not a variable. -/
theorem exists_redex (hc : Convergent rules) {g : Grounding σ} (hg : Normal rules g) (a : Term σ)
    (h : ¬ IsNormal (GroundStep rules) (g.groundTerm a)) :
    ∃ (c : Context σ) (s : Term σ), a = c.fill s ∧ (∀ x, s ≠ .var x) ∧ ∃ eq ∈ rules, ∃ γ : Grounding σ,
      (∀ z ∈ occ eq.left, IsNormal (GroundStep rules) (γ z)) ∧ g.groundTerm s = γ.groundTerm eq.left := by
  classical
  induction a with
  | var x => exact absurd (hg x) h
  | const k =>
    simp only [IsNormal, not_forall, not_not] at h
    obtain ⟨_, eq, heq, γ, c, hu, _⟩ := h
    cases c with
    | app => simp [GroundCtx.fill, Grounding.groundTerm] at hu
    | hole =>
      simp only [GroundCtx.fill, Grounding.groundTerm] at hu
      refine ⟨.hole, .const k, rfl, (fun x hx => by cases hx), eq, heq, γ, fun z hz => ?_, hu⟩
      cases hl : eq.left with
      | var x => exact absurd hl (hc.nonvar eq heq x)
      | const _ => rw [hl] at hz; simp [occ] at hz
      | app _ _ => rw [hl] at hu; simp [Grounding.groundTerm] at hu
  | app f ts ih =>
    by_cases hall : ∀ i, IsNormal (GroundStep rules) (g.groundTerm (ts i))
    · simp only [IsNormal, not_forall, not_not] at h
      obtain ⟨_, eq, heq, γ, c, hu, _⟩ := h
      cases c with
      | hole =>
        simp only [GroundCtx.fill] at hu
        refine ⟨.hole, .app f ts, rfl, (fun x hx => by cases hx), eq, heq, γ, fun z hz => ?_, hu⟩
        cases hl : eq.left with
        | var x => exact absurd hl (hc.nonvar eq heq x)
        | const _ => rw [hl] at hz; simp [occ] at hz
        | app f' ls =>
          rw [hl] at hu hz
          simp only [Grounding.groundTerm, GroundTerm.app.injEq] at hu
          obtain ⟨hf, he⟩ := hu
          subst hf
          have he := eq_of_heq he
          simp only [occ, List.mem_flatMap] at hz
          obtain ⟨i, _, hi⟩ := hz
          refine normal_value (ls i) ?_ z hi
          rw [← congrFun he i]
          exact hall i
      | app f' args pos inner =>
        simp only [GroundCtx.fill, Grounding.groundTerm, GroundTerm.app.injEq] at hu
        obtain ⟨hf, he⟩ := hu
        subst hf
        have hp := congrFun (eq_of_heq he) pos
        simp only [Function.update_self] at hp
        exact absurd (hall pos) fun hn => hn _ (by rw [hp]; exact (GroundStep.root heq γ).ctx inner)
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨c, s, hs, hv, rest⟩ := ih i hi
      refine ⟨.app f ts i c, s, ?_, hv, rest⟩
      simp only [Context.fill, ← hs, Function.update_eq_self]

/-! ## The search -/

/-- Goals: pairs of terms to be made equal. -/
abbrev Goals (σ : LPSignature.{u, u, v, u}) := List (Term σ × Term σ)

/-- `g` solves the goals modulo the rules. -/
def Solves (rules : Set (Equation σ)) (g : Grounding σ) (gs : Goals σ) : Prop :=
  ∀ p ∈ gs, GroundCongruent rules (g.groundTerm p.1) (g.groundTerm p.2)

/-- `g` makes the two sides of every goal the same term. -/
def Unifies (g : Grounding σ) (gs : Goals σ) : Prop := ∀ p ∈ gs, g.groundTerm p.1 = g.groundTerm p.2

/-- Every closed unifier of the goals is an instance of `μ`, by itself. -/
def General (μ : Subst σ) (gs : Goals σ) : Prop :=
  ∀ g : Grounding σ, Unifies g gs → ∀ x, g x = g.groundTerm (μ x)

/-- The goals under a substitution. -/
def Goals.subst (θ : Subst σ) (gs : Goals σ) : Goals σ := gs.map fun p => (θ.applyTerm p.1, θ.applyTerm p.2)

/-- A goal with `t` on the given side. -/
def goal (left : Bool) (t other : Term σ) : Term σ × Term σ := if left then (t, other) else (other, t)

/-- A narrowing step: a side of a goal, a position in it that is not a variable, and a rule. -/
structure Step (rules : Set (Equation σ)) (gs : Goals σ) where
  pre : Goals σ
  post : Goals σ
  left : Bool
  other : Term σ
  ctx : Context σ
  sub : Term σ
  eq : Equation σ
  mem : eq ∈ rules
  nonvar : ∀ x, sub ≠ .var x
  split : gs = pre ++ goal left (ctx.fill sub) other :: post

/-- Rename variables. -/
def rename (r : σ.vars → σ.vars) (t : Term σ) : Term σ := Subst.applyTerm (fun x => .var (r x)) t

/-- The goals after a step with the renaming `r` of the rule and the unifier `μ`. -/
def Step.next {gs : Goals σ} (st : Step rules gs) (r : σ.vars → σ.vars) (μ : Subst σ) : Goals σ :=
  (st.pre ++ goal st.left (st.ctx.fill (rename r st.eq.right)) st.other :: st.post).subst μ

variable [DecidableEq σ.vars]

/-- The search from these goals is finished and everything it returns is in `out`. -/
inductive Finished (rules : Set (Equation σ)) (names : Set σ.vars) (out : Set (Subst σ)) :
    Goals σ → Subst σ → Set σ.vars → Prop
  | done {θ : Subst σ} {T : Set σ.vars} (h : θ ∈ out) : Finished rules names out [] θ T
  | select {gs gs' : Goals σ} {θ : Subst σ} {T : Set σ.vars} (h : ∀ p ∈ gs', p ∈ gs ∨ (p.2, p.1) ∈ gs)
      (rest : Finished rules names out gs' θ T) : Finished rules names out gs θ T
  | normalize {gs gs' : Goals σ} {θ : Subst σ} {T : Set σ.vars}
      (h : ∀ p ∈ gs', ∃ q ∈ gs, Rewrites rules q.1 p.1 ∧ Rewrites rules q.2 p.2)
      (rest : Finished rules names out gs' θ T) : Finished rules names out gs θ T
  | eliminate {x : σ.vars} {t : Term σ} {gs : Goals σ} {θ : Subst σ} {T T' : Set σ.vars}
      (h : ∀ y ∈ T', y ∈ T ∧ (Stays rules t ∨ x ∉ occ (θ y)))
      (rest : Finished rules names out (gs.subst (Subst.single x t)) ((Subst.single x t).comp θ) T') :
      Finished rules names out ((.var x, t) :: gs) θ T
  | decompose {f : σ.functionSymbols} {as bs : Fin (σ.functionArity f) → Term σ} {gs : Goals σ} {θ : Subst σ}
      {T : Set σ.vars} (hf : IsConstructorFunc rules f)
      (rest : Finished rules names out ((List.finRange _).map (fun i => (as i, bs i)) ++ gs) θ T) :
      Finished rules names out ((.app f as, .app f bs) :: gs) θ T
  | clash {f g : σ.functionSymbols} {as : Fin (σ.functionArity f) → Term σ}
      {bs : Fin (σ.functionArity g) → Term σ} {gs : Goals σ} {θ : Subst σ} {T : Set σ.vars}
      (hf : IsConstructorFunc rules f) (hg : IsConstructorFunc rules g) (hne : f ≠ g) :
      Finished rules names out ((.app f as, .app g bs) :: gs) θ T
  | clashConst {c d : σ.constants} {gs : Goals σ} {θ : Subst σ} {T : Set σ.vars}
      (hc : IsConstructorConst rules c) (hd : IsConstructorConst rules d) (hne : c ≠ d) :
      Finished rules names out ((.const c, .const d) :: gs) θ T
  | clashMixed {f : σ.functionSymbols} {as : Fin (σ.functionArity f) → Term σ} {c : σ.constants} {gs : Goals σ}
      {θ : Subst σ} {T : Set σ.vars} (hf : IsConstructorFunc rules f) (hc : IsConstructorConst rules c) :
      Finished rules names out ((.app f as, .const c) :: gs) θ T
  | occurs {x : σ.vars} {t : Term σ} {gs : Goals σ} {θ : Subst σ} {T : Set σ.vars} (h : Rigid rules x t)
      (hne : t ≠ .var x) : Finished rules names out ((.var x, t) :: gs) θ T
  | narrow {gs : Goals σ} {θ : Subst σ} {T : Set σ.vars} (ν : Subst σ) (r : Step rules gs → σ.vars → σ.vars)
      (μ : Step rules gs → Subst σ)
      (unifier : (∃ g, Unifies g gs) → General ν gs ∧ ν.comp θ ∈ out)
      (fresh : ∀ st, ∀ z ∈ occ st.eq.left, (∀ p ∈ gs, r st z ∉ occ p.1 ∧ r st z ∉ occ p.2) ∧
        ∀ x ∈ names, r st z ∉ occ (θ x))
      (inj : ∀ st, ∀ y ∈ occ st.eq.left, ∀ z ∈ occ st.eq.left, r st y = r st z → y = z)
      (general : ∀ st, (∃ g, Unifies g [(st.sub, rename (r st) st.eq.left)]) →
        General (μ st) [(st.sub, rename (r st) st.eq.left)])
      (rest : ∀ st, (∃ g, Unifies g [(st.sub, rename (r st) st.eq.left)]) →
        (∀ x ∈ T, ∀ t', ¬ Rewrite rules ((μ st).applyTerm (θ x)) t') →
        Finished rules names out (st.next (r st) (μ st)) ((μ st).comp θ) T) :
      Finished rules names out gs θ T

/-! ## Every solution is covered -/

omit [DecidableEq σ.vars] in
theorem Solves.subst {g : Grounding σ} {θ : Subst σ} {gs : Goals σ}
    (h : Solves rules (fun x => g.groundTerm (θ x)) gs) : Solves rules g (gs.subst θ) := by
  intro p hp
  simp only [Goals.subst, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simp only [ground_subst]
  exact h q hq

omit [DecidableEq σ.vars] in
theorem Solves.congr {g g' : Grounding σ} {gs : Goals σ} (h : Solves rules g gs)
    (hgg : ∀ x, GroundCongruent rules (g x) (g' x)) : Solves rules g' gs := by
  intro p hp
  exact ((congr_ground p.1 fun x _ => hgg x).symm.trans (h p hp)).trans (congr_ground p.2 fun x _ => hgg x)

omit [DecidableEq σ.vars] in
theorem ground_rename (g : Grounding σ) (r : σ.vars → σ.vars) (t : Term σ) :
    g.groundTerm (rename r t) = Grounding.groundTerm (fun x => g (r x)) t := ground_subst g _ t

/-- From any point of the search: a normal closed substitution `ρ` that solves the goals and continues `s` is
covered by a returned substitution. -/
theorem Finished.covers_from (hc : Convergent rules) {names : Set σ.vars} {out : Set (Subst σ)} {gs : Goals σ}
    {θ : Subst σ} {T : Set σ.vars} (h : Finished rules names out gs θ T) {s : Grounding σ} (hs : Normal rules s) :
    T ⊆ names → ∀ ρ : Grounding σ, Normal rules ρ → Solves rules ρ gs →
      (∀ x ∈ names, GroundCongruent rules (ρ.groundTerm (θ x)) (s x)) → (∀ x ∈ T, ρ.groundTerm (θ x) = s x) →
      ∃ θ' ∈ out, ∃ ρ' : Grounding σ, Normal rules ρ' ∧
        ∀ x ∈ names, GroundCongruent rules (ρ'.groundTerm (θ' x)) (s x) := by
  induction h with
  | done h => exact fun _ ρ hρ _ hθ _ => ⟨_, h, ρ, hρ, hθ⟩
  | select h _ ih =>
    refine fun hT ρ hρ hsol hθ htr => ih hT ρ hρ (fun p hp => ?_) hθ htr
    rcases h p hp with h | h
    · exact hsol p h
    · exact (hsol _ h).symm
  | normalize h _ ih =>
    refine fun hT ρ hρ hsol hθ htr => ih hT ρ hρ (fun p hp => ?_) hθ htr
    obtain ⟨q, hq, h1, h2⟩ := h p hp
    exact ((h1.groundCongruent ρ).symm.trans (hsol q hq)).trans (h2.groundCongruent ρ)
  | @eliminate x t gs θ T T' h _ ih =>
    intro hT ρ hρ hsol hθ htr
    have hx : GroundCongruent rules (ρ x) (ρ.groundTerm t) := hsol _ (List.mem_cons_self ..)
    have hval : ∀ y, GroundCongruent rules (ρ y) (ρ.groundTerm (Subst.single x t y)) := by
      intro y
      by_cases hy : y = x
      · subst hy; rw [Subst.single_eq]; exact hx
      · rw [Subst.single_ne t hy]; exact .refl _
    have hstep : ∀ y, ρ.groundTerm (((Subst.single x t).comp θ) y) =
        Grounding.groundTerm (fun z => ρ.groundTerm (Subst.single x t z)) (θ y) := fun y => ground_subst ρ _ _
    refine ih (fun y hy => hT (h y hy).1) ρ hρ (Solves.subst ?_) (fun y hy => ?_) (fun y hy => ?_)
    · exact Solves.congr (fun p hp => hsol p (List.mem_cons_of_mem _ hp)) hval
    · rw [hstep]
      exact (congr_ground (θ y) fun z _ => hval z).symm.trans (hθ y hy)
    · rw [hstep, ← htr y (h y hy).1]
      refine groundTerm_congr (θ y) fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx
        rcases (h y hy).2 with hst | hno
        · rw [Subst.single_eq]
          exact (hc.eq_of_normal (hρ z) (hst.normal hρ) hx).symm
        · exact absurd hz hno
      · rw [Subst.single_ne t hzx]; rfl
  | @decompose f as bs gs θ T hf _ ih =>
    intro hT ρ hρ hsol hθ htr
    refine ih hT ρ hρ (fun p hp => ?_) hθ htr
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_map] at hp
      obtain ⟨i, _, rfl⟩ := hp
      exact constructor_app_injective hc.acc hc.conf hf (hsol _ (List.mem_cons_self ..)) i
    · exact hsol p (List.mem_cons_of_mem _ hp)
  | clash hf hg hne =>
    intro _ ρ _ hsol _ _
    exact absurd (hsol _ (List.mem_cons_self ..)) (constructor_app_disjoint hc.acc hc.conf hf hg hne _ _)
  | clashConst h1 h2 hne =>
    intro _ ρ _ hsol _ _
    exact absurd (hsol _ (List.mem_cons_self ..)) (constructor_const_disjoint hc.conf h1 h2 hne)
  | clashMixed hf h2 =>
    intro _ ρ _ hsol _ _
    exact absurd (hsol _ (List.mem_cons_self ..)) (constructor_app_const_disjoint hc.acc hc.conf hf h2 _)
  | @occurs x t gs θ T h hne =>
    intro _ ρ hρ hsol _ _
    obtain ⟨w, hw, hwn, _, hlt⟩ := h.size hc hρ
    have hx : GroundCongruent rules (ρ x) (ρ.groundTerm t) := hsol _ (List.mem_cons_self ..)
    have e := hc.eq_of_normal (hρ x) hwn (hx.trans hw)
    have := hlt hne
    rw [← e] at this
    exact absurd this (lt_irrefl _)
  | @narrow gs θ T ν r μ unifier fresh inj general _ ih =>
    intro hT ρ hρ hsol hθ htr
    by_cases huni : Unifies ρ gs
    · -- the goals are unified as they stand
      obtain ⟨hgen, hout⟩ := unifier ⟨ρ, huni⟩
      refine ⟨_, hout, ρ, hρ, fun x hx => ?_⟩
      have e : ρ.groundTerm ((ν.comp θ) x) = ρ.groundTerm (θ x) :=
        (ground_subst ρ ν (θ x)).trans (groundTerm_congr (θ x) fun z _ => (hgen ρ huni z).symm)
      rw [e]
      exact hθ x hx
    · -- some side is reducible; its innermost redex gives a step
      simp only [Unifies, not_forall] at huni
      obtain ⟨p, hp, hpne⟩ := huni
      have hside : ∃ (left : Bool) (a other : Term σ), p = goal left a other ∧
          ¬ IsNormal (GroundStep rules) (ρ.groundTerm a) := by
        by_cases h1 : IsNormal (GroundStep rules) (ρ.groundTerm p.1)
        · refine ⟨false, p.2, p.1, rfl, fun h2 => hpne (hc.eq_of_normal h1 h2 (hsol p hp))⟩
        · exact ⟨true, p.1, p.2, rfl, h1⟩
      obtain ⟨left, a, other, rfl, hred⟩ := hside
      obtain ⟨c, w, rfl, hv, eq, heq, γ, hγ, hmatch⟩ := exists_redex hc hρ a hred
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hp
      let st : Step rules gs := ⟨pre, post, left, other, c, w, eq, heq, hv, hsplit⟩
      -- the common instance of the goals and of the renamed rule
      classical
      let δ : Grounding σ := fun z => if hz : ∃ y ∈ occ eq.left, r st y = z then γ hz.choose else ρ z
      have hδr : ∀ y ∈ occ eq.left, δ (r st y) = γ y := by
        intro y hy
        have hz : ∃ y' ∈ occ eq.left, r st y' = r st y := ⟨y, hy, rfl⟩
        have e : hz.choose = y := inj st _ hz.choose_spec.1 _ hy hz.choose_spec.2
        simp only [δ, hz, ↓reduceDIte, e]
      have hδρ : ∀ z, (∀ y ∈ occ eq.left, r st y ≠ z) → δ z = ρ z := by
        intro z hz
        have : ¬ ∃ y ∈ occ eq.left, r st y = z := fun ⟨y, hy, e⟩ => hz y hy e
        simp only [δ, this, ↓reduceDIte]
      have hδn : Normal rules δ := by
        intro z
        by_cases hz : ∃ y ∈ occ eq.left, r st y = z
        · simp only [δ, hz, ↓reduceDIte]
          exact hγ _ hz.choose_spec.1
        · simp only [δ, hz, ↓reduceDIte]
          exact hρ z
      -- on the goals and on the values of `names` nothing has changed
      have hδgoal : ∀ q ∈ gs, δ.groundTerm q.1 = ρ.groundTerm q.1 ∧ δ.groundTerm q.2 = ρ.groundTerm q.2 := by
        intro q hq
        constructor
        · exact groundTerm_congr q.1 fun z hz => hδρ z fun y hy e => ((fresh st y hy).1 q hq).1 (e ▸ hz)
        · exact groundTerm_congr q.2 fun z hz => hδρ z fun y hy e => ((fresh st y hy).1 q hq).2 (e ▸ hz)
      have hδθ : ∀ x ∈ names, δ.groundTerm (θ x) = ρ.groundTerm (θ x) := fun x hx =>
        groundTerm_congr (θ x) fun z hz => hδρ z fun y hy e => (fresh st y hy).2 x hx (e ▸ hz)
      have hocc : ∀ (c : Context σ) (t : Term σ), ∀ z ∈ occ t, z ∈ occ (c.fill t) := by
        intro c t z hz
        induction c with
        | hole => exact hz
        | app f args pos inner ih =>
          refine mem_occ_app (ts := Function.update args pos (inner.fill t)) pos ?_
          rw [Function.update_self]
          exact ih
      have hδw : δ.groundTerm w = ρ.groundTerm w := by
        refine groundTerm_congr w fun z hz => hδρ z fun y hy e => ?_
        have hf := (fresh st y hy).1 _ hp
        have hz' : z ∈ occ (c.fill w) := hocc c w z hz
        cases left with
        | true => exact hf.1 (e ▸ hz')
        | false => exact hf.2 (e ▸ hz')
      have hδl : δ.groundTerm (rename (r st) eq.left) = γ.groundTerm eq.left :=
        (ground_rename δ (r st) eq.left).trans (groundTerm_congr eq.left hδr)
      have hδright : δ.groundTerm (rename (r st) eq.right) = γ.groundTerm eq.right :=
        (ground_rename δ (r st) eq.right).trans
          (groundTerm_congr eq.right fun y hy => hδr y (hc.vars eq heq y hy))
      have hunif : Unifies δ [(st.sub, rename (r st) st.eq.left)] := by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact hδw.trans (hmatch.trans hδl.symm)
      have hμ : ∀ x, δ x = δ.groundTerm (μ st x) := general st ⟨δ, hunif⟩ δ hunif
      have hμt : ∀ t : Term σ, δ.groundTerm ((μ st).applyTerm t) = δ.groundTerm t := fun t =>
        (ground_subst δ _ t).trans (groundTerm_congr t fun z _ => (hμ z).symm)
      -- the rewritten side is equal to the old one modulo the rules
      have hcl : ∀ (c : Context σ), GroundCongruent rules (δ.groundTerm (c.fill (rename (r st) eq.right)))
          (δ.groundTerm (c.fill w)) := by
        intro c
        rw [← groundContext_fill, ← groundContext_fill, hδright]
        have e : δ.groundTerm w = γ.groundTerm eq.left := hδw.trans hmatch
        rw [e]
        exact ((GroundStep.root heq γ).ctx _).groundCongruent.symm
      refine ih st ⟨δ, hunif⟩ ?_ hT δ hδn ?_ (fun x hx => ?_) (fun x hx => ?_)
      · -- the step is not dropped
        intro x hx t' hrw
        refine not_normal_of_rewrite hrw δ ?_
        rw [hμt, hδθ x (hT hx), htr x hx]
        exact hs x
      · -- the new goals are solved
        refine Solves.subst (Solves.congr (g := δ) ?_ fun x => by rw [← hμ x]; exact .refl _)
        intro q hq
        have old : ∀ q ∈ gs, GroundCongruent rules (δ.groundTerm q.1) (δ.groundTerm q.2) := by
          intro q hq
          rw [(hδgoal q hq).1, (hδgoal q hq).2]
          exact hsol q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact old q (by rw [hsplit]; exact List.mem_append_left _ hq)
        · rcases List.mem_cons.mp hq with rfl | hq
          · have h0 := old _ hp
            cases left with
            | true => exact (hcl c).trans h0
            | false => exact GroundCongruent.trans h0 (hcl c).symm
          · exact old q (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      · change GroundCongruent rules (δ.groundTerm ((μ st).applyTerm (θ x))) (s x)
        rw [hμt, hδθ x hx]
        exact hθ x hx
      · change δ.groundTerm ((μ st).applyTerm (θ x)) = s x
        rw [hμt, hδθ x (hT hx)]
        exact htr x hx

/-- Every closed substitution with the property `C` is an instance of a member of `out` on `names`, modulo the
rules and by a normal substitution. -/
def Covers (rules : Set (Equation σ)) (names : Set σ.vars) (out : Set (Subst σ)) (C : Grounding σ → Prop) : Prop :=
  ∀ s, C s → ∃ θ ∈ out, ∃ ρ : Grounding σ, Normal rules ρ ∧ ∀ x ∈ names, GroundCongruent rules (ρ.groundTerm (θ x)) (s x)

/-- **A finished search covers every solution of its goals.** -/
theorem Finished.covers (hc : Convergent rules) {names : Set σ.vars} {out : Set (Subst σ)} {goals : Goals σ}
    (h : Finished rules names out goals (Subst.id σ) names) :
    Covers rules names out (fun g => Solves rules g goals) := by
  intro s hsol
  choose n hn hnn using fun x => hc.exists_normal (s x)
  obtain ⟨θ, hθ, ρ, hρ, hx⟩ := h.covers_from hc (s := n) hnn subset_rfl n hnn (Solves.congr hsol hn)
    (fun _ _ => .refl _) fun _ _ => rfl
  exact ⟨θ, hθ, ρ, hρ, fun x hxn => (hx x hxn).trans (hn x).symm⟩

end Mettapedia.Logic.SaturatedModels.SaturationReadout.Narrowing
