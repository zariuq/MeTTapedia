module

/-!
# Family-indexed scoped hypothetical contexts and memo-key soundness

This module specifies the calculus constructs `(with (F k v) P)` and
`(reset (F ...) P)` for hypothetical judgments whose local assumptions are
stratified by judgment family (`Fam`).

Motivation: a single flat ambient assumption list (`Γ`) cannot directly express
kernels that reset a subset of assumption families while preserving another —
for example, Megalodon's protected fragment clears term-variable (`G`) and
proof-hypothesis (`H`) assumptions inside `TypeLam`/`TypeApp`/`PfTypeLam` while
keeping type-variable (`D`) assumptions in scope.  Family-indexed contexts model
this cleanly with zero per-language lookup rules (`in-ctx`, `lookup`).

## Main definitions and theorems

* `FamCtx Fam Key Val`: finite list of family-tagged assumptions `(f, k, v)`,
  with `withAssump`, `resetFams`, `sliceFams`, `lookup`, and `keyFresh`.
* `ScopedDerivable T inj Γ j`: inductive derivability under `(with ...)` and
  `(reset ...)` premises.
* `ScopedDerivable.weaken`: monotonicity under family-wise context inclusion,
  preserved across both `withAssump` and `reset`.
* `ScopedDerivable.cut_stratified` & `ScopedDerivable.cut_closed`:
  hypothetical cut under `reset` — holds whenever the substituted derivation
  uses no family cleared by an inner `reset` that keeps `f` alive.
* `ScopedDerivable.to_slice`: strengthening / restriction to reachable families.
* `resetFams_disjoint_mem` & `resetFams_cleared_not_mem`: exact selective
  clearing (`D` stays visible while `G` and `H` vanish).
* `memo_slice_sound`: a memo entry keyed by `(sliceFams keep Γ, j)` replays
  soundly in any context `Γ'` whose `keep`-slice extends `sliceFams keep Γ`.
* `Controls`: positive and negative controls for Megalodon's `D / G / H`
  fragment, sibling scope isolation, unkeyed-memo unsoundness, and
  unstratified cut failure across `reset`.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.LogicalFramework.ScopedContext

set_option autoImplicit false

/-! ## 1. Family-indexed finite contexts -/

/-- A finite family-indexed assumption context. -/
abbrev FamCtx (Fam Key Val : Type) := List (Fam × Key × Val)

/-- Extend `Γ` with one assumption `(f, k, v)` in family `f`. -/
def withAssump {Fam Key Val : Type} (f : Fam) (k : Key) (v : Val)
    (Γ : FamCtx Fam Key Val) : FamCtx Fam Key Val :=
  (f, k, v) :: Γ

/-- Clear every assumption whose family lies in `fs`, keeping all other families intact. -/
def resetFams {Fam Key Val : Type} [DecidableEq Fam]
    (fs : List Fam) (Γ : FamCtx Fam Key Val) : FamCtx Fam Key Val :=
  Γ.filter (fun e => !(decide (e.1 ∈ fs)))

/-- Restrict `Γ` to assumptions whose family lies in `keep`. -/
def sliceFams {Fam Key Val : Type} [DecidableEq Fam]
    (keep : List Fam) (Γ : FamCtx Fam Key Val) : FamCtx Fam Key Val :=
  Γ.filter (fun e => decide (e.1 ∈ keep))

/-- Nearest binding of `k` in family `f`. -/
def lookup {Fam Key Val : Type} [DecidableEq Fam] [DecidableEq Key]
    (f : Fam) (k : Key) : FamCtx Fam Key Val → Option Val
  | [] => none
  | (f', k', v) :: rest =>
      if f' = f ∧ k' = k then some v else lookup f k rest

/-- Key `k` has no assumption in family `f` inside `Γ`. -/
def keyFresh {Fam Key Val : Type} (f : Fam) (k : Key) (Γ : FamCtx Fam Key Val) : Prop :=
  ∀ v, (f, k, v) ∉ Γ

/-- Pointwise context inclusion. -/
def subCtx {Fam Key Val : Type} (Γ Δ : FamCtx Fam Key Val) : Prop :=
  ∀ e, e ∈ Γ → e ∈ Δ

theorem subCtx_refl {Fam Key Val : Type} (Γ : FamCtx Fam Key Val) : subCtx Γ Γ :=
  fun _ h => h

theorem subCtx_trans {Fam Key Val : Type} {Γ Δ Ξ : FamCtx Fam Key Val}
    (h1 : subCtx Γ Δ) (h2 : subCtx Δ Ξ) : subCtx Γ Ξ :=
  fun e he => h2 e (h1 e he)

theorem subCtx_cons {Fam Key Val : Type} {Γ Δ : FamCtx Fam Key Val}
    (e : Fam × Key × Val) (h : subCtx Γ Δ) : subCtx (e :: Γ) (e :: Δ) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | htl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h x htl)

theorem mem_resetFams_iff {Fam Key Val : Type} [DecidableEq Fam]
    (fs : List Fam) (Γ : FamCtx Fam Key Val) (e : Fam × Key × Val) :
    e ∈ resetFams fs Γ ↔ e ∈ Γ ∧ e.1 ∉ fs := by
  simp [resetFams]

theorem resetFams_disjoint_mem {Fam Key Val : Type} [DecidableEq Fam]
    {fs : List Fam} {Γ : FamCtx Fam Key Val}
    {f : Fam} {k : Key} {v : Val} (hnot : f ∉ fs) :
    (f, k, v) ∈ resetFams fs Γ ↔ (f, k, v) ∈ Γ := by
  simp [resetFams, hnot]

theorem resetFams_cleared_not_mem {Fam Key Val : Type} [DecidableEq Fam]
    {fs : List Fam} {Γ : FamCtx Fam Key Val}
    {f : Fam} {k : Key} {v : Val} (hin : f ∈ fs) :
    (f, k, v) ∉ resetFams fs Γ := by
  simp [resetFams, hin]

theorem subCtx_resetFams {Fam Key Val : Type} [DecidableEq Fam]
    (fs : List Fam) {Γ Δ : FamCtx Fam Key Val}
    (h : subCtx Γ Δ) : subCtx (resetFams fs Γ) (resetFams fs Δ) := by
  intro e he
  rw [mem_resetFams_iff] at he ⊢
  exact ⟨h e he.1, he.2⟩

theorem resetFams_withAssump_of_mem {Fam Key Val : Type} [DecidableEq Fam]
    {fs : List Fam} {f : Fam} {k : Key} {v : Val}
    {Γ : FamCtx Fam Key Val} (hin : f ∈ fs) :
    resetFams fs (withAssump f k v Γ) = resetFams fs Γ := by
  simp [resetFams, withAssump, hin]

theorem resetFams_withAssump_of_not_mem {Fam Key Val : Type} [DecidableEq Fam]
    {fs : List Fam} {f : Fam} {k : Key} {v : Val}
    {Γ : FamCtx Fam Key Val} (hnot : f ∉ fs) :
    resetFams fs (withAssump f k v Γ) = withAssump f k v (resetFams fs Γ) := by
  simp [resetFams, withAssump, hnot]

theorem mem_sliceFams_iff {Fam Key Val : Type} [DecidableEq Fam]
    (keep : List Fam) (Γ : FamCtx Fam Key Val) (e : Fam × Key × Val) :
    e ∈ sliceFams keep Γ ↔ e ∈ Γ ∧ e.1 ∈ keep := by
  simp [sliceFams]

theorem sliceFams_sub {Fam Key Val : Type} [DecidableEq Fam]
    (keep : List Fam) (Γ : FamCtx Fam Key Val) :
    subCtx (sliceFams keep Γ) Γ :=
  fun e he => (mem_sliceFams_iff keep Γ e).mp he |>.1

theorem lookup_some_mem {Fam Key Val : Type} [DecidableEq Fam] [DecidableEq Key]
    {f : Fam} {k : Key} {v : Val} {Γ : FamCtx Fam Key Val}
    (h : lookup f k Γ = some v) : (f, k, v) ∈ Γ := by
  induction Γ with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨f', k', v'⟩
      simp only [lookup] at h
      split at h
      · next hfk =>
          cases h; rcases hfk with ⟨rfl, rfl⟩
          exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- Fresh keys inserted into `Γ` have a unique assumption in `Γ`. -/
theorem assumption_of_fresh_key {Fam Key Val : Type}
    {f : Fam} {k : Key} {v w : Val} {Γ : FamCtx Fam Key Val}
    (hfresh : keyFresh f k Γ) (hmem : (f, k, w) ∈ withAssump f k v Γ) :
    w = v := by
  rcases List.mem_cons.mp hmem with heq | htl
  · cases heq; rfl
  · exact absurd htl (hfresh w)

/-! ## 2. Scoped premises, rules, and inductive derivability -/

/-- A premise of a rule in the family-indexed hypothetical calculus. -/
inductive ScopedPremise (Fam Key Val J : Type) where
  /-- Plain premise call evaluated in the active context. -/
  | req (j : J)
  /-- `(with (f k v) p)`: extend family `f` for the duration of `p` only. -/
  | withAssump (f : Fam) (k : Key) (v : Val) (p : ScopedPremise Fam Key Val J)
  /-- `(reset fs p)`: clear all families in `fs` for the duration of `p` only. -/
  | reset (fs : List Fam) (p : ScopedPremise Fam Key Val J)
  deriving DecidableEq, Repr

/-- Ground rule instance with scoped premises and one conclusion. -/
structure ScopedRule (Fam Key Val J : Type) where
  prems : List (ScopedPremise Fam Key Val J)
  concl : J
  deriving DecidableEq, Repr

mutual

/-- Derivability in a family-indexed context under rules `T`.
    `inj f k v` maps a context entry `(f, k, v)` to its object judgment. -/
inductive ScopedDerivable {Fam Key Val J : Type} [DecidableEq Fam]
    (T : List (ScopedRule Fam Key Val J)) (inj : Fam → Key → Val → J) :
    FamCtx Fam Key Val → J → Prop where
  | assumption {Γ f k v} (h : (f, k, v) ∈ Γ) :
      ScopedDerivable T inj Γ (inj f k v)
  | rule {Γ r} (hr : r ∈ T)
      (hp : ∀ p ∈ r.prems, ScopedPremDerivable T inj Γ p) :
      ScopedDerivable T inj Γ r.concl

/-- Premise derivability mirroring `(with ...)` and `(reset ...)`. -/
inductive ScopedPremDerivable {Fam Key Val J : Type} [DecidableEq Fam]
    (T : List (ScopedRule Fam Key Val J)) (inj : Fam → Key → Val → J) :
    FamCtx Fam Key Val → ScopedPremise Fam Key Val J → Prop where
  | req {Γ j} (h : ScopedDerivable T inj Γ j) :
      ScopedPremDerivable T inj Γ (.req j)
  | withAssump {Γ f k v p} (h : ScopedPremDerivable T inj (withAssump f k v Γ) p) :
      ScopedPremDerivable T inj Γ (.withAssump f k v p)
  | reset {Γ fs p} (h : ScopedPremDerivable T inj (resetFams fs Γ) p) :
      ScopedPremDerivable T inj Γ (.reset fs p)

end

/-! ## 3. Structural metatheory: inversion, weakening, stratified cut, strengthening -/

section Metatheory

variable {Fam Key Val J : Type} [DecidableEq Fam]

/-- Inversion: a derivable judgment is either an assumption in `Γ` or concludes a rule of `T`. -/
theorem ScopedDerivable.ends_with
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {Γ : FamCtx Fam Key Val} {j : J}
    (h : ScopedDerivable T inj Γ j) :
    (∃ f k v, (f, k, v) ∈ Γ ∧ inj f k v = j) ∨
      ∃ r ∈ T, r.concl = j ∧ ∀ p ∈ r.prems, ScopedPremDerivable T inj Γ p := by
  cases h with
  | assumption hm => exact Or.inl ⟨_, _, _, hm, rfl⟩
  | rule hr hp => exact Or.inr ⟨_, hr, rfl, hp⟩

mutual

/-- **Weakening.** Enlarging any family preserves derivability across `withAssump` and `reset`. -/
theorem ScopedDerivable.weaken
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {Γ Δ : FamCtx Fam Key Val} {j : J}
    (h : ScopedDerivable T inj Γ j) (hsub : subCtx Γ Δ) :
    ScopedDerivable T inj Δ j :=
  match h with
  | .assumption hm => .assumption (hsub _ hm)
  | .rule hr hp => .rule hr (fun p hpm => (hp p hpm).weaken hsub)

/-- Weakening for scoped premises. -/
theorem ScopedPremDerivable.weaken
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {Γ Δ : FamCtx Fam Key Val} {p : ScopedPremise Fam Key Val J}
    (h : ScopedPremDerivable T inj Γ p) (hsub : subCtx Γ Δ) :
    ScopedPremDerivable T inj Δ p :=
  match h with
  | .req hj => .req (hj.weaken hsub)
  | .withAssump hp => .withAssump (hp.weaken (subCtx_cons _ hsub))
  | .reset hp => .reset (hp.weaken (subCtx_resetFams _ hsub))

end

/-- A premise respects stratification for cutting family `f` whose derivation rests on `support`:
    whenever a `reset fs` keeps `f` alive (`f ∉ fs`), it leaves every family in `support` alive. -/
def PremStratified (f : Fam) (support : List Fam) : ScopedPremise Fam Key Val J → Prop
  | .req _ => True
  | .withAssump _ _ _ p => PremStratified f support p
  | .reset fs p => (f ∈ fs ∨ ∀ g ∈ support, g ∉ fs) ∧ PremStratified f support p

mutual

private theorem cut_strat_aux
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {f : Fam} {k : Key} {v : Val} {support : List Fam}
    (hstrat : ∀ r ∈ T, ∀ p ∈ r.prems, PremStratified f support p)
    {Γ : FamCtx Fam Key Val}
    (hsupp : ∀ e ∈ Γ, e.1 ∈ support)
    (ha : ScopedDerivable T inj Γ (inj f k v))
    {Ξ Δ : FamCtx Fam Key Val} {u : J}
    (hd : ScopedDerivable T inj Ξ u)
    (hΓΔ : subCtx Γ Δ)
    (hsub : subCtx Ξ (withAssump f k v Δ)) :
    ScopedDerivable T inj Δ u :=
  match hd with
  | .assumption hm => by
      rcases List.mem_cons.mp (hsub _ hm) with heq | htl
      · cases heq; exact ha.weaken hΓΔ
      · exact .assumption htl
  | .rule hr hp =>
      .rule hr (fun p hpm =>
        cut_strat_prem_aux hstrat hsupp ha (hp p hpm) (hstrat _ hr p hpm) hΓΔ hsub)

private theorem cut_strat_prem_aux
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {f : Fam} {k : Key} {v : Val} {support : List Fam}
    (hstrat : ∀ r ∈ T, ∀ p ∈ r.prems, PremStratified f support p)
    {Γ : FamCtx Fam Key Val}
    (hsupp : ∀ e ∈ Γ, e.1 ∈ support)
    (ha : ScopedDerivable T inj Γ (inj f k v))
    {Ξ Δ : FamCtx Fam Key Val} {p : ScopedPremise Fam Key Val J}
    (hd : ScopedPremDerivable T inj Ξ p)
    (hps : PremStratified f support p)
    (hΓΔ : subCtx Γ Δ)
    (hsub : subCtx Ξ (withAssump f k v Δ)) :
    ScopedPremDerivable T inj Δ p :=
  match p, hd, hps with
  | .req _, .req hu, _ =>
      .req (cut_strat_aux hstrat hsupp ha hu hΓΔ hsub)
  | .withAssump _ _ _ _, .withAssump hq, hps' =>
      .withAssump (cut_strat_prem_aux hstrat hsupp ha hq hps'
        (fun e he => List.mem_cons_of_mem _ (hΓΔ e he))
        (fun e he => by
          rcases List.mem_cons.mp he with rfl | htl
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp (hsub e htl) with rfl | htl'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl')))
  | .reset fs _, .reset hq, ⟨hf_or, hps'⟩ =>
      .reset (match hf_or with
        | .inl hfin =>
            hq.weaken fun e he => by
              rw [mem_resetFams_iff] at he ⊢
              rcases List.mem_cons.mp (hsub e he.1) with rfl | htl
              · exact absurd hfin he.2
              · exact ⟨htl, he.2⟩
        | .inr hdisj =>
            cut_strat_prem_aux hstrat hsupp ha hq hps'
              (fun e he => (mem_resetFams_iff fs Δ e).mpr ⟨hΓΔ e he, hdisj e.1 (hsupp e he)⟩)
              (fun e he => by
                rw [mem_resetFams_iff] at he
                rcases List.mem_cons.mp (hsub e he.1) with rfl | htl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ ((mem_resetFams_iff fs Δ e).mpr ⟨htl, he.2⟩)))

end

/-- **Stratified cut.** An assumption `(f, k, v)` derivable from families in `support`
    can be eliminated whenever no `reset` clears a family in `support` while keeping `f` alive.
    (See `control_unstratified_cut_fails` showing why this side condition is tight.) -/
theorem ScopedDerivable.cut_stratified
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {f : Fam} {k : Key} {v : Val} {support : List Fam}
    (hstrat : ∀ r ∈ T, ∀ p ∈ r.prems, PremStratified f support p)
    {Γ : FamCtx Fam Key Val}
    (hsupp : ∀ e ∈ Γ, e.1 ∈ support)
    (ha : ScopedDerivable T inj Γ (inj f k v))
    {j : J} (hd : ScopedDerivable T inj (withAssump f k v Γ) j) :
    ScopedDerivable T inj Γ j :=
  cut_strat_aux hstrat hsupp ha hd (subCtx_refl Γ) (subCtx_refl _)

/-- **Closed cut corollary:** an assumption proved in the empty context can always be cut,
    regardless of any `reset` premises in `T`. -/
theorem ScopedDerivable.cut_closed
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {f : Fam} {k : Key} {v : Val}
    (ha : ScopedDerivable T inj [] (inj f k v))
    {Γ : FamCtx Fam Key Val} {j : J}
    (hd : ScopedDerivable T inj (withAssump f k v Γ) j) :
    ScopedDerivable T inj Γ j := by
  have hstrat_all : ∀ p : ScopedPremise Fam Key Val J, PremStratified f ([] : List Fam) p := by
    intro p
    induction p with
    | req _ => trivial
    | withAssump _ _ _ _ ih => exact ih
    | reset _ _ ih => exact ⟨Or.inr (by simp), ih⟩
  have hstrat : ∀ r ∈ T, ∀ p ∈ r.prems, PremStratified f ([] : List Fam) p :=
    fun _ _ p _ => hstrat_all p
  exact cut_strat_aux hstrat (fun _ h => by simp at h) ha hd
    (fun _ h => by simp at h) (subCtx_refl _)

/-- Every `req` leaf of a scoped premise satisfies `P`. -/
def PremIn (P : J → Prop) : ScopedPremise Fam Key Val J → Prop
  | .req j => P j
  | .withAssump _ _ _ p => PremIn P p
  | .reset _ p => PremIn P p

mutual

/-- **Strengthening / slice independence.** If `P` excludes assumptions outside `keep`
    and is closed backward under rules of `T`, any `P`-derivation in `Γ` already holds
    in `sliceFams keep Γ`. -/
theorem ScopedDerivable.to_slice
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {keep : List Fam} {P : J → Prop}
    (hno : ∀ f k v, P (inj f k v) → f ∈ keep)
    (hclosed : ∀ r ∈ T, P r.concl → ∀ p ∈ r.prems, PremIn P p)
    {Γ : FamCtx Fam Key Val} {j : J}
    (hj : P j) (h : ScopedDerivable T inj Γ j) :
    ScopedDerivable T inj (sliceFams keep Γ) j :=
  match h with
  | .assumption hm =>
      .assumption ((mem_sliceFams_iff keep _ _).mpr ⟨hm, hno _ _ _ hj⟩)
  | .rule hr hp =>
      .rule hr (fun p hpm => (hp p hpm).to_slice hno hclosed (hclosed _ hr hj p hpm))

/-- Premise strengthening onto `sliceFams keep`. -/
theorem ScopedPremDerivable.to_slice
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {keep : List Fam} {P : J → Prop}
    (hno : ∀ f k v, P (inj f k v) → f ∈ keep)
    (hclosed : ∀ r ∈ T, P r.concl → ∀ p ∈ r.prems, PremIn P p)
    {Γ : FamCtx Fam Key Val} {p : ScopedPremise Fam Key Val J}
    (hp : PremIn P p) (h : ScopedPremDerivable T inj Γ p) :
    ScopedPremDerivable T inj (sliceFams keep Γ) p :=
  match p, h, hp with
  | .req _, .req hj, hjp =>
      .req (hj.to_slice hno hclosed hjp)
  | .withAssump f k v q, .withAssump hq, hqp =>
      have hsub : subCtx (sliceFams keep (withAssump f k v Γ))
          (withAssump f k v (sliceFams keep Γ)) := by
        intro e he
        rw [mem_sliceFams_iff] at he
        rcases List.mem_cons.mp he.1 with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((mem_sliceFams_iff keep Γ e).mpr ⟨htl, he.2⟩)
      .withAssump ((ScopedPremDerivable.to_slice (p := q) hno hclosed hqp hq).weaken hsub)
  | .reset fs q, .reset hq, hqp =>
      have hsub : subCtx (sliceFams keep (resetFams fs Γ))
          (resetFams fs (sliceFams keep Γ)) := by
        intro e he
        rw [mem_sliceFams_iff, mem_resetFams_iff] at he
        rw [mem_resetFams_iff, mem_sliceFams_iff]
        exact ⟨⟨he.1.1, he.2⟩, he.1.2⟩
      .reset ((ScopedPremDerivable.to_slice (p := q) hno hclosed hqp hq).weaken hsub)

end

/-- **Context-keyed memoization soundness.**
    If a cached judgment `j` (in slice-closed fragment `P`) was proved in `Γ`,
    it replays soundly in any `Γ'` whose `keep`-slice extends `sliceFams keep Γ`. -/
theorem memo_slice_sound
    {T : List (ScopedRule Fam Key Val J)} {inj : Fam → Key → Val → J}
    {keep : List Fam} {P : J → Prop}
    (hno : ∀ f k v, P (inj f k v) → f ∈ keep)
    (hclosed : ∀ r ∈ T, P r.concl → ∀ p ∈ r.prems, PremIn P p)
    {Γ Γ' : FamCtx Fam Key Val} {j : J}
    (hj : P j)
    (hkey : subCtx (sliceFams keep Γ) (sliceFams keep Γ'))
    (hcached : ScopedDerivable T inj Γ j) :
    ScopedDerivable T inj Γ' j :=
  ((hcached.to_slice hno hclosed hj).weaken hkey).weaken (sliceFams_sub keep Γ')

end Metatheory

/-! ## 4. Positive & negative controls (Megalodon `D / G / H` fragment) -/

namespace Controls

/-- The three assumption families of the declarative Megalodon kernel. -/
inductive MgFam where
  | D  -- type variables in scope
  | G  -- term variable typing `x : A`
  | H  -- proof hypotheses `h : P`
  deriving DecidableEq, Repr

/-- Miniature judgment universe witnessing `D1` clearing, sibling scoping, memo safety, and cut. -/
inductive MiniJ where
  | tpVar (a : String)
  | tmVar (x : String) (ty : String)
  | pfHyp (h : String) (prop : String)
  | bodyUnderTypeLam (j : MiniJ)
  | pairGoal (j1 j2 : MiniJ)
  deriving DecidableEq, Repr

def miniInj : MgFam → String → String → MiniJ
  | .D, a, _ => .tpVar a
  | .G, x, ty => .tmVar x ty
  | .H, h, pr => .pfHyp h pr

def rTypeLamD : ScopedRule MgFam String String MiniJ :=
  ⟨[.reset [.G, .H] (.req (.tpVar "a"))], .bodyUnderTypeLam (.tpVar "a")⟩

def rTypeLamG : ScopedRule MgFam String String MiniJ :=
  ⟨[.reset [.G, .H] (.req (.tmVar "x" "o"))], .bodyUnderTypeLam (.tmVar "x" "o")⟩

def rTypeLamH : ScopedRule MgFam String String MiniJ :=
  ⟨[.reset [.G, .H] (.req (.pfHyp "h" "P"))], .bodyUnderTypeLam (.pfHyp "h" "P")⟩

def rPairScoped : ScopedRule MgFam String String MiniJ :=
  ⟨[.withAssump .G "x" "o" (.req (.tmVar "x" "o")), .req (.tmVar "x" "o")],
   .pairGoal (.tmVar "x" "o") (.tmVar "x" "o")⟩

/-- Rules capturing `TypeLam` resetting `[G, H]` while keeping `D`, plus a `with`-scoped branch. -/
def miniRules : List (ScopedRule MgFam String String MiniJ) :=
  [rTypeLamD, rTypeLamG, rTypeLamH, rPairScoped]

/-- Positive control (`D1`): type variable `"a"` in `D` survives `reset [G, H]`. -/
theorem control_d1_typevar_survives_reset :
    ScopedDerivable miniRules miniInj
      [(.D, "a", "*"), (.G, "x", "o"), (.H, "h", "P")]
      (.bodyUnderTypeLam (.tpVar "a")) := by
  apply ScopedDerivable.rule (r := rTypeLamD) (by simp [miniRules])
  intro p hp
  simp only [rTypeLamD, List.mem_singleton] at hp
  subst hp
  exact .reset (.req (.assumption (f := MgFam.D) (k := "a") (v := "*") (by decide)))

/-- Negative control (`D1`): term variable `"x" : "o"` in `G` is blocked after `reset [G, H]`. -/
theorem control_d1_termvar_blocked_by_reset :
    ¬ ScopedDerivable miniRules miniInj
        [(.D, "a", "*"), (.G, "x", "o"), (.H, "h", "P")]
        (.bodyUnderTypeLam (.tmVar "x" "o")) := by
  intro h
  rcases h.ends_with with ⟨f0, _, _, _, heq⟩ | ⟨r, hr, hconcl, hp⟩
  · cases f0 <;> simp [miniInj] at heq
  · simp only [miniRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> try (simp [rTypeLamD, rTypeLamH, rPairScoped] at hconcl)
    have h1 := hp (.reset [.G, .H] (.req (.tmVar "x" "o"))) (by simp [rTypeLamG])
    cases h1 with
    | reset h2 =>
        cases h2 with
        | req h3 =>
            rcases h3.ends_with with ⟨f1, k1, v1, hm1, heq1⟩ | ⟨r', hr', hc', _⟩
            · cases f1 <;> simp [miniInj] at heq1
              rcases heq1 with ⟨rfl, rfl⟩
              exact resetFams_cleared_not_mem (by decide) hm1
            · simp only [miniRules, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl <;>
                simp [rTypeLamD, rTypeLamG, rTypeLamH, rPairScoped] at hc'

/-- Negative control: `(with (G x o) ...)` in premise 1 does NOT leak into sibling premise 2. -/
theorem control_with_no_sibling_leak :
    ¬ ScopedDerivable miniRules miniInj [] (.pairGoal (.tmVar "x" "o") (.tmVar "x" "o")) := by
  intro h
  rcases h.ends_with with ⟨_, _, _, hm, _⟩ | ⟨r, hr, hconcl, hp⟩
  · simp at hm
  · simp only [miniRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> try (simp [rTypeLamD, rTypeLamG, rTypeLamH] at hconcl)
    have h2 := hp (.req (.tmVar "x" "o")) (by simp [rPairScoped])
    cases h2 with
    | req h3 =>
        rcases h3.ends_with with ⟨_, _, _, hm, _⟩ | ⟨r', hr', hc', _⟩
        · simp at hm
        · simp only [miniRules, List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl <;>
            simp [rTypeLamD, rTypeLamG, rTypeLamH, rPairScoped] at hc'

/-- Negative control: unkeyed memoization is unsound when local assumptions vary —
    the same judgment `pfHyp "h" "P"` is derivable in `Γ₁` and underivable in `Γ₂`. -/
theorem control_unkeyed_memo_unsound :
    ∃ (Γ₁ Γ₂ : FamCtx MgFam String String) (j : MiniJ),
      ScopedDerivable miniRules miniInj Γ₁ j ∧ ¬ ScopedDerivable miniRules miniInj Γ₂ j := by
  refine ⟨[(.H, "h", "P")], [], .pfHyp "h" "P",
    .assumption (f := MgFam.H) (k := "h") (v := "P") List.mem_cons_self, ?_⟩
  intro h
  rcases h.ends_with with ⟨_, _, _, hm, _⟩ | ⟨r, hr, hc, _⟩
  · simp at hm
  · simp only [miniRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [rTypeLamD, rTypeLamG, rTypeLamH, rPairScoped] at hc

def rBadLiftG : ScopedRule MgFam String String MiniJ :=
  ⟨[.req (.tmVar "x" "o")], .tpVar "a"⟩

/-- Negative control: unstratified cut fails across `reset` — if `D`-assumption `"a"`
    was derived from `G`-assumption `"x"`, cutting it into a rule running `reset [G, H]`
    yields an underivable conclusion. -/
theorem control_unstratified_cut_fails :
    ScopedDerivable [rBadLiftG, rTypeLamD] miniInj [(.G, "x", "o")] (.tpVar "a") ∧
    ScopedDerivable [rBadLiftG, rTypeLamD] miniInj
      (withAssump .D "a" "*" [(.G, "x", "o")]) (.bodyUnderTypeLam (.tpVar "a")) ∧
    ¬ ScopedDerivable [rBadLiftG, rTypeLamD] miniInj
        [(.G, "x", "o")] (.bodyUnderTypeLam (.tpVar "a")) := by
  refine ⟨?_, ?_, ?_⟩
  · apply ScopedDerivable.rule (r := rBadLiftG) (by simp)
    intro p hp; simp only [rBadLiftG, List.mem_singleton] at hp; subst hp
    exact .req (.assumption (f := MgFam.G) (k := "x") (v := "o") List.mem_cons_self)
  · apply ScopedDerivable.rule (r := rTypeLamD) (by simp)
    intro p hp; simp only [rTypeLamD, List.mem_singleton] at hp; subst hp
    exact .reset (.req (.assumption (f := MgFam.D) (k := "a") (v := "*") (by decide)))
  · intro h
    rcases h.ends_with with ⟨f0, _, _, _, heq⟩ | ⟨r, hr, hc, hp⟩
    · cases f0 <;> simp [miniInj] at heq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [rBadLiftG] at hc
      · have h1 := hp (.reset [.G, .H] (.req (.tpVar "a"))) (by simp [rTypeLamD])
        cases h1 with
        | reset h2 =>
            cases h2 with
            | req h3 =>
                rcases h3.ends_with with ⟨_, _, _, hm, _⟩ | ⟨r', hr', hc', hp'⟩
                · simp [resetFams] at hm
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rcases hr' with rfl | rfl
                  · have h4 := hp' (.req (.tmVar "x" "o")) (by simp [rBadLiftG])
                    cases h4 with
                    | req h5 =>
                        rcases h5.ends_with with ⟨_, _, _, hm, _⟩ | ⟨r'', hr'', hc'', _⟩
                        · simp [resetFams] at hm
                        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr''
                          rcases hr'' with rfl | rfl <;> simp [rBadLiftG, rTypeLamD] at hc''
                  · simp [rTypeLamD] at hc'

end Controls

end Mettapedia.Logic.TierZero.LogicalFramework.ScopedContext
