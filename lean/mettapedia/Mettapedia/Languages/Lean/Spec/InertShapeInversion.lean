module

public import Mettapedia.Languages.Lean.Spec.NatShapeLogRel

/-!
# Conversion inversion for arbitrary ranked inert theories

This module factors the finite-shape logical relation of `NatShapeLattice` /
`NatShapeLogRel` into a structural criterion `InertTheory t` covering any `.v438`
signature whose constants are inert (no `delta`, no computation equations, no
projections, no structure eta) and whose constant types are well-foundedly
ranked (`InertTheory.ranked`).

Sections 1–5 establish pure-`Spec` conversion inversion (`inert_sort_inv`,
`inert_forallE_inv`, and `inert_sort_forallE_false`) for every `InertTheory t`,
reusing the finite-shape lattice (`Shape`, `WShape`, `WShapeFun`, `TShape`) and
simultaneous substitution (`Subst`, `esubst`, `TypePath`, `stripExpr`) without
duplicating the lattice infrastructure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InertShapeInversion

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open Mettapedia.Languages.Lean.Spec.NatShapeLogRel
open Revision (Theory Derives Grows)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. Rank-restricted environments and `InertTheory` -/

/-- Restrict an environment's lookup table by a decidable predicate on names. -/
def restrictEnv (E : Env) (P : Name → Bool) : Env where
  lookup n := if P n then E.lookup n else none
  quotInit := E.quotInit

theorem restrictEnv_le (E : Env) (P : Name → Bool) : (restrictEnv E P).LE E where
  lookup {c ci} h := by
    change (if P c then E.lookup c else none) = some ci at h
    cases hp : P c with
    | false => simp [hp] at h
    | true => simpa [hp] using h
  quotInit := id

theorem restrictEnv_mono (E : Env) {P Q : Name → Bool}
    (hPQ : ∀ n, P n = true → Q n = true) : (restrictEnv E P).LE (restrictEnv E Q) where
  lookup {c ci} h := by
    change (if P c then E.lookup c else none) = some ci at h
    cases hp : P c with
    | false => simp [hp] at h
    | true =>
      simp only [hp, ite_true] at h
      change (if Q c then E.lookup c else none) = some ci
      simp [hPQ c hp, h]
  quotInit := id

/-- Restrict a theory's environment to constants of rank strictly below `r`. -/
def belowTheory (t : Theory) (rank : Name → Nat) (r : Nat) : Theory :=
  { t with env := restrictEnv t.env (fun n => decide (rank n < r)) }

theorem belowTheory_grows (t : Theory) (rank : Name → Nat) (r : Nat) :
    Grows (belowTheory t rank r) t where
  revision := rfl
  projection := rfl
  names := restrictEnv_le t.env _
  features _ _ h := h
  equations _ _ h := h

theorem belowTheory_grows_mono (t : Theory) (rank : Name → Nat) {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) :
    Grows (belowTheory t rank r₁) (belowTheory t rank r₂) where
  revision := rfl
  projection := rfl
  names := restrictEnv_mono t.env (fun _ h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle))
  features _ _ h := h
  equations _ _ h := h

theorem belowTheory_visible_lookup_iff {t : Theory} (hrev : t.revision = .v438)
    (rank : Name → Nat) (r : Nat) {c : Name} {ci : ConstInfo} :
    (belowTheory t rank r).visible.lookup c = some ci ↔
      rank c < r ∧ t.visible.lookup c = some ci := by
  have hv1 : (belowTheory t rank r).visible = (belowTheory t rank r).env.hideProofs := by
    simp [Theory.visible, belowTheory, Revision.visible, hrev]
  have hv2 : t.visible = t.env.hideProofs := by
    simp [Theory.visible, Revision.visible, hrev]
  rw [hv1, hv2]
  change ((if decide (rank c < r) then t.env.lookup c else none).map ConstInfo.hideProof = some ci) ↔
    rank c < r ∧ (t.env.lookup c).map ConstInfo.hideProof = some ci
  by_cases hlt : rank c < r
  · simp [hlt]
  · simp [hlt]

/-- Telescope prefix context `[.cdecl D_{k-1}, ..., .cdecl D_0]` from a list of domains `Δ`. -/
def telPrefix (Δ : List Expr) (k : Nat) : List LocalDecl :=
  ((Δ.take k).map LocalDecl.cdecl).reverse

theorem telPrefix_zero (Δ : List Expr) : telPrefix Δ 0 = [] := rfl

theorem telPrefix_succ {Δ : List Expr} {k : Nat} (hk : k < Δ.length) :
    telPrefix Δ (k + 1) = .cdecl (Δ[k]'hk) :: telPrefix Δ k := by
  simp only [telPrefix, List.take_succ_eq_append_getElem hk, List.map_append,
    List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- Generalized structural abstraction criterion for a `.v438` theory whose constants
have no delta unfolding and no computation equations, whose constant types are
well-foundedly ranked, and where projections (if permitted on a structure `tn`) only
occur on structures whose constructor fields are all `Prop`-typed in `belowTheory`.
Structure `eta` is permitted on any declared structure. -/
structure PropStructTheory (t : Theory) : Prop where
  revision : t.revision = .v438
  closed : EnvClosed t.visible t.equations
  no_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  no_equations : ∀ df, ¬ t.equations df
  ranked : ∃ rank : Name → Nat, ∃ bound : Nat,
    (∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) ∧
    (∀ ⦃c ci U ls⦄,
      t.visible.lookup c = some ci →
      constAllowed .safe ci →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      ∃ u, Derives (belowTheory t rank (rank c)) U .safe []
        (ci.type.instL ls) (ci.type.instL ls) (.sort u)) ∧
    (∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i⦄
      {ΔC : List Expr} {BC : Expr},
      t.allow Features.projections tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (hΔC : ΔC.length = nP + nF) →
      (hi : i < nF) →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ctorU →
      (Expr.forallTel ΔC BC).LevelWF ctorU ∧
      Derives (belowTheory t rank (rank ctorNm)) U .safe
        (telPrefix (ΔC.map (·.instL ls)) (nP + i))
        ((ΔC[nP + i]'(by omega)).instL ls)
        ((ΔC[nP + i]'(by omega)).instL ls)
        (.sort .zero))

namespace PropStructTheory

theorem products {t : Theory} (ht : PropStructTheory t) : RevisionProducts.Signature t .safe where
  definition _ _ _ hit _ hval := by
    have hnone := ht.no_delta hit
    rw [hval] at hnone; cases hnone
  equation _ law := (ht.no_equations _ law).elim

theorem constant_formed {t : Theory} (ht : PropStructTheory t) {c : Name} {ci : ConstInfo}
    {U : Nat} {ls : List VLevel}
    (hit : t.visible.lookup c = some ci) (hsafe : constAllowed .safe ci)
    (hwf : ∀ l ∈ ls, l.WF U) (hlen : ls.length = ci.uvars) :
    ∃ u, Derives t U .safe [] (ci.type.instL ls) (ci.type.instL ls) (.sort u) := by
  obtain ⟨rank, _, _, hrank, _⟩ := ht.ranked
  obtain ⟨u, hty⟩ := hrank hit hsafe hwf hlen
  exact ⟨u, hty.weakenTheory (belowTheory_grows t rank (rank c))⟩

theorem grows_below_bound {t : Theory} (ht : PropStructTheory t) {rank : Name → Nat} {bound : Nat}
    (hb : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) :
    Grows t (belowTheory t rank bound) where
  revision := rfl
  projection := rfl
  names := {
    lookup := by
      intro c raw hit
      have hvis : t.visible.lookup c = some raw.hideProof := by
        have hv : t.visible = t.env.hideProofs := by
          simp [Theory.visible, Revision.visible, ht.revision]
        rw [hv]
        change (t.env.lookup c).map ConstInfo.hideProof = some raw.hideProof
        rw [hit]; rfl
      have hlt : rank c < bound := hb hvis
      change (if decide (rank c < bound) then t.env.lookup c else none) = some raw
      simp [hlt, hit]
    quotInit := id
  }
  features _ _ h := h
  equations _ _ h := h

theorem below_closed {t : Theory} (ht : PropStructTheory t) (rank : Name → Nat) (r : Nat) :
    EnvClosed (belowTheory t rank r).visible (belowTheory t rank r).equations where
  type_closed hit :=
    ht.closed.type_closed ((belowTheory_visible_lookup_iff ht.revision rank r).1 hit).2
  value_closed hit hval :=
    ht.closed.value_closed ((belowTheory_visible_lookup_iff ht.revision rank r).1 hit).2 hval
  eqn_closed law :=
    ht.closed.eqn_closed ((belowTheory_grows t rank r).laws law)

end PropStructTheory

structure InertTheory (t : Theory) : Prop where
  revision : t.revision = .v438
  closed : EnvClosed t.visible t.equations
  no_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  no_proj : ∀ n, ¬ t.allow Features.projections n = true
  no_eta : ∀ n, ¬ t.allow Features.eta n = true
  no_equations : ∀ df, ¬ t.equations df
  ranked : ∃ rank : Name → Nat, ∃ bound : Nat,
    (∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) ∧
    (∀ ⦃c ci U ls⦄,
      t.visible.lookup c = some ci →
      constAllowed .safe ci →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      ∃ u, Derives (belowTheory t rank (rank c)) U .safe []
        (ci.type.instL ls) (ci.type.instL ls) (.sort u))

namespace InertTheory

theorem toPropStruct {t : Theory} (ht : InertTheory t) : PropStructTheory t where
  revision := ht.revision
  closed := ht.closed
  no_delta := ht.no_delta
  no_equations := ht.no_equations
  ranked := by
    obtain ⟨rank, bound, hb, hrank⟩ := ht.ranked
    exact ⟨rank, bound, hb, hrank, fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} grant =>
      absurd grant (ht.no_proj _)⟩

theorem quiet {t : Theory} (ht : InertTheory t) : ProjectionFree.Inactive t :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h => ht.no_proj _ h

theorem products {t : Theory} (ht : InertTheory t) : RevisionProducts.Signature t .safe where
  definition _ _ _ hit _ hval := by
    have hnone := ht.no_delta hit
    rw [hval] at hnone; cases hnone
  equation _ law := (ht.no_equations _ law).elim

theorem constant_formed {t : Theory} (ht : InertTheory t) {c : Name} {ci : ConstInfo}
    {U : Nat} {ls : List VLevel}
    (hit : t.visible.lookup c = some ci) (hsafe : constAllowed .safe ci)
    (hwf : ∀ l ∈ ls, l.WF U) (hlen : ls.length = ci.uvars) :
    ∃ u, Derives t U .safe [] (ci.type.instL ls) (ci.type.instL ls) (.sort u) := by
  obtain ⟨rank, _, _, hrank⟩ := ht.ranked
  obtain ⟨u, hty⟩ := hrank hit hsafe hwf hlen
  exact ⟨u, hty.weakenTheory (belowTheory_grows t rank (rank c))⟩

theorem grows_below_bound {t : Theory} (ht : InertTheory t) {rank : Name → Nat} {bound : Nat}
    (hb : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) :
    Grows t (belowTheory t rank bound) where
  revision := rfl
  projection := rfl
  names := {
    lookup := by
      intro c raw hit
      have hvis : t.visible.lookup c = some raw.hideProof := by
        have hv : t.visible = t.env.hideProofs := by
          simp [Theory.visible, Revision.visible, ht.revision]
        rw [hv]
        change (t.env.lookup c).map ConstInfo.hideProof = some raw.hideProof
        rw [hit]; rfl
      have hlt : rank c < bound := hb hvis
      change (if decide (rank c < bound) then t.env.lookup c else none) = some raw
      simp [hlt, hit]
    quotInit := id
  }
  features _ _ h := h
  equations _ _ h := h

end InertTheory

/-! ## 2. Context validity, simultaneous substitution, and 4-rule weak-head reduction -/

/-- Pure `Spec` context well-formedness for any theory `t`. -/
inductive InertCtx (t : Theory) (U : Nat) : List LocalDecl → Prop where
  | nil : InertCtx t U []
  | cdecl {Γ A u} :
      InertCtx t U Γ →
      Derives t U .safe Γ A A (.sort u) →
      InertCtx t U (.cdecl A :: Γ)
  | ldecl {Γ A v u} :
      InertCtx t U Γ →
      Derives t U .safe Γ A A (.sort u) →
      Derives t U .safe Γ v v A →
      InertCtx t U (.ldecl A v :: Γ)

private theorem der_left {t : Theory} {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) : Derives t U .safe Γ x x T :=
  h.trans h.symm

private theorem der_right {t : Theory} {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) : Derives t U .safe Γ y y T :=
  h.symm.trans h

private theorem derives_outside {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {x y T : Expr} (h : Derives t U .safe [] x y T)
    (hx : x.ClosedN 0) (hy : y.ClosedN 0) (hT : T.ClosedN 0) (Γ : List LocalDecl) :
    Derives t U .safe Γ x y T := by
  induction Γ with
  | nil => exact h
  | cons d _ ih =>
    have hw := ih.weak hclosed d
    simp only [Expr.lift, hx.liftN_eq (Nat.le_refl 0), hy.liftN_eq (Nat.le_refl 0),
      hT.liftN_eq (Nat.le_refl 0)] at hw
    exact hw

theorem InertCtx.lookup_formed {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    (hctx : InertCtx t U Γ) {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) :
    ∃ u, Derives t U .safe Γ A A (.sort u) := by
  induction hctx generalizing i A with
  | nil => cases h
  | cdecl _ hA ih =>
    cases h with
    | zeroC => exact ⟨_, hA.weak ht.closed _⟩
    | succ h' => obtain ⟨u, hu⟩ := ih h'; exact ⟨u, hu.weak ht.closed _⟩
  | ldecl _ hA _ ih =>
    cases h with
    | zeroL => exact ⟨_, hA.weak ht.closed _⟩
    | succ h' => obtain ⟨u, hu⟩ := ih h'; exact ⟨u, hu.weak ht.closed _⟩

theorem InertCtx.values {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    (hctx : InertCtx t U Γ) : RevisionProducts.Values t .safe U Γ := by
  induction hctx with
  | nil => intro _ _ _ h; cases h
  | cdecl _ _ ih => exact ih.extend ht.closed _ (by nofun)
  | ldecl _ _ hv ih =>
    exact ih.extend ht.closed _ (by
      intro _ _ eq; cases eq
      exact (RevisionProducts.endpoints ht.closed ht.products hv ih).1)

theorem InertCtx.levelScope {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    (hctx : InertCtx t U Γ) : ∀ d ∈ Γ, LocalDecl.LevelWF U d := by
  induction hctx with
  | nil => intro _ hm; cases hm
  | cdecl _ hA ih =>
    have hwf := ((hA.forget (fun _ => ht.closed)).levelScope ih).1
    exact List.forall_mem_cons.mpr ⟨hwf, ih⟩
  | ldecl _ _ hv ih =>
    have hwf := (hv.forget (fun _ => ht.closed)).levelScope ih
    exact List.forall_mem_cons.mpr ⟨⟨hwf.2.2, hwf.1⟩, ih⟩

/-- Type-formation validity for every `PropStructTheory t` in any `InertCtx t U Γ`. -/
theorem InertCtx.validity {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    {x y A : Expr} (h : Derives t U .safe Γ x y A) (hctx : InertCtx t U Γ) :
    ∃ u, Derives t U .safe Γ A A (.sort u) := by
  induction h with
  | bvar hv => exact hctx.lookup_formed ht hv
  | bvarZeta hv => exact hctx.lookup_formed ht (LocalValLookup.toTyLookup hv)
  | symm _ ih | eta _ ih => exact ih hctx
  | trans _ _ ih₁ _ => exact ih₁ hctx
  | sortDF wf _ _ => exact ⟨_, .sortDF wf wf rfl⟩
  | @constDF Γ c ci ls ls' hit safe _ wfl _ len _ =>
    obtain ⟨u, hty⟩ := ht.constant_formed hit safe wfl len
    have hcl := (ht.closed.type_closed hit).instL ls
    exact ⟨u, derives_outside ht.closed hty hcl hcl trivial _⟩
  | appDF _ arg ihf _ =>
    obtain ⟨_, hPi⟩ := ihf hctx
    obtain ⟨_, _, hcod⟩ :=
      (RevisionProducts.endpoints ht.closed ht.products hPi (hctx.values ht)).1 _ _ rfl
    exact ⟨_, hcod.inst_cdecl ht.closed (der_left arg)⟩
  | lamDF dom _ _ ihb =>
    have hA := der_left dom
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, .forallEDF hA hB⟩
  | forallEDF dom body =>
    have hwf :=
      ((Derives.forallEDF dom body).forget (fun _ => ht.closed)).levelScope (hctx.levelScope ht)
    exact ⟨_, .sortDF hwf.2.2 hwf.2.2 rfl⟩
  | defeqDF hAB _ => exact ⟨_, der_right hAB⟩
  | beta _ ha ihb iha =>
    obtain ⟨_, hA⟩ := iha hctx
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, hB.inst_cdecl ht.closed ha⟩
  | proofIrrel hp _ _ => exact ⟨_, hp⟩
  | delta hit _ hval =>
    have hnone := ht.no_delta hit; rw [hval] at hnone; cases hnone
  | extra law => exact (ht.no_equations _ law).elim
  | letDF dom val _ _ _ ihb =>
    have hA := der_left dom
    have hv := der_left val
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA hv)
    exact ⟨_, hB.inst_ldecl ht.closed hv⟩
  | zeta val _ ihv ihb =>
    obtain ⟨_, hA⟩ := ihv hctx
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA val)
    exact ⟨_, hB.inst_ldecl ht.closed val⟩
  | natLitDF _ _ ih => exact ih hctx
  | strLitDF rev => rw [ht.revision] at rev; cases rev
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfield _ _ _ _ _ _ =>
    exact ⟨_, hfield⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihval =>
    exact ihval hctx
  | structEta _ _ _ _ _ _ _ _ ihe _ =>
    exact ihe hctx
  | unique _ _ _ _ ihx _ _ => exact ihx hctx

/-- Simultaneous reflexive substitution witness `Γ₀ ⊢ σ : Γ` over an arbitrary theory `t`. -/
structure InertSubstSelf (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (σ : Subst)
    (Γ : List LocalDecl) : Prop where
  bvar : ∀ {i : Nat} {A : Expr}, LocalTyLookup Γ i A →
    Derives t U .safe Γ₀ (σ i) (σ i) (esubst σ A)
  bvarZeta : ∀ {i : Nat} {v A : Expr}, LocalValLookup Γ i v A →
    Derives t U .safe Γ₀ (σ i) (esubst σ v) (esubst σ A)

theorem InertSubstSelf.id {t : Theory} {U : Nat} {Γ : List LocalDecl} :
    InertSubstSelf t U Γ Subst.id Γ where
  bvar h := by rw [esubst_id]; exact .bvar h
  bvarZeta h := by rw [esubst_id, esubst_id]; exact .bvarZeta h

theorem InertSubstSelf.lift_cdecl {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A : Expr}
    (S : InertSubstSelf t U Γ₀ σ Γ) :
    InertSubstSelf t U (.cdecl (esubst σ A) :: Γ₀) σ.lift (.cdecl A :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroC => rw [lift_esubst]; exact .bvar .zeroC
    | succ h' =>
      rw [lift_esubst]
      exact (S.bvar h').weak hclosed (.cdecl (esubst σ A))
  bvarZeta := by
    intro i w B h
    cases h with
    | succ h' =>
      rw [lift_esubst, lift_esubst]
      exact (S.bvarZeta h').weak hclosed (.cdecl (esubst σ A))

theorem InertSubstSelf.lift_ldecl {t : Theory} (hclosed : EnvClosed t.visible t.equations)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {A v : Expr}
    (S : InertSubstSelf t U Γ₀ σ Γ) :
    InertSubstSelf t U (.ldecl (esubst σ A) (esubst σ v) :: Γ₀) σ.lift (.ldecl A v :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroL => rw [lift_esubst]; exact .bvar .zeroL
    | succ h' =>
      rw [lift_esubst]
      exact (S.bvar h').weak hclosed (.ldecl (esubst σ A) (esubst σ v))
  bvarZeta := by
    intro i w B h
    cases h with
    | zero => rw [lift_esubst, lift_esubst]; exact .bvarZeta .zero
    | succ h' =>
      rw [lift_esubst, lift_esubst]
      exact (S.bvarZeta h').weak hclosed (.ldecl (esubst σ A) (esubst σ v))

theorem InertSubstSelf.cons_cdecl {t : Theory} {U : Nat} {Γ₀ Γ : List LocalDecl}
    {σ : Subst} {A a : Expr} (S : InertSubstSelf t U Γ₀ σ Γ)
    (ha : Derives t U .safe Γ₀ a a (esubst σ A)) :
    InertSubstSelf t U Γ₀ (σ.cons a) (.cdecl A :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroC => rw [lift_esubst_cons]; exact ha
    | succ h' => rw [lift_esubst_cons]; exact S.bvar h'
  bvarZeta := by
    intro i w B h
    cases h with
    | succ h' => rw [lift_esubst_cons, lift_esubst_cons]; exact S.bvarZeta h'

theorem InertSubstSelf.cons_ldecl {t : Theory} {U : Nat} {Γ₀ Γ : List LocalDecl}
    {σ : Subst} {A v a : Expr} (S : InertSubstSelf t U Γ₀ σ Γ)
    (hv : Derives t U .safe Γ₀ a (esubst σ v) (esubst σ A)) :
    InertSubstSelf t U Γ₀ (σ.cons a) (.ldecl A v :: Γ) where
  bvar := by
    intro i B h
    cases h with
    | zeroL => rw [lift_esubst_cons]; exact der_left hv
    | succ h' => rw [lift_esubst_cons]; exact S.bvar h'
  bvarZeta := by
    intro i w B h
    cases h with
    | zero => rw [lift_esubst_cons, lift_esubst_cons]; exact hv
    | succ h' => rw [lift_esubst_cons, lift_esubst_cons]; exact S.bvarZeta h'

private theorem esubst_appN (σ : Subst) (f : Expr) (xs : List Expr) :
    esubst σ (f.appN xs) = (esubst σ f).appN (xs.map (esubst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem esubst_projArgs (σ : Subst) (tn : Name) (params : List Expr) (n : Nat) (e : Expr) :
    (params ++ (List.range n).map (fun j => Expr.proj tn j e)).map (esubst σ) =
      params.map (esubst σ) ++ (List.range n).map (fun j => Expr.proj tn j (esubst σ e)) := by
  simp [List.map_append, List.map_map, Function.comp, esubst]

private theorem esubst_getD (σ : Subst) (xs : List Expr) (k : Nat) :
    (xs.map (esubst σ)).getD k (.sort .zero) = esubst σ (xs.getD k (.sort .zero)) := by
  simp only [List.getD, List.getElem?_map]
  cases xs[k]? <;> rfl

private def liftK : Nat → Subst → Subst
  | 0, σ => σ
  | k + 1, σ => (liftK k σ).lift

private theorem liftK_lt {k i : Nat} (σ : Subst) (h : i < k) : liftK k σ i = .bvar i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j => simp [liftK, Subst.lift, ih (Nat.lt_of_succ_lt_succ h), Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm]

private theorem liftK_ge {k i : Nat} (σ : Subst) (h : k ≤ i) :
    liftK k σ i = (σ (i - k)).liftN k 0 := by
  induction k generalizing i with
  | zero => simp [liftK, Expr.liftN_zero]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ j =>
      have hk : k ≤ j := Nat.le_of_succ_le_succ h
      simp only [liftK, Subst.lift, ih hk, Expr.lift]
      rw [Expr.liftN_liftN_merge _ k 1 0 0 (Nat.zero_le _) (Nat.zero_le _), Nat.succ_sub_succ]

private theorem esubst_liftK_hasLooseBVar (e : Expr) :
    ∀ (σ : Subst) (d : Nat), (esubst (liftK (d + 1) σ) e).hasLooseBVar d = e.hasLooseBVar d := by
  induction e with
  | bvar i =>
    intro σ d
    by_cases hlt : i < d + 1
    · rw [esubst, liftK_lt σ hlt]
    · have hge : d + 1 ≤ i := Nat.le_of_not_lt hlt
      rw [esubst, liftK_ge σ hge]
      rw [Expr.hasLooseBVar_liftN_gap _ (Nat.zero_le d) (by omega)]
      have hne : i ≠ d := by omega
      simp [Expr.hasLooseBVar, hne]
  | sort | const | lit => intro _ _; rfl
  | app _ _ ih1 ih2 => intro σ d; simp [esubst, Expr.hasLooseBVar, ih1, ih2]
  | lam A _ ih1 ih2 =>
    intro σ d
    simp only [esubst, Expr.hasLooseBVar, ih1]
    have h2 := ih2 σ (d + 1)
    simpa [liftK] using congrArg (A.hasLooseBVar d || ·) h2
  | forallE A _ ih1 ih2 =>
    intro σ d
    simp only [esubst, Expr.hasLooseBVar, ih1]
    have h2 := ih2 σ (d + 1)
    simpa [liftK] using congrArg (A.hasLooseBVar d || ·) h2
  | letE A v _ ih1 ih2 ih3 =>
    intro σ d
    simp only [esubst, Expr.hasLooseBVar, ih1, ih2]
    have h3 := ih3 σ (d + 1)
    simpa [liftK] using congrArg ((A.hasLooseBVar d || v.hasLooseBVar d) || ·) h3
  | proj _ _ _ ih => intro σ d; simp [esubst, Expr.hasLooseBVar, ih]

private theorem esubst_lift_hasLooseBVar (σ : Subst) (e : Expr) :
    (esubst σ.lift e).hasLooseBVar 0 = e.hasLooseBVar 0 :=
  esubst_liftK_hasLooseBVar e σ 0

theorem InertDerives.subst_self {t : Theory} (ht : PropStructTheory t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) (S : InertSubstSelf t U Γ₀ σ Γ) :
    Derives t U .safe Γ₀ (esubst σ x) (esubst σ y) (esubst σ T) := by
  induction h generalizing Γ₀ σ with
  | bvar hv => exact S.bvar hv
  | symm _ ih => exact (ih S).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)
  | sortDF wf₁ wf₂ eq => exact .sortDF wf₁ wf₂ eq
  | constDF hit safe scope wfl wfr len eq =>
    rw [closedN_esubst_zero ((ht.closed.type_closed hit).instL _)]
    exact .constDF hit safe scope wfl wfr len eq
  | appDF _ _ ihf iha =>
    rw [esubst_inst]
    exact .appDF (ihf S) (iha S)
  | lamDF _ _ ihA ihb => exact .lamDF (ihA S) (ihb (S.lift_cdecl ht.closed))
  | forallEDF _ _ ihA ihB => exact .forallEDF (ihA S) (ihB (S.lift_cdecl ht.closed))
  | defeqDF _ _ ihT ihe => exact .defeqDF (ihT S) (ihe S)
  | beta _ _ ihb iha =>
    rw [esubst_inst, esubst_inst]
    exact .beta (ihb (S.lift_cdecl ht.closed)) (iha S)
  | eta _ ih =>
    simp only [esubst, lift_esubst]
    exact .eta (ih S)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel (ihp S) (ih₁ S) (ih₂ S)
  | delta hit _ hval =>
    have hnone := ht.no_delta hit; rw [hval] at hnone; cases hnone
  | extra law => exact (ht.no_equations _ law).elim
  | bvarZeta hv => exact S.bvarZeta hv
  | letDF _ _ _ ihA ihv ihb =>
    rw [esubst_inst]
    exact .letDF (ihA S) (ihv S) (ihb (S.lift_ldecl ht.closed))
  | zeta _ _ ihv ihb =>
    rw [esubst_inst, esubst_inst]
    exact .zeta (ihv S) (ihb (S.lift_ldecl ht.closed))
  | natLitDF hit _ ih =>
    rw [closedN_esubst_zero (natLitToConstructor_closed _ 0)]
    exact .natLitDF hit (by simpa [esubst, closedN_esubst_zero (natLitToConstructor_closed _ 0)] using ih S)
  | strLitDF rev => rw [ht.revision] at rev; cases rev
  | @projDF Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
      i ls params indices s₁ s₂ fieldLvl fieldTy ΓT ΔC lT vT BC rTys stepDoms stepBodies finalBody
      grant hl hlc arity _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hDoms hBodies hr0 hsteps hnext _ hfinal _ hguard ihHead ihSort ihObj ihDep ihField =>
    have hObj := ihObj S
    have hSort := ihSort S
    have hFld := ihField S
    simp only [esubst_appN, esubst, List.map_append] at hObj hSort ⊢
    refine .projDF (vT := vT) (rTys := rTys.map (esubst σ)) (stepDoms := stepDoms.map (esubst σ))
      (stepBodies := stepBodies.map (esubst σ.lift)) (finalBody := esubst σ.lift finalBody)
      grant hl hlc arity ?_ hΔC hi (by simpa using hparams) (by simpa using hindices)
      hls1 hls2 hlsScope hctorScope hSort hObj (by simpa using hrTys) (by simpa using hDoms)
      (by simpa using hBodies) ?_ ?_ ?_ ?_ ?_ hFld hguard
    · intro hidden
      have proof := ihHead hidden S
      have hTcl : T.ClosedN 0 := ht.closed.type_closed hl
      have hArcl : (Expr.forallTel ΓT (.sort lT)).ClosedN 0 := arity.closed hTcl
      rw [closedN_esubst_zero (hTcl.instL ls), closedN_esubst_zero (hArcl.instL ls), esubst] at proof
      exact proof
    · rw [List.getElem?_map, hr0, Option.map_some]
      have hCcl : (Expr.forallTel ΔC BC).ClosedN 0 := ht.closed.type_closed hlc
      exact congrArg some (closedN_esubst_zero (hCcl.instL ls) σ)
    · intro j
      rw [List.getElem?_map, hsteps j, Option.map_some, esubst, esubst_getD, esubst_getD]
    · intro j
      rw [List.getElem?_map, hnext j, Option.map_some, esubst_inst, esubst_getD,
        ← esubst_projArgs σ tn params i s₁, esubst_getD]
    · intro j before guard uses
      rw [esubst_getD, esubst_lift_hasLooseBVar] at uses
      rw [esubst_getD]
      exact ihDep j before guard uses S
    · rw [List.getElem?_map, hfinal, Option.map_some, esubst]
  | @projBeta Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
      i ls args fieldTy val ΔC BC aTys aDoms aBodies
      grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext _ _ _
      ihArgs ihProj ihVal =>
    have hP := ihProj S
    simp only [esubst, esubst_appN] at hP ⊢
    refine .projBeta (aTys := aTys.map (esubst σ)) (aDoms := aDoms.map (esubst σ))
      (aBodies := aBodies.map (esubst σ.lift)) grant hl hlc hΔC hls hi (by simpa using hargs)
      ?_ (by simpa using haTys) (by simpa using haDoms) (by simpa using haBodies)
      ?_ ?_ ?_ ?_ hP (ihVal S)
    · rw [List.getElem?_map, hval, Option.map_some]
    · rw [List.getElem?_map, ha0, Option.map_some]
      have hCcl : (Expr.forallTel ΔC BC).ClosedN 0 := ht.closed.type_closed hlc
      exact congrArg some (closedN_esubst_zero (hCcl.instL ls) σ)
    · intro j
      rw [List.getElem?_map, hasteps j, Option.map_some, esubst, esubst_getD, esubst_getD]
    · intro j
      rw [List.getElem?_map, hanext j, Option.map_some, esubst_inst, esubst_getD, esubst_getD]
    · intro j
      rw [esubst_getD, esubst_getD]
      exact ihArgs j S
  | @structEta Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e
      ΔC BC grant hl hlc hΔC hls hparams _ _ ihObj ihFields =>
    have hO := ihObj S
    have hF := ihFields S
    simp only [esubst_appN, esubst, esubst_projArgs] at hO hF ⊢
    exact .structEta grant hl hlc hΔC hls (by simpa using hparams) hO hF
  | unique rev _ _ _ ihx ihy ihg =>
    have hg := ihg ((S.lift_cdecl ht.closed).lift_cdecl ht.closed)
    simp only [lift_esubst] at hg
    have hl2 : ∀ (e : Expr), esubst σ.lift.lift (e.liftN 2) = (esubst σ e).liftN 2 := by
      intro e
      have h1 := lift_esubst e σ
      have h2 := lift_esubst e.lift σ.lift
      simpa [Expr.lift, Expr.liftN_liftN_merge] using h2.trans (congrArg Expr.lift h1)
    rw [hl2] at hg
    exact .unique rev (ihx S) (ihy S) hg

theorem InertDerives.inst_congr_type {t : Theory} {U : Nat} {Γ : List LocalDecl}
    {A a a' B : Expr} {u v : VLevel}
    (hA : Derives t U .safe Γ A A (.sort u))
    (ha : Derives t U .safe Γ a a' A)
    (hB : Derives t U .safe (.cdecl A :: Γ) B B (.sort v)) :
    Derives t U .safe Γ (B.inst a) (B.inst a') (.sort v) := by
  have hlam := Derives.lamDF hA hB
  have happ : Derives t U .safe Γ (.app (.lam A B) a) (.app (.lam A B) a') (.sort v) := by
    simpa [Expr.inst] using Derives.appDF hlam ha
  have hb1 : Derives t U .safe Γ (.app (.lam A B) a) (B.inst a) (.sort v) := by
    simpa [Expr.inst] using Derives.beta hB (der_left ha)
  have hb2 : Derives t U .safe Γ (.app (.lam A B) a') (B.inst a') (.sort v) := by
    simpa [Expr.inst] using Derives.beta hB (der_right ha)
  exact hb1.symm.trans (happ.trans hb2)

theorem InertDerives.inst_congr {t : Theory} {U : Nat} {Γ : List LocalDecl}
    {A a a' e B : Expr} {u v : VLevel}
    (hA : Derives t U .safe Γ A A (.sort u))
    (ha : Derives t U .safe Γ a a' A)
    (he : Derives t U .safe (.cdecl A :: Γ) e e B)
    (hB : Derives t U .safe (.cdecl A :: Γ) B B (.sort v)) :
    Derives t U .safe Γ (e.inst a) (e.inst a') (B.inst a) := by
  have hlam := Derives.lamDF hA he
  have happ := Derives.appDF hlam ha
  have hb1 := Derives.beta he (der_left ha)
  have hb2 := Derives.defeqDF (InertDerives.inst_congr_type hA ha hB).symm
    (Derives.beta he (der_right ha))
  exact hb1.symm.trans (happ.trans hb2)

theorem InertDerives.change_ldecl {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    {A A' v v' x y T : Expr} {u : VLevel}
    (hAA' : Derives t U .safe Γ A A' (.sort u))
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A' v' :: Γ) x y T := by
  have S : InertSubstSelf t U (.ldecl A' v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb
      rw [esubst_id]
      cases hb with
      | zeroL => exact .defeqDF (hAA'.symm.weak ht.closed _) (.bvar .zeroL)
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak ht.closed (.ldecl A' v')
    bvarZeta := by
      intro i w B hv
      rw [esubst_id, esubst_id]
      cases hv with
      | zero =>
        exact (Derives.defeqDF (hAA'.symm.weak ht.closed _) (.bvarZeta .zero)).trans
          (hvv'.symm.weak ht.closed _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak ht.closed (.ldecl A' v')
  }
  simpa [esubst_id] using InertDerives.subst_self ht h S

theorem InertDerives.change_ldecl_val {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ : List LocalDecl} {A v v' x y T : Expr}
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A v' :: Γ) x y T := by
  have S : InertSubstSelf t U (.ldecl A v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb
      rw [esubst_id]
      cases hb with
      | zeroL => exact .bvar .zeroL
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak ht.closed (.ldecl A v')
    bvarZeta := by
      intro i w B hv
      rw [esubst_id, esubst_id]
      cases hv with
      | zero => exact (Derives.bvarZeta .zero).trans (hvv'.symm.weak ht.closed _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak ht.closed (.ldecl A v')
  }
  simpa [esubst_id] using InertDerives.subst_self ht h S

private theorem inert_esubst_lift_fun (σ : Subst) (e : Expr) :
    esubst (fun i => (σ i).lift) e = (esubst σ e).lift := by
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr
  intro i
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]

/-- Simultaneous substitution congruence `Γ₀ ⊢ σ ≡ σ' : Γ` over an `InertTheory t`. -/
structure InertSubstCongr (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (σ σ' : Subst)
    (Γ : List LocalDecl) : Prop where
  ctx : InertCtx t U Γ
  left : InertSubstSelf t U Γ₀ σ Γ
  right : InertSubstSelf t U Γ₀ σ' Γ
  congr : ∀ {e₁ e₂ T : Expr}, Derives t U .safe Γ e₁ e₂ T →
    Derives t U .safe Γ₀ (esubst σ e₁) (esubst σ' e₂) (esubst σ T)

theorem InertSubstCongr.of_self {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ : Subst} (hctx : InertCtx t U Γ)
    (S : InertSubstSelf t U Γ₀ σ Γ) : InertSubstCongr t U Γ₀ σ σ Γ where
  ctx := hctx
  left := S
  right := S
  congr h := InertDerives.subst_self ht h S

theorem InertSubstCongr.nil {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ₀ : List LocalDecl}
    (σ : Subst) : InertSubstCongr t U Γ₀ σ σ [] :=
  InertSubstCongr.of_self ht .nil (InertSubstSelf.mk (fun h => nomatch h) (fun h => nomatch h))

theorem InertSubstCongr.weak {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} (d : LocalDecl)
    (S : InertSubstCongr t U Γ₀ σ σ' Γ) :
    InertSubstCongr t U (d :: Γ₀) (fun i => (σ i).lift) (fun i => (σ' i).lift) Γ where
  ctx := S.ctx
  left := {
    bvar h := by rw [inert_esubst_lift_fun]; exact (S.left.bvar h).weak ht.closed d
    bvarZeta h := by
      rw [inert_esubst_lift_fun, inert_esubst_lift_fun]
      exact (S.left.bvarZeta h).weak ht.closed d
  }
  right := {
    bvar h := by rw [inert_esubst_lift_fun]; exact (S.right.bvar h).weak ht.closed d
    bvarZeta h := by
      rw [inert_esubst_lift_fun, inert_esubst_lift_fun]
      exact (S.right.bvarZeta h).weak ht.closed d
  }
  congr h := by
    rw [inert_esubst_lift_fun, inert_esubst_lift_fun, inert_esubst_lift_fun]
    exact (S.congr h).weak ht.closed d

theorem InertSubstCongr.cons_cdecl {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {A a a' : Expr} {u : VLevel}
    (S : InertSubstCongr t U Γ₀ σ σ' Γ)
    (hA : Derives t U .safe Γ A A (.sort u))
    (ha : Derives t U .safe Γ₀ a a' (esubst σ A)) :
    InertSubstCongr t U Γ₀ (σ.cons a) (σ'.cons a') (.cdecl A :: Γ) := by
  have hctx' : InertCtx t U (.cdecl A :: Γ) := .cdecl S.ctx hA
  have hA_eq : Derives t U .safe Γ₀ (esubst σ A) (esubst σ' A) (.sort u) := S.congr hA
  have Sl' : InertSubstSelf t U Γ₀ (σ.cons a) (.cdecl A :: Γ) := S.left.cons_cdecl (der_left ha)
  have Sr' : InertSubstSelf t U Γ₀ (σ'.cons a') (.cdecl A :: Γ) :=
    S.right.cons_cdecl (Derives.defeqDF hA_eq (der_right ha))
  refine ⟨hctx', Sl', Sr', fun {e₁ e₂ T} h => ?_⟩
  obtain ⟨v, hT⟩ := hctx'.validity ht h
  have h1 := InertDerives.subst_self ht h Sl'
  have he₂_l := InertDerives.subst_self ht (der_right h) (S.left.lift_cdecl ht.closed)
  have he₂_r := InertDerives.subst_self ht (der_right h) (S.right.lift_cdecl ht.closed)
  have hT_l := InertDerives.subst_self ht hT (S.left.lift_cdecl ht.closed)
  have hT_r := InertDerives.subst_self ht hT (S.right.lift_cdecl ht.closed)
  have h2 : Derives t U .safe Γ₀ (esubst (σ.cons a) e₂) (esubst (σ.cons a') e₂)
      (esubst (σ.cons a) T) := by
    rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
    exact InertDerives.inst_congr (der_left hA_eq) ha he₂_l hT_l
  have hT_a_a' := InertDerives.inst_congr_type (der_left hA_eq) ha hT_l
  have ha'_l := der_right ha
  have ha'_r := Derives.defeqDF hA_eq ha'_l
  have hT_lam := S.congr (Derives.lamDF hA hT)
  have hT_a'_eq : Derives t U .safe Γ₀ ((esubst σ.lift T).inst a') ((esubst σ'.lift T).inst a') (.sort v) := by
    have happ : Derives t U .safe Γ₀
        (.app (.lam (esubst σ A) (esubst σ.lift T)) a')
        (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.appDF hT_lam ha'_l
    have hbL : Derives t U .safe Γ₀
        (.app (.lam (esubst σ A) (esubst σ.lift T)) a') ((esubst σ.lift T).inst a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.beta hT_l ha'_l
    have hbR : Derives t U .safe Γ₀
        (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') ((esubst σ'.lift T).inst a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.beta hT_r ha'_r
    exact hbL.symm.trans (happ.trans hbR)
  have he_lam := S.congr (Derives.lamDF hA (der_right h))
  have h3 : Derives t U .safe Γ₀ (esubst (σ.cons a') e₂) (esubst (σ'.cons a') e₂)
      (esubst (σ.cons a) T) := by
    rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
    have happ := Derives.appDF he_lam ha'_l
    have hbL := Derives.beta he₂_l ha'_l
    have hbR := Derives.defeqDF hT_a'_eq.symm (Derives.beta he₂_r ha'_r)
    exact Derives.defeqDF hT_a_a'.symm (hbL.symm.trans (happ.trans hbR))
  exact h1.trans (h2.trans h3)

theorem InertSubstCongr.lift_cdecl {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {A : Expr} {u : VLevel}
    (S : InertSubstCongr t U Γ₀ σ σ' Γ) (hA : Derives t U .safe Γ A A (.sort u)) :
    InertSubstCongr t U (.cdecl (esubst σ A) :: Γ₀) σ.lift σ'.lift (.cdecl A :: Γ) := by
  have h1 : σ.lift = Subst.cons (fun i => (σ i).lift) (.bvar 0) := by
    funext i; cases i <;> rfl
  have h2 : σ'.lift = Subst.cons (fun i => (σ' i).lift) (.bvar 0) := by
    funext i; cases i <;> rfl
  rw [h1, h2]
  refine (S.weak ht (.cdecl (esubst σ A))).cons_cdecl ht hA ?_
  rw [inert_esubst_lift_fun]
  exact Derives.bvar .zeroC

theorem InertSubstCongr.cons_ldecl {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {A v x x' : Expr} {u : VLevel}
    (S : InertSubstCongr t U Γ₀ σ σ' Γ)
    (hA : Derives t U .safe Γ A A (.sort u))
    (hv : Derives t U .safe Γ v v A)
    (hx : Derives t U .safe Γ₀ x (esubst σ v) (esubst σ A))
    (hx' : Derives t U .safe Γ₀ x' (esubst σ' v) (esubst σ' A)) :
    InertSubstCongr t U Γ₀ (σ.cons x) (σ'.cons x') (.ldecl A v :: Γ) := by
  have hctx' : InertCtx t U (.ldecl A v :: Γ) := .ldecl S.ctx hA hv
  have Sl' := S.left.cons_ldecl hx
  have Sr' := S.right.cons_ldecl hx'
  have hA_l := InertDerives.subst_self ht hA S.left
  have hA_r := InertDerives.subst_self ht hA S.right
  have hv_l := InertDerives.subst_self ht hv S.left
  have hv_r := InertDerives.subst_self ht hv S.right
  refine ⟨hctx', Sl', Sr', fun {e₁ e₂ T} h => ?_⟩
  obtain ⟨w, hT⟩ := hctx'.validity ht h
  have hT_l := InertDerives.subst_self ht hT (S.left.lift_ldecl ht.closed)
  have hT_r := InertDerives.subst_self ht hT (S.right.lift_ldecl ht.closed)
  have he₁_l := InertDerives.subst_self ht (der_left h) (S.left.lift_ldecl ht.closed)
  have he₂_r := InertDerives.subst_self ht (der_right h) (S.right.lift_ldecl ht.closed)
  have hlet_mid : Derives t U .safe Γ₀
      (.letE (esubst σ A) (esubst σ v) (esubst σ.lift e₁))
      (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift e₂))
      (esubst σ (T.inst v)) := by
    simpa [esubst] using S.congr (Derives.letDF hA hv h)
  have hT_v_v' : Derives t U .safe Γ₀ (esubst σ (T.inst v)) (esubst σ' (T.inst v)) (.sort w) := by
    have hl : Derives t U .safe Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T))
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift T)) (.sort w) := by
      simpa [esubst, Expr.inst] using S.congr (Derives.letDF hA hv hT)
    have hz1 : Derives t U .safe Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T)) (esubst σ (T.inst v)) (.sort w) := by
      simpa [esubst, Expr.inst] using InertDerives.subst_self ht (Derives.zeta hv hT) S.left
    have hz2 : Derives t U .safe Γ₀
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift T)) (esubst σ' (T.inst v)) (.sort w) := by
      simpa [esubst, Expr.inst] using InertDerives.subst_self ht (Derives.zeta hv hT) S.right
    exact hz1.symm.trans (hl.trans hz2)
  have hT_v_x : Derives t U .safe Γ₀ (esubst σ (T.inst v)) (esubst (σ.cons x) T) (.sort w) := by
    rw [← inst_lift_cons, esubst_inst]
    have hl : Derives t U .safe Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T))
        (.letE (esubst σ A) x (esubst σ.lift T)) (.sort w) := by
      simpa [esubst, Expr.inst] using Derives.letDF hA_l hx.symm hT_l
    have hz1 : Derives t U .safe Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift T))
        ((esubst σ.lift T).inst (esubst σ v)) (.sort w) := by
      simpa [esubst, Expr.inst] using Derives.zeta hv_l hT_l
    have hz2 : Derives t U .safe Γ₀
        (.letE (esubst σ A) x (esubst σ.lift T))
        ((esubst σ.lift T).inst x) (.sort w) := by
      simpa [esubst, Expr.inst] using
        Derives.zeta (der_left hx) (InertDerives.change_ldecl_val ht hx.symm hT_l)
    exact hz1.symm.trans (hl.trans hz2)
  have hT_v'_x' : Derives t U .safe Γ₀ (esubst σ' (T.inst v)) (esubst (σ'.cons x') T) (.sort w) := by
    rw [← inst_lift_cons, esubst_inst]
    have hl : Derives t U .safe Γ₀
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift T))
        (.letE (esubst σ' A) x' (esubst σ'.lift T)) (.sort w) := by
      simpa [esubst, Expr.inst] using Derives.letDF hA_r hx'.symm hT_r
    have hz1 : Derives t U .safe Γ₀
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift T))
        ((esubst σ'.lift T).inst (esubst σ' v)) (.sort w) := by
      simpa [esubst, Expr.inst] using Derives.zeta hv_r hT_r
    have hz2 : Derives t U .safe Γ₀
        (.letE (esubst σ' A) x' (esubst σ'.lift T))
        ((esubst σ'.lift T).inst x') (.sort w) := by
      simpa [esubst, Expr.inst] using
        Derives.zeta (der_left hx') (InertDerives.change_ldecl_val ht hx'.symm hT_r)
    exact hz1.symm.trans (hl.trans hz2)
  have hleft_step : Derives t U .safe Γ₀
      (esubst (σ.cons x) e₁) (.letE (esubst σ A) (esubst σ v) (esubst σ.lift e₁))
      (esubst σ (T.inst v)) := by
    have hl : Derives t U .safe Γ₀
        (.letE (esubst σ A) (esubst σ v) (esubst σ.lift e₁))
        (.letE (esubst σ A) x (esubst σ.lift e₁)) (esubst σ (T.inst v)) := by
      rw [esubst_inst]; exact Derives.letDF hA_l hx.symm he₁_l
    have hz : Derives t U .safe Γ₀
        (.letE (esubst σ A) x (esubst σ.lift e₁))
        (esubst (σ.cons x) e₁) (esubst (σ.cons x) T) := by
      rw [← inst_lift_cons, ← inst_lift_cons]
      exact Derives.zeta (der_left hx) (InertDerives.change_ldecl_val ht hx.symm he₁_l)
    exact (hl.trans (Derives.defeqDF hT_v_x.symm hz)).symm
  have hright_step : Derives t U .safe Γ₀
      (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift e₂))
      (esubst (σ'.cons x') e₂) (esubst σ (T.inst v)) := by
    have hl : Derives t U .safe Γ₀
        (.letE (esubst σ' A) (esubst σ' v) (esubst σ'.lift e₂))
        (.letE (esubst σ' A) x' (esubst σ'.lift e₂)) (esubst σ' (T.inst v)) := by
      rw [esubst_inst]; exact Derives.letDF hA_r hx'.symm he₂_r
    have hz : Derives t U .safe Γ₀
        (.letE (esubst σ' A) x' (esubst σ'.lift e₂))
        (esubst (σ'.cons x') e₂) (esubst (σ'.cons x') T) := by
      rw [← inst_lift_cons, ← inst_lift_cons]
      exact Derives.zeta (der_left hx') (InertDerives.change_ldecl_val ht hx'.symm he₂_r)
    exact Derives.defeqDF hT_v_v'.symm (hl.trans (Derives.defeqDF hT_v'_x'.symm hz))
  exact Derives.defeqDF hT_v_x (hleft_step.trans (hlet_mid.trans hright_step))

theorem InertTypePath.supply_cdecl {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ : List LocalDecl} {A B₁ B₂ x : Expr}
    (p : TypePath t U .safe (.cdecl A :: Γ) B₁ B₂) (hx : Derives t U .safe Γ x x A) :
    TypePath t U .safe Γ (B₁.inst x) (B₂.inst x) :=
  p.map (·.inst x) fun _ _ _ h => ⟨_, h.inst_cdecl ht.closed hx⟩

/-- Deterministic 4-rule weak-head reduction for inert theories (`beta`, `zeta`, `bvarZeta`, `app`). -/
inductive InertWHRed (Γ : List LocalDecl) : Expr → Expr → Prop where
  | beta {A b a} : InertWHRed Γ (.app (.lam A b) a) (b.inst a)
  | zeta {A v b} : InertWHRed Γ (.letE A v b) (b.inst v)
  | bvarZeta {i v A} : LocalValLookup Γ i v A → InertWHRed Γ (.bvar i) v
  | app {f f' a} : InertWHRed Γ f f' → InertWHRed Γ (.app f a) (.app f' a)

theorem InertWHRed.determ {Γ : List LocalDecl} {e e₁ e₂ : Expr}
    (h₁ : InertWHRed Γ e e₁) (h₂ : InertWHRed Γ e e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | beta =>
    cases h₂ with
    | beta => rfl
    | app hf => cases hf
  | zeta => cases h₂; rfl
  | bvarZeta hv₁ =>
    cases h₂ with
    | bvarZeta hv₂ =>
      have hdet : ∀ {Γ : List LocalDecl} {i : Nat} {v₁ A₁ v₂ A₂ : Expr},
          LocalValLookup Γ i v₁ A₁ → LocalValLookup Γ i v₂ A₂ → v₁ = v₂ := by
        intro Γ i v₁ A₁ v₂ A₂ a b
        induction a generalizing v₂ A₂ with
        | zero => cases b; rfl
        | succ _ ih => cases b with | succ b' => exact congrArg Expr.lift (ih b')
      exact hdet hv₁ hv₂
  | app hf₁ ih =>
    cases h₂ with
    | beta => cases hf₁
    | app hf₂ => exact congrArg (Expr.app · _) (ih hf₂)

/-- Reflexive-transitive closure of `InertWHRed`. -/
inductive InertWHRedS (Γ : List LocalDecl) : Expr → Expr → Prop where
  | rfl {e} : InertWHRedS Γ e e
  | step {e₁ e₂ e₃} : InertWHRed Γ e₁ e₂ → InertWHRedS Γ e₂ e₃ → InertWHRedS Γ e₁ e₃

theorem InertWHRedS.single {Γ : List LocalDecl} {e₁ e₂ : Expr} (h : InertWHRed Γ e₁ e₂) :
    InertWHRedS Γ e₁ e₂ := .step h .rfl

theorem InertWHRedS.trans {Γ : List LocalDecl} {e₁ e₂ e₃ : Expr}
    (h₁ : InertWHRedS Γ e₁ e₂) (h₂ : InertWHRedS Γ e₂ e₃) : InertWHRedS Γ e₁ e₃ := by
  induction h₁ with
  | rfl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem InertWHRedS.app {Γ : List LocalDecl} {f f' a : Expr} (h : InertWHRedS Γ f f') :
    InertWHRedS Γ (.app f a) (.app f' a) := by
  induction h with
  | rfl => exact .rfl
  | step hs _ ih => exact .step (.app hs) ih

def InertWHNF (Γ : List LocalDecl) (e : Expr) : Prop := ∀ e', ¬ InertWHRed Γ e e'

theorem InertWHNF.sort {Γ : List LocalDecl} {l : VLevel} : InertWHNF Γ (.sort l) :=
  fun _ h => nomatch h

theorem InertWHNF.forallE {Γ : List LocalDecl} {A B : Expr} : InertWHNF Γ (.forallE A B) :=
  fun _ h => nomatch h

theorem InertWHNF.whRedS {Γ : List LocalDecl} {e e' : Expr}
    (hnf : InertWHNF Γ e) (h : InertWHRedS Γ e e') : e = e' := by
  cases h with
  | rfl => rfl
  | step hs _ => exact absurd hs (hnf _)

theorem InertWHRedS.determ {Γ : List LocalDecl} {e e₁ e₂ : Expr}
    (h₁ : InertWHRedS Γ e e₁) (hnf₁ : InertWHNF Γ e₁)
    (h₂ : InertWHRedS Γ e e₂) (hnf₂ : InertWHNF Γ e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | rfl => exact hnf₁.whRedS h₂
  | step hs₁ _ ih =>
    cases h₂ with
    | rfl => exact absurd hs₁ (hnf₂ _)
    | step hs₂ h₂' =>
      cases InertWHRed.determ hs₁ hs₂
      exact ih hnf₁ h₂' hnf₂

theorem InertWHRedS.determ_l {Γ : List LocalDecl} {e e₁ e₂ : Expr}
    (h₁ : InertWHRedS Γ e e₁) (h₂ : InertWHRedS Γ e e₂) (hnf : InertWHNF Γ e₂) :
    InertWHRedS Γ e₁ e₂ := by
  induction h₁ with
  | rfl => exact h₂
  | step hs₁ _ ih =>
    cases h₂ with
    | rfl => exact absurd hs₁ (hnf _)
    | step hs₂ h₂' =>
      cases InertWHRed.determ hs₁ hs₂
      exact ih h₂'

/-! ## 3. Six-constructor inert finite-shape model `InertLE` and soundness -/

/-- Six-constructor relational shape interpretation `m ≤ ⟦e⟧_ρ` where every constant
and literal denotes `⊥`. -/
inductive InertLE : Valuation → TShape → Expr → Prop where
  | bot {ρ : Valuation} {m : TShape} {e : Expr} :
      m ≤ TShape.bot →
      InertLE ρ m e
  | bvar {ρ : Valuation} {m : TShape} {i : Nat} :
      m ≤ ρ i →
      InertLE ρ m (.bvar i)
  | sort {ρ : Valuation} {m : TShape} {l : VLevel} :
      m ≤ TShape.sort (vlevelNonZero l) →
      InertLE ρ m (.sort l)
  | app {ρ : Valuation} {f a m : TShape} {F X : Expr} :
      InertLE ρ f F →
      InertLE ρ a X →
      m ≤ TShape.app f a →
      InertLE ρ m (.app F X)
  | lam {ρ : Valuation} {n : Nat} {a : WShape n} {f : WShapeFun n} {m : TShape} {A F : Expr} :
      InertLE ρ a.T A →
      WShape.HasDom f a →
      (∀ x : WShape n, x.HasType a → InertLE (ρ.push x.T) (f.app x).T F) →
      m ≤ (WShape.lam' f).T →
      InertLE ρ m (.lam A F)
  | forallE {ρ : Valuation} {n : Nat} {b b' : WShape n} {f : WShapeFun n} {m : TShape}
      {B F : Expr} :
      InertLE ρ b.T B →
      InertLE ρ b'.T B →
      WShape.HasDom f b' →
      (∀ x : WShape n, x.HasType b' → InertLE (ρ.push x.T) (f.app x).T F) →
      m ≤ (WShape.forallE b f).T →
      InertLE ρ m (.forallE B F)

namespace InertLE

theorem mono {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hle : m₁ ≤ m₂) (h : InertLE ρ m₂ e) : InertLE ρ m₁ e := by
  cases h with
  | bot hb => exact .bot (TShape.le_trans hle hb)
  | bvar hb => exact .bvar (TShape.le_trans hle hb)
  | sort hb => exact .sort (TShape.le_trans hle hb)
  | app hf ha hb => exact .app hf ha (TShape.le_trans hle hb)
  | lam ha hd hb hle' => exact .lam ha hd hb (TShape.le_trans hle hle')
  | forallE hb hb' hd hbody hle' => exact .forallE hb hb' hd hbody (TShape.le_trans hle hle')

theorem mono_l {ρ₁ ρ₂ : Valuation} {m : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h : InertLE ρ₁ m e) : InertLE ρ₂ m e := by
  induction h generalizing ρ₂ with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar (TShape.le_trans hb (hρ _))
  | sort hb => exact .sort hb
  | app _ _ hb ihf iha => exact .app (ihf hρ) (iha hρ) hb
  | lam _ hd _ hle iha ihb =>
    exact .lam (iha hρ) hd (fun x hx => ihb x hx (hρ.push (TShape.le_refl _))) hle
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    exact .forallE (ihb hρ) (ihb' hρ) hd
      (fun x hx => ihbody x hx (hρ.push (TShape.le_refl _))) hle

theorem bvar_iff {ρ : Valuation} {m : TShape} {i : Nat} :
    InertLE ρ m (.bvar i) ↔ m ≤ ρ i :=
  ⟨fun h => by cases h with
    | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
    | bvar hb => exact hb,
   .bvar⟩

theorem sort_le {ρ : Valuation} {m : TShape} {l : VLevel}
    (h : InertLE ρ m (.sort l)) : m ≤ TShape.sort (vlevelNonZero l) := by
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | sort hb => exact hb

theorem const_le {ρ : Valuation} {m : TShape} {c : Name} {ls : List VLevel}
    (h : InertLE ρ m (.const c ls)) : m ≤ TShape.bot := by
  cases h with
  | bot hb => exact hb

theorem natToPeano_le {ρ : Valuation} {m : TShape} (k : Nat)
    (h : InertLE ρ m (natToPeano k)) : m ≤ TShape.bot := by
  cases k with
  | zero => exact const_le h
  | succ j =>
    cases h with
    | bot hb => exact hb
    | @app _ f a _ _ _ hf _ hle =>
      have hfb : f ≤ TShape.bot := const_le hf
      have happ := TShape.app_mono hfb (TShape.le_refl a)
      rw [TShape.app_bot_l] at happ
      exact TShape.le_trans hle happ

theorem closedN_iff {e : Expr} {k : Nat} (hc : e.ClosedN k)
    {ρ₁ ρ₂ : Valuation} (hag : ∀ i, i < k → ρ₁ i = ρ₂ i) {m : TShape} :
    InertLE ρ₁ m e ↔ InertLE ρ₂ m e := by
  have dir : ∀ {ρ₁ ρ₂ : Valuation} {m : TShape} {e : Expr} {k : Nat},
      e.ClosedN k → (∀ i, i < k → ρ₁ i = ρ₂ i) → InertLE ρ₁ m e → InertLE ρ₂ m e := by
    intro ρ₁ ρ₂ m e k hc hag h
    induction h generalizing k ρ₂ with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar (hag _ hc ▸ hb)
    | sort hb => exact .sort hb
    | app _ _ hb ihf iha => exact .app (ihf hc.1 hag) (iha hc.2 hag) hb
    | lam _ hd _ hle iha ihb =>
      refine .lam (iha hc.1 hag) hd (fun x hx => ihb x hx hc.2 (fun i hi => ?_)) hle
      cases i with
      | zero => rfl
      | succ j => exact hag j (Nat.lt_of_succ_lt_succ hi)
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      refine .forallE (ihb hc.1 hag) (ihb' hc.1 hag) hd
        (fun x hx => ihbody x hx hc.2 (fun i hi => ?_)) hle
      cases i with
      | zero => rfl
      | succ j => exact hag j (Nat.lt_of_succ_lt_succ hi)
  exact ⟨dir hc hag, dir hc (fun i hi => (hag i hi).symm)⟩

theorem closed_iff {e : Expr} (hc : e.ClosedN 0) {ρ₁ ρ₂ : Valuation} {m : TShape} :
    InertLE ρ₁ m e ↔ InertLE ρ₂ m e :=
  closedN_iff hc (fun _ h => absurd h (Nat.not_lt_zero _))

theorem liftN_iff {ρ₁ ρ₂ : Valuation} {n k : Nat} {m : TShape} {e : Expr}
    (h1 : ∀ i, i < k → ρ₁ i = ρ₂ i)
    (h2 : ∀ i, k ≤ i → ρ₁ i = ρ₂ (n + i)) :
    InertLE ρ₁ m e ↔ InertLE ρ₂ m (e.liftN n k) := by
  constructor
  · intro h
    induction h generalizing k ρ₂ with
    | bot hb => exact .bot hb
    | @bvar ρ m i hb =>
      simp only [Expr.liftN, Lean4Lean.liftVar]
      split
      · next hlt => exact .bvar (h1 i hlt ▸ hb)
      · next hge => exact .bvar (h2 i (Nat.le_of_not_lt hge) ▸ hb)
    | sort hb => exact .sort hb
    | app _ _ hb ihf iha => exact .app (ihf h1 h2) (iha h1 h2) hb
    | lam _ hd _ hle iha ihb =>
      refine .lam (iha h1 h2) hd (fun x hx => ihb x hx (fun i hi => ?_) (fun i hi => ?_)) hle
      · cases i with
        | zero => rfl
        | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hi)
      · cases i with
        | zero => omega
        | succ j =>
          have hj : k ≤ j := Nat.le_of_succ_le_succ hi
          simpa [Valuation.push, Nat.add_succ] using h2 j hj
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      refine .forallE (ihb h1 h2) (ihb' h1 h2) hd
        (fun x hx => ihbody x hx (fun i hi => ?_) (fun i hi => ?_)) hle
      · cases i with
        | zero => rfl
        | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hi)
      · cases i with
        | zero => omega
        | succ j =>
          have hj : k ≤ j := Nat.le_of_succ_le_succ hi
          simpa [Valuation.push, Nat.add_succ] using h2 j hj
  · intro h
    generalize heq : e.liftN n k = e' at h
    induction h generalizing e k ρ₁ with
    | bot hb => exact .bot hb
    | bvar hb =>
      cases e with
      | bvar j =>
        simp only [Expr.liftN, Lean4Lean.liftVar] at heq
        split at heq
        · next hlt => cases heq; exact .bvar (h1 _ hlt ▸ hb)
        · next hge => cases heq; exact .bvar (h2 _ (Nat.le_of_not_lt hge) ▸ hb)
      | _ => cases heq
    | sort hb =>
      cases e with
      | sort l => cases heq; exact .sort hb
      | _ => cases heq
    | app _ _ hb ihf iha =>
      cases e with
      | app F' X' =>
        cases heq
        exact .app (ihf h1 h2 rfl) (iha h1 h2 rfl) hb
      | _ => cases heq
    | lam _ hd _ hle iha ihb =>
      cases e with
      | lam A' F' =>
        cases heq
        refine .lam (iha h1 h2 rfl) hd
          (fun x hx => ihb x hx (fun i hi => ?_) (fun i hi => ?_) rfl) hle
        · cases i with
          | zero => rfl
          | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hi)
        · cases i with
          | zero => omega
          | succ j =>
            have hj : k ≤ j := Nat.le_of_succ_le_succ hi
            simpa [Valuation.push, Nat.add_succ] using h2 j hj
      | _ => cases heq
    | forallE _ _ hd _ hle ihb ihb' ihbody =>
      cases e with
      | forallE B' F' =>
        cases heq
        refine .forallE (ihb h1 h2 rfl) (ihb' h1 h2 rfl) hd
          (fun x hx => ihbody x hx (fun i hi => ?_) (fun i hi => ?_) rfl) hle
        · cases i with
          | zero => rfl
          | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hi)
        · cases i with
          | zero => omega
          | succ j =>
            have hj : k ≤ j := Nat.le_of_succ_le_succ hi
            simpa [Valuation.push, Nat.add_succ] using h2 j hj
      | _ => cases heq

theorem weak_iff {ρ : Valuation} {x m : TShape} {e : Expr} :
    InertLE (ρ.push x) m e.lift ↔ InertLE ρ m e :=
  (liftN_iff (n := 1) (k := 0) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun i _ => by simp [Valuation.push, Nat.one_add])).symm

theorem weak {ρ : Valuation} {x m : TShape} {e : Expr} (h : InertLE ρ m e) :
    InertLE (ρ.push x) m e.lift := weak_iff.2 h

theorem subst_of {ρ ρ' : Valuation} {m : TShape} {M : Expr} {σ : Subst}
    (hM : InertLE ρ' m M) (hσ : ∀ i, InertLE ρ (ρ' i) (σ i)) :
    InertLE ρ m (esubst σ M) := by
  induction hM generalizing ρ σ with
  | bot hb => exact .bot hb
  | bvar hb => exact (hσ _).mono hb
  | sort hb => exact .sort hb
  | app _ _ hb ihf iha => exact .app (ihf hσ) (iha hσ) hb
  | lam _ hd _ hle iha ihb =>
    refine .lam (iha hσ) hd (fun x hx => ihb x hx fun i => ?_) hle
    cases i with
    | zero => exact .bvar (TShape.le_refl _)
    | succ j => exact (hσ j).weak
  | forallE _ _ hd _ hle ihb ihb' ihbody =>
    refine .forallE (ihb hσ) (ihb' hσ) hd (fun x hx => ihbody x hx fun i => ?_) hle
    cases i with
    | zero => exact .bvar (TShape.le_refl _)
    | succ j => exact (hσ j).weak

theorem inst_of {ρ : Valuation} {a m : TShape} {F A : Expr}
    (hF : InertLE (ρ.push a) m F) (hA : InertLE ρ a A) : InertLE ρ m (F.inst A) := by
  rw [inst_eq_esubst, Subst.liftAt_zero]
  refine subst_of hF fun i => ?_
  cases i with
  | zero => exact hA
  | succ j => exact .bvar (TShape.le_refl _)

theorem lam_inv' {ρ : Valuation} {n : Nat} {f : WShapeFun n} {A F : Expr}
    (h : InertLE ρ (WShape.lam' f).T (.lam A F)) (x : WShape n) :
    InertLE (ρ.push x.T) (f.app x).T F := by
  by_cases hnz : ShapeFun.NonZero f.1
  · cases h with
    | bot hb =>
      have hlam : WShape.lam' f = WShape.lam f hnz := by unfold WShape.lam'; simp [hnz]
      rw [hlam] at hb
      have := TShape.le_bot.1 hb; cases this
    | @lam _ m a g _ _ _ _ hd hbody hle =>
      have hlam : WShape.lam' f = WShape.lam f hnz := by unfold WShape.lam'; simp [hnz]
      rw [hlam] at hle
      obtain ⟨p, hp_le, hp_ty, hgx⟩ := WShape.HasDom.elim_T hd x.T
      have hfx_le : (f.app x).T ≤ (g.app p).T := by
        have h1 := TShape.app_lam_eqv f hnz x
        have h2 := TShape.app_mono hle (TShape.le_refl x.T)
        exact TShape.le_trans h1.2 (TShape.le_trans h2 hgx)
      exact ((hbody p hp_ty).mono hfx_le).mono_l ((Valuation.LE.refl ρ).push hp_le)
  · rw [WShapeFun.app_of_not_nonZero hnz x]
    exact .bot (TShape.le_bot.2 rfl)

theorem lam_inv {ρ : Valuation} {n : Nat} {f : WShapeFun n} {A F X : Expr} {x : WShape n}
    (h : InertLE ρ (WShape.lam' f).T (.lam A F)) (hx : InertLE ρ x.T X) :
    InertLE ρ (f.app x).T (F.inst X) :=
  inst_of (lam_inv' h x) hx

theorem forallE_inv' {ρ : Valuation} {n : Nat} {b : WShape n} {f : WShapeFun n} {B F : Expr}
    (h : InertLE ρ (WShape.forallE b f).T (.forallE B F)) :
    InertLE ρ b.T B ∧ ∀ x : WShape n, InertLE (ρ.push x.T) (f.app x).T F := by
  cases h with
  | bot hb => have := TShape.le_bot.1 hb; cases this
  | @forallE _ m b₀ b₀' g _ _ _ hb₀ _ hd hbody hle =>
    rcases TShape.le_forallE_inv hle with hbot | ⟨n', b', f', heq, hb_le, hf_le⟩
    · have := TShape.le_bot.1 hbot; cases this
    · have hnn : n = n' := Nat.succ.inj (congrArg Sigma.fst heq)
      subst hnn
      have hpair := eq_of_heq (Sigma.mk.inj heq).2
      have hval := ShapeS.forallE.inj (congrArg Subtype.val hpair)
      have hb_eq : b = b' := Subtype.ext hval.1
      have hf_eq : f = f' := Subtype.ext hval.2
      subst hb_eq; subst hf_eq
      refine ⟨hb₀.mono hb_le, fun x => ?_⟩
      let K := max n m
      have hnK : n ≤ K := Nat.le_max_left n m
      have hmK : m ≤ K := Nat.le_max_right n m
      have hstep1 : (f.app x).T ≤ ((f.lift K hnK).app (x.lift K hnK)).T := by
        rw [← WShapeFun.lift_app f x hnK]; exact (TShape.lift_eqv hnK).1
      have hstep2 : ((f.lift K hnK).app (x.lift K hnK)).T ≤ ((g.lift K hmK).app (x.lift K hnK)).T :=
        WShape.le_to_T (WShapeFun.app_mono_l hf_le (x.lift K hnK))
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (g.lift K hmK).2.app_spec (x.lift K hnK).2
      obtain ⟨⟨ox, oy⟩, hom, hp⟩ := List.mem_map.1 hm0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have hwox := (g.2.2 (ox, oy) hom).1
      have hwoy := (g.2.2 (ox, oy) hom).2
      let oxw : WShape m := ⟨ox, hwox⟩
      let oyw : WShape m := ⟨oy, hwoy⟩
      obtain ⟨p, hp_le, hp_ty, hp_app⟩ := hd.app_witness oxw
      have hle_y : ((g.lift K hmK).app (x.lift K hnK)).T ≤ (g.app p).T := by
        have heq' : (g.lift K hmK).app (x.lift K hnK) = oyw.lift K hmK := Subtype.ext heq0
        rw [heq']
        exact TShape.le_trans (TShape.lift_eqv hmK).2
          (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := oxw) (y := oyw) hom) hp_app))
      have hp_le_x : p.T ≤ x.T := by
        have hox_le : oxw.T ≤ x.T :=
          (TShape.LE.def hmK hnK).2 hx0
        exact TShape.le_trans (WShape.le_to_T hp_le) hox_le
      exact ((hbody p hp_ty).mono (TShape.le_trans hstep1 (TShape.le_trans hstep2 hle_y))).mono_l
        ((Valuation.LE.refl ρ).push hp_le_x)

theorem forallE_inv {ρ : Valuation} {n : Nat} {b : WShape n} {f : WShapeFun n} {B F : Expr}
    (h : InertLE ρ (WShape.forallE b f).T (.forallE B F)) :
    InertLE ρ b.T B ∧ ∀ {a : WShape n} {A : Expr},
      InertLE ρ a.T A → InertLE ρ (f.app a).T (F.inst A) :=
  ⟨(forallE_inv' h).1, fun ha => inst_of ((forallE_inv' h).2 _) ha⟩

theorem forallE_single {ρ : Valuation} {n : Nat} {a x t : WShape n} {A B : Expr}
    (ha : InertLE ρ a.T A) (hx : x.HasType a) (ht : InertLE (ρ.push x.T) t.T B) :
    InertLE ρ (WShape.forallE a (WShapeFun.single x t)).T (.forallE A B) := by
  refine .forallE ha ha (WShape.HasDom.single hx) (fun z _ => ?_) (TShape.le_refl _)
  by_cases hxz : x ≤ z
  · rw [WShapeFun.app_single_ge hxz]
    exact ht.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hxz))
  · rw [WShapeFun.app_single_not_ge hxz]
    exact .bot (TShape.le_bot.2 rfl)

theorem forallE_shape_cases0 {ρ : Valuation} {B F : Expr} {a : WShape 0}
    (h : InertLE ρ a.T (.forallE B F)) : a = WShape.bot := by
  cases h with
  | bot hb => exact TShape.le_bot.1 hb
  | forallE _ _ _ _ hle =>
    rcases TShape.le_forallE_inv hle with hb | ⟨m, _, _, heq, _, _⟩
    · exact TShape.le_bot.1 hb
    · have h0 : (0 : Nat) = m + 1 := congrArg Sigma.fst heq; cases h0

theorem forallE_shape_casesS {ρ : Valuation} {B F : Expr} {k : Nat} {a : WShape (k + 1)}
    (h : InertLE ρ a.T (.forallE B F)) (ha : a.HasType WShape.type) :
    a = WShape.bot ∨ ∃ d f, a = WShape.forallE d f ∧ WShape.HasTypePi f d true := by
  cases h with
  | bot hb => exact Or.inl (TShape.le_bot.1 hb)
  | forallE _ _ _ _ hle =>
    rcases TShape.le_forallE_inv hle with hb | ⟨m, b', f', heq, _, _⟩
    · exact Or.inl (TShape.le_bot.1 hb)
    · have hkm : k = m := Nat.succ.inj (congrArg Sigma.fst heq)
      subst hkm
      have haeq : a = WShape.forallE b' f' := eq_of_heq (Sigma.mk.inj heq).2
      subst haeq
      exact Or.inr ⟨b', f', rfl, WShape.HasType.forallE_sort.1 ha⟩

theorem compat_join {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h1 : InertLE ρ₁ m₁ e) (h2 : InertLE ρ₂ m₂ e) :
    ∃ hc : m₁.Compat m₂, InertLE ρ₂ (TShape.join m₁ m₂ hc) e := by
  have mk : ∀ {ρ : Valuation} {a₁ a₂ m : TShape} {e : Expr},
      a₁ ≤ m → a₂ ≤ m → InertLE ρ m e →
      ∃ hc : a₁.Compat a₂, InertLE ρ (TShape.join a₁ a₂ hc) e := fun h1 h2 hm =>
    let hc := (TShape.compat_refl _).mono h1 h2
    ⟨hc, hm.mono (TShape.join_lub hc h1 h2)⟩
  have bot_r : ∀ {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr},
      ρ₁.LE ρ₂ → InertLE ρ₁ m₁ e → m₂ ≤ TShape.bot →
      ∃ hc : m₁.Compat m₂, InertLE ρ₂ (TShape.join m₁ m₂ hc) e := fun hρ h1 hb2 =>
    mk (TShape.le_refl _) (TShape.le_trans hb2 (TShape.bot_le _)) (h1.mono_l hρ)
  induction h1 generalizing ρ₂ m₂ with
  | bot hb1 =>
    exact mk (TShape.le_trans hb1 (TShape.bot_le _)) (TShape.le_refl _) h2
  | bvar hb1 =>
    exact mk (TShape.le_trans hb1 (hρ _)) (bvar_iff.1 h2) (.bvar (TShape.le_refl _))
  | sort hb1 =>
    exact mk hb1 (sort_le h2) (.sort (TShape.le_refl _))
  | app _ _ hb₁ ihf iha =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.app ‹_› ‹_› hb₁) hb2
    | app hf₂ ha₂ hb₂ =>
      obtain ⟨hcf, hfj⟩ := ihf hρ hf₂
      obtain ⟨hca, haj⟩ := iha hρ ha₂
      exact mk (TShape.le_trans hb₁ (TShape.app_mono (TShape.join_le_l hcf) (TShape.join_le_l hca)))
        (TShape.le_trans hb₂ (TShape.app_mono (TShape.join_le_r hcf) (TShape.join_le_r hca)))
        (.app hfj haj (TShape.le_refl _))
  | @lam _ n₁ a₁ f₁ m₁ A F ha₁ hd₁ hbody₁ hle₁ iha ihb =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.lam ha₁ hd₁ hbody₁ hle₁) hb2
    | @lam _ n₂ a₂ f₂ m₂ _ _ ha₂ hd₂ hbody₂ hle₂ =>
      obtain ⟨hca, haJ⟩ := iha hρ ha₂
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hC : ∀ (x₁ y₁ : WShape n₁) (x₂ y₂ : WShape n₂),
          (x₁.1, y₁.1) ∈ f₁.1 → (x₂.1, y₂.1) ∈ f₂.1 → (hcx : x₁.T.Compat x₂.T) →
          ∃ hcy : y₁.T.Compat y₂.T,
            InertLE (ρ₂.push (TShape.join x₁.T x₂.T hcx)) (TShape.join y₁.T y₂.T hcy) F := by
        intro x₁ y₁ x₂ y₂ hm₁ hm₂ hcx
        obtain ⟨x₁', hx1le, hx1ty, hx1app⟩ := hd₁.app_witness x₁
        obtain ⟨x₂', hx2le, hx2ty, hx2app⟩ := hd₂.app_witness x₂
        have hx1leT := TShape.le_trans (WShape.le_to_T hx1le) (TShape.join_le_l hcx)
        have hx2leT := TShape.le_trans (WShape.le_to_T hx2le) (TShape.join_le_r hcx)
        have hi2 := (hbody₂ x₂' hx2ty).mono_l ((Valuation.LE.refl ρ₂).push hx2leT)
        obtain ⟨hc', hj'⟩ := ihb x₁' hx1ty (hρ.push hx1leT) hi2
        have hy1_le := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₁) (y := y₁) hm₁) hx1app)
        have hy2_le := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₂) (y := y₂) hm₂) hx2app)
        exact mk (TShape.le_trans hy1_le (TShape.join_le_l hc'))
          (TShape.le_trans hy2_le (TShape.join_le_r hc')) hj'
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        let ox1w : WShape n₁ := ⟨ox₁, (f₁.2.2 (ox₁, oy₁) hom₁).1⟩
        let oy1w : WShape n₁ := ⟨oy₁, (f₁.2.2 (ox₁, oy₁) hom₁).2⟩
        let ox2w : WShape n₂ := ⟨ox₂, (f₂.2.2 (ox₂, oy₂) hom₂).1⟩
        let oy2w : WShape n₂ := ⟨oy₂, (f₂.2.2 (ox₂, oy₂) hom₂).2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        obtain ⟨hcy, _⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        exact (TShape.Compat.def le1 le2).1 hcy
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hcaW : (a₁.lift k le1).Compat (a₂.lift k le2) := (TShape.Compat.def le1 le2).1 hca
      let aJW : WShape k := (a₁.lift k le1).join (a₂.lift k le2) hcaW
      have hdJ : WShape.HasDom fJ aJW :=
        WShape.HasDom.join hcf hcaW ((WShape.HasDom.lift_iff le1).2 hd₁) ((WShape.HasDom.lift_iff le2).2 hd₂)
      have hbodyJ : ∀ x : WShape k, x.HasType aJW → InertLE (ρ₂.push x.T) (fJ.app x).T F := by
        intro x _
        obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := (f₁.lift k le1).2.app_spec x.2
        obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := (f₂.lift k le2).2.app_spec x.2
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm1
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        let ox1w : WShape n₁ := ⟨ox₁, (f₁.2.2 (ox₁, oy₁) hom₁).1⟩
        let oy1w : WShape n₁ := ⟨oy₁, (f₁.2.2 (ox₁, oy₁) hom₁).2⟩
        let ox2w : WShape n₂ := ⟨ox₂, (f₂.2.2 (ox₂, oy₂) hom₂).1⟩
        let oy2w : WShape n₂ := ⟨oy₂, (f₂.2.2 (ox₂, oy₂) hom₂).2⟩
        have hx1T : ox1w.T ≤ x.T :=
          (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx1)
        have hx2T : ox2w.T ≤ x.T :=
          (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx2)
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.compat_refl x.T).mono hx1T hx2T
        obtain ⟨hcy, hjy⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        have hfj_le : (fJ.app x).T ≤ TShape.join oy1w.T oy2w.T hcy := by
          have hstep := WShapeFun.app_join_le hcf x
          have hcyW := WShapeFun.app_compat hcf x
          have h1eq : (f₁.lift k le1).app x = oy1w.lift k le1 := Subtype.ext heq1
          have h2eq : (f₂.lift k le2).app x = oy2w.lift k le2 := Subtype.ext heq2
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_refl k)).2 ?_
          dsimp only [WShape.T, TShape.join]; rw [WShape.lift_self, WShape.lift_self]
          exact WShape.le_trans hstep (by
            have : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcyW).1 =
              (oy1w.lift k le1).1.join (oy2w.lift k le2).1 := by simp [WShape.join, h1eq, h2eq]
            change (WShape.join ((f₁.lift k le1).app x) ((f₂.lift k le2).app x) hcyW).1 ≤ _
            rw [this]; exact Shape.le_refl _)
        exact (hjy.mono hfj_le).mono_l ((Valuation.LE.refl ρ₂).push (TShape.join_lub hcxT hx1T hx2T))
      refine mk ?_ ?_ (.lam haJ hdJ hbodyJ (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_lam' le1]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_l hcf))
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_lam' le2]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_r hcf))
  | @forallE _ n₁ b₁ b₁' f₁ m₁ B F hb₁ hb₁' hd₁ hbody₁ hle₁ ihb ihb' ihbody =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.forallE hb₁ hb₁' hd₁ hbody₁ hle₁) hb2
    | @forallE _ n₂ b₂ b₂' f₂ m₂ _ _ hb₂ hb₂' hd₂ hbody₂ hle₂ =>
      obtain ⟨hcb, hbJ⟩ := ihb hρ hb₂
      obtain ⟨hcb', hb'J⟩ := ihb' hρ hb₂'
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hC : ∀ (x₁ y₁ : WShape n₁) (x₂ y₂ : WShape n₂),
          (x₁.1, y₁.1) ∈ f₁.1 → (x₂.1, y₂.1) ∈ f₂.1 → (hcx : x₁.T.Compat x₂.T) →
          ∃ hcy : y₁.T.Compat y₂.T,
            InertLE (ρ₂.push (TShape.join x₁.T x₂.T hcx)) (TShape.join y₁.T y₂.T hcy) F := by
        intro x₁ y₁ x₂ y₂ hm₁ hm₂ hcx
        obtain ⟨x₁', hx1le, hx1ty, hx1app⟩ := hd₁.app_witness x₁
        obtain ⟨x₂', hx2le, hx2ty, hx2app⟩ := hd₂.app_witness x₂
        have hx1leT := TShape.le_trans (WShape.le_to_T hx1le) (TShape.join_le_l hcx)
        have hx2leT := TShape.le_trans (WShape.le_to_T hx2le) (TShape.join_le_r hcx)
        have hi2 := (hbody₂ x₂' hx2ty).mono_l ((Valuation.LE.refl ρ₂).push hx2leT)
        obtain ⟨hc', hj'⟩ := ihbody x₁' hx1ty (hρ.push hx1leT) hi2
        have hy1_le := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₁) (y := y₁) hm₁) hx1app)
        have hy2_le := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₂) (y := y₂) hm₂) hx2app)
        exact mk (TShape.le_trans hy1_le (TShape.join_le_l hc'))
          (TShape.le_trans hy2_le (TShape.join_le_r hc')) hj'
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        let ox1w : WShape n₁ := ⟨ox₁, (f₁.2.2 (ox₁, oy₁) hom₁).1⟩
        let oy1w : WShape n₁ := ⟨oy₁, (f₁.2.2 (ox₁, oy₁) hom₁).2⟩
        let ox2w : WShape n₂ := ⟨ox₂, (f₂.2.2 (ox₂, oy₂) hom₂).1⟩
        let oy2w : WShape n₂ := ⟨oy₂, (f₂.2.2 (ox₂, oy₂) hom₂).2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        obtain ⟨hcy, _⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        exact (TShape.Compat.def le1 le2).1 hcy
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hcbW : (b₁.lift k le1).Compat (b₂.lift k le2) := (TShape.Compat.def le1 le2).1 hcb
      have hcb'W : (b₁'.lift k le1).Compat (b₂'.lift k le2) := (TShape.Compat.def le1 le2).1 hcb'
      let bJW : WShape k := (b₁.lift k le1).join (b₂.lift k le2) hcbW
      let b'JW : WShape k := (b₁'.lift k le1).join (b₂'.lift k le2) hcb'W
      have hdJ : WShape.HasDom fJ b'JW :=
        WShape.HasDom.join hcf hcb'W ((WShape.HasDom.lift_iff le1).2 hd₁) ((WShape.HasDom.lift_iff le2).2 hd₂)
      have hbodyJ : ∀ x : WShape k, x.HasType b'JW → InertLE (ρ₂.push x.T) (fJ.app x).T F := by
        intro x _
        obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := (f₁.lift k le1).2.app_spec x.2
        obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := (f₂.lift k le2).2.app_spec x.2
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm1
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        let ox1w : WShape n₁ := ⟨ox₁, (f₁.2.2 (ox₁, oy₁) hom₁).1⟩
        let oy1w : WShape n₁ := ⟨oy₁, (f₁.2.2 (ox₁, oy₁) hom₁).2⟩
        let ox2w : WShape n₂ := ⟨ox₂, (f₂.2.2 (ox₂, oy₂) hom₂).1⟩
        let oy2w : WShape n₂ := ⟨oy₂, (f₂.2.2 (ox₂, oy₂) hom₂).2⟩
        have hx1T : ox1w.T ≤ x.T :=
          (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx1)
        have hx2T : ox2w.T ≤ x.T :=
          (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx2)
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.compat_refl x.T).mono hx1T hx2T
        obtain ⟨hcy, hjy⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        have hfj_le : (fJ.app x).T ≤ TShape.join oy1w.T oy2w.T hcy := by
          have hstep := WShapeFun.app_join_le hcf x
          have hcyW := WShapeFun.app_compat hcf x
          have h1eq : (f₁.lift k le1).app x = oy1w.lift k le1 := Subtype.ext heq1
          have h2eq : (f₂.lift k le2).app x = oy2w.lift k le2 := Subtype.ext heq2
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_refl k)).2 ?_
          dsimp only [WShape.T, TShape.join]; rw [WShape.lift_self, WShape.lift_self]
          exact WShape.le_trans hstep (by
            have : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcyW).1 =
              (oy1w.lift k le1).1.join (oy2w.lift k le2).1 := by simp [WShape.join, h1eq, h2eq]
            change (WShape.join ((f₁.lift k le1).app x) ((f₂.lift k le2).app x) hcyW).1 ≤ _
            rw [this]; exact Shape.le_refl _)
        exact (hjy.mono hfj_le).mono_l ((Valuation.LE.refl ρ₂).push (TShape.join_lub hcxT hx1T hx2T))
      refine mk ?_ ?_ (.forallE hbJ hb'J hdJ hbodyJ (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_forallE le1]
        exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨WShape.join_le_l hcbW, WShapeFun.join_le_l hcf⟩)
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_forallE le2]
        exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨WShape.join_le_r hcbW, WShapeFun.join_le_r hcf⟩)

theorem compat {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (h1 : InertLE ρ m₁ e) (h2 : InertLE ρ m₂ e) : m₁.Compat m₂ :=
  (compat_join (Valuation.LE.refl ρ) h1 h2).1

theorem join {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (h1 : InertLE ρ m₁ e) (h2 : InertLE ρ m₂ e) :
    InertLE ρ (TShape.join m₁ m₂ (compat h1 h2)) e :=
  (compat_join (Valuation.LE.refl ρ) h1 h2).2

theorem subst_inv {ρ : Valuation} {m : TShape} {M : Expr} {σ : Subst}
    (h : InertLE ρ m (esubst σ M)) :
    ∃ ρ', InertLE ρ' m M ∧ ∀ i, InertLE ρ (ρ' i) (σ i) := by
  have bvarCase : ∀ {ρ : Valuation} {m : TShape} {j : Nat} {σ : Subst},
      InertLE ρ m (σ j) →
      ∃ ρ', InertLE ρ' m (.bvar j) ∧ ∀ i, InertLE ρ (ρ' i) (σ i) := by
    intro ρ m j σ hN
    refine ⟨fun k => if k = j then m else TShape.bot, .bvar (by simp [TShape.le_refl]), fun k => ?_⟩
    by_cases hk : k = j
    · subst hk; simpa using hN
    · simp [hk]; exact .bot (TShape.le_refl _)
  generalize heq : esubst σ M = N at h
  induction h generalizing M σ with
  | bot hb => exact ⟨Valuation.nil, .bot hb, fun _ => .bot (TShape.le_refl _)⟩
  | bvar hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .bvar hb)
    | _ => cases heq
  | sort hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .sort hb)
    | sort l => cases heq; exact ⟨Valuation.nil, .sort hb, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | app hf ha hb ihf iha =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .app hf ha hb)
    | app F' X' =>
      cases heq
      obtain ⟨ρ₁, hF, hσ₁⟩ := ihf rfl
      obtain ⟨ρ₂, hX, hσ₂⟩ := iha rfl
      have hc : ρ₁.Compat ρ₂ := fun i => compat (hσ₁ i) (hσ₂ i)
      refine ⟨ρ₁.join ρ₂ hc, .app (hF.mono_l (Valuation.join_le_l hc))
        (hX.mono_l (Valuation.join_le_r hc)) hb, fun i => join (hσ₁ i) (hσ₂ i)⟩
    | _ => cases heq
  | @lam ρ n a f m A F ha hd hbody hle iha ihb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .lam ha hd hbody hle)
    | lam A' F' =>
      cases heq
      have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ f.1),
          ∃ ρ', InertLE ρ' (WShape.T ⟨p.2, (f.2.2 p hp).2⟩) F' ∧
          ∀ i, InertLE (ρ.push (WShape.T ⟨p.1, (f.2.2 p hp).1⟩)) (ρ' i) (σ.lift i) := by
        intro p hp
        let p1w : WShape n := ⟨p.1, (f.2.2 p hp).1⟩
        let p2w : WShape n := ⟨p.2, (f.2.2 p hp).2⟩
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨ρx, hFx, hσx⟩ := ihb x' hx'ty rfl
        have hple := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
        exact ⟨ρx, hFx.mono hple, fun i => (hσx i).mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hx'le))⟩
      obtain ⟨ρA, hA', hσA⟩ := iha rfl
      have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
          ∃ ρ', InertLE ρ' a.T A' ∧ (∀ i, InertLE ρ (ρ' i) (σ i)) ∧
            ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              InertLE (ρ'.push (WShape.T ⟨p.1, (f.2.2 p (hsub p hp)).1⟩))
                (WShape.T ⟨p.2, (f.2.2 p (hsub p hp)).2⟩) F' := by
        intro fl
        induction fl with
        | nil => intro _; exact ⟨ρA, hA', hσA, fun _ h => absurd h List.not_mem_nil⟩
        | cons p fl ih =>
          intro hsub
          obtain ⟨ρ₁, hFp, hσ₁⟩ := hpair p (hsub p List.mem_cons_self)
          obtain ⟨ρ₂, hA₂, hσ₂, htl⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          let ρ₁' : Valuation := fun i => ρ₁ (i + 1)
          have hσ₁' : ∀ i, InertLE ρ (ρ₁' i) (σ i) := fun i => weak_iff.1 (hσ₁ (i + 1))
          have hc : ρ₁'.Compat ρ₂ := fun i => compat (hσ₁' i) (hσ₂ i)
          refine ⟨ρ₁'.join ρ₂ hc, hA₂.mono_l (Valuation.join_le_r hc),
            fun i => join (hσ₁' i) (hσ₂ i), fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine hFp.mono_l fun i => ?_
            cases i with
            | zero =>
              have h0 := hσ₁ 0; simp only [Subst.lift] at h0
              have hle : ρ₁ 0 ≤ _ := bvar_iff.1 h0
              exact hle
            | succ j => exact Valuation.join_le_l hc j
          · exact (htl q hq').mono_l ((Valuation.join_le_r hc).push (TShape.le_refl _))
      obtain ⟨ρ', hA', hσ', hF'⟩ := hfold f.1 (fun _ h => h)
      refine ⟨ρ', .lam hA' hd (fun x _ => ?_) hle, hσ'⟩
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hfx : f.app x = ⟨y0, (f.2.2 (x0, y0) hm0).2⟩ := Subtype.ext heq0
      rw [hfx]
      exact (hF' (x0, y0) hm0).mono_l
        ((Valuation.LE.refl ρ').push (WShape.le_to_T (x := ⟨x0, (f.2.2 (x0, y0) hm0).1⟩) hx0))
    | _ => cases heq
  | @forallE ρ n b b' f m B F hb hb' hd hbody hle ihb ihb' ihbody =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .forallE hb hb' hd hbody hle)
    | forallE B' F' =>
      cases heq
      have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ f.1),
          ∃ ρ', InertLE ρ' (WShape.T ⟨p.2, (f.2.2 p hp).2⟩) F' ∧
          ∀ i, InertLE (ρ.push (WShape.T ⟨p.1, (f.2.2 p hp).1⟩)) (ρ' i) (σ.lift i) := by
        intro p hp
        let p1w : WShape n := ⟨p.1, (f.2.2 p hp).1⟩
        let p2w : WShape n := ⟨p.2, (f.2.2 p hp).2⟩
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨ρx, hFx, hσx⟩ := ihbody x' hx'ty rfl
        have hple := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
        exact ⟨ρx, hFx.mono hple, fun i => (hσx i).mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hx'le))⟩
      obtain ⟨ρ₁, hB₁, hσ₁⟩ := ihb rfl
      obtain ⟨ρ₂, hB₂, hσ₂⟩ := ihb' rfl
      have hc0 : ρ₁.Compat ρ₂ := fun i => compat (hσ₁ i) (hσ₂ i)
      let ρ0 := ρ₁.join ρ₂ hc0
      have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
          ∃ ρ', InertLE ρ' b.T B' ∧ InertLE ρ' b'.T B' ∧
            (∀ i, InertLE ρ (ρ' i) (σ i)) ∧
            ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              InertLE (ρ'.push (WShape.T ⟨p.1, (f.2.2 p (hsub p hp)).1⟩))
                (WShape.T ⟨p.2, (f.2.2 p (hsub p hp)).2⟩) F' := by
        intro fl
        induction fl with
        | nil =>
          intro _
          exact ⟨ρ0, hB₁.mono_l (Valuation.join_le_l hc0), hB₂.mono_l (Valuation.join_le_r hc0),
            fun i => join (hσ₁ i) (hσ₂ i), fun _ h => absurd h List.not_mem_nil⟩
        | cons p fl ih =>
          intro hsub
          obtain ⟨ρp, hFp, hσp⟩ := hpair p (hsub p List.mem_cons_self)
          obtain ⟨ρr, hBr, hBr', hσr, htl⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          let ρp' : Valuation := fun i => ρp (i + 1)
          have hσp' : ∀ i, InertLE ρ (ρp' i) (σ i) := fun i => weak_iff.1 (hσp (i + 1))
          have hc : ρp'.Compat ρr := fun i => compat (hσp' i) (hσr i)
          refine ⟨ρp'.join ρr hc, hBr.mono_l (Valuation.join_le_r hc),
            hBr'.mono_l (Valuation.join_le_r hc), fun i => join (hσp' i) (hσr i), fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine hFp.mono_l fun i => ?_
            cases i with
            | zero =>
              have h0 := hσp 0; simp only [Subst.lift] at h0
              have hle : ρp 0 ≤ _ := bvar_iff.1 h0
              exact hle
            | succ j => exact Valuation.join_le_l hc j
          · exact (htl q hq').mono_l ((Valuation.join_le_r hc).push (TShape.le_refl _))
      obtain ⟨ρ', hB', hB'', hσ', hF'⟩ := hfold f.1 (fun _ h => h)
      refine ⟨ρ', .forallE hB' hB'' hd (fun x _ => ?_) hle, hσ'⟩
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hfx : f.app x = ⟨y0, (f.2.2 (x0, y0) hm0).2⟩ := Subtype.ext heq0
      rw [hfx]
      exact (hF' (x0, y0) hm0).mono_l
        ((Valuation.LE.refl ρ').push (WShape.le_to_T (x := ⟨x0, (f.2.2 (x0, y0) hm0).1⟩) hx0))
    | _ => cases heq

theorem subst_iff {ρ : Valuation} {m : TShape} {M : Expr} {σ : Subst} :
    InertLE ρ m (esubst σ M) ↔ ∃ ρ', InertLE ρ' m M ∧ ∀ i, InertLE ρ (ρ' i) (σ i) :=
  ⟨subst_inv, fun ⟨_, hM, hσ⟩ => subst_of hM hσ⟩

theorem inst_iff {ρ : Valuation} {m : TShape} {F A : Expr} :
    InertLE ρ m (F.inst A) ↔ ∃ a, InertLE (ρ.push a) m F ∧ InertLE ρ a A := by
  constructor
  · intro h
    rw [inst_eq_esubst, Subst.liftAt_zero] at h
    obtain ⟨ρ', hF, hσ⟩ := subst_iff.1 h
    refine ⟨ρ' 0, hF.mono_l ?_, hσ 0⟩
    intro i; cases i with
    | zero => exact TShape.le_refl _
    | succ j =>
      have hj := hσ (j + 1); simp only [Subst.cons, Subst.id] at hj
      have hle : ρ' (j + 1) ≤ ρ j := bvar_iff.1 hj
      exact hle
  · rintro ⟨a, hF, hA⟩; exact inst_of hF hA

end InertLE

/-- Relational typing witness for `InertLE`. -/
def InertInterpTyped (ρ : Valuation) (m : TShape) (M A : Expr) : Prop :=
  ∃ m' a, m ≤ m' ∧ InertLE ρ m' M ∧ InertLE ρ a A ∧ m'.HasType a

theorem InertInterpTyped.bot {ρ : Valuation} {m : TShape} {M A : Expr} (hb : m ≤ TShape.bot) :
    InertInterpTyped ρ m M A :=
  ⟨TShape.bot, TShape.bot, hb, .bot (TShape.le_refl _), .bot (TShape.le_refl _),
   TShape.HasType.bot_iff.2 (TShape.HasType.bot_iff.2 TShape.HasType.sort_type)⟩

theorem InertInterpTyped.hsort' {ρ : Valuation} {A : Expr} {u : VLevel}
    (H : ∀ {a}, InertLE ρ a A → InertInterpTyped ρ a A (.sort u))
    {a : TShape} (h : InertLE ρ a A) :
    ∃ a', a ≤ a' ∧ InertLE ρ a' A ∧ a'.HasType (TShape.sort (vlevelNonZero u)) := by
  obtain ⟨a', s, ha', ha'A, hs, ht⟩ := H h
  exact ⟨a', ha', ha'A, TShape.HasType.mono_r (InertLE.sort_le hs) TShape.HasType.sort_type ht⟩

theorem InertInterpTyped.hsort {ρ : Valuation} {A : Expr} {u : VLevel}
    (H : ∀ {a}, InertLE ρ a A → InertInterpTyped ρ a A (.sort u))
    {a : TShape} (h : InertLE ρ a A) :
    ∃ a', a ≤ a' ∧ InertLE ρ a' A ∧ a'.HasType TShape.type := by
  obtain ⟨a', h1, h2, h3⟩ := InertInterpTyped.hsort' H h
  exact ⟨a', h1, h2, h3.toType⟩

/-- Valuation fitting for `InertLE`. -/
inductive InertFits : List LocalDecl → Valuation → Prop where
  | nil : InertFits [] Valuation.nil
  | cdecl {Γ : List LocalDecl} {ρ : Valuation} {A : Expr} {a x : TShape} :
      InertFits Γ ρ →
      InertLE ρ a (stripExpr Γ A) →
      x.HasType a →
      InertFits (.cdecl A :: Γ) (ρ.push x)
  | ldecl {Γ : List LocalDecl} {ρ : Valuation} {A v : Expr} :
      InertFits Γ ρ →
      (∀ {m}, InertLE ρ m (stripExpr Γ v) → InertInterpTyped ρ m (stripExpr Γ v) (stripExpr Γ A)) →
      InertFits (.ldecl A v :: Γ) ρ

theorem InertFits.bvar {Γ : List LocalDecl} {ρ : Valuation} (W : InertFits Γ ρ)
    {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) {m : TShape}
    (hm : InertLE ρ m (stripExpr Γ (.bvar i))) :
    InertInterpTyped ρ m (stripExpr Γ (.bvar i)) (stripExpr Γ A) := by
  induction W generalizing i A m with
  | nil => cases h
  | @cdecl Γ ρ B a x _ ha hx ih =>
    cases h with
    | zeroC =>
      rw [stripExpr_bvar_zero_cdecl] at hm ⊢
      rw [stripExpr_lift_cdecl]
      exact ⟨x, a, InertLE.bvar_iff.1 hm, .bvar (TShape.le_refl _), ha.weak, hx⟩
    | succ h' =>
      rw [stripExpr_bvar_succ_cdecl] at hm ⊢
      rw [stripExpr_lift_cdecl]
      obtain ⟨m', b, hm', hm'i, hb, ht⟩ := ih h' (InertLE.weak_iff.1 hm)
      exact ⟨m', b, hm', hm'i.weak, hb.weak, ht⟩
  | @ldecl Γ ρ B v _ hv ih =>
    cases h with
    | zeroL =>
      rw [stripExpr_bvar_zero_ldecl] at hm ⊢
      rw [stripExpr_lift_ldecl]
      exact hv hm
    | succ h' =>
      rw [stripExpr_bvar_succ_ldecl] at hm ⊢
      rw [stripExpr_lift_ldecl]
      exact ih h' hm

private theorem WShape.HasDom.inert_join_self {n : Nat} {f₁ f₂ : WShapeFun n} {a : WShape n}
    (hcf : f₁.Compat f₂) (h1 : WShape.HasDom f₁ a) (h2 : WShape.HasDom f₂ a) :
    WShape.HasDom (f₁.join f₂ hcf) a :=
  (WShape.HasDom.join hcf (WShape.compat_refl a) h1 h2).mono_r
    (WShape.join_lub _ (WShape.le_refl a) (WShape.le_refl a)) h1.isType

theorem InertLE.sound_app {ρ : Valuation} {m : TShape} {F X A B : Expr}
    (H1 : ∀ {m}, InertLE ρ m F → InertInterpTyped ρ m F (.forallE A B))
    (h1 : InertLE ρ m (.app F X)) :
    InertInterpTyped ρ m (.app F X) (B.inst X) := by
  by_cases hm : m ≤ TShape.bot
  · exact InertInterpTyped.bot hm
  cases h1 with
  | bot hb => exact InertInterpTyped.bot hb
  | @app _ f a _ _ _ hf ha hle =>
    obtain ⟨f', s', hff', hf', hs', htf'⟩ := H1 hf
    have hf'_nbot : ¬ f' ≤ TShape.bot := fun hb => by
      have h1' := TShape.app_mono (TShape.le_trans hff' hb) (TShape.le_refl a)
      rw [TShape.app_bot_l] at h1'; exact hm (TShape.le_trans hle h1')
    have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_nbot (htf'.bot_r hb)
    cases hs' with
    | bot hb => exact absurd hb hs'_nbot
    | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ hb_pi hb_pi' hd_pi hbody_pi hsle =>
      rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
      · exact absurd hsb hs'_nbot
      · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g, hnz, rfl, hlam⟩
        · exact absurd hfb hf'_nbot
        · let K := max n_g n_s
          let L := max K a.1
          have hKL : K ≤ L := Nat.le_max_left K a.1
          have haL : a.1 ≤ L := Nat.le_max_right K a.1
          have hng : n_g ≤ L := Nat.le_trans (Nat.le_max_left n_g n_s) hKL
          have hns : n_s ≤ L := Nat.le_trans (Nat.le_max_right n_g n_s) hKL
          have hlamL : WShape.HasTypeLam (g.lift L hng) (b_s.lift L hns) (f_s.lift L hns) := by
            have h := (Shape.HasType.lift_iff (n := K + 1) (m := L + 1)
              (x := ShapeS.lam (g.lift K (Nat.le_max_left n_g n_s)).1)
              (a := ShapeS.forallE (b_s.lift K (Nat.le_max_right n_g n_s)).1
                (f_s.lift K (Nat.le_max_right n_g n_s)).1)
              (Nat.succ_le_succ hKL)).2 (Shape.HasType.lam_forallE_iff.2 hlam)
            have h' := Shape.HasType.lam_forallE_iff.1 h
            have hgL : ShapeFun.lift (Shape.lift L) (g.lift K (Nat.le_max_left n_g n_s)).1 =
                (g.lift L hng).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left n_g n_s) hKL)
            have hbL : (b_s.lift K (Nat.le_max_right n_g n_s)).1.lift L =
                (b_s.lift L hns).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right n_g n_s) hKL)
            have hfL : ShapeFun.lift (Shape.lift L) (f_s.lift K (Nat.le_max_right n_g n_s)).1 =
                (f_s.lift L hns).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right n_g n_s) hKL)
            rwa [hgL, hbL, hfL] at h'
          let aL : WShape L := a.2.lift L haL
          have happ_eqv := TShape.app_lam_eqv (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) aL
          have hglift := TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
          have hm_le : m ≤ ((g.lift L hng).app aL).T :=
            TShape.le_trans hle
              (TShape.le_trans (TShape.app_mono (TShape.le_trans hff' hglift.1) (TShape.lift_eqv haL).1)
                happ_eqv.1)
          have hm'_app : InertLE ρ ((g.lift L hng).app aL).T (.app F X) :=
            .app hf' ha
              (TShape.le_trans happ_eqv.2 (TShape.app_mono hglift.2 (TShape.lift_eqv haL).2))
          have hs'_L : InertLE ρ (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T (.forallE A B) := by
            have hs_orig : InertLE ρ (WShape.forallE b_s f_s).T (.forallE A B) :=
              .forallE hb_pi hb_pi' hd_pi hbody_pi hsle
            have hle_L : (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T ≤ (WShape.forallE b_s f_s).T := by
              rw [← WShape.lift_forallE hns]; exact (TShape.lift_eqv (Nat.succ_le_succ hns)).2
            exact hs_orig.mono hle_L
          have ha_out : InertLE ρ ((f_s.lift L hns).app aL).T (B.inst X) :=
            hs'_L.forallE_inv.2 (ha.mono (TShape.lift_eqv haL).2)
          exact ⟨((g.lift L hng).app aL).T, ((f_s.lift L hns).app aL).T,
            hm_le, hm'_app, ha_out, TShape.HasType.T_iff.2 (WShape.HasType.app_lam hlamL aL)⟩

theorem InertLE.app_lam_le {ρ : Valuation} {m : TShape} {A F X : Expr}
    (h : InertLE ρ m (.app (.lam A F) X)) : InertLE ρ m (F.inst X) := by
  cases h with
  | bot hb => exact .bot hb
  | @app _ f a _ _ _ hf ha hle =>
    cases hf with
    | bot hb =>
      refine .bot (TShape.le_trans hle ?_)
      have h1 := TShape.app_mono hb (TShape.le_refl a); rwa [TShape.app_bot_l] at h1
    | @lam _ n a_d g _ _ _ ha_d hd hbody hf_le =>
      let k := max n a.1
      have hn : n ≤ k := Nat.le_max_left n a.1
      have ha_k : a.1 ≤ k := Nat.le_max_right n a.1
      have hf_orig : InertLE ρ (WShape.lam' g).T (.lam A F) :=
        .lam ha_d hd hbody (TShape.le_refl _)
      have hf_k : InertLE ρ (WShape.lam' (g.lift k hn)).T (.lam A F) := by
        refine hf_orig.mono ?_
        rw [← WShape.lift_lam' hn]; exact (TShape.lift_eqv (Nat.succ_le_succ hn)).2
      have hinst := hf_k.lam_inv (ha.mono (TShape.lift_eqv ha_k).2)
      have hm_le : m ≤ ((g.lift k hn).app (a.2.lift k ha_k)).T := by
        have hlift_lam : (WShape.lam' g).T ≤ (WShape.lam' (g.lift k hn)).T := by
          rw [← WShape.lift_lam' hn]; exact (TShape.lift_eqv (Nat.succ_le_succ hn)).1
        exact TShape.le_trans hle
          (TShape.le_trans (TShape.app_mono (TShape.le_trans hf_le hlift_lam) (TShape.lift_eqv ha_k).1)
            (TShape.app_lam' (g.lift k hn) (a.2.lift k ha_k)).1)
      exact hinst.mono hm_le

theorem InertLE.sound_lam {ρ : Valuation} {m : TShape} {A F B : Expr}
    (H2 : ∀ {a x : TShape}, InertLE ρ a A → x.HasType a →
      ∀ {e : TShape}, InertLE (ρ.push x) e F → InertInterpTyped (ρ.push x) e F B)
    (h1 : InertLE ρ m (.lam A F)) :
    InertInterpTyped ρ m (.lam A F) (.forallE A B) := by
  by_cases hm : m ≤ TShape.bot
  · exact InertInterpTyped.bot hm
  cases h1 with
  | bot hb => exact InertInterpTyped.bot hb
  | @lam _ n a f _ _ _ ha hd hbody hle =>
    have hbuild : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
        ∃ n', ∃ (hnn' : n ≤ n'), ∀ k (hnk : n' ≤ k),
          ∃ f' b : WShapeFun k,
            (∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              WShapeFun.single
                (WShape.lift k (⟨p.1, (f.2.2 p (hsub p hp)).1⟩ : WShape n) (Nat.le_trans hnn' hnk))
                (WShape.lift k (⟨p.2, (f.2.2 p (hsub p hp)).2⟩ : WShape n) (Nat.le_trans hnn' hnk)) ≤ f') ∧
            WShape.HasDom f' (a.lift k (Nat.le_trans hnn' hnk)) ∧
            WShape.HasDom b (a.lift k (Nat.le_trans hnn' hnk)) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              InertLE (ρ.push x.T) (f'.app x).T F) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              InertLE (ρ.push x.T) (b.app x).T B) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              (f'.app x).HasType (b.app x)) := by
      intro fl
      induction fl with
      | nil =>
        intro _
        refine ⟨n, Nat.le_refl n, fun k hnk => ?_⟩
        have haK : (a.lift k hnk).HasType WShape.type := by
          have := (WShape.HasType.lift_iff hnk).2 hd.isType; rwa [WShape.lift_sort] at this
        refine ⟨WShapeFun.bot, WShapeFun.bot, fun _ h => absurd h List.not_mem_nil,
          WShape.HasDom.bot haK, WShape.HasDom.bot haK,
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by
            rw [WShapeFun.bot_app]
            exact WShape.HasType.bot_iff.2 (WShape.HasType.bot_iff.2 Shape.HasType.sort_type)⟩
      | cons p fl ih =>
        intro hsub
        have hp_mem : p ∈ f.1 := hsub p List.mem_cons_self
        let p1w : WShape n := ⟨p.1, (f.2.2 p hp_mem).1⟩
        let p2w : WShape n := ⟨p.2, (f.2.2 p hp_mem).2⟩
        obtain ⟨k₁, hnk1, H1⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨e', b', hle_e, he', hb', heb'⟩ := H2 ha (TShape.HasType.T_iff.2 hx'ty) (hbody x' hx'ty)
        let m' := max e'.1 b'.1
        refine ⟨max k₁ m', Nat.le_trans hnk1 (Nat.le_max_left _ _), fun k hk => ?_⟩
        have hk1 : k₁ ≤ k := Nat.le_trans (Nat.le_max_left k₁ m') hk
        have hmk : m' ≤ k := Nat.le_trans (Nat.le_max_right k₁ m') hk
        have hnk : n ≤ k := Nat.le_trans hnk1 hk1
        have hek : e'.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hmk
        have hbk : b'.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) hmk
        obtain ⟨f₁, b₁, hsing₁, hd1₁, hd2₁, hi1₁, hi2₁, hi3₁⟩ := H1 k hk1
        let x'k : WShape k := x'.lift k hnk
        let e'k : WShape k := e'.2.lift k hek
        let b'k : WShape k := b'.2.lift k hbk
        let sf : WShapeFun k := WShapeFun.single x'k e'k
        let sb : WShapeFun k := WShapeFun.single x'k b'k
        have hi1_any : ∀ z : WShape k, InertLE (ρ.push z.T) (f₁.app z).T F := fun z =>
          let ⟨z', hz'le, hz'ty, hz'app⟩ := hd1₁.app_witness z
          ((hi1₁ z' hz'ty).mono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have hi2_any : ∀ z : WShape k, InertLE (ρ.push z.T) (b₁.app z).T B := fun z =>
          let ⟨z', hz'le, hz'ty, hz'app⟩ := hd2₁.app_witness z
          ((hi2₁ z' hz'ty).mono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have he'_at : InertLE (ρ.push x'k.T) e'k.T F :=
          (he'.mono (TShape.lift_eqv hek).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hb'_at : InertLE (ρ.push x'k.T) b'k.T B :=
          (hb'.mono (TShape.lift_eqv hbk).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hcf : f₁.Compat sf := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := InertLE.compat (hi1_any z)
            (he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcW : (f₁.app z).Compat e'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this; rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (f₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        have hcb : b₁.Compat sb := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := InertLE.compat (hi2_any z)
            (hb'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcW : (b₁.app z).Compat b'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this; rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (b₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        refine ⟨f₁.join sf hcf, b₁.join sb hcb, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine WShapeFun.le_trans ?_ (WShapeFun.join_le_r hcf)
            refine WShapeFun.single_le_iff.2 ?_
            rw [WShapeFun.app_single_ge ((WShape.lift_le_lift hnk).2 hx'le)]
            have hp2_le := TShape.le_trans
              (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp_mem) hx'app)) hle_e
            exact (TShape.LE.def hnk hek).1 hp2_le
          · exact WShapeFun.le_trans (hsing₁ q hq') (WShapeFun.join_le_l hcf)
        · exact WShape.HasDom.inert_join_self hcf hd1₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · exact WShape.HasDom.inert_join_self hcb hd2₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · intro x _
          have hsf : InertLE (ρ.push x.T) (sf.app x).T F := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']; exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcf x
          have hcx := WShapeFun.app_compat hcf x
          have hcxT : (f₁.app x).T.Compat (sf.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((f₁.app x).join (sf.app x) hcx).T ≤ TShape.join (f₁.app x).T (sf.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact (InertLE.join (hi1_any x) hsf).mono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x _
          have hsb : InertLE (ρ.push x.T) (sb.app x).T B := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact hb'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']; exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcb x
          have hcx := WShapeFun.app_compat hcb x
          have hcxT : (b₁.app x).T.Compat (sb.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((b₁.app x).join (sb.app x) hcx).T ≤ TShape.join (b₁.app x).T (sb.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact (InertLE.join (hi2_any x) hsb).mono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x hx
          have ht1 := hi3₁ x hx
          have ht2 : (sf.app x).HasType (sb.app x) := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle', WShapeFun.app_single_ge hle']
              exact (TShape.HasType.def hek hbk).1 heb'
            · rw [WShapeFun.app_single_not_ge hle', WShapeFun.app_single_not_ge hle']
              exact WShape.HasType.bot_iff.2 (WShape.HasType.bot_iff.2 Shape.HasType.sort_type)
          have hcfx := WShapeFun.app_compat hcf x
          have hcbx := WShapeFun.app_compat hcb x
          have hJ_ty := WShape.HasType.join hcfx hcbx ht1 ht2
          have hf_eqv1 := WShapeFun.app_join_le hcf x
          have hf_eqv2 := WShape.join_lub hcfx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcf) x)
            (WShapeFun.app_mono_l (WShapeFun.join_le_r hcf) x)
          have hb_le := WShape.join_lub hcbx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcb) x)
            (WShapeFun.app_mono_l (WShapeFun.join_le_r hcb) x)
          have hb_ge := WShapeFun.app_join_le hcb x
          have hb_istype : ((b₁.join sb hcb).app x).HasType WShape.type :=
            Shape.HasType.mono_equiv ((b₁.app x).join (sb.app x) hcbx).2 ((b₁.join sb hcb).app x).2
              Shape.WF.sort hb_le hb_ge hJ_ty.isType
          exact Shape.HasType.mono_equiv ((f₁.app x).join (sf.app x) hcfx).2 ((f₁.join sf hcf).app x).2
            ((b₁.join sb hcb).app x).2 hf_eqv2 hf_eqv1
            (WShape.HasType.mono_r hb_le hb_istype hJ_ty)
    obtain ⟨n', hnn', H⟩ := hbuild f.1 (fun _ h => h)
    obtain ⟨f', b, hsing, hd1, hd2, hi1, hi2, hi3⟩ := H n' (Nat.le_refl n')
    have ha' : InertLE ρ (a.lift n' hnn').T A := ha.mono (TShape.lift_eqv hnn').2
    have hfl_le : f.lift n' hnn' ≤ f' := by
      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      let oxw : WShape n := ⟨ox, (f.2.2 (ox, oy) hom).1⟩
      have h1' := WShapeFun.single_le_iff.1 (hsing (ox, oy) hom)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'.2.app_spec (oxw.lift n' hnn').2
      exact ⟨x0, y0, hm0, hx0, heq0 ▸ h1'⟩
    refine ⟨(WShape.lam' f').T, (WShape.forallE (a.lift n' hnn') b).T, ?_,
      .lam ha' hd1 hi1 (TShape.le_refl _),
      .forallE ha' ha' hd2 hi2 (TShape.le_refl _),
      TShape.HasType.T_iff.2 (WShape.HasType.lam'_of_hasTypeLam (WShape.HasTypeLam.of_forall hd1 hd2 hi3))⟩
    refine TShape.le_trans hle (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ hnn')).1 ?_)
    rw [WShape.lift_lam' hnn']
    exact WShape.le_to_T (WShape.lam'_le_lam' hfl_le)

theorem InertLE.sound_forallE {ρ : Valuation} {m : TShape} {A B : Expr} {u v : VLevel}
    (H1 : ∀ {a : TShape}, InertLE ρ a A →
      ∃ a', a ≤ a' ∧ InertLE ρ a' A ∧ a'.HasType (TShape.sort (vlevelNonZero u)))
    (H2 : ∀ {a x : TShape}, InertLE ρ a A → x.HasType a →
      ∀ {e : TShape}, InertLE (ρ.push x) e B → InertInterpTyped (ρ.push x) e B (.sort v))
    (h1 : InertLE ρ m (.forallE A B)) :
    InertInterpTyped ρ m (.forallE A B) (.sort (.imax u v)) := by
  by_cases hm : m ≤ TShape.bot
  · exact InertInterpTyped.bot hm
  cases h1 with
  | bot hb => exact InertInterpTyped.bot hb
  | @forallE _ n b₀ b f _ _ _ hb₀ hb hd hbody hle =>
    have hbuild : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
        ∃ n', ∃ (hnn' : n ≤ n'), ∀ k (hnk : n' ≤ k),
          ∃ f' : WShapeFun k,
            (∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              WShapeFun.single
                (WShape.lift k (⟨p.1, (f.2.2 p (hsub p hp)).1⟩ : WShape n) (Nat.le_trans hnn' hnk))
                (WShape.lift k (⟨p.2, (f.2.2 p (hsub p hp)).2⟩ : WShape n) (Nat.le_trans hnn' hnk)) ≤ f') ∧
            WShape.HasDom f' (b.lift k (Nat.le_trans hnn' hnk)) ∧
            (∀ x : WShape k, x.HasType (b.lift k (Nat.le_trans hnn' hnk)) →
              InertLE (ρ.push x.T) (f'.app x).T B) ∧
            (∀ x : WShape k, x.HasType (b.lift k (Nat.le_trans hnn' hnk)) →
              (f'.app x).HasType (WShape.sort (vlevelNonZero v))) := by
      intro fl
      induction fl with
      | nil =>
        intro _
        refine ⟨n, Nat.le_refl n, fun k hnk => ?_⟩
        have hbK : (b.lift k hnk).HasType WShape.type := by
          have := (WShape.HasType.lift_iff hnk).2 hd.isType; rwa [WShape.lift_sort] at this
        refine ⟨WShapeFun.bot, fun _ h => absurd h List.not_mem_nil,
          WShape.HasDom.bot hbK,
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => by rw [WShapeFun.bot_app]; exact WShape.HasType.bot_iff.2 Shape.HasType.sort_type⟩
      | cons p fl ih =>
        intro hsub
        have hp_mem : p ∈ f.1 := hsub p List.mem_cons_self
        let p1w : WShape n := ⟨p.1, (f.2.2 p hp_mem).1⟩
        let p2w : WShape n := ⟨p.2, (f.2.2 p hp_mem).2⟩
        obtain ⟨k₁, hnk1, H1'⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨f'x, s', hle_e, he', hs', hty'⟩ := H2 hb (TShape.HasType.T_iff.2 hx'ty) (hbody x' hx'ty)
        have hf'x_ty : f'x.HasType (TShape.sort (vlevelNonZero v)) :=
          TShape.HasType.mono_r (InertLE.sort_le hs') TShape.HasType.sort_type hty'
        refine ⟨max k₁ f'x.1, Nat.le_trans hnk1 (Nat.le_max_left _ _), fun k hk => ?_⟩
        have hk1 : k₁ ≤ k := Nat.le_trans (Nat.le_max_left k₁ f'x.1) hk
        have hfk : f'x.1 ≤ k := Nat.le_trans (Nat.le_max_right k₁ f'x.1) hk
        have hnk : n ≤ k := Nat.le_trans hnk1 hk1
        obtain ⟨f₁, hsing₁, hd1₁, hi1₁, hi2₁⟩ := H1' k hk1
        let x'k : WShape k := x'.lift k hnk
        let f'k : WShape k := f'x.2.lift k hfk
        let sf : WShapeFun k := WShapeFun.single x'k f'k
        have hi1_any : ∀ z : WShape k, InertLE (ρ.push z.T) (f₁.app z).T B := fun z =>
          let ⟨z', hz'le, hz'ty, hz'app⟩ := hd1₁.app_witness z
          ((hi1₁ z' hz'ty).mono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have he'_at : InertLE (ρ.push x'k.T) f'k.T B :=
          (he'.mono (TShape.lift_eqv hfk).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hcf : f₁.Compat sf := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := InertLE.compat (hi1_any z)
            (he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcW : (f₁.app z).Compat f'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this; rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (f₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        refine ⟨f₁.join sf hcf, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine WShapeFun.le_trans ?_ (WShapeFun.join_le_r hcf)
            refine WShapeFun.single_le_iff.2 ?_
            rw [WShapeFun.app_single_ge ((WShape.lift_le_lift hnk).2 hx'le)]
            have hp2_le := TShape.le_trans
              (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp_mem) hx'app)) hle_e
            exact (TShape.LE.def hnk hfk).1 hp2_le
          · exact WShapeFun.le_trans (hsing₁ q hq') (WShapeFun.join_le_l hcf)
        · exact WShape.HasDom.inert_join_self hcf hd1₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · intro x _
          have hsf : InertLE (ρ.push x.T) (sf.app x).T B := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']; exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcf x
          have hcx := WShapeFun.app_compat hcf x
          have hcxT : (f₁.app x).T.Compat (sf.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((f₁.app x).join (sf.app x) hcx).T ≤ TShape.join (f₁.app x).T (sf.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact (InertLE.join (hi1_any x) hsf).mono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x hx
          have ht1 := hi2₁ x hx
          have ht2 : (sf.app x).HasType (WShape.sort (vlevelNonZero v)) := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              have h := (TShape.HasType.def hfk (Nat.zero_le k)).1 hf'x_ty
              dsimp only [TShape.sort] at h; rwa [WShape.lift_sort] at h
            · rw [WShapeFun.app_single_not_ge hle']
              exact WShape.HasType.bot_iff.2 Shape.HasType.sort_type
          have hcfx := WShapeFun.app_compat hcf x
          have hJ_ty := WShape.HasType.join hcfx (WShape.compat_refl (WShape.sort (vlevelNonZero v))) ht1 ht2
          have hjs : WShape.join (n := k) (WShape.sort (vlevelNonZero v)) (WShape.sort (vlevelNonZero v))
              (WShape.compat_refl _) = WShape.sort (vlevelNonZero v) :=
            Subtype.ext (Shape.join_sort (vlevelNonZero v))
          rw [hjs] at hJ_ty
          have hf_eqv1 := WShapeFun.app_join_le hcf x
          have hf_eqv2 := WShape.join_lub hcfx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcf) x)
            (WShapeFun.app_mono_l (WShapeFun.join_le_r hcf) x)
          exact Shape.HasType.mono_equiv ((f₁.app x).join (sf.app x) hcfx).2 ((f₁.join sf hcf).app x).2
            Shape.WF.sort hf_eqv2 hf_eqv1 hJ_ty
    obtain ⟨n', hnn', H⟩ := hbuild f.1 (fun _ h => h)
    have hcb : b₀.T.Compat b.T := InertLE.compat hb₀ hb
    obtain ⟨b'', hbj_le, hb'', hb''_ty⟩ := H1 (InertLE.join hb₀ hb)
    let K := max n' b''.1
    have hn'K : n' ≤ K := Nat.le_max_left n' b''.1
    have hb''K : b''.1 ≤ K := Nat.le_max_right n' b''.1
    have hnK : n ≤ K := Nat.le_trans hnn' hn'K
    obtain ⟨f', hsing, hd', hi1', hi2'⟩ := H K hn'K
    let b''K : WShape K := b''.2.lift K hb''K
    have hb_le_b''K : b.lift K hnK ≤ b''K :=
      (TShape.LE.def hnK hb''K).1 (TShape.le_trans (TShape.join_le_r hcb) hbj_le)
    have hb0_le_b''K : b₀.lift K hnK ≤ b''K :=
      (TShape.LE.def hnK hb''K).1 (TShape.le_trans (TShape.join_le_l hcb) hbj_le)
    have hb''K_ty : b''K.HasType WShape.type := by
      have := (TShape.HasType.def hb''K (Nat.zero_le K)).1 hb''_ty.toType
      dsimp only [TShape.type, TShape.sort] at this; rwa [WShape.lift_sort] at this
    have hfl_le : f.lift K hnK ≤ f' := by
      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      let oxw : WShape n := ⟨ox, (f.2.2 (ox, oy) hom).1⟩
      have h1' := WShapeFun.single_le_iff.1 (hsing (ox, oy) hom)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'.2.app_spec (oxw.lift K hnK).2
      exact ⟨x0, y0, hm0, hx0, heq0 ▸ h1'⟩
    have hpi_v : WShape.HasTypePi f' b''K (vlevelNonZero v) := by
      have hdom' : WShape.HasDom f' b''K := hd'.mono_r hb_le_b''K hb''K_ty
      have hpi_b : WShape.HasTypePi f' (b.lift K hnK) (vlevelNonZero v) :=
        WShape.HasTypePi.of_forall hd' hi2'
      exact ⟨hdom', hpi_b.2⟩
    have hpi_imax : (WShape.forallE b''K f').HasType (WShape.sort (vlevelNonZero (.imax u v))) := by
      rw [vlevelNonZero_imax]
      exact Shape.HasType.forallE_sort_iff.2 hpi_v
    have hb''K_A : InertLE ρ b''K.T A := hb''.mono (TShape.lift_eqv hb''K).2
    have hbK_A : InertLE ρ (b.lift K hnK).T A := hb.mono (TShape.lift_eqv hnK).2
    refine ⟨(WShape.forallE b''K f').T, TShape.sort (vlevelNonZero (.imax u v)), ?_,
      .forallE hb''K_A hbK_A hd' hi1' (TShape.le_refl _),
      .sort (TShape.le_refl _), ?_⟩
    · refine TShape.le_trans hle (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ hnK)).1 ?_)
      rw [WShape.lift_forallE hnK]
      exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨hb0_le_b''K, hfl_le⟩)
    · rw [TShape.HasType.def (Nat.le_refl (K + 1)) (Nat.zero_le (K + 1))]
      dsimp only [WShape.T, TShape.sort]; rw [WShape.lift_self, WShape.lift_sort]
      exact hpi_imax

private theorem InertLE.proj_le {ρ : Valuation} {m : TShape} {tn : Name} {i : Nat} {s : Expr}
    (h : InertLE ρ m (.proj tn i s)) : m ≤ TShape.bot := by
  cases h with
  | bot hb => exact hb

private theorem InertLE.appN_bot_le {ρ : Valuation} {f : Expr} {xs : List Expr}
    (hf : ∀ {m}, InertLE ρ m f → m ≤ TShape.bot) :
    ∀ {m}, InertLE ρ m (f.appN xs) → m ≤ TShape.bot := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    intro m hm
    exact ih (fun {m'} h' => by
      cases h' with
      | bot hb => exact hb
      | @app _ _ a_s _ _ _ hff _ hb =>
        have hfb := TShape.app_mono (hf hff) (TShape.le_refl a_s)
        rw [TShape.app_bot_l] at hfb
        exact TShape.le_trans hb hfb) hm

private theorem InertLE.appN_const_le {ρ : Valuation} {m : TShape} {c : Name}
    {ls : List VLevel} {xs : List Expr} (h : InertLE ρ m ((Expr.const c ls).appN xs)) :
    m ≤ TShape.bot :=
  InertLE.appN_bot_le InertLE.const_le h

private theorem stripExpr_proj (Γ : List LocalDecl) (tn : Name) (i : Nat) (e : Expr) :
    stripExpr Γ (.proj tn i e) = .proj tn i (stripExpr Γ e) := rfl

private theorem stripExpr_appN (Γ : List LocalDecl) (f : Expr) (xs : List Expr) :
    stripExpr Γ (f.appN xs) = (stripExpr Γ f).appN (xs.map (stripExpr Γ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem stripSubst_telPrefix (Δ : List Expr) (k : Nat) :
    stripSubst (telPrefix Δ k) = Subst.id := by
  have go : ∀ (L : List LocalDecl), (∀ d ∈ L, ∃ A, d = .cdecl A) → stripSubst L = Subst.id := by
    intro L hL
    induction L with
    | nil => rfl
    | cons d tl ih =>
      obtain ⟨A, rfl⟩ := hL d List.mem_cons_self
      have htl := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      change (stripSubst tl).lift = Subst.id
      rw [htl]; funext i; cases i with
      | zero => rfl
      | succ j => simp [Subst.lift, Subst.id, Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm]
  refine go (telPrefix Δ k) fun d hd => ?_
  simp only [telPrefix, List.mem_reverse, List.mem_map] at hd
  obtain ⟨A, _, rfl⟩ := hd
  exact ⟨A, rfl⟩

private theorem stripExpr_telPrefix (Δ : List Expr) (k : Nat) (e : Expr) :
    stripExpr (telPrefix Δ k) e = zetaErase e := by
  simp [stripExpr, stripSubst_telPrefix, esubst_id]

private def argSub (xs : List Expr) : Nat → Subst
  | 0 => Subst.id
  | k + 1 => (argSub xs k).cons (xs.getD k (.sort .zero))

private theorem argSub_lt (xs : List Expr) :
    ∀ {k i : Nat}, i < k → argSub xs k i = xs.getD (k - 1 - i) (.sort .zero) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro i hi
    cases i with
    | zero => simp [argSub, Subst.cons]
    | succ j =>
      have hj : j < k := Nat.lt_of_succ_lt_succ hi
      have hsub : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
      rw [argSub, Subst.cons, hsub]
      exact ih hj

private theorem esubst_congr_closedN {e : Expr} {k : Nat} (hc : e.ClosedN k)
    {σ₁ σ₂ : Subst} (heq : ∀ i < k, σ₁ i = σ₂ i) : esubst σ₁ e = esubst σ₂ e := by
  induction e generalizing k σ₁ σ₂ with
  | bvar i => exact heq i hc
  | sort | const | lit => rfl
  | app _ _ ih1 ih2 => rw [esubst, esubst, ih1 hc.1 heq, ih2 hc.2 heq]
  | lam _ _ ih1 ih2 =>
    rw [esubst, esubst, ih1 hc.1 heq]
    refine congrArg (Expr.lam _) (ih2 hc.2 fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ j => simp [Subst.lift, heq j (Nat.lt_of_succ_lt_succ hi)]
  | forallE _ _ ih1 ih2 =>
    rw [esubst, esubst, ih1 hc.1 heq]
    refine congrArg (Expr.forallE _) (ih2 hc.2 fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ j => simp [Subst.lift, heq j (Nat.lt_of_succ_lt_succ hi)]
  | letE _ _ _ ih1 ih2 ih3 =>
    rw [esubst, esubst, ih1 hc.1 heq, ih2 hc.2.1 heq]
    refine congrArg (Expr.letE _ _) (ih3 hc.2.2 fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ j => simp [Subst.lift, heq j (Nat.lt_of_succ_lt_succ hi)]
  | proj _ _ _ ih => exact congrArg (Expr.proj _ _) (ih hc heq)

private theorem zetaErase_esubst_gen (e : Expr) :
    ∀ (σ : Subst), zetaErase (esubst σ e) = esubst (fun i => zetaErase (σ i)) (zetaErase e) := by
  induction e with
  | bvar i => intro _; rfl
  | sort | const => intro _; rfl
  | lit l =>
    intro σ
    cases l with
    | natVal n =>
      have hcl : (natToPeano n).ClosedN 0 := by
        simpa [zetaErase_natLitToConstructor] using closedN_zetaErase (natLitToConstructor_closed n 0)
      exact (closedN_esubst_zero hcl _).symm
    | strVal _ => rfl
  | app _ _ ih1 ih2 => intro σ; simp [esubst, zetaErase, ih1, ih2]
  | lam _ _ ih1 ih2 =>
    intro σ
    have hlift : (fun i => zetaErase (σ.lift i)) = Subst.lift (fun i => zetaErase (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j => exact zetaErase_lift (σ j)
    simp [esubst, zetaErase, ih1, ih2, hlift]
  | forallE _ _ ih1 ih2 =>
    intro σ
    have hlift : (fun i => zetaErase (σ.lift i)) = Subst.lift (fun i => zetaErase (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j => exact zetaErase_lift (σ j)
    simp [esubst, zetaErase, ih1, ih2, hlift]
  | letE _ _ _ _ ih2 ih3 =>
    intro σ
    simp only [esubst, zetaErase, ih2, ih3]
    rw [esubst_inst, inst_eq_esubst, Subst.liftAt_zero, esubst_comp,
      inst_eq_esubst, Subst.liftAt_zero, esubst_comp]
    apply esubst_congr; intro i; cases i with
    | zero => rfl
    | succ j => simp only [Subst.lift, zetaErase_lift]
  | proj _ _ _ ih => intro σ; simp [esubst, zetaErase, ih]

private theorem stripExpr_esubst_argSub (Γ : List LocalDecl) (args : List Expr) {k : Nat}
    {e : Expr} (hc : e.ClosedN k) :
    stripExpr Γ (esubst (argSub args k) e) =
      esubst (argSub (args.map (stripExpr Γ)) k) (zetaErase e) := by
  simp only [stripExpr, zetaErase_esubst_gen, esubst_comp]
  apply esubst_congr_closedN (closedN_zetaErase hc)
  intro i hi
  rw [argSub_lt _ hi, argSub_lt _ hi]
  have hget : (args.map (stripExpr Γ)).getD (k - 1 - i) (.sort .zero) =
      stripExpr Γ (args.getD (k - 1 - i) (.sort .zero)) := by
    simp only [List.getD, List.getElem?_map]
    cases args[k - 1 - i]? <;> rfl
  rw [hget]; rfl

private theorem closedN_forallTel_drop {Δ : List Expr} {BC : Expr} :
    ∀ {k : Nat}, (Expr.forallTel Δ BC).ClosedN k →
      (∀ (j : Nat) (hj : j < Δ.length), (Δ[j]'hj).ClosedN (k + j)) ∧
      BC.ClosedN (k + Δ.length) := by
  induction Δ with
  | nil => intro k hc; exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa using hc⟩
  | cons A rest ih =>
    intro k hc
    rw [Expr.forallTel_cons] at hc
    obtain ⟨hrest, hBC⟩ := ih hc.2
    refine ⟨fun j hj => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hBC⟩
    cases j with
    | zero => simpa using hc.1
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      simpa [Nat.add_assoc, Nat.add_comm 1] using hrest j' hj'

private theorem levelWF_forallTel_all {Δ : List Expr} {BC : Expr} {U : Nat}
    (hwf : (Expr.forallTel Δ BC).LevelWF U) :
    (∀ d ∈ Δ, d.LevelWF U) ∧ BC.LevelWF U := by
  induction Δ with
  | nil => exact ⟨(fun _ hm => nomatch hm), hwf⟩
  | cons A rest ih =>
    rw [Expr.forallTel_cons] at hwf
    obtain ⟨hrest, hBC⟩ := ih hwf.2
    exact ⟨List.forall_mem_cons.mpr ⟨hwf.1, hrest⟩, hBC⟩

private theorem levelWF_liftN {e : Expr} {U n k : Nat} (h : e.LevelWF U) :
    (e.liftN n k).LevelWF U := by
  induction e generalizing k with
  | bvar | lit => trivial
  | sort | const => exact h
  | app _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | forallE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj _ _ _ ih => exact ih h

private theorem levelWF_instL {e : Expr} {U V : Nat} {ls : List VLevel}
    (he : e.LevelWF U) (hls : ∀ l ∈ ls, l.WF V) (hlen : ls.length = U) :
    (e.instL ls).LevelWF V := by
  have lvl : ∀ {l : VLevel}, l.WF U → (l.inst ls).WF V := by
    intro l hl
    induction l with
    | zero => trivial
    | succ _ ih => exact ih hl
    | max _ _ ih1 ih2 => exact ⟨ih1 hl.1, ih2 hl.2⟩
    | imax _ _ ih1 ih2 => exact ⟨ih1 hl.1, ih2 hl.2⟩
    | param i =>
      have hi : i < ls.length := hlen ▸ hl
      simp only [VLevel.inst, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hls _ (List.getElem_mem hi)
  induction e with
  | bvar | lit => trivial
  | sort l => exact lvl he
  | const _ us =>
    intro l hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    exact lvl (he u hu)
  | app _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | forallE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩
  | proj _ _ _ ih => exact ih he

private theorem levelWF_appN_head {f : Expr} {xs : List Expr} {U : Nat}
    (h : (f.appN xs).LevelWF U) : f.LevelWF U := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih => exact (ih h).1

private theorem levelWF_appN_const {c : Name} {ls : List VLevel} {xs : List Expr} {U : Nat}
    (h : ((Expr.const c ls).appN xs).LevelWF U) : ∀ l ∈ ls, l.WF U :=
  levelWF_appN_head h

private theorem aTys_eq_esubst {ΔC : List Expr} {BC : Expr} {ls : List VLevel}
    {args aTys aDoms aBodies : List Expr}
    (h0 : aTys[0]? = some ((Expr.forallTel ΔC BC).instL ls))
    (hsteps : ∀ k : Fin ΔC.length,
      aTys[k.val]? = some (.forallE (aDoms.getD k.val (.sort .zero))
        (aBodies.getD k.val (.sort .zero))))
    (hnext : ∀ k : Fin ΔC.length,
      aTys[k.val + 1]? = some ((aBodies.getD k.val (.sort .zero)).inst
        (args.getD k.val (.sort .zero)))) :
    ∀ k, k ≤ ΔC.length →
      aTys[k]? = some (esubst (argSub args k) ((Expr.forallTel (ΔC.drop k) BC).instL ls)) := by
  intro k
  induction k with
  | zero => intro _; simpa [argSub, esubst_id] using h0
  | succ k ih =>
    intro hk
    have hlt : k < ΔC.length := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hlt)
    have hstep := hsteps ⟨k, hlt⟩
    rw [List.drop_eq_getElem_cons hlt, Expr.forallTel_cons, Expr.instL, esubst] at hprev
    have heq := Option.some.inj (hstep.symm.trans hprev)
    injection heq with _ hbody
    rw [hnext ⟨k, hlt⟩, hbody, inst_lift_cons]
    rfl

private def pushVec : ∀ {k : Nat}, Valuation → (Fin k → TShape) → Valuation
  | 0, ρ, _ => ρ
  | _ + 1, ρ, xs => (pushVec ρ (fun j => xs j.castSucc)).push (xs ⟨_, Nat.lt_succ_self _⟩)

private theorem pushVec_lt : ∀ {k : Nat} (ρ : Valuation) (xs : Fin k → TShape) {i : Nat} (hi : i < k),
    pushVec ρ xs i = xs ⟨k - 1 - i, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _ _ _ hi; omega
  | succ k ih =>
    intro ρ xs i hi
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < k := Nat.lt_of_succ_lt_succ hi
      have hsub : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
      change pushVec ρ (fun r => xs r.castSucc) j = xs ⟨k + 1 - 1 - (j + 1), _⟩
      rw [ih ρ (fun r => xs r.castSucc) hj]
      exact congrArg xs (Fin.ext hsub.symm)

/-- Rank-stratified soundness of `InertLE` for every `PropStructTheory t`. -/
theorem InertLE.sound_below {t : Theory} (ht : PropStructTheory t)
    {rank : Name → Nat}
    (hprop : ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i⦄
      {ΔC : List Expr} {BC : Expr},
      t.allow Features.projections tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (hΔC : ΔC.length = nP + nF) →
      (hi : i < nF) →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ctorU →
      (Expr.forallTel ΔC BC).LevelWF ctorU ∧
      Derives (belowTheory t rank (rank ctorNm)) U .safe
        (telPrefix (ΔC.map (·.instL ls)) (nP + i))
        ((ΔC[nP + i]'(by omega)).instL ls)
        ((ΔC[nP + i]'(by omega)).instL ls)
        (.sort .zero)) :
    ∀ (r : Nat) {U : Nat} {Γ : List LocalDecl} {M N A : Expr},
      Derives (belowTheory t rank r) U .safe Γ M N A →
      (∀ d ∈ Γ, LocalDecl.LevelWF U d) →
      ∀ {ρ : Valuation}, InertFits Γ ρ →
        (∀ {m : TShape}, InertLE ρ m (stripExpr Γ M) ↔ InertLE ρ m (stripExpr Γ N)) ∧
        (∀ {m : TShape}, InertLE ρ m (stripExpr Γ M) →
          InertInterpTyped ρ m (stripExpr Γ M) (stripExpr Γ A)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih_rank =>
    intro U Γ M N A h
    have hcl_r : EnvClosed (belowTheory t rank r).visible (belowTheory t rank r).equations :=
      ht.below_closed rank r
    induction h with
    | bvar hv =>
      intro _ ρ W; exact ⟨fun {_} => Iff.rfl, fun hm => W.bvar hv hm⟩
    | bvarZeta hv =>
      intro _ ρ W
      rw [stripExpr_bvarZeta hv]
      exact ⟨fun {_} => Iff.rfl, fun hm => by
        rw [← stripExpr_bvarZeta hv] at hm ⊢
        exact W.bvar (LocalValLookup.toTyLookup hv) hm⟩
    | symm _ ih =>
      intro hΓ ρ W
      obtain ⟨heq, hty⟩ := ih hΓ W
      refine ⟨fun {_} => heq.symm, fun hm => ?_⟩
      obtain ⟨m', a, hm', hm'M, haA, htm⟩ := hty (heq.2 hm)
      exact ⟨m', a, hm', heq.1 hm'M, haA, htm⟩
    | trans _ _ ih1 ih2 =>
      intro hΓ ρ W
      obtain ⟨heq1, hty1⟩ := ih1 hΓ W
      obtain ⟨heq2, _⟩ := ih2 hΓ W
      exact ⟨fun {_} => heq1.trans heq2, hty1⟩
    | @sortDF Γ l₁ l₂ _ _ heq =>
      intro _ ρ _
      have hnz : vlevelNonZero l₁ = vlevelNonZero l₂ := vlevelNonZero_congr heq
      simp only [stripExpr_sort]
      refine ⟨fun {_} => ⟨fun h => .sort (hnz ▸ InertLE.sort_le h),
        fun h => .sort (hnz.symm ▸ InertLE.sort_le h)⟩, fun {m} hm => ?_⟩
      refine ⟨TShape.sort (vlevelNonZero l₁), TShape.type, InertLE.sort_le hm,
        .sort (TShape.le_refl _), ?_, TShape.HasType.sort_type⟩
      have hsucc : vlevelNonZero (.succ l₁) = true := vlevelNonZero_succ l₁
      exact .sort (by rw [hsucc]; exact TShape.le_refl _)
    | constDF =>
      intro _ ρ _
      simp only [stripExpr_const]
      exact ⟨fun {_} => ⟨fun h => .bot (InertLE.const_le h), fun h => .bot (InertLE.const_le h)⟩,
        fun hm => InertInterpTyped.bot (InertLE.const_le hm)⟩
    | appDF _ _ ihf iha =>
      intro hΓ ρ W
      obtain ⟨hf_eq, hf_ty⟩ := ihf hΓ W
      obtain ⟨ha_eq, _⟩ := iha hΓ W
      rw [stripExpr_app, stripExpr_app, stripExpr_inst_cdecl _ _ _ _]
      refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
      · cases hm with
        | bot hb => exact .bot hb
        | app hf ha hle => exact .app (hf_eq.1 hf) (ha_eq.1 ha) hle
      · cases hm with
        | bot hb => exact .bot hb
        | app hf ha hle => exact .app (hf_eq.2 hf) (ha_eq.2 ha) hle
      · exact InertLE.sound_app (fun {m'} hm' => by simpa [stripExpr_forallE] using hf_ty hm') hm
    | lamDF hA _ ihA ihb =>
      intro hΓ ρ W
      have hΓA : ∀ d ∈ LocalDecl.cdecl _ :: _, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨((hA.forget (fun _ => hcl_r)).levelScope hΓ).1, hΓ⟩
      obtain ⟨hA_eq, _⟩ := ihA hΓ W
      rw [stripExpr_lam, stripExpr_lam, stripExpr_forallE]
      refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
      · cases hm with
        | bot hb => exact .bot hb
        | lam ha hd hbody hle =>
          exact .lam (hA_eq.1 ha) hd
            (fun x hx => (ihb hΓA (W.cdecl ha (TShape.HasType.T_iff.2 hx))).1.1 (hbody x hx)) hle
      · cases hm with
        | bot hb => exact .bot hb
        | lam ha hd hbody hle =>
          exact .lam (hA_eq.2 ha) hd
            (fun x hx => (ihb hΓA (W.cdecl (hA_eq.2 ha) (TShape.HasType.T_iff.2 hx))).1.2 (hbody x hx)) hle
      · exact InertLE.sound_lam (fun ha hx => (ihb hΓA (W.cdecl ha hx)).2) hm
    | forallEDF hA _ ihA ihB =>
      intro hΓ ρ W
      have hΓA : ∀ d ∈ LocalDecl.cdecl _ :: _, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨((hA.forget (fun _ => hcl_r)).levelScope hΓ).1, hΓ⟩
      obtain ⟨hA_eq, hA_ty⟩ := ihA hΓ W
      rw [stripExpr_forallE, stripExpr_forallE, stripExpr_sort]
      refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
      · cases hm with
        | bot hb => exact .bot hb
        | forallE hb hb' hd hbody hle =>
          exact .forallE (hA_eq.1 hb) (hA_eq.1 hb') hd
            (fun x hx => (ihB hΓA (W.cdecl hb' (TShape.HasType.T_iff.2 hx))).1.1 (hbody x hx)) hle
      · cases hm with
        | bot hb => exact .bot hb
        | forallE hb hb' hd hbody hle =>
          exact .forallE (hA_eq.2 hb) (hA_eq.2 hb') hd
            (fun x hx => (ihB hΓA (W.cdecl (hA_eq.2 hb') (TShape.HasType.T_iff.2 hx))).1.2 (hbody x hx)) hle
      · exact InertLE.sound_forallE
          (fun {a} ha => InertInterpTyped.hsort' (fun {x} hx => by simpa [stripExpr_sort] using hA_ty hx) ha)
          (fun {a x} ha hx {e} he => by simpa [stripExpr_sort] using (ihB hΓA (W.cdecl ha hx)).2 he) hm
    | defeqDF _ _ ihAB ihxy =>
      intro hΓ ρ W
      obtain ⟨hAB_eq, _⟩ := ihAB hΓ W
      obtain ⟨hxy_eq, hxy_ty⟩ := ihxy hΓ W
      refine ⟨hxy_eq, fun hm => ?_⟩
      obtain ⟨m', a, hm', hm'x, haA, htm⟩ := hxy_ty hm
      exact ⟨m', a, hm', hm'x, hAB_eq.1 haA, htm⟩
    | beta _ ha ihb iha =>
      intro hΓ ρ W
      have hΓA : ∀ d ∈ LocalDecl.cdecl _ :: _, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨((ha.forget (fun _ => hcl_r)).levelScope hΓ).2.2, hΓ⟩
      obtain ⟨_, ha_ty⟩ := iha hΓ W
      rw [stripExpr_app, stripExpr_lam, stripExpr_inst_cdecl _ _ _ _, stripExpr_inst_cdecl _ _ _ _]
      refine ⟨fun {m} => ⟨InertLE.app_lam_le, fun hm => ?_⟩, fun hm => ?_⟩
      · obtain ⟨x, hb_m, hx_a⟩ := InertLE.inst_iff.1 hm
        obtain ⟨x', a_ty, hxx', hx'a, haA, htx'⟩ := ha_ty hx_a
        let k := max (max x'.1 a_ty.1) m.1
        have hx'k : x'.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have ha_k : a_ty.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hmk : m.1 ≤ k := Nat.le_max_right _ _
        let x'W : WShape k := x'.2.lift k hx'k
        let aW : WShape k := a_ty.2.lift k ha_k
        let mW : WShape k := m.2.lift k hmk
        let f : WShapeFun k := WShapeFun.single x'W mW
        have htx'W : x'W.HasType aW := (TShape.HasType.def hx'k ha_k).1 htx'
        have hm_le : m ≤ TShape.app (WShape.lam' f).T x' :=
          TShape.le_trans (TShape.lift_eqv hmk).1
            (TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono (TShape.le_refl _) (TShape.lift_eqv hx'k).2))
        refine .app (.lam (haA.mono (TShape.lift_eqv ha_k).2) (WShape.HasDom.single htx'W) (fun z _ => ?_) (TShape.le_refl _)) hx'a hm_le
        by_cases hxz : x'W ≤ z
        · rw [WShapeFun.app_single_ge hxz]
          have hle_z := TShape.le_trans hxx' (TShape.le_trans (TShape.lift_eqv hx'k).1 (WShape.le_to_T hxz))
          exact (hb_m.mono (TShape.lift_eqv hmk).2).mono_l ((Valuation.LE.refl ρ).push hle_z)
        · rw [WShapeFun.app_single_not_ge hxz]; exact .bot (TShape.le_bot.2 rfl)
      · exact InertLE.sound_app (InertLE.sound_lam (fun ha hx => (ihb hΓA (W.cdecl ha hx)).2)) hm
    | @eta Γ A B f _ ihf =>
      intro hΓ ρ W
      obtain ⟨_, hf_ty⟩ := ihf hΓ W
      rw [stripExpr_lam, stripExpr_app, stripExpr_lift_cdecl, stripExpr_bvar_zero_cdecl]
      have heq : ∀ {m : TShape},
          InertLE ρ m (.lam (stripExpr Γ A) (.app (stripExpr Γ f).lift (.bvar 0))) ↔
          InertLE ρ m (stripExpr Γ f) := by
        intro m
        constructor
        · intro hm
          cases hm with
          | bot hb => exact .bot hb
          | @lam _ n a g _ _ _ ha hd hbody hle =>
            have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ g.1),
                ∃ fp : TShape, InertLE ρ fp (stripExpr Γ f) ∧
                  (WShape.T ⟨p.2, (g.2.2 p hp).2⟩) ≤ TShape.app fp (WShape.T ⟨p.1, (g.2.2 p hp).1⟩) := by
              intro p hp
              let p1w : WShape n := ⟨p.1, (g.2.2 p hp).1⟩
              let p2w : WShape n := ⟨p.2, (g.2.2 p hp).2⟩
              obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
              have hgx' := hbody x' hx'ty
              have hp2_gx' := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
              cases hgx' with
              | bot hb =>
                exact ⟨TShape.bot, .bot (TShape.le_refl _),
                  TShape.le_trans hp2_gx' (TShape.le_trans hb (TShape.bot_le _))⟩
              | app hfp ha0 hle0 =>
                have hfp' := InertLE.weak_iff.1 hfp
                have ha0_le := TShape.le_trans (InertLE.bvar_iff.1 ha0) (WShape.le_to_T hx'le)
                exact ⟨_, hfp', TShape.le_trans hp2_gx'
                  (TShape.le_trans hle0 (TShape.app_mono (TShape.le_refl _) ha0_le))⟩
            have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ g.1),
                ∃ fJ : TShape, InertLE ρ fJ (stripExpr Γ f) ∧
                  ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
                    (WShape.T ⟨p.2, (g.2.2 p (hsub p hp)).2⟩) ≤
                      TShape.app fJ (WShape.T ⟨p.1, (g.2.2 p (hsub p hp)).1⟩) := by
              intro fl
              induction fl with
              | nil => intro _; exact ⟨TShape.bot, .bot (TShape.le_refl _), fun _ h => absurd h List.not_mem_nil⟩
              | cons p fl ih =>
                intro hsub
                obtain ⟨fp, hfp, hp_le⟩ := hpair p (hsub p List.mem_cons_self)
                obtain ⟨fr, hfr, hr_le⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
                have hc := InertLE.compat hfp hfr
                refine ⟨TShape.join fp fr hc, InertLE.join hfp hfr, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact TShape.le_trans hp_le (TShape.app_mono (TShape.join_le_l hc) (TShape.le_refl _))
                · exact TShape.le_trans (hr_le q hq') (TShape.app_mono (TShape.join_le_r hc) (TShape.le_refl _))
            obtain ⟨fJ, hfJ, hall⟩ := hfold g.1 (fun _ h => h)
            obtain ⟨f', s', hfJ_le, hf', hs', htf'⟩ := hf_ty hfJ
            by_cases hf'_bot : f' ≤ TShape.bot
            · have hnotnz : ¬ ShapeFun.NonZero g.1 := by
                rintro ⟨p, hp, hne⟩
                have h1 := TShape.le_trans (hall p hp)
                  (TShape.app_mono (TShape.le_trans hfJ_le hf'_bot) (TShape.le_refl _))
                rw [TShape.app_bot_l] at h1
                exact hne (Shape.le_bot.2 (congrArg Subtype.val (TShape.le_bot.1 h1)))
              refine .bot (TShape.le_trans hle ?_)
              unfold WShape.lam'; simp [hnotnz]; exact TShape.le_bot.2 rfl
            · have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_bot (htf'.bot_r hb)
              rw [stripExpr_forallE] at hs'
              cases hs' with
              | bot hb => exact absurd hb hs'_nbot
              | forallE _ _ _ _ hsle =>
                rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
                · exact absurd hsb hs'_nbot
                · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g', hnz', rfl, _⟩
                  · exact absurd hfb hf'_bot
                  · let K := max n n_g
                    have hnK : n ≤ K := Nat.le_max_left n n_g
                    have hngK : n_g ≤ K := Nat.le_max_right n n_g
                    have hg_le : g.lift K hnK ≤ g'.lift K hngK := by
                      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
                      obtain ⟨⟨ox, oy⟩, hom, hpair'⟩ := List.mem_map.1 hxy
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair'
                      let oxw : WShape n := ⟨ox, (g.2.2 (ox, oy) hom).1⟩
                      let oyw : WShape n := ⟨oy, (g.2.2 (ox, oy) hom).2⟩
                      have hoy_app : oyw.T ≤ ((g'.lift K hngK).app (oxw.lift K hnK)).T := by
                        have h1 := TShape.le_trans (hall (ox, oy) hom) (TShape.app_mono hfJ_le (TShape.le_refl _))
                        have hgl := TShape.lift_eqv (x := WShape.lam g' hnz') (Nat.succ_le_succ hngK)
                        have heqv := TShape.app_lam_eqv (g'.lift K hngK)
                          ((WShapeFun.nonZero_lift_iff hngK).2 hnz') (oxw.lift K hnK)
                        exact TShape.le_trans h1
                          (TShape.le_trans (TShape.app_mono hgl.1 (TShape.lift_eqv hnK).1) heqv.1)
                      have hoy_w : oyw.lift K hnK ≤ (g'.lift K hngK).app (oxw.lift K hnK) := by
                        have := (TShape.LE.def hnK (Nat.le_refl K)).1 hoy_app
                        dsimp only [WShape.T] at this; rwa [WShape.lift_self] at this
                      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (g'.lift K hngK).2.app_spec (oxw.lift K hnK).2
                      exact ⟨x0, y0, hm0, hx0, heq0 ▸ hoy_w⟩
                    have hlam_le : (WShape.lam' g).T ≤ (WShape.lam g' hnz').T := by
                      have h1 : (WShape.lam' g).T ≤ (WShape.lam' (g.lift K hnK)).T := by
                        rw [← WShape.lift_lam' hnK]; exact (TShape.lift_eqv (Nat.succ_le_succ hnK)).1
                      have h2 : (WShape.lam' (g.lift K hnK)).T ≤ (WShape.lam' (g'.lift K hngK)).T :=
                        WShape.le_to_T (WShape.lam'_le_lam' hg_le)
                      have h3 : (WShape.lam' (g'.lift K hngK)).T ≤ (WShape.lam g' hnz').T := by
                        have hnzK := (WShapeFun.nonZero_lift_iff hngK).2 hnz'
                        unfold WShape.lam'; simp only [hnzK, dite_true]
                        exact (TShape.lift_eqv (x := WShape.lam g' hnz') (Nat.succ_le_succ hngK)).2
                      exact TShape.le_trans h1 (TShape.le_trans h2 h3)
                    exact hf'.mono (TShape.le_trans hle hlam_le)
        · intro hm
          obtain ⟨f', s', hmf', hf', hs', htf'⟩ := hf_ty hm
          by_cases hf'_bot : f' ≤ TShape.bot
          · exact .bot (TShape.le_trans hmf' hf'_bot)
          · have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_bot (htf'.bot_r hb)
            rw [stripExpr_forallE] at hs'
            cases hs' with
            | bot hb => exact absurd hb hs'_nbot
            | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ hb_pi hb_pi' hd_pi hbody_pi hsle =>
              rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
              · exact absurd hsb hs'_nbot
              · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g, hnz, rfl, hlam⟩
                · exact absurd hfb hf'_bot
                · let K := max n_g n_s
                  have hng : n_g ≤ K := Nat.le_max_left n_g n_s
                  have hns : n_s ≤ K := Nat.le_max_right n_g n_s
                  have hs_orig : InertLE ρ (WShape.forallE b_s f_s).T
                      (.forallE (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) B)) :=
                    .forallE hb_pi hb_pi' hd_pi hbody_pi hsle
                  have hb_A : InertLE ρ (b_s.lift K hns).T (stripExpr Γ A) :=
                    hs_orig.forallE_inv.1.mono (TShape.lift_eqv hns).2
                  have hm_le : m ≤ (WShape.lam' (g.lift K hng)).T := by
                    have hnzK := (WShapeFun.nonZero_lift_iff hng).2 hnz
                    unfold WShape.lam'; simp only [hnzK, dite_true]
                    exact TShape.le_trans hmf' (TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)).1
                  refine .lam hb_A hlam.2.1 (fun x _ => ?_) hm_le
                  have happ_le : ((g.lift K hng).app x).T ≤ TShape.app (WShape.lam g hnz).T x.T := by
                    have heqv := TShape.app_lam_eqv (g.lift K hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) x
                    have hgl := TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
                    exact TShape.le_trans heqv.2 (TShape.app_mono hgl.2 (TShape.le_refl _))
                  exact .app hf'.weak (.bvar (TShape.le_refl x.T)) happ_le
      refine ⟨heq, fun hm => ?_⟩
      obtain ⟨m', a, hm', hm'f, ha, htm⟩ := hf_ty (heq.1 hm)
      exact ⟨m', a, hm', heq.2 hm'f, ha, htm⟩
    | @proofIrrel Γ P p q _ _ _ ihP ihp ihq =>
      intro hΓ ρ W
      obtain ⟨_, hP_ty⟩ := ihP hΓ W
      obtain ⟨_, hp_ty⟩ := ihp hΓ W
      obtain ⟨_, hq_ty⟩ := ihq hΓ W
      have toBot : ∀ {M : Expr},
          (∀ {m}, InertLE ρ m M → InertInterpTyped ρ m M (stripExpr Γ P)) →
          ∀ {m}, InertLE ρ m M → m ≤ TShape.bot := by
        intro M hM m hm
        obtain ⟨m', a, hmm', _, haP, htm'⟩ := hM hm
        obtain ⟨a', s, haa', _, hs0, hta'⟩ := hP_ty haP
        rw [stripExpr_sort] at hs0
        have ha'_prop : a'.HasType (TShape.sort false) := by
          have hle := InertLE.sort_le hs0; rw [vlevelNonZero_zero] at hle
          exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta'
        have hm'_a' : m'.HasType a' := TShape.HasType.mono_r haa' ha'_prop.toType htm'
        exact TShape.le_trans hmm' (ha'_prop.proofIrrel hm'_a')
      exact ⟨fun {_} => ⟨fun h => .bot (toBot hp_ty h), fun h => .bot (toBot hq_ty h)⟩,
        fun h => InertInterpTyped.bot (toBot hp_ty h)⟩
    | delta hit _ hval =>
      have hnone := ht.no_delta ((belowTheory_visible_lookup_iff ht.revision rank r).1 hit).2
      rw [hval] at hnone; cases hnone
    | extra law => exact (ht.no_equations _ ((belowTheory_grows t rank r).laws law)).elim
    | @letDF Γ A A' _ v v' b b' B _ hv _ _ ihv ihb =>
      intro hΓ ρ W
      have hlv := (hv.forget (fun _ => hcl_r)).levelScope hΓ
      have hΓL : ∀ d ∈ LocalDecl.ldecl A v :: Γ, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨⟨hlv.2.2, hlv.1⟩, hΓ⟩
      obtain ⟨hv_eq, hv_ty⟩ := ihv hΓ W
      obtain ⟨hb_eq, hb_ty⟩ := ihb hΓL (W.ldecl hv_ty)
      rw [stripExpr_letE, stripExpr_letE, ← stripExpr_inst_ldecl Γ A v B]
      refine ⟨fun {m} => ?_, hb_ty⟩
      refine hb_eq.trans ?_
      rw [stripExpr_inst_ldecl Γ A v b', stripExpr_inst_ldecl Γ A' v' b',
        stripExpr_inst_cdecl Γ A b' v, stripExpr_inst_cdecl Γ A b' v']
      simp only [InertLE.inst_iff]
      exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, hv_eq.1 h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, hv_eq.2 h2⟩⟩
    | zeta hv _ ihv ihb =>
      intro hΓ ρ W
      have hlv := (hv.forget (fun _ => hcl_r)).levelScope hΓ
      have hΓL : ∀ d ∈ LocalDecl.ldecl _ _ :: _, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨⟨hlv.2.2, hlv.1⟩, hΓ⟩
      obtain ⟨_, hv_ty⟩ := ihv hΓ W
      obtain ⟨_, hb_ty⟩ := ihb hΓL (W.ldecl hv_ty)
      rw [stripExpr_letE, ← stripExpr_inst_ldecl _ _ _ _, ← stripExpr_inst_ldecl _ _ _ _]
      exact ⟨fun {_} => Iff.rfl, hb_ty⟩
    | natLitDF _ _ _ =>
      intro _ ρ _
      rw [stripExpr_natLit, stripExpr_natLitToConstructor, stripExpr_const]
      exact ⟨fun {_} => Iff.rfl, fun hm => InertInterpTyped.bot (InertLE.natToPeano_le _ hm)⟩
    | strLitDF rev =>
      change t.revision = .v436 at rev
      rw [ht.revision] at rev; cases rev
    | projDF =>
      intro _ ρ _
      rw [stripExpr_proj, stripExpr_proj]
      exact ⟨fun {_} => ⟨fun h => .bot (InertLE.proj_le h), fun h => .bot (InertLE.proj_le h)⟩,
        fun hm => InertInterpTyped.bot (InertLE.proj_le hm)⟩
    | @projBeta Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
        i ls args fieldTy val ΔC BC aTys aDoms aBodies
        grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext _ hproj _
        ihArgs _ _ =>
      intro hΓ ρ W
      rw [stripExpr_proj]
      have hl_t := ((belowTheory_visible_lookup_iff ht.revision rank r).1 hl).2
      obtain ⟨hrank_lt, hlc_t⟩ := (belowTheory_visible_lookup_iff ht.revision rank r).1 hlc
      have hls_wf : ∀ l ∈ ls, l.WF U :=
        levelWF_appN_const ((hproj.forget (fun _ => hcl_r)).levelScope hΓ).1
      obtain ⟨hctor_lwf, hfield_prop⟩ := hprop grant hl_t hlc_t hΔC hi hls_wf hls
      have hctor_cl : (Expr.forallTel ΔC BC).ClosedN 0 := ht.closed.type_closed hlc_t
      have haTys_eq := aTys_eq_esubst ha0 (fun k => hasteps (k.cast hΔC)) (fun k => hanext (k.cast hΔC))
      have haDoms_eq : ∀ (k : Nat) (hk : k < nP + nF),
          aDoms.getD k (.sort .zero) = esubst (argSub args k) ((ΔC[k]'(hΔC ▸ hk)).instL ls) := by
        intro k hk
        have h1 := hasteps ⟨k, hk⟩
        have h2 := haTys_eq k (Nat.le_of_lt (hΔC ▸ hk))
        rw [List.drop_eq_getElem_cons (hΔC ▸ hk), Expr.forallTel_cons, Expr.instL, esubst] at h2
        injection (Option.some.inj (h1.symm.trans h2))
      have hclosed_dom : ∀ (k : Nat) (hk : k < nP + nF),
          ((ΔC[k]'(hΔC ▸ hk)).instL ls).ClosedN k := fun k hk => by
        have h := (closedN_forallTel_drop hctor_cl).1 k (hΔC ▸ hk)
        rw [Nat.zero_add] at h
        exact h.instL ls
      have hback : ∀ (k : Nat) (hk : k ≤ nP + i) (xs : Fin k → TShape),
          (∀ j : Fin k, InertLE ρ (xs j) (stripExpr Γ (args.getD j.val (.sort .zero)))) →
          ∃ xs' : Fin k → TShape,
            (∀ j : Fin k, xs j ≤ xs' j) ∧
            InertFits (telPrefix (ΔC.map (·.instL ls)) k) (pushVec Valuation.nil xs') := by
        intro k
        induction k with
        | zero =>
          intro _ _ _
          exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, .nil⟩
        | succ k ih =>
          intro hk xs hxs
          have hk_lt : k < nP + nF := by omega
          have hlast := hxs ⟨k, Nat.lt_succ_self k⟩
          obtain ⟨xk', dk, hxk_le, _, hdk, htxk'⟩ := (ihArgs ⟨k, hk_lt⟩ hΓ W).2 hlast
          rw [haDoms_eq k hk_lt, stripExpr_esubst_argSub Γ args (hclosed_dom k hk_lt)] at hdk
          obtain ⟨ρy, hdk_y, hσy⟩ := InertLE.subst_inv hdk
          have hys_ok : ∀ j : Fin k,
              InertLE ρ (TShape.join (xs j.castSucc) (ρy (k - 1 - j.val))
                (InertLE.compat (hxs j.castSucc) (by
                  have h := hσy (k - 1 - j.val)
                  rw [argSub_lt _ (by omega)] at h
                  have hidx : k - 1 - (k - 1 - j.val) = j.val := by omega
                  rw [hidx] at h
                  have hget : (args.map (stripExpr Γ)).getD j.val (.sort .zero) =
                      stripExpr Γ (args.getD j.val (.sort .zero)) := by
                    simp only [List.getD, List.getElem?_map]; cases args[j.val]? <;> rfl
                  rwa [hget] at h)))
                (stripExpr Γ (args.getD j.val (.sort .zero))) := by
            intro j
            exact InertLE.join (hxs j.castSucc) (by
              have h := hσy (k - 1 - j.val)
              rw [argSub_lt _ (by omega)] at h
              have hidx : k - 1 - (k - 1 - j.val) = j.val := by omega
              rw [hidx] at h
              have hget : (args.map (stripExpr Γ)).getD j.val (.sort .zero) =
                  stripExpr Γ (args.getD j.val (.sort .zero)) := by
                simp only [List.getD, List.getElem?_map]; cases args[j.val]? <;> rfl
              rwa [hget] at h)
          let ys : Fin k → TShape := fun j =>
            TShape.join (xs j.castSucc) (ρy (k - 1 - j.val))
              (InertLE.compat (hxs j.castSucc) (by
                have h := hσy (k - 1 - j.val)
                rw [argSub_lt _ (by omega)] at h
                have hidx : k - 1 - (k - 1 - j.val) = j.val := by omega
                rw [hidx] at h
                have hget : (args.map (stripExpr Γ)).getD j.val (.sort .zero) =
                    stripExpr Γ (args.getD j.val (.sort .zero)) := by
                  simp only [List.getD, List.getElem?_map]; cases args[j.val]? <;> rfl
                rwa [hget] at h))
          obtain ⟨xs'_prev, hys_le, hW_prev⟩ := ih (Nat.le_of_lt hk) ys hys_ok
          let xs' : Fin (k + 1) → TShape := fun j =>
            if h : j.val < k then xs'_prev ⟨j.val, h⟩ else xk'
          have hxs_le' : ∀ j : Fin (k + 1), xs j ≤ xs' j := by
            intro j
            by_cases hj : j.val < k
            · simp only [xs', hj, dite_true]
              exact TShape.le_trans (TShape.join_le_l _) (hys_le ⟨j.val, hj⟩)
            · simp only [xs', hj, dite_false]
              have hjlt : j.val < k + 1 := j.isLt
              have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show j.val = k by omega)
              rw [hjk]; exact hxk_le
          have hdk_prev : InertLE (pushVec Valuation.nil xs'_prev) dk
              (stripExpr (telPrefix (ΔC.map (·.instL ls)) k) ((ΔC[k]'(hΔC ▸ hk_lt)).instL ls)) := by
            rw [stripExpr_telPrefix]
            have h1 : InertLE (pushVec Valuation.nil (fun j : Fin k => ρy (k - 1 - j.val))) dk
                (zetaErase ((ΔC[k]'(hΔC ▸ hk_lt)).instL ls)) := by
              refine (InertLE.closedN_iff (closedN_zetaErase (hclosed_dom k hk_lt)) ?_).1 hdk_y
              intro idx hidx
              rw [pushVec_lt _ _ hidx]
              have hrev : k - 1 - (k - 1 - idx) = idx := by omega
              rw [hrev]
            refine h1.mono_l fun idx => ?_
            by_cases hidx : idx < k
            · rw [pushVec_lt _ _ hidx, pushVec_lt _ _ hidx]
              exact TShape.le_trans (TShape.join_le_r _) (hys_le ⟨k - 1 - idx, by omega⟩)
            · have hbot : ∀ {n : Nat} (v : Fin n → TShape) {i : Nat}, n ≤ i →
                  pushVec Valuation.nil v i = TShape.bot := by
                intro n
                induction n with
                | zero => intro _ _ _; rfl
                | succ n ihn =>
                  intro v i hi
                  cases i with
                  | zero => omega
                  | succ j => exact ihn _ (Nat.le_of_succ_le_succ hi)
              rw [hbot _ (Nat.le_of_not_lt hidx), hbot _ (Nat.le_of_not_lt hidx)]
              exact TShape.le_refl _
          have hW_ext : InertFits (telPrefix (ΔC.map (·.instL ls)) (k + 1)) (pushVec Valuation.nil xs') := by
            have hk_map : k < (ΔC.map (·.instL ls)).length := by simp [hΔC, hk_lt]
            rw [telPrefix_succ hk_map]
            have heq_prev : (fun j : Fin k => xs' j.castSucc) = xs'_prev := by
              funext j; simp [xs', j.isLt]
            have heq_last : xs' ⟨k, Nat.lt_succ_self k⟩ = xk' := by simp [xs']
            simpa [pushVec, heq_prev, heq_last, List.getElem_map] using hW_prev.cdecl hdk_prev htxk'
          exact ⟨xs', hxs_le', hW_ext⟩
      have toBot_val : ∀ {m : TShape}, InertLE ρ m (stripExpr Γ val) → m ≤ TShape.bot := by
        intro m hm
        have hval_getD : args.getD (nP + i) (.sort .zero) = val := by
          simp [List.getD, hval]
        have hm' : InertLE ρ m (stripExpr Γ (args.getD (nP + i) (.sort .zero))) := by
          rwa [hval_getD]
        obtain ⟨m', a, hmm', _, ha, htm'⟩ := (ihArgs ⟨nP + i, by omega⟩ hΓ W).2 hm'
        rw [haDoms_eq (nP + i) (by omega), stripExpr_esubst_argSub Γ args (hclosed_dom (nP + i) (by omega))] at ha
        obtain ⟨ρy, ha_y, hσy⟩ := InertLE.subst_inv ha
        let xs : Fin (nP + i) → TShape := fun j => ρy (nP + i - 1 - j.val)
        have hxs : ∀ j : Fin (nP + i), InertLE ρ (xs j) (stripExpr Γ (args.getD j.val (.sort .zero))) := by
          intro j
          have h := hσy (nP + i - 1 - j.val)
          rw [argSub_lt _ (by omega)] at h
          have hidx : nP + i - 1 - (nP + i - 1 - j.val) = j.val := by omega
          rw [hidx] at h
          have hget : (args.map (stripExpr Γ)).getD j.val (.sort .zero) =
              stripExpr Γ (args.getD j.val (.sort .zero)) := by
            simp only [List.getD, List.getElem?_map]; cases args[j.val]? <;> rfl
          rwa [hget] at h
        obtain ⟨xs', hxs_le, hW_tel⟩ := hback (nP + i) (Nat.le_refl _) xs hxs
        have ha_tel : InertLE (pushVec Valuation.nil xs') a
            (stripExpr (telPrefix (ΔC.map (·.instL ls)) (nP + i)) ((ΔC[nP + i]'(by omega)).instL ls)) := by
          rw [stripExpr_telPrefix]
          have h1 : InertLE (pushVec Valuation.nil xs) a
              (zetaErase ((ΔC[nP + i]'(by omega)).instL ls)) := by
            refine (InertLE.closedN_iff (closedN_zetaErase (hclosed_dom (nP + i) (by omega))) ?_).1 ha_y
            intro idx hidx
            rw [pushVec_lt _ _ hidx]
            have hrev : nP + i - 1 - (nP + i - 1 - idx) = idx := by omega
            simp only [xs, hrev]
          refine h1.mono_l fun idx => ?_
          by_cases hidx : idx < nP + i
          · rw [pushVec_lt _ _ hidx, pushVec_lt _ _ hidx]; exact hxs_le _
          · have hbot : ∀ {n : Nat} (v : Fin n → TShape) {j : Nat}, n ≤ j →
                pushVec Valuation.nil v j = TShape.bot := by
              intro n
              induction n with
              | zero => intro _ _ _; rfl
              | succ n ihn =>
                intro v j hj
                cases j with
                | zero => omega
                | succ j' => exact ihn _ (Nat.le_of_succ_le_succ hj)
            rw [hbot _ (Nat.le_of_not_lt hidx), hbot _ (Nat.le_of_not_lt hidx)]
            exact TShape.le_refl _
        have htel_lwf : ∀ d ∈ telPrefix (ΔC.map (·.instL ls)) (nP + i), LocalDecl.LevelWF U d := by
          intro d hd
          simp only [telPrefix, List.mem_reverse, List.mem_map] at hd
          obtain ⟨e, he, rfl⟩ := hd
          have he' : e ∈ ΔC.map (·.instL ls) := List.mem_of_mem_take he
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he'
          exact levelWF_instL ((levelWF_forallTel_all hctor_lwf).1 e₀ he₀) hls_wf hls
        obtain ⟨a', s, haa', _, hs0, hta'⟩ :=
          (ih_rank (rank ctorNm) hrank_lt hfield_prop htel_lwf hW_tel).2 ha_tel
        rw [stripExpr_sort] at hs0
        have ha'_prop : a'.HasType (TShape.sort false) := by
          have hle := InertLE.sort_le hs0; rw [vlevelNonZero_zero] at hle
          exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta'
        have hm'_a' : m'.HasType a' := TShape.HasType.mono_r haa' ha'_prop.toType htm'
        exact TShape.le_trans hmm' (ha'_prop.proofIrrel hm'_a')
      exact ⟨fun {_} => ⟨fun h => .bot (InertLE.proj_le h), fun h => .bot (toBot_val h)⟩,
        fun hm => InertInterpTyped.bot (InertLE.proj_le hm)⟩
    | @structEta Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e _ _ _ _ _ _ _ _ _ _ ihe _ =>
      intro hΓ ρ W
      obtain ⟨_, he_ty⟩ := ihe hΓ W
      have toBot_e : ∀ {m : TShape}, InertLE ρ m (stripExpr Γ e) → m ≤ TShape.bot := by
        intro m hm
        obtain ⟨m', a, hmm', _, ha, htm'⟩ := he_ty hm
        rw [stripExpr_appN, stripExpr_const] at ha
        exact TShape.le_trans hmm' (htm'.bot_r (InertLE.appN_const_le ha))
      rw [stripExpr_appN, stripExpr_const]
      exact ⟨fun {_} => ⟨fun h => .bot (toBot_e h), fun h => .bot (InertLE.appN_const_le h)⟩,
        fun h => InertInterpTyped.bot (toBot_e h)⟩
    | @unique Γ A x y _ hx _ _ ihx ihy ihg =>
      intro hΓ ρ W
      have hA_wf : A.LevelWF U := ((hx.forget (fun _ => hcl_r)).levelScope hΓ).2.2
      have hΓ1 : ∀ d ∈ LocalDecl.cdecl A :: Γ, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨hA_wf, hΓ⟩
      have hΓ2 : ∀ d ∈ GenericPair.context Γ A, LocalDecl.LevelWF U d := by
        refine List.forall_mem_cons.mpr ⟨?_, hΓ1⟩
        exact levelWF_liftN hA_wf
      obtain ⟨_, hx_ty⟩ := ihx hΓ W
      obtain ⟨_, hy_ty⟩ := ihy hΓ W
      have toBot : ∀ {M : Expr},
          (∀ {m}, InertLE ρ m M → InertInterpTyped ρ m M (stripExpr Γ A)) →
          ∀ {m}, InertLE ρ m M → m ≤ TShape.bot := by
        intro M hM m hm
        obtain ⟨m', a, hmm', _, haA, htm'⟩ := hM hm
        have W1 : InertFits (.cdecl A :: Γ) (ρ.push m') := W.cdecl haA htm'
        have haA1 : InertLE (ρ.push m') a (stripExpr (.cdecl A :: Γ) A.lift) := by
          rw [stripExpr_lift_cdecl]; exact haA.weak
        have W2 : InertFits (GenericPair.context Γ A) ((ρ.push m').push TShape.bot) :=
          W1.cdecl haA1 (TShape.HasType.bot_iff.2 htm'.isType)
        have hb1 : InertLE ((ρ.push m').push TShape.bot) m'
            (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
          dsimp only [GenericPair.context]
          rw [stripExpr_bvar_succ_cdecl, stripExpr_bvar_zero_cdecl]
          exact .bvar (TShape.le_refl m')
        have hb0 := (ihg hΓ2 W2).1.1 hb1
        dsimp only [GenericPair.context] at hb0
        rw [stripExpr_bvar_zero_cdecl] at hb0
        exact TShape.le_trans hmm' (InertLE.bvar_iff.1 hb0)
      exact ⟨fun {_} => ⟨fun h => .bot (toBot hx_ty h), fun h => .bot (toBot hy_ty h)⟩,
        fun h => InertInterpTyped.bot (toBot hx_ty h)⟩

/-- Soundness of `InertLE` for every derivation in any `PropStructTheory t`. -/
theorem InertLE.sound {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    {M N A : Expr} (h : Derives t U .safe Γ M N A) (hΓ : ∀ d ∈ Γ, LocalDecl.LevelWF U d) :
    ∀ {ρ : Valuation}, InertFits Γ ρ →
      (∀ {m : TShape}, InertLE ρ m (stripExpr Γ M) ↔ InertLE ρ m (stripExpr Γ N)) ∧
      (∀ {m : TShape}, InertLE ρ m (stripExpr Γ M) →
        InertInterpTyped ρ m (stripExpr Γ M) (stripExpr Γ A)) := by
  obtain ⟨rank, bound, hbound, _, hprop⟩ := ht.ranked
  exact InertLE.sound_below ht hprop bound (h.weakenTheory (ht.grows_below_bound hbound)) hΓ

theorem InertCtx.fits {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    (hctx : InertCtx t U Γ) : InertFits Γ Valuation.nil := by
  induction hctx with
  | nil => exact .nil
  | cdecl hprev hA ih =>
    obtain ⟨a', _, ha'A, ha'_ty⟩ := InertInterpTyped.hsort
      (fun {a} ha => by simpa [stripExpr_sort] using (InertLE.sound ht hA (hprev.levelScope ht) ih).2 ha)
      (.bot (TShape.le_refl _))
    have hpush : Valuation.nil.push TShape.bot = Valuation.nil := by
      funext i; cases i <;> rfl
    rw [← hpush]
    exact ih.cdecl ha'A (TShape.HasType.bot_iff.2 ha'_ty)
  | ldecl hprev _ hv ih => exact ih.ldecl (InertLE.sound ht hv (hprev.levelScope ht) ih).2

/-! ## 4. Inert level-indexed logical relation and rank-stratified adequacy -/

structure InertLogRelBase (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (n : Nat) where
  DefEq (M N A : Expr) (m a : WShape n) : Prop
  TyDefEq (A B : Expr) (a : WShape n) : Prop

structure InertLogRel (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (n : Nat)
    extends InertLogRelBase t U Γ₀ n where
  sort_iff : ∀ {M N A r r'},
    DefEq M N A (.sort r) (.sort r') ↔
      (∃ l, TypePath t U .safe Γ₀ A (.sort l)) ∧
      ∃ l₁ l₂, InertWHRedS Γ₀ M (.sort l₁) ∧ InertWHRedS Γ₀ N (.sort l₂) ∧
        TypePath t U .safe Γ₀ M (.sort l₁) ∧ TypePath t U .safe Γ₀ N (.sort l₂) ∧ l₁ ≈ l₂
  sort_iff_ty : ∀ {M N r},
    TyDefEq M N (.sort r) ↔
      ∃ l₁ l₂, InertWHRedS Γ₀ M (.sort l₁) ∧ InertWHRedS Γ₀ N (.sort l₂) ∧
        TypePath t U .safe Γ₀ M (.sort l₁) ∧ TypePath t U .safe Γ₀ N (.sort l₂) ∧ l₁ ≈ l₂
  bot : ∀ {M N A a}, a.HasType WShape.type → DefEq M N A .bot a
  toType : ∀ {M N A m r}, DefEq M N A m (.sort r) → TyDefEq M N m
  left : ∀ {M N A m a}, DefEq M N A m a → DefEq M M A m a
  left_ty : ∀ {M N m}, TyDefEq M N m → TyDefEq M M m
  symm : ∀ {M N A m a}, DefEq M N A m a → DefEq N M A m a
  symm_ty : ∀ {M N m}, TyDefEq M N m → TyDefEq N M m
  trans : ∀ {M₁ M₂ M₃ A m a}, DefEq M₁ M₂ A m a → DefEq M₂ M₃ A m a → DefEq M₁ M₃ A m a
  trans_ty : ∀ {M₁ M₂ M₃ m}, TyDefEq M₁ M₂ m → TyDefEq M₂ M₃ m → TyDefEq M₁ M₃ m
  conv : ∀ {A B M N m a}, TyDefEq A B a → DefEq M N A m a → DefEq M N B m a
  mono_r_2 : ∀ {a a' M N A m}, a ≤ a' → m.HasType a → a'.HasType WShape.type →
    DefEq M N A m a' → DefEq M N A m a
  mono_r_2_ty : ∀ {a a' A B}, a ≤ a' → a.HasType WShape.type → a'.HasType WShape.type →
    TyDefEq A B a' → TyDefEq A B a
  mono_r_1 : ∀ {a a' M N A m}, a ≤ a' → m.HasType a → m.HasType a' →
    TyDefEq A A a' → DefEq M N A m a → DefEq M N A m a'
  mono_l : ∀ {m m' M N A a}, m ≤ m' → m.HasType a → m'.HasType a →
    DefEq M N A m' a → DefEq M N A m a
  join_ty : ∀ {A B m₁ m₂} (hC : m₁.Compat m₂),
    m₁.HasType WShape.type → m₂.HasType WShape.type →
    TyDefEq A B m₁ → TyDefEq A B m₂ → TyDefEq A B (m₁.join m₂ hC)
  whr : ∀ {M M' N N' A m a},
    InertWHRedS Γ₀ M M' → Derives t U .safe Γ₀ M M' A →
    InertWHRedS Γ₀ N N' → Derives t U .safe Γ₀ N N' A →
    (DefEq M N A m a ↔ DefEq M' N' A m a)
  whr_ty : ∀ {A A' B B' m},
    InertWHRedS Γ₀ A A' → TypePath t U .safe Γ₀ A A' →
    InertWHRedS Γ₀ B B' → TypePath t U .safe Γ₀ B B' →
    (TyDefEq A B m ↔ TyDefEq A' B' m)

/-! ### Rank 0: `InertLR0` -/

def InertLR0.TyDefEq (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (A B : Expr) : WShape 0 → Prop
  | ⟨.bot, _⟩ | ⟨.nat, _⟩ => True
  | ⟨.sort _, _⟩ =>
      ∃ l₁ l₂, InertWHRedS Γ₀ A (.sort l₁) ∧ InertWHRedS Γ₀ B (.sort l₂) ∧
        TypePath t U .safe Γ₀ A (.sort l₁) ∧ TypePath t U .safe Γ₀ B (.sort l₂) ∧ l₁ ≈ l₂

def InertLR0.DefEq (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) (M N A : Expr)
    (m a : WShape 0) : Prop :=
  match a.1 with
  | .bot | .nat => True
  | .sort _ =>
      match m.1 with
      | .bot => True
      | _ => (∃ l, TypePath t U .safe Γ₀ A (.sort l)) ∧ InertLR0.TyDefEq t U Γ₀ M N m

theorem InertLR0.TyDefEq.left {t : Theory} {U : Nat} {Γ₀ : List LocalDecl} {M N : Expr}
    {m : WShape 0} (h : InertLR0.TyDefEq t U Γ₀ M N m) : InertLR0.TyDefEq t U Γ₀ M M m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot | nat => trivial
  | sort _ => obtain ⟨l₁, _, rM, _, pM, _, _⟩ := h; exact ⟨l₁, l₁, rM, rM, pM, pM, rfl⟩

theorem InertLR0.TyDefEq.symm {t : Theory} {U : Nat} {Γ₀ : List LocalDecl} {M N : Expr}
    {m : WShape 0} (h : InertLR0.TyDefEq t U Γ₀ M N m) : InertLR0.TyDefEq t U Γ₀ N M m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot | nat => trivial
  | sort _ => obtain ⟨l₁, l₂, rM, rN, pM, pN, heq⟩ := h; exact ⟨l₂, l₁, rN, rM, pN, pM, heq.symm⟩

theorem InertLR0.TyDefEq.trans {t : Theory} {U : Nat} {Γ₀ : List LocalDecl}
    {M₁ M₂ M₃ : Expr} {m : WShape 0}
    (h1 : InertLR0.TyDefEq t U Γ₀ M₁ M₂ m) (h2 : InertLR0.TyDefEq t U Γ₀ M₂ M₃ m) :
    InertLR0.TyDefEq t U Γ₀ M₁ M₃ m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot | nat => trivial
  | sort _ =>
    obtain ⟨l₁, l₂, r1, r2, p1, _, e12⟩ := h1
    obtain ⟨l₂', l₃, r2', r3, _, p3, e23⟩ := h2
    have hEq := r2.determ InertWHNF.sort r2' InertWHNF.sort
    injection hEq with hEq; subst hEq
    exact ⟨l₁, l₃, r1, r3, p1, p3, e12.trans e23⟩

theorem InertLR0.TyDefEq.whr {t : Theory} {U : Nat} {Γ₀ : List LocalDecl}
    {A A' B B' : Expr} {m : WShape 0}
    (hA : InertWHRedS Γ₀ A A') (pA : TypePath t U .safe Γ₀ A A')
    (hB : InertWHRedS Γ₀ B B') (pB : TypePath t U .safe Γ₀ B B') :
    InertLR0.TyDefEq t U Γ₀ A B m ↔ InertLR0.TyDefEq t U Γ₀ A' B' m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot | nat => exact Iff.rfl
  | sort _ =>
    constructor <;> intro ⟨l₁, l₂, r1, r2, q1, q2, heq⟩
    · exact ⟨l₁, l₂, InertWHRedS.determ_l hA r1 InertWHNF.sort,
        InertWHRedS.determ_l hB r2 InertWHNF.sort, pA.symm.trans q1, pB.symm.trans q2, heq⟩
    · exact ⟨l₁, l₂, hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2, heq⟩

def InertLR0 (t : Theory) (U : Nat) (Γ₀ : List LocalDecl) : InertLogRel t U Γ₀ 0 where
  DefEq := InertLR0.DefEq t U Γ₀
  TyDefEq := InertLR0.TyDefEq t U Γ₀
  sort_iff := Iff.rfl
  sort_iff_ty := Iff.rfl
  bot {_ _ _ a} _ := by rcases a with ⟨sa, _⟩; cases sa <;> trivial
  toType {_ _ _ m _} h := by rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | sort _ | nat => exact h.2
  left {_ _ _ m a} h := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | sort _ | nat => exact ⟨h.1, h.2.left⟩
  left_ty := InertLR0.TyDefEq.left
  symm {_ _ _ m a} h := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | sort _ | nat => exact ⟨h.1, h.2.symm⟩
  symm_ty := InertLR0.TyDefEq.symm
  trans {_ _ _ _ m a} h1 h2 := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | sort _ | nat => exact ⟨h1.1, h1.2.trans h2.2⟩
  trans_ty := InertLR0.TyDefEq.trans
  conv {_ _ _ _ m a} hTy h := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot | nat => trivial
    | sort _ =>
      rcases m with ⟨sm, _⟩
      cases sm with
      | bot => trivial
      | sort _ | nat => obtain ⟨_, l₂, _, _, _, pB, _⟩ := hTy; exact ⟨⟨l₂, pB⟩, h.2⟩
  mono_r_2 {a a' _ _ _ _} le _ _ h := by
    rcases a with ⟨sa, _⟩; rcases a' with ⟨sa', _⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => cases sa' with | sort _ => exact h | bot | nat => cases le
  mono_r_2_ty {a a' _ _} le _ _ h := by
    rcases a with ⟨sa, _⟩; rcases a' with ⟨sa', _⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => cases sa' with | sort _ => exact h | bot | nat => cases le
  mono_r_1 {a a' _ _ _ m} le h1 _ _ h := by
    rcases a with ⟨sa, _⟩; rcases a' with ⟨sa', _⟩
    cases sa with
    | bot =>
      have hmb : m = WShape.bot := WShape.HasType.bot_r h1
      subst hmb; cases sa' <;> trivial
    | sort _ => cases sa' with | sort _ => exact h | bot | nat => cases le
    | nat => cases sa' with | nat => trivial | bot | sort _ => cases le
  mono_l {m m' _ _ _ a} le _ _ h := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot | nat => trivial
    | sort _ =>
      rcases m with ⟨sm, _⟩; rcases m' with ⟨sm', _⟩
      cases sm with
      | bot => trivial
      | sort _ => cases sm' with | sort _ => exact h | bot | nat => cases le
      | nat => cases sm' with | nat => exact h | bot | sort _ => cases le
  join_ty {_ _ m₁ m₂} hC _ _ h1 h2 := by
    rcases m₁ with ⟨s1, _⟩; rcases m₂ with ⟨s2, _⟩
    cases s1 with
    | bot => simpa [WShape.join, Shape.join] using h2
    | sort r1 =>
      cases s2 with
      | bot => simpa [WShape.join, Shape.join] using h1
      | sort r2 =>
        have hr : r1 = r2 := by simpa [WShape.Compat, Shape.Compat, Shape.compat] using hC
        subst hr; simpa [WShape.join, Shape.join] using h1
      | nat => cases hC
    | nat =>
      cases s2 with
      | bot | nat => trivial
      | sort _ => cases hC
  whr {_ _ _ _ _ m a} hM dM hN dN := by
    rcases a with ⟨sa, _⟩
    cases sa with
    | bot | nat => exact Iff.rfl
    | sort _ =>
      rcases m with ⟨sm, _⟩
      cases sm with
      | bot => exact Iff.rfl
      | sort _ | nat =>
        constructor <;> rintro ⟨⟨l, pA⟩, hty⟩
        · exact ⟨⟨l, pA⟩, (InertLR0.TyDefEq.whr hM (TypePath.one (pA.cast dM))
            hN (TypePath.one (pA.cast dN))).1 hty⟩
        · exact ⟨⟨l, pA⟩, (InertLR0.TyDefEq.whr hM (TypePath.one (pA.cast dM))
            hN (TypePath.one (pA.cast dN))).2 hty⟩
  whr_ty := InertLR0.TyDefEq.whr

/-! ### Rank `n + 1`: `InertLRS` -/

def InertLRS.PiDefEq {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    (IH : InertLogRel t U Γ₀ n) (B F₁ F₂ : Expr) (b : WShape n) (f : WShapeFun n) : Prop :=
  (∀ {a b' : Expr} {p : WShape n}, p.HasType b → Derives t U .safe Γ₀ a b' B → IH.DefEq a b' B p b →
    IH.TyDefEq (F₁.inst a) (F₁.inst b') (f.app p) ∧
    IH.TyDefEq (F₂.inst a) (F₂.inst b') (f.app p)) ∧
  (∀ {a : Expr} {p : WShape n}, p.HasType b → Derives t U .safe Γ₀ a a B → IH.DefEq a a B p b →
    IH.TyDefEq (F₁.inst a) (F₂.inst a) (f.app p))

theorem InertLRS.PiDefEq.left {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {B F₁ F₂ : Expr} {b : WShape n} {f : WShapeFun n}
    (h : InertLRS.PiDefEq IH B F₁ F₂ b f) : InertLRS.PiDefEq IH B F₁ F₁ b f :=
  ⟨fun hp ha a1 => ⟨(h.1 hp ha a1).1, (h.1 hp ha a1).1⟩,
   fun hp ha a1 => (h.1 hp ha a1).1⟩

def InertLRS.ValTyPi2 {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    (IH : InertLogRel t U Γ₀ n) (M₁ M₂ : Expr) (b : WShape n) (f : WShapeFun n) : Prop :=
  ∃ B₁ F₁ B₂ F₂ u₁ v₁ u₂ v₂,
    InertWHRedS Γ₀ M₁ (.forallE B₁ F₁) ∧ InertWHRedS Γ₀ M₂ (.forallE B₂ F₂) ∧
    TypePath t U .safe Γ₀ M₁ (.forallE B₁ F₁) ∧ TypePath t U .safe Γ₀ M₂ (.forallE B₂ F₂) ∧
    TypePath t U .safe Γ₀ B₁ B₂ ∧ TypePath t U .safe (.cdecl B₁ :: Γ₀) F₁ F₂ ∧
    Derives t U .safe Γ₀ B₁ B₁ (.sort u₁) ∧ Derives t U .safe (.cdecl B₁ :: Γ₀) F₁ F₁ (.sort v₁) ∧
    Derives t U .safe Γ₀ B₂ B₂ (.sort u₂) ∧ Derives t U .safe (.cdecl B₂ :: Γ₀) F₂ F₂ (.sort v₂) ∧
    IH.TyDefEq B₁ B₂ b ∧
    InertLRS.PiDefEq IH B₁ F₁ F₂ b f

def InertLRS.LamDefEq {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    (IH : InertLogRel t U Γ₀ n) (M N A₁ A₂ : Expr)
    (m : WShapeFun n) (a₁ : WShape n) (a₂ : WShapeFun n) : Prop :=
  (∀ {a b : Expr} {p : WShape n}, p.HasType a₁ → Derives t U .safe Γ₀ a b A₁ → IH.DefEq a b A₁ p a₁ →
    IH.DefEq (.app M a) (.app M b) (A₂.inst a) (m.app p) (a₂.app p) ∧
    IH.DefEq (.app N a) (.app N b) (A₂.inst a) (m.app p) (a₂.app p)) ∧
  (∀ {a : Expr} {p : WShape n}, p.HasType a₁ → Derives t U .safe Γ₀ a a A₁ → IH.DefEq a a A₁ p a₁ →
    IH.DefEq (.app M a) (.app N a) (A₂.inst a) (m.app p) (a₂.app p))

theorem InertLRS.LamDefEq.left {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M N A₁ A₂ : Expr} {m : WShapeFun n} {a₁ : WShape n}
    {a₂ : WShapeFun n} (h : InertLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂) :
    InertLRS.LamDefEq IH M M A₁ A₂ m a₁ a₂ :=
  ⟨fun hp ha a1 => ⟨(h.1 hp ha a1).1, (h.1 hp ha a1).1⟩, fun hp ha a1 => (h.1 hp ha a1).1⟩

theorem InertLRS.LamDefEq.symm {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M N A₁ A₂ : Expr} {m : WShapeFun n} {a₁ : WShape n}
    {a₂ : WShapeFun n} (h : InertLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂) :
    InertLRS.LamDefEq IH N M A₁ A₂ m a₁ a₂ :=
  ⟨fun hp ha a1 => ⟨(h.1 hp ha a1).2, (h.1 hp ha a1).1⟩, fun hp ha a1 => IH.symm (h.2 hp ha a1)⟩

theorem InertLRS.LamDefEq.trans {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M₁ M₂ M₃ A₁ A₂ : Expr} {m : WShapeFun n} {a₁ : WShape n}
    {a₂ : WShapeFun n} (h1 : InertLRS.LamDefEq IH M₁ M₂ A₁ A₂ m a₁ a₂)
    (h2 : InertLRS.LamDefEq IH M₂ M₃ A₁ A₂ m a₁ a₂) :
    InertLRS.LamDefEq IH M₁ M₃ A₁ A₂ m a₁ a₂ :=
  ⟨fun hp ha a1 => ⟨(h1.1 hp ha a1).1, (h2.1 hp ha a1).2⟩,
   fun hp ha a1 => IH.trans (h1.2 hp ha a1) (h2.2 hp ha a1)⟩

theorem InertLRS.PiDefEq.mono_r_2 {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {B F₁ F₂ : Expr} {b b' : WShape n} {f f' : WShapeFun n}
    {r r' : Bool} (le₁ : b ≤ b') (le₂ : f ≤ f')
    (htpi : WShape.HasTypePi f b r) (htpi' : WShape.HasTypePi f' b' r')
    (hValB : IH.TyDefEq B B b') (h : InertLRS.PiDefEq IH B F₁ F₂ b' f') :
    InertLRS.PiDefEq IH B F₁ F₂ b f := by
  refine ⟨fun {a b₀ p} hp ha a1 => ?_, fun {a p} hp ha a1 => ?_⟩
  all_goals
    have hp' := WShape.HasType.mono_r le₁ (WShape.HasTypePi.isType_dom htpi') hp
    have a2 := IH.mono_r_1 le₁ hp hp' hValB a1
    have hm_tgt := (WShape.HasTypePi.app htpi p).toType
    have hm_src := (WShape.HasTypePi.app htpi' p).toType
  · obtain ⟨t1, t2⟩ := h.1 hp' ha a2
    exact ⟨IH.mono_r_2_ty (WShapeFun.app_mono_l le₂ p) hm_tgt hm_src t1,
           IH.mono_r_2_ty (WShapeFun.app_mono_l le₂ p) hm_tgt hm_src t2⟩
  · exact IH.mono_r_2_ty (WShapeFun.app_mono_l le₂ p) hm_tgt hm_src (h.2 hp' ha a2)

theorem InertLRS.LamDefEq.mono_r_1 {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M N A₁ A₂ : Expr} {m : WShapeFun n} {a₁ a₁' : WShape n}
    {a₂ a₂' : WShapeFun n} (le₁ : a₁ ≤ a₁') (le₂ : a₂ ≤ a₂')
    (hm : WShape.HasTypeLam m a₁ a₂) (hm' : WShape.HasTypeLam m a₁' a₂')
    (piEV : InertLRS.PiDefEq IH A₁ A₂ A₂ a₁' a₂')
    (h : InertLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂) :
    InertLRS.LamDefEq IH M N A₁ A₂ m a₁' a₂' := by
  refine ⟨fun {a b x} hx ha a1 => ?_, fun {a x} hx ha a1 => ?_⟩
  all_goals
    obtain ⟨x', le', hax, h1⟩ := WShape.HasDom.elim hm.2.1 x
    have hax' := WShape.HasType.mono_r le₁ hx.isType hax
    have a1_down := IH.mono_r_2 le₁ hax hx.isType (IH.mono_l le' hax' hx a1)
    have hg_x := WShape.HasTypeLam.app hm x'
    have hg_p := Shape.HasType.mono_equiv (m.app x').2 (m.app x).2 (a₂.app x').2
      (WShapeFun.app_mono_r m le') h1 hg_x
    have le_cod := WShape.le_trans (WShapeFun.app_mono_r a₂ le') (WShapeFun.app_mono_l le₂ x)
    have ht_cod := (WShape.HasTypePi.app hm'.1 x).toType
    have hm_target := WShape.HasType.mono_r le_cod ht_cod hg_p
  · obtain ⟨p1, p2⟩ := h.1 hax ha a1_down
    have tyA₂ := (piEV.1 hx (der_left ha) (IH.left a1)).1
    exact ⟨IH.mono_r_1 le_cod hg_p hm_target tyA₂ (IH.mono_l h1 hg_p hg_x p1),
           IH.mono_r_1 le_cod hg_p hm_target tyA₂ (IH.mono_l h1 hg_p hg_x p2)⟩
  · exact IH.mono_r_1 le_cod hg_p hm_target (piEV.2 hx ha a1) (IH.mono_l h1 hg_p hg_x (h.2 hax ha a1_down))

theorem InertLRS.LamDefEq.mono_r_2 {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M N A₁ A₂ : Expr} {m : WShapeFun n} {a₁ a₁' : WShape n}
    {a₂ a₂' : WShapeFun n} {r' : Bool} (le₁ : a₁ ≤ a₁') (le₂ : a₂ ≤ a₂')
    (hm : WShape.HasTypeLam m a₁ a₂) (hValA₁ : IH.TyDefEq A₁ A₁ a₁')
    (htpi' : WShape.HasTypePi a₂' a₁' r') (h : InertLRS.LamDefEq IH M N A₁ A₂ m a₁' a₂') :
    InertLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂ := by
  refine ⟨fun {a b x} hp ha a1 => ?_, fun {a x} hp ha a1 => ?_⟩
  all_goals
    have hp' := WShape.HasType.mono_r le₁ (WShape.HasTypePi.isType_dom htpi') hp
    have a1' := IH.mono_r_1 le₁ hp hp' hValA₁ a1
    have hm_tgt := WShape.HasTypeLam.app hm x
    have ht_src := (WShape.HasTypePi.app htpi' x).toType
  · obtain ⟨d1, d2⟩ := h.1 hp' ha a1'
    exact ⟨IH.mono_r_2 (WShapeFun.app_mono_l le₂ x) hm_tgt ht_src d1,
           IH.mono_r_2 (WShapeFun.app_mono_l le₂ x) hm_tgt ht_src d2⟩
  · exact IH.mono_r_2 (WShapeFun.app_mono_l le₂ x) hm_tgt ht_src (h.2 hp' ha a1')

theorem InertLRS.LamDefEq.mono_l {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M N A₁ A₂ : Expr} {m m' : WShapeFun n} {a₁ : WShape n}
    {a₂ : WShapeFun n} (le : m ≤ m') (hm : WShape.HasTypeLam m a₁ a₂)
    (hm' : WShape.HasTypeLam m' a₁ a₂) (h : InertLRS.LamDefEq IH M N A₁ A₂ m' a₁ a₂) :
    InertLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂ := by
  refine ⟨fun {a b x} hp ha a1 => ?_, fun {a x} hp ha a1 => ?_⟩
  all_goals
    have hm_tgt := WShape.HasTypeLam.app hm x
    have hm_src := WShape.HasTypeLam.app hm' x
  · obtain ⟨d1, d2⟩ := h.1 hp ha a1
    exact ⟨IH.mono_l (WShapeFun.app_mono_l le x) hm_tgt hm_src d1,
           IH.mono_l (WShapeFun.app_mono_l le x) hm_tgt hm_src d2⟩
  · exact IH.mono_l (WShapeFun.app_mono_l le x) hm_tgt hm_src (h.2 hp ha a1)

theorem InertLRS.PiDefEq.join {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {B₁ F₁ F₂ : Expr} {b₁ b₂ : WShape n} {f₁ f₂ : WShapeFun n}
    {r₁ r₂ : Bool} (htB₁ : b₁.HasType WShape.type) (htB₂ : b₂.HasType WShape.type)
    (hC_b : b₁.Compat b₂) (ht₁ : WShape.HasTypePi f₁ b₁ r₁) (ht₂ : WShape.HasTypePi f₂ b₂ r₂)
    (hC_f : f₁.Compat f₂) (hE₁ : InertLRS.PiDefEq IH B₁ F₁ F₂ b₁ f₁)
    (hE₂ : InertLRS.PiDefEq IH B₁ F₁ F₂ b₂ f₂) :
    InertLRS.PiDefEq IH B₁ F₁ F₂ (b₁.join b₂ hC_b) (f₁.join f₂ hC_f) := by
  have htB_join : (b₁.join b₂ hC_b).HasType WShape.type := by
    have hJ := htB₁.join hC_b (WShape.compat_refl _) htB₂; rwa [WShape.sort_join_sort] at hJ
  refine ⟨fun {a b' p} hp ha a1 => ?_, fun {a p} hp ha a1 => ?_⟩
  all_goals
    obtain ⟨dx, dle, dht, dapp⟩ := WShape.HasDom.elim ht₁.1 p
    have c2 := IH.mono_r_2 (WShape.join_le_l hC_b) dht htB_join
      (IH.mono_l dle (WShape.HasType.mono_r (WShape.join_le_l hC_b) htB_join dht) hp a1)
    obtain ⟨ex, ele, eht, eapp⟩ := WShape.HasDom.elim ht₂.1 p
    have c3 := IH.mono_r_2 (WShape.join_le_r hC_b) eht htB_join
      (IH.mono_l ele (WShape.HasType.mono_r (WShape.join_le_r hC_b) htB_join eht) hp a1)
    have ht_f1 := (WShape.HasTypePi.app ht₁ p).toType
    have ht_f2 := (WShape.HasTypePi.app ht₂ p).toType
    have hC_fp := WShapeFun.app_compat hC_f p
    have ht_fJ' : ((f₁.app p).join (f₂.app p) hC_fp).HasType WShape.type := by
      have hJ := ht_f1.join hC_fp (WShape.compat_refl _) ht_f2; rwa [WShape.sort_join_sort] at hJ
    have hle_J := WShapeFun.app_join_le_join hC_f p
    have ht_fJ : ((f₁.join f₂ hC_f).app p).HasType WShape.type :=
      Shape.HasType.mono_equiv ((f₁.app p).join (f₂.app p) hC_fp).2 ((f₁.join f₂ hC_f).app p).2
        WShape.type.2 (WShapeFun.join_app_le hC_f p) hle_J ht_fJ'
    have cvt_d {X Y} (h : IH.TyDefEq X Y (f₁.app dx)) : IH.TyDefEq X Y (f₁.app p) :=
      IH.mono_r_2_ty dapp ht_f1 (WShape.HasTypePi.app ht₁ dx).toType h
    have cvt_e {X Y} (h : IH.TyDefEq X Y (f₂.app ex)) : IH.TyDefEq X Y (f₂.app p) :=
      IH.mono_r_2_ty eapp ht_f2 (WShape.HasTypePi.app ht₂ ex).toType h
  · constructor
    · exact IH.mono_r_2_ty hle_J ht_fJ ht_fJ' <| IH.join_ty hC_fp ht_f1 ht_f2
        (cvt_d (hE₁.1 dht ha c2).1) (cvt_e (hE₂.1 eht ha c3).1)
    · exact IH.mono_r_2_ty hle_J ht_fJ ht_fJ' <| IH.join_ty hC_fp ht_f1 ht_f2
        (cvt_d (hE₁.1 dht ha c2).2) (cvt_e (hE₂.1 eht ha c3).2)
  · exact IH.mono_r_2_ty hle_J ht_fJ ht_fJ' <| IH.join_ty hC_fp ht_f1 ht_f2
      (cvt_d (hE₁.2 dht ha c2)) (cvt_e (hE₂.2 eht ha c3))

theorem InertLRS.LamDefEq.whr {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M M' N N' A₁ A₂ : Expr} {m : WShapeFun n} {a₁ : WShape n}
    {a₂ : WShapeFun n}
    (hM : InertWHRedS Γ₀ M M') (dM : Derives t U .safe Γ₀ M M' (.forallE A₁ A₂))
    (hN : InertWHRedS Γ₀ N N') (dN : Derives t U .safe Γ₀ N N' (.forallE A₁ A₂)) :
    InertLRS.LamDefEq IH M N A₁ A₂ m a₁ a₂ ↔ InertLRS.LamDefEq IH M' N' A₁ A₂ m a₁ a₂ := by
  constructor <;> intro ⟨pav, pae⟩ <;>
    refine ⟨fun {a b p} hp ha a1 => ?_, fun {a p} hp ha a1 => ?_⟩
  · obtain ⟨d1, d2⟩ := pav hp ha a1
    have hMa := Derives.appDF dM (der_left ha)
    have hNa := Derives.appDF dN (der_left ha)
    have hMb_a := (Derives.appDF (der_left dM) ha).symm.trans (Derives.appDF dM ha)
    have hNb_a := (Derives.appDF (der_left dN) ha).symm.trans (Derives.appDF dN ha)
    exact ⟨(IH.whr (InertWHRedS.app hM) hMa (InertWHRedS.app hM) hMb_a).1 d1,
           (IH.whr (InertWHRedS.app hN) hNa (InertWHRedS.app hN) hNb_a).1 d2⟩
  · exact (IH.whr (InertWHRedS.app hM) (Derives.appDF dM ha)
      (InertWHRedS.app hN) (Derives.appDF dN ha)).1 (pae hp ha a1)
  · obtain ⟨d1, d2⟩ := pav hp ha a1
    have hMa := Derives.appDF dM (der_left ha)
    have hNa := Derives.appDF dN (der_left ha)
    have hMb_a := (Derives.appDF (der_left dM) ha).symm.trans (Derives.appDF dM ha)
    have hNb_a := (Derives.appDF (der_left dN) ha).symm.trans (Derives.appDF dN ha)
    exact ⟨(IH.whr (InertWHRedS.app hM) hMa (InertWHRedS.app hM) hMb_a).2 d1,
           (IH.whr (InertWHRedS.app hN) hNa (InertWHRedS.app hN) hNb_a).2 d2⟩
  · exact (IH.whr (InertWHRedS.app hM) (Derives.appDF dM ha)
      (InertWHRedS.app hN) (Derives.appDF dN ha)).2 (pae hp ha a1)

def InertLRS.TyDefEq {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    (IH : InertLogRel t U Γ₀ n) (M N : Expr) : WShape (n + 1) → Prop
  | ⟨.bot, _⟩ | ⟨.nat, _⟩ | ⟨.zero, _⟩ | ⟨.succ _, _⟩ | ⟨.lam _, _⟩ => True
  | ⟨.sort _, _⟩ =>
      ∃ l₁ l₂, InertWHRedS Γ₀ M (.sort l₁) ∧ InertWHRedS Γ₀ N (.sort l₂) ∧
        TypePath t U .safe Γ₀ M (.sort l₁) ∧ TypePath t U .safe Γ₀ N (.sort l₂) ∧ l₁ ≈ l₂
  | ⟨.forallE b f, wf⟩ => InertLRS.ValTyPi2 IH M N ⟨b, wf.1⟩ ⟨f, wf.2⟩

theorem InertLRS.TyDefEq.left {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M N : Expr} {m : WShape (n + 1)}
    (h : InertLRS.TyDefEq IH M N m) : InertLRS.TyDefEq IH M M m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot | nat | zero | succ _ | lam _ => trivial
  | sort _ => obtain ⟨l₁, _, rM, _, pM, _, _⟩ := h; exact ⟨l₁, l₁, rM, rM, pM, pM, rfl⟩
  | forallE b f =>
    obtain ⟨B₁, F₁, _, _, u₁, v₁, _, _, rM, _, pM, _, _, _, hB₁, hF₁, _, _, hValB, hE⟩ := h
    exact ⟨B₁, F₁, B₁, F₁, u₁, v₁, u₁, v₁, rM, rM, pM, pM, .same, .same,
      hB₁, hF₁, hB₁, hF₁, IH.left_ty hValB, hE.left⟩

theorem InertLRS.TyDefEq.symm {t : Theory} (ht : PropStructTheory t) {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M N : Expr} {m : WShape (n + 1)}
    (h : InertLRS.TyDefEq IH M N m) : InertLRS.TyDefEq IH N M m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot | nat | zero | succ _ | lam _ => trivial
  | sort _ => obtain ⟨l₁, l₂, rM, rN, pM, pN, heq⟩ := h; exact ⟨l₂, l₁, rN, rM, pN, pM, heq.symm⟩
  | forallE b f =>
    obtain ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rM, rN, pM, pN, pB, pF,
      hB₁, hF₁, hB₂, hF₂, hValB, hE1, hE2⟩ := h
    have hValB' := IH.symm_ty hValB
    refine ⟨B₂, F₂, B₁, F₁, u₂, v₂, u₁, v₁, rN, rM, pN, pM,
      pB.symm, pB.change_cdecl_path ht.closed pF.symm,
      hB₂, hF₂, hB₁, hF₁, hValB', fun hp ha a1 => ?_, fun hp ha a1 => ?_⟩
    · exact (hE1 hp (pB.symm.cast ha) (IH.conv hValB' a1)).symm
    · exact IH.symm_ty (hE2 hp (pB.symm.cast ha) (IH.conv hValB' a1))

theorem InertLRS.TyDefEq.trans {t : Theory} (ht : PropStructTheory t) {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {M₁ M₂ M₃ : Expr} {m : WShape (n + 1)}
    (h1 : InertLRS.TyDefEq IH M₁ M₂ m) (h2 : InertLRS.TyDefEq IH M₂ M₃ m) :
    InertLRS.TyDefEq IH M₁ M₃ m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot | nat | zero | succ _ | lam _ => trivial
  | sort _ =>
    obtain ⟨l₁, l₂, r1, r2, p1, _, e12⟩ := h1
    obtain ⟨l₂', l₃, r2', r3, _, p3, e23⟩ := h2
    have hEq := r2.determ InertWHNF.sort r2' InertWHNF.sort
    injection hEq with hEq; subst hEq
    exact ⟨l₁, l₃, r1, r3, p1, p3, e12.trans e23⟩
  | forallE b f =>
    obtain ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, r1, r2, p1, _, pB12, pF12,
      hB₁, hF₁, _, _, hValB12, hE1⟩ := h1
    obtain ⟨B₂', F₂', B₃, F₃, _, _, u₃, v₃, r2', r3, _, p3, pB23, pF23,
      _, _, hB₃, hF₃, hValB23, hE2⟩ := h2
    have hEq := r2.determ InertWHNF.forallE r2' InertWHNF.forallE
    injection hEq with hB2eq hF2eq; subst hB2eq; subst hF2eq
    have pF23' := pB12.symm.change_cdecl_path ht.closed pF23
    refine ⟨B₁, F₁, B₃, F₃, u₁, v₁, u₃, v₃, r1, r3, p1, p3,
      pB12.trans pB23, pF12.trans pF23', hB₁, hF₁, hB₃, hF₃,
      IH.trans_ty hValB12 hValB23, fun hp ha a1 => ?_, fun hp ha a1 => ?_⟩
    · exact ⟨(hE1.1 hp ha a1).1, (hE2.1 hp (pB12.cast ha) (IH.conv hValB12 a1)).2⟩
    · exact IH.trans_ty (hE1.2 hp ha a1) (hE2.2 hp (pB12.cast ha) (IH.conv hValB12 a1))

theorem InertLRS.TyDefEq.whr {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    {IH : InertLogRel t U Γ₀ n} {A A' B B' : Expr} {m : WShape (n + 1)}
    (hA : InertWHRedS Γ₀ A A') (pA : TypePath t U .safe Γ₀ A A')
    (hB : InertWHRedS Γ₀ B B') (pB : TypePath t U .safe Γ₀ B B') :
    InertLRS.TyDefEq IH A B m ↔ InertLRS.TyDefEq IH A' B' m := by
  rcases m with ⟨sm, _⟩
  cases sm with
  | bot | nat | zero | succ _ | lam _ => exact Iff.rfl
  | sort _ =>
    constructor <;> intro ⟨l₁, l₂, r1, r2, q1, q2, heq⟩
    · exact ⟨l₁, l₂, InertWHRedS.determ_l hA r1 InertWHNF.sort,
        InertWHRedS.determ_l hB r2 InertWHNF.sort, pA.symm.trans q1, pB.symm.trans q2, heq⟩
    · exact ⟨l₁, l₂, hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2, heq⟩
  | forallE b f =>
    constructor <;>
      intro ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, r1, r2, q1, q2, rest⟩
    · exact ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂,
        InertWHRedS.determ_l hA r1 InertWHNF.forallE, InertWHRedS.determ_l hB r2 InertWHNF.forallE,
        pA.symm.trans q1, pB.symm.trans q2, rest⟩
    · exact ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂,
        hA.trans r1, hB.trans r2, pA.trans q1, pB.trans q2, rest⟩

def InertLRS.DefEq {t : Theory} {U n : Nat} {Γ₀ : List LocalDecl}
    (IH : InertLogRel t U Γ₀ n) (M N A : Expr) (m a : WShape (n + 1)) : Prop :=
  match ha : a.1 with
  | .bot | .nat => True
  | .sort _ =>
      match m.1 with
      | .bot => True
      | _ => (∃ l, TypePath t U .safe Γ₀ A (.sort l)) ∧ InertLRS.TyDefEq IH M N m
  | .forallE a₁ a₂ =>
      have wfa1 : a₁.WF := (ha ▸ a.2).1
      have wfa2 : ShapeFun.WF Shape.WF a₂ := (ha ▸ a.2).2
      match hm : m.1 with
      | .bot => True
      | .lam mg =>
          ∃ A₁ A₂ u v,
            InertWHRedS Γ₀ A (.forallE A₁ A₂) ∧ TypePath t U .safe Γ₀ A (.forallE A₁ A₂) ∧
            Derives t U .safe Γ₀ A₁ A₁ (.sort u) ∧ IH.TyDefEq A₁ A₁ ⟨a₁, wfa1⟩ ∧
            Derives t U .safe (.cdecl A₁ :: Γ₀) A₂ A₂ (.sort v) ∧
            InertLRS.PiDefEq IH A₁ A₂ A₂ ⟨a₁, wfa1⟩ ⟨a₂, wfa2⟩ ∧
            InertLRS.LamDefEq IH M N A₁ A₂ ⟨mg, (hm ▸ m.2).1⟩ ⟨a₁, wfa1⟩ ⟨a₂, wfa2⟩
      | _ => False
  | _ => False

def InertLRS {t : Theory} (ht : PropStructTheory t) {U n : Nat} {Γ₀ : List LocalDecl}
    (IH : InertLogRel t U Γ₀ n) : InertLogRel t U Γ₀ (n + 1) where
  DefEq := InertLRS.DefEq IH
  TyDefEq := InertLRS.TyDefEq IH
  sort_iff := Iff.rfl
  sort_iff_ty := Iff.rfl
  bot {_ _ _ a} ha := by
    rcases WShape.HasType.type_casesS ha with rfl | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl, _⟩ <;> trivial
  toType {_ _ _ m _} h := by rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | _ => exact h.2
  left {_ _ _ m a} h := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | _ => exact ⟨h.1, h.2.left⟩
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam mg =>
        obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP⟩ := h
        exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP.left⟩
      | sort _ | nat | zero | succ _ | forallE _ _ => exact h
    | zero | succ _ | lam _ => exact h
  left_ty := InertLRS.TyDefEq.left
  symm {_ _ _ m a} h := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | _ => exact ⟨h.1, h.2.symm ht⟩
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam mg =>
        obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP⟩ := h
        exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP.symm⟩
      | sort _ | nat | zero | succ _ | forallE _ _ => exact h
    | zero | succ _ | lam _ => exact h
  symm_ty := InertLRS.TyDefEq.symm ht
  trans {_ _ _ _ m a} h1 h2 := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | _ => exact ⟨h1.1, h1.2.trans ht h2.2⟩
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam mg =>
        obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP1⟩ := h1
        obtain ⟨A₁', A₂', _, _, rA', _, _, _, _, _, hP2⟩ := h2
        have hEq := rA.determ InertWHNF.forallE rA' InertWHNF.forallE
        injection hEq with h1eq h2eq; subst h1eq; subst h2eq
        exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP1.trans hP2⟩
      | sort _ | nat | zero | succ _ | forallE _ _ => exact h1
    | zero | succ _ | lam _ => exact h1
  trans_ty := InertLRS.TyDefEq.trans ht
  conv {_ _ _ _ m a} hTy h := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot | nat => trivial
    | sort _ =>
      rcases m with ⟨sm, _⟩
      cases sm with
      | bot => trivial
      | _ => obtain ⟨_, l₂, _, _, _, pB, _⟩ := hTy; exact ⟨⟨l₂, pB⟩, h.2⟩
    | forallE a₁ a₂ =>
      obtain ⟨B, F, B', F', u₁, v₁, u₂, v₂, rA, rA', _, pA', pBB', pFF',
        _, _, hB', hF', hValB, hEdge⟩ := hTy
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam mg =>
        obtain ⟨A₁, A₂, _, _, rA₁, _, _, _, _, _, hP⟩ := h
        have hEq := rA.determ InertWHNF.forallE rA₁ InertWHNF.forallE
        injection hEq with h1eq h2eq; subst h1eq; subst h2eq
        refine ⟨B', F', u₂, v₂, rA', pA', hB', IH.left_ty (IH.symm_ty hValB), hF', ?_, ?_⟩
        · refine ⟨fun hp ha a1 => ?_, fun hp ha a1 => ?_⟩ <;>
            have ha' := pBB'.symm.cast ha
          · exact and_self_iff.2 (hEdge.1 hp ha' (IH.conv (IH.symm_ty hValB) a1)).2
          · exact (hEdge.1 hp ha' (IH.conv (IH.symm_ty hValB) a1)).2
        · refine ⟨fun hp ha a1 => ?_, fun hp ha a1 => ?_⟩
          all_goals
            have a2 := IH.conv (IH.symm_ty hValB) a1
            have ha' := pBB'.symm.cast ha
            have c := hEdge.2 hp (der_left ha') (IH.left a2)
          · obtain ⟨v1, v2⟩ := hP.1 hp ha' a2
            exact ⟨IH.conv c v1, IH.conv c v2⟩
          · exact IH.conv c (hP.2 hp ha' a2)
      | sort _ | nat | zero | succ _ | forallE _ _ => exact h
    | zero | succ _ | lam _ => exact h
  mono_r_2 {a a' M N A m} le hm ht' h := by
    rcases a with ⟨sa, wa⟩; rcases a' with ⟨sa', wa'⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => cases sa' with | sort _ => exact h | _ => cases le
    | forallE a₁ a₂ =>
      cases sa' with
      | forallE a₁' a₂' =>
        have hle : (⟨a₁, wa.1⟩ : WShape n) ≤ ⟨a₁', wa'.1⟩ ∧
            (⟨a₂, wa.2⟩ : WShapeFun n) ≤ ⟨a₂', wa'.2⟩ := by
          simpa [LE.le, Shape.le, ShapeFun.LE, Bool.and_eq_true] using le
        rcases m with ⟨sm, wm⟩
        cases sm with
        | bot => trivial
        | lam mg =>
          have hp : WShape.HasTypePi ⟨a₂, wa.2⟩ ⟨a₁, wa.1⟩ true :=
            Shape.HasType.forallE_sort_iff.1 hm.isType
          have hp' : WShape.HasTypePi ⟨a₂', wa'.2⟩ ⟨a₁', wa'.1⟩ true :=
            Shape.HasType.forallE_sort_iff.1 ht'
          have hm' : WShape.HasTypeLam ⟨mg, wm.1⟩ ⟨a₁, wa.1⟩ ⟨a₂, wa.2⟩ :=
            Shape.HasType.lam_forallE_iff.1 hm
          obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hEdge, hP⟩ := h
          exact ⟨A₁, A₂, u, v, rA, pA, hA₁,
            IH.mono_r_2_ty hle.1 (WShape.HasTypePi.isType_dom hp) (WShape.HasTypePi.isType_dom hp') hValA, hA₂,
            hEdge.mono_r_2 hle.1 hle.2 hp hp' hValA,
            hP.mono_r_2 hle.1 hle.2 hm' hValA hp'⟩
        | sort _ | nat | zero | succ _ | forallE _ _ => exact h
      | _ => cases le
    | zero | succ _ | lam _ => cases hm.isType
  mono_r_2_ty {a a' A B} le ha ha' h := by
    rcases a with ⟨sa, wa⟩; rcases a' with ⟨sa', wa'⟩
    cases sa with
    | bot | nat => trivial
    | sort _ => cases sa' with | sort _ => exact h | _ => cases le
    | forallE a₁ a₂ =>
      cases sa' with
      | forallE a₁' a₂' =>
        have hle : (⟨a₁, wa.1⟩ : WShape n) ≤ ⟨a₁', wa'.1⟩ ∧
            (⟨a₂, wa.2⟩ : WShapeFun n) ≤ ⟨a₂', wa'.2⟩ := by
          simpa [LE.le, Shape.le, ShapeFun.LE, Bool.and_eq_true] using le
        have hp : WShape.HasTypePi ⟨a₂, wa.2⟩ ⟨a₁, wa.1⟩ true :=
          Shape.HasType.forallE_sort_iff.1 ha
        have hp' : WShape.HasTypePi ⟨a₂', wa'.2⟩ ⟨a₁', wa'.1⟩ true :=
          Shape.HasType.forallE_sort_iff.1 ha'
        obtain ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rA, rB, pA, pB, pBB, pFF,
          hB₁, hF₁, hB₂, hF₂, hValB, hEdge⟩ := h
        exact ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rA, rB, pA, pB, pBB, pFF,
          hB₁, hF₁, hB₂, hF₂,
          IH.mono_r_2_ty hle.1 (WShape.HasTypePi.isType_dom hp) (WShape.HasTypePi.isType_dom hp') hValB,
          hEdge.mono_r_2 hle.1 hle.2 hp hp' (IH.left_ty hValB)⟩
      | _ => cases le
    | zero | succ _ | lam _ => trivial
  mono_r_1 {a a' M N A m} le ha ha' hA h := by
    rcases a' with ⟨sa', wa'⟩
    cases sa' with
    | bot | nat => trivial
    | sort _ =>
      rcases a with ⟨sa, wa⟩
      cases sa with
      | bot => have hmb : m = WShape.bot := WShape.HasType.bot_r ha; subst hmb; trivial
      | sort _ => exact h
      | _ => cases le
    | forallE a₁' a₂' =>
      rcases a with ⟨sa, wa⟩
      cases sa with
      | bot => have hmb : m = WShape.bot := WShape.HasType.bot_r ha; subst hmb; trivial
      | forallE a₁ a₂ =>
        have hle : (⟨a₁, wa.1⟩ : WShape n) ≤ ⟨a₁', wa'.1⟩ ∧
            (⟨a₂, wa.2⟩ : WShapeFun n) ≤ ⟨a₂', wa'.2⟩ := by
          simpa [LE.le, Shape.le, ShapeFun.LE, Bool.and_eq_true] using le
        rcases m with ⟨sm, wm⟩
        cases sm with
        | bot => trivial
        | lam mg =>
          have hm_lam := Shape.HasType.lam_forallE_iff.1 ha
          have hm'_lam := Shape.HasType.lam_forallE_iff.1 ha'
          obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, _, hA₂, _, hP⟩ := h
          obtain ⟨B₁, F₁, _, _, u₁, v₁, _, _, rA', _, pA', _, _, _,
            hB₁, hF₁, _, _, hValB, hEdge_tgt⟩ := hA
          have hEq := rA.determ InertWHNF.forallE rA' InertWHNF.forallE
          injection hEq with h1eq h2eq; subst h1eq; subst h2eq
          exact ⟨A₁, A₂, u₁, v₁, rA, pA, hB₁, IH.left_ty hValB, hF₁, hEdge_tgt.left,
            hP.mono_r_1 hle.1 hle.2 hm_lam hm'_lam hEdge_tgt.left⟩
        | sort _ | nat | zero | succ _ | forallE _ _ => exact h
      | _ => cases le
    | zero | succ _ | lam _ => cases ha'.isType
  mono_l {m m' M N A a} le hm hm' h := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot | nat => trivial
    | sort _ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | sort _ => rcases m' with ⟨sm', _⟩; cases sm' with | sort _ => exact h | _ => cases le
      | nat => rcases m' with ⟨sm', _⟩; cases sm' with | nat => exact h | _ => cases le
      | forallE b f =>
        rcases m' with ⟨sm', wm'⟩
        cases sm' with
        | forallE b' f' =>
          have hle : (⟨b, wm.1⟩ : WShape n) ≤ ⟨b', wm'.1⟩ ∧
              (⟨f, wm.2⟩ : WShapeFun n) ≤ ⟨f', wm'.2⟩ := by
            simpa [LE.le, Shape.le, ShapeFun.LE, Bool.and_eq_true] using le
          have hp : WShape.HasTypePi ⟨f, wm.2⟩ ⟨b, wm.1⟩ true :=
            Shape.HasType.forallE_sort_iff.1 hm.toType
          have hp' : WShape.HasTypePi ⟨f', wm'.2⟩ ⟨b', wm'.1⟩ true :=
            Shape.HasType.forallE_sort_iff.1 hm'.toType
          obtain ⟨hAp, B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rM, rN, pM, pN, pB, pF,
            hB₁, hF₁, hB₂, hF₂, hValB, hEdge⟩ := h
          exact ⟨hAp, B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rM, rN, pM, pN, pB, pF,
            hB₁, hF₁, hB₂, hF₂,
            IH.mono_r_2_ty hle.1 (WShape.HasTypePi.isType_dom hp) (WShape.HasTypePi.isType_dom hp') hValB,
            hEdge.mono_r_2 hle.1 hle.2 hp hp' (IH.left_ty hValB)⟩
        | _ => cases le
      | zero | succ _ | lam _ => cases hm
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => trivial
      | lam g =>
        rcases m' with ⟨sm', wm'⟩
        cases sm' with
        | lam g' =>
          have hm_lam : WShape.HasTypeLam ⟨g, wm.1⟩ ⟨a₁, wa.1⟩ ⟨a₂, wa.2⟩ :=
            Shape.HasType.lam_forallE_iff.1 hm
          have hm'_lam : WShape.HasTypeLam ⟨g', wm'.1⟩ ⟨a₁, wa.1⟩ ⟨a₂, wa.2⟩ :=
            Shape.HasType.lam_forallE_iff.1 hm'
          obtain ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP⟩ := h
          exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP.mono_l le hm_lam hm'_lam⟩
        | _ => cases le
      | sort _ | nat | zero | succ _ | forallE _ _ => cases hm
    | zero | succ _ | lam _ => cases hm.isType
  join_ty {A B m₁ m₂} hC hm₁ hm₂ h1 h2 := by
    rcases WShape.HasType.type_casesS hm₁ with rfl | ⟨r1, rfl⟩ | rfl | ⟨b₁, f₁, rfl, hp₁⟩
    · rwa [WShape.bot_join]
    · rcases WShape.HasType.type_casesS hm₂ with rfl | ⟨r2, rfl⟩ | rfl | ⟨b₂, f₂, rfl, hp₂⟩
      · rwa [WShape.join_bot]
      · have hr : r1 = r2 := WShape.sort_compat_sort.1 hC
        subst hr; rwa [WShape.sort_join_sort]
      · cases hC
      · cases hC
    · rcases WShape.HasType.type_casesS hm₂ with rfl | ⟨r2, rfl⟩ | rfl | ⟨b₂, f₂, rfl, hp₂⟩
      · rwa [WShape.join_bot]
      · cases hC
      · rwa [WShape.nat_join_nat]
      · cases hC
    · rcases WShape.HasType.type_casesS hm₂ with rfl | ⟨r2, rfl⟩ | rfl | ⟨b₂, f₂, rfl, hp₂⟩
      · rwa [WShape.join_bot]
      · cases hC
      · cases hC
      · rw [WShape.forallE_join_forallE hC]
        have hCb : b₁.Compat b₂ := (Eq.mp (Bool.and_eq_true _ _) hC).1
        have hCf : f₁.Compat f₂ := (Eq.mp (Bool.and_eq_true _ _) hC).2
        obtain ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rA, rB, pA, pB, pBB, pFF,
          hB₁, hF₁, hB₂, hF₂, hValB₁, hEdge₁⟩ := h1
        obtain ⟨B₁', F₁', B₂', F₂', _, _, _, _, rA', rB', _, _, _, _,
          _, _, _, _, hValB₂, hEdge₂⟩ := h2
        have hEq1 := rA.determ InertWHNF.forallE rA' InertWHNF.forallE
        injection hEq1 with hB1eq hF1eq; subst hB1eq; subst hF1eq
        have hEq2 := rB.determ InertWHNF.forallE rB' InertWHNF.forallE
        injection hEq2 with hB2eq hF2eq; subst hB2eq; subst hF2eq
        exact ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rA, rB, pA, pB, pBB, pFF,
          hB₁, hF₁, hB₂, hF₂,
          IH.join_ty hCb (WShape.HasTypePi.isType_dom hp₁) (WShape.HasTypePi.isType_dom hp₂) hValB₁ hValB₂,
          InertLRS.PiDefEq.join (WShape.HasTypePi.isType_dom hp₁) (WShape.HasTypePi.isType_dom hp₂)
            hCb hp₁ hp₂ hCf hEdge₁ hEdge₂⟩
  whr {M M' N N' A m a} hM dM hN dN := by
    rcases a with ⟨sa, wa⟩
    cases sa with
    | bot | nat => exact Iff.rfl
    | sort _ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => exact Iff.rfl
      | _ =>
        constructor <;> rintro ⟨⟨l, pA⟩, hty⟩
        · exact ⟨⟨l, pA⟩, (InertLRS.TyDefEq.whr hM (TypePath.one (pA.cast dM))
            hN (TypePath.one (pA.cast dN))).1 hty⟩
        · exact ⟨⟨l, pA⟩, (InertLRS.TyDefEq.whr hM (TypePath.one (pA.cast dM))
            hN (TypePath.one (pA.cast dN))).2 hty⟩
    | forallE a₁ a₂ =>
      rcases m with ⟨sm, wm⟩
      cases sm with
      | lam mg =>
        constructor <;> rintro ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE, hP⟩
        · exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE,
            (InertLRS.LamDefEq.whr hM (pA.cast dM) hN (pA.cast dN)).1 hP⟩
        · exact ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hE,
            (InertLRS.LamDefEq.whr hM (pA.cast dM) hN (pA.cast dN)).2 hP⟩
      | _ => exact Iff.rfl
    | zero | succ _ | lam _ => exact Iff.rfl
  whr_ty := InertLRS.TyDefEq.whr

def InertLR {t : Theory} (ht : PropStructTheory t) (U : Nat) (Γ₀ : List LocalDecl) :
    ∀ {n}, InertLogRel t U Γ₀ n
  | 0 => InertLR0 t U Γ₀
  | _ + 1 => InertLRS ht (InertLR ht U Γ₀)

/-! ### Rank-lifting equivalences for `InertLR` -/

private theorem InertLRS.PiDefEq.lift_aux {t : Theory} (ht : PropStructTheory t) {U n n' : Nat}
    {Γ₀ : List LocalDecl} {B F₁ F₂ : Expr} {b : WShape n} {f : WShapeFun n}
    (le : n ≤ n') (htpi : WShape.HasTypePi f b true)
    (IH1 : ∀ {M N : Expr} {m : WShape n}, m.HasType WShape.type →
      ((InertLR ht U Γ₀).TyDefEq M N (m.lift n' le) ↔ (InertLR ht U Γ₀).TyDefEq M N m))
    (IH2 : ∀ {M N A : Expr} {m a : WShape n}, m.HasType a →
      ((InertLR ht U Γ₀).DefEq M N A (m.lift n' le) (a.lift n' le) ↔ (InertLR ht U Γ₀).DefEq M N A m a)) :
    InertLRS.PiDefEq (InertLR ht U Γ₀) B F₁ F₂ (b.lift n' le) (f.lift n' le) ↔
    InertLRS.PiDefEq (InertLR ht U Γ₀) B F₁ F₂ b f := by
  constructor <;> intro hEdge
  · refine ⟨fun {a b' p} hp ha v => ?_, fun {a p} hp ha v => ?_⟩
    all_goals
      have hp' := (WShape.HasType.lift_iff le).2 hp
      have v' := (IH2 hp).2 v
    · obtain ⟨r1, r2⟩ := hEdge.1 hp' ha v'
      rw [← WShapeFun.lift_app] at r1 r2
      exact ⟨(IH1 (WShape.HasTypePi.app htpi p).toType).1 r1, (IH1 (WShape.HasTypePi.app htpi p).toType).1 r2⟩
    · have r := hEdge.2 hp' ha v'
      rw [← WShapeFun.lift_app] at r
      exact (IH1 (WShape.HasTypePi.app htpi p).toType).1 r
  · refine ⟨fun {a b' p} hp ha v => ?_, fun {a p} hp ha v => ?_⟩
    all_goals
      obtain ⟨xL, yL, hmL, hxL, heqL, _⟩ := (f.lift n' le).2.app_spec p.2
      obtain ⟨⟨q0, y0⟩, hm0, hpair⟩ := List.mem_map.1 hmL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨qx, qy, hm0', qxle, qyle, hq⟩ := htpi.1 q0 y0 hm0
      let qxw : WShape n := ⟨qx, (f.2.2 (qx, qy) hm0').1⟩
      let y0w : WShape n := ⟨y0, (f.2.2 (q0, y0) hm0).2⟩
      have hqw : qxw.HasType b := hq
      have hqx_le_p := Shape.le_trans ((Shape.lift_le_lift le).2 qxle) hxL
      have hq' := (WShape.HasType.lift_iff le).2 hqw
      have v' := (IH2 hqw).1 ((InertLR ht U Γ₀).mono_l hqx_le_p hq' hp v)
      have ht_q : (f.app qxw).HasType WShape.type := (WShape.HasTypePi.app htpi qxw).toType
      have ht_y0 : y0w.HasType WShape.type := (htpi.2 q0 y0 hm0).toType
      have hy0_le : y0w ≤ f.app qxw := Shape.le_trans qyle (f.2.app_of_mem hm0')
      have ht_q_l : ((f.app qxw).lift n' le).HasType WShape.type := by
        simpa [WShape.type] using (WShape.HasType.lift_iff le).2 ht_q
      have ht_y0_l : (y0w.lift n' le).HasType WShape.type := by
        simpa [WShape.type] using (WShape.HasType.lift_iff le).2 ht_y0
      have heq_app : (f.lift n' le).app p = y0w.lift n' le := Subtype.ext heqL
      rw [heq_app]
    · obtain ⟨r1, r2⟩ := hEdge.1 hqw ha v'
      exact ⟨(InertLR ht U Γ₀).mono_r_2_ty ((WShape.lift_le_lift le).2 hy0_le) ht_y0_l ht_q_l ((IH1 ht_q).2 r1),
             (InertLR ht U Γ₀).mono_r_2_ty ((WShape.lift_le_lift le).2 hy0_le) ht_y0_l ht_q_l ((IH1 ht_q).2 r2)⟩
    · exact (InertLR ht U Γ₀).mono_r_2_ty ((WShape.lift_le_lift le).2 hy0_le) ht_y0_l ht_q_l
        ((IH1 ht_q).2 (hEdge.2 hqw ha v'))

private theorem InertLRS.LamDefEq.lift_aux {t : Theory} (ht : PropStructTheory t) {U n n' : Nat}
    {Γ₀ : List LocalDecl} {M N A₁ A₂ : Expr} {g a₂ : WShapeFun n} {a₁ : WShape n}
    (le : n ≤ n') (htm : WShape.HasTypeLam g a₁ a₂)
    (IH : ∀ {M N A : Expr} {m a : WShape n}, m.HasType a →
      ((InertLR ht U Γ₀).DefEq M N A (m.lift n' le) (a.lift n' le) ↔ (InertLR ht U Γ₀).DefEq M N A m a))
    (hEdge : InertLRS.PiDefEq (InertLR ht U Γ₀) A₁ A₂ A₂ a₁ a₂) :
    InertLRS.LamDefEq (InertLR ht U Γ₀) M N A₁ A₂ (g.lift n' le) (a₁.lift n' le) (a₂.lift n' le) ↔
    InertLRS.LamDefEq (InertLR ht U Γ₀) M N A₁ A₂ g a₁ a₂ := by
  constructor <;> intro hP
  · refine ⟨fun {a b p} hp ha v => ?_, fun {a p} hp ha v => ?_⟩
    all_goals
      have hp' := (WShape.HasType.lift_iff le).2 hp
      have v' := (IH hp).2 v
    · obtain ⟨r1, r2⟩ := hP.1 hp' ha v'
      rw [← WShapeFun.lift_app, ← WShapeFun.lift_app] at r1 r2
      exact ⟨(IH (WShape.HasTypeLam.app htm p)).1 r1, (IH (WShape.HasTypeLam.app htm p)).1 r2⟩
    · have r := hP.2 hp' ha v'
      rw [← WShapeFun.lift_app, ← WShapeFun.lift_app] at r
      exact (IH (WShape.HasTypeLam.app htm p)).1 r
  · refine ⟨fun {a' b' p} hp ha v => ?_, fun {a' p} hp ha v => ?_⟩
    all_goals
      obtain ⟨xgL, ygL, hmgL, hxgL, heqgL, _⟩ := (g.lift n' le).2.app_spec p.2
      obtain ⟨xaL, yaL, hmaL, hxaL, heqaL, _⟩ := (a₂.lift n' le).2.app_spec p.2
      obtain ⟨⟨qg, yg⟩, hmg0, hpg⟩ := List.mem_map.1 hmgL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpg
      obtain ⟨⟨qa, ya⟩, hma0, hpa⟩ := List.mem_map.1 hmaL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpa
      let qgw : WShape n := ⟨qg, (g.2.2 (qg, yg) hmg0).1⟩
      let ygw : WShape n := ⟨yg, (g.2.2 (qg, yg) hmg0).2⟩
      let qaw : WShape n := ⟨qa, (a₂.2.2 (qa, ya) hma0).1⟩
      let yaw : WShape n := ⟨ya, (a₂.2.2 (qa, ya) hma0).2⟩
      obtain ⟨qg', hqg'_le, hqg, hqg'_app⟩ := WShape.HasDom.elim htm.2.1 qgw
      obtain ⟨qa', hqa'_le, hqa, hqa'_app⟩ := WShape.HasDom.elim htm.1.1 qaw
      have heq_g : (g.lift n' le).app p = ygw.lift n' le := Subtype.ext heqgL
      have heq_a : (a₂.lift n' le).app p = yaw.lift n' le := Subtype.ext heqaL
      rw [heq_g, heq_a]
      have v_lo := (IH hqg).1 ((InertLR ht U Γ₀).mono_l
        (Shape.le_trans ((Shape.lift_le_lift le).2 hqg'_le) hxgL)
        ((WShape.HasType.lift_iff le).2 hqg) hp v)
      have v_lo_qa := (IH hqa).1 ((InertLR ht U Γ₀).mono_l
        (Shape.le_trans ((Shape.lift_le_lift le).2 hqa'_le) hxaL)
        ((WShape.HasType.lift_iff le).2 hqa) hp v)
      have ht_lo := WShape.HasTypeLam.app htm qg'
      have vt_qa := hEdge.2 hqa (der_left ha) ((InertLR ht U Γ₀).left v_lo_qa)
      have vt_qa' := (InertLR ht U Γ₀).mono_r_2_ty hqa'_app (WShape.HasTypePi.app htm.1 qaw).toType
        (WShape.HasTypePi.app htm.1 qa').toType vt_qa
      have hya_le : yaw ≤ a₂.app qaw := a₂.2.app_of_mem hma0
      have hle_ya : a₂.app qaw ≤ yaw := a₂.2.app_le_of_mem hma0
      have ya_sort : yaw.HasType WShape.type :=
        Shape.HasType.mono_equiv (a₂.app qaw).2 yaw.2 WShape.type.2 hle_ya hya_le
          (WShape.HasTypePi.app htm.1 qaw).toType
      have hyg_le : ygw ≤ g.app qg' := Shape.le_trans (g.2.app_of_mem hmg0) hqg'_app
      have hle_yg : g.app qg' ≤ ygw :=
        Shape.le_trans (WShapeFun.app_mono_r g hqg'_le) (g.2.app_le_of_mem hmg0)
      have ht_yg_qg' := Shape.HasType.mono_equiv (g.app qg').2 ygw.2 (a₂.app qg').2 hle_yg hyg_le ht_lo
      have le_a2_ya : a₂.app qg' ≤ yaw := by
        refine (WShape.lift_le_lift le).1 ?_
        rw [WShapeFun.lift_app, ← heq_a]
        exact WShapeFun.app_mono_r (a₂.lift n' le)
          (Shape.le_trans ((Shape.lift_le_lift le).2 hqg'_le) hxgL)
      have ht_yg := WShape.HasType.mono_r le_a2_ya ya_sort ht_yg_qg'
      have vt_ya := (InertLR ht U Γ₀).mono_r_2_ty hya_le ya_sort (WShape.HasTypePi.app htm.1 qaw).toType vt_qa'
      have go {X Y : Expr} (r : (InertLR ht U Γ₀).DefEq X Y (A₂.inst a') (g.app qg') (a₂.app qg')) :
          (InertLR ht U Γ₀).DefEq X Y (A₂.inst a') (ygw.lift n' le) (yaw.lift n' le) :=
        (IH ht_yg).2 <|
          (InertLR ht U Γ₀).mono_r_1 le_a2_ya ht_yg_qg' ht_yg vt_ya <|
          (InertLR ht U Γ₀).mono_l hyg_le ht_yg_qg' ht_lo r
    · obtain ⟨r1, r2⟩ := hP.1 hqg ha v_lo; exact ⟨go r1, go r2⟩
    · exact go (hP.2 hqg ha v_lo)

private theorem InertLR.lift_succ_aux {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ₀ : List LocalDecl} :
    ∀ {n : Nat},
      (∀ {M N : Expr} {m : WShape n}, m.HasType WShape.type →
        (InertLRS.TyDefEq (InertLR ht U Γ₀) M N (m.lift (n + 1) (Nat.le_succ n)) ↔
          (InertLR ht U Γ₀).TyDefEq M N m)) ∧
      (∀ {M N A : Expr} {m a : WShape n}, m.HasType a →
        (InertLRS.DefEq (InertLR ht U Γ₀) M N A
          (m.lift (n + 1) (Nat.le_succ n)) (a.lift (n + 1) (Nat.le_succ n)) ↔
          (InertLR ht U Γ₀).DefEq M N A m a))
  | 0 => by
    refine ⟨fun {M N m} _ => ?_, fun {M N A m a} _ => ?_⟩
    · rcases m with ⟨sm, _⟩; cases sm <;> exact Iff.rfl
    · rcases a with ⟨sa, _⟩
      cases sa with
      | bot | nat => exact Iff.rfl
      | sort _ => rcases m with ⟨sm, _⟩; cases sm <;> exact Iff.rfl
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := InertLR.lift_succ_aux ht (U := U) (Γ₀ := Γ₀) (n := k)
    have hty : ∀ {M N : Expr} {m : WShape (k + 1)}, m.HasType WShape.type →
        (InertLRS.TyDefEq (InertLR ht U Γ₀) M N (m.lift (k + 2) (Nat.le_succ (k + 1))) ↔
          (InertLR ht U Γ₀).TyDefEq M N m) := by
      intro M N m hmt
      rcases WShape.HasType.type_casesS hmt with rfl | ⟨_, rfl⟩ | rfl | ⟨b, f, rfl, htpi⟩
      · exact Iff.rfl
      · exact Iff.rfl
      · exact Iff.rfl
      · rw [WShape.lift_forallE (Nat.le_succ k)]
        constructor <;>
          intro ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rM, rN, pM, pN, pB, pF,
            hB₁, hF₁, hB₂, hF₂, hValB, hE⟩ <;>
          refine ⟨B₁, F₁, B₂, F₂, u₁, v₁, u₂, v₂, rM, rN, pM, pN, pB, pF,
            hB₁, hF₁, hB₂, hF₂, ?_, ?_⟩
        · exact (ih1 (WShape.HasTypePi.isType_dom htpi)).1 hValB
        · exact (InertLRS.PiDefEq.lift_aux ht (Nat.le_succ k) htpi ih1 ih2).1 hE
        · exact (ih1 (WShape.HasTypePi.isType_dom htpi)).2 hValB
        · exact (InertLRS.PiDefEq.lift_aux ht (Nat.le_succ k) htpi ih1 ih2).2 hE
    refine ⟨hty, fun {M N A m a} hma => ?_⟩
    rcases WShape.HasType.type_casesS hma.isType with rfl | ⟨r, rfl⟩ | rfl | ⟨a₁, a₂, rfl, htpi_a⟩
    · exact Iff.rfl
    · rcases m with ⟨sm, wm⟩
      cases sm with
      | bot => exact Iff.rfl
      | sort _ | nat | forallE _ _ => exact and_congr_right fun _ => hty hma.toType
      | zero | succ _ | lam _ => cases hma
    · rw [WShape.lift_nat]; exact Iff.rfl
    · rcases WShape.HasType.forallE_inv hma with rfl | ⟨g, hnz, rfl, htm⟩
      · rw [WShape.lift_bot, WShape.lift_forallE (Nat.le_succ k)]; exact Iff.rfl
      · rw [WShape.lift_forallE (Nat.le_succ k)]
        have hnz' := (WShapeFun.nonZero_lift_iff (Nat.le_succ k)).2 hnz
        have hlam_eq : (WShape.lam g hnz).lift (k + 2) (Nat.le_succ (k + 1)) =
            WShape.lam (g.lift (k + 1) (Nat.le_succ k)) hnz' := rfl
        rw [hlam_eq]
        constructor <;>
          intro ⟨A₁, A₂, u, v, rA, pA, hA₁, hValA, hA₂, hEdge, hP⟩
        · have hEdge' := (InertLRS.PiDefEq.lift_aux ht (Nat.le_succ k) htm.1 ih1 ih2).1 hEdge
          exact ⟨A₁, A₂, u, v, rA, pA, hA₁, (ih1 (WShape.HasTypePi.isType_dom htpi_a)).1 hValA, hA₂, hEdge',
            (InertLRS.LamDefEq.lift_aux ht (Nat.le_succ k) htm ih2 hEdge').1 hP⟩
        · have hEdge' := (InertLRS.PiDefEq.lift_aux ht (Nat.le_succ k) htm.1 ih1 ih2).2 hEdge
          exact ⟨A₁, A₂, u, v, rA, pA, hA₁, (ih1 (WShape.HasTypePi.isType_dom htpi_a)).2 hValA, hA₂, hEdge',
            (InertLRS.LamDefEq.lift_aux ht (Nat.le_succ k) htm ih2 hEdge).2 hP⟩

theorem InertLR.DefEq.lift {t : Theory} (ht : PropStructTheory t) {U n n' : Nat} {Γ₀ : List LocalDecl}
    {M N A : Expr} {m a : WShape n} (le : n ≤ n') (hma : m.HasType a) :
    (InertLR ht U Γ₀).DefEq M N A (m.lift n' le) (a.lift n' le) ↔ (InertLR ht U Γ₀).DefEq M N A m a := by
  induction le with
  | refl => rw [WShape.lift_self, WShape.lift_self]
  | @step k hle ih =>
    rw [← WShape.lift_lift hle (Nat.le_succ k), ← WShape.lift_lift hle (Nat.le_succ k)]
    exact ((InertLR.lift_succ_aux ht).2 ((WShape.HasType.lift_iff hle).2 hma)).trans ih

theorem InertLR.TyDefEq.lift {t : Theory} (ht : PropStructTheory t) {U n n' : Nat} {Γ₀ : List LocalDecl}
    {M N : Expr} {m : WShape n} (le : n ≤ n') (hmt : m.HasType WShape.type) :
    (InertLR ht U Γ₀).TyDefEq M N (m.lift n' le) ↔ (InertLR ht U Γ₀).TyDefEq M N m := by
  induction le with
  | refl => rw [WShape.lift_self]
  | @step k hle ih =>
    rw [← WShape.lift_lift hle (Nat.le_succ k)]
    have hmt' : (m.lift k hle).HasType WShape.type := by
      simpa [WShape.type] using (WShape.HasType.lift_iff hle).2 hmt
    exact ((InertLR.lift_succ_aux ht).1 hmt').trans ih

theorem InertLR.toValTy {t : Theory} (ht : PropStructTheory t) {U n n' : Nat} {Γ₀ : List LocalDecl}
    {M N : Expr} {u : VLevel} {ρ : Valuation} {m a : WShape n'} {b : WShape n}
    (le_n : n ≤ n') (le_a : b.T ≤ m.T) (htb : b.HasType WShape.type)
    (hSort : InertLE ρ a.T (.sort u)) (hmem : m.HasType a)
    (H : (InertLR ht U Γ₀).DefEq M N (.sort u) m a) :
    (InertLR ht U Γ₀).TyDefEq M N b := by
  have hle_a : a ≤ WShape.sort (vlevelNonZero u) := by
    have h := (TShape.LE.def (Nat.le_refl n') (Nat.zero_le n')).1 (InertLE.sort_le hSort)
    dsimp only [WShape.T, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h
  have hmem_s := WShape.HasType.mono_r hle_a WShape.HasType.sort_type hmem
  have hty_s : (InertLR (n := n') ht U Γ₀).TyDefEq (.sort u) (.sort u) (WShape.sort (vlevelNonZero u)) :=
    (InertLR (n := n') ht U Γ₀).sort_iff_ty.2 ⟨u, u, .rfl, .rfl, .same, .same, rfl⟩
  have hTy_m := (InertLR ht U Γ₀).toType ((InertLR ht U Γ₀).mono_r_1 hle_a hmem hmem_s hty_s H)
  have hle_bm : b.lift n' le_n ≤ m := by
    have h := (TShape.LE.def le_n (Nat.le_refl n')).1 le_a
    dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h
  have hbt' : (b.lift n' le_n).HasType WShape.type := by
    simpa [WShape.type] using (WShape.HasType.lift_iff le_n).2 htb
  exact (InertLR.TyDefEq.lift ht le_n htb).1
    ((InertLR ht U Γ₀).mono_r_2_ty hle_bm hbt' hmem_s.toType hTy_m)

/-! ### Well-formed substitutions and adequacy for `InertLR` -/

def InertLR.Subst1 {t : Theory} (ht : PropStructTheory t) (U : Nat) (Γ₀ : List LocalDecl)
    (x x' A₀ A A' : Expr) (ρ : Valuation) : Prop :=
  Derives t U .safe Γ₀ x x' A ∧
  ∀ {n : Nat} (a : WShape n), InertLE ρ a.T A₀ →
    (a.HasType WShape.type → TypePath t U .safe Γ₀ A A' ∧ (InertLR ht U Γ₀).TyDefEq A A' a) ∧
    ∀ {m : WShape n}, InertLE ρ m.T (.bvar 0) → m.HasType a →
      (InertLR ht U Γ₀).DefEq x x' A m a

inductive InertLR.SubstWF {t : Theory} (ht : PropStructTheory t) (U : Nat) (Γ₀ : List LocalDecl) :
    Subst → Subst → List LocalDecl → Valuation → Prop where
  | nil (σ : Subst) : InertLR.SubstWF ht U Γ₀ σ σ [] Valuation.nil
  | cons_cdecl {σ σ' : Subst} {Γ : List LocalDecl} {ρ : Valuation}
      {A x x' : Expr} {u : VLevel} {a p : TShape} :
      InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ →
      InertLE ρ a (stripExpr Γ A) →
      p.HasType a →
      Derives t U .safe Γ A A (.sort u) →
      InertLR.Subst1 ht U Γ₀ x x' (stripExpr (.cdecl A :: Γ) A.lift) (esubst σ A) (esubst σ' A) (ρ.push p) →
      InertLR.SubstWF ht U Γ₀ (σ.cons x) (σ'.cons x') (.cdecl A :: Γ) (ρ.push p)
  | cons_ldecl {σ σ' : Subst} {Γ : List LocalDecl} {ρ : Valuation}
      {A v x x' : Expr} {u : VLevel} :
      InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ →
      (∀ {m}, InertLE ρ m (stripExpr Γ v) →
        InertInterpTyped ρ m (stripExpr Γ v) (stripExpr Γ A)) →
      Derives t U .safe Γ A A (.sort u) →
      Derives t U .safe Γ v v A →
      Derives t U .safe Γ₀ x (esubst σ v) (esubst σ A) →
      Derives t U .safe Γ₀ x' (esubst σ' v) (esubst σ' A) →
      (∀ {n : Nat} (a : WShape n), InertLE ρ a.T (stripExpr Γ A) → a.HasType WShape.type →
        TypePath t U .safe Γ₀ (esubst σ A) (esubst σ' A) ∧
        (InertLR ht U Γ₀).TyDefEq (esubst σ A) (esubst σ' A) a) →
      (∀ {n : Nat} {m a : WShape n}, InertLE ρ m.T (stripExpr Γ v) →
        InertLE ρ a.T (stripExpr Γ A) → m.HasType a →
        (InertLR ht U Γ₀).DefEq x x' (esubst σ A) m a ∧
        (InertLR ht U Γ₀).DefEq x (esubst σ v) (esubst σ A) m a ∧
        (InertLR ht U Γ₀).DefEq (esubst σ v) (esubst σ' v) (esubst σ A) m a) →
      InertLR.SubstWF ht U Γ₀ (σ.cons x) (σ'.cons x') (.ldecl A v :: Γ) ρ

theorem InertLR.SubstWF.fits {t : Theory} {ht : PropStructTheory t} {U : Nat} {Γ₀ Γ : List LocalDecl}
    {σ σ' : Subst} {ρ : Valuation} (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ) : InertFits Γ ρ := by
  induction W with
  | nil _ => exact .nil
  | cons_cdecl _ ha hp _ _ ih => exact .cdecl ih ha hp
  | cons_ldecl _ hv_ty _ _ _ _ _ _ ih => exact .ldecl ih hv_ty

theorem InertLR.SubstWF.toSubstCongr {t : Theory} {ht : PropStructTheory t} {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {ρ : Valuation}
    (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ) : InertSubstCongr t U Γ₀ σ σ' Γ := by
  induction W with
  | nil σ => exact InertSubstCongr.nil ht σ
  | cons_cdecl _ _ _ hA h0 ih => exact ih.cons_cdecl ht hA h0.1
  | cons_ldecl _ _ hA hv hx hx' _ _ ih => exact ih.cons_ldecl ht hA hv hx hx'

theorem InertLR.SubstWF.left {t : Theory} {ht : PropStructTheory t} {U : Nat} {Γ₀ Γ : List LocalDecl}
    {σ σ' : Subst} {ρ : Valuation} (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ) :
    InertLR.SubstWF ht U Γ₀ σ σ Γ ρ := by
  induction W with
  | nil σ => exact .nil σ
  | cons_cdecl _ ha hp hA h0 ih =>
    refine .cons_cdecl ih ha hp hA ⟨der_left h0.1, fun a ha' => ⟨fun hta => ?_, fun hM hmem => ?_⟩⟩
    · exact ⟨.same, (InertLR ht U Γ₀).left_ty ((h0.2 a ha').1 hta).2⟩
    · exact (InertLR ht U Γ₀).left ((h0.2 a ha').2 hM hmem)
  | cons_ldecl _ hv_ty hA hv hx _ hTyA hVal ih =>
    refine .cons_ldecl ih hv_ty hA hv hx hx
      (fun a ha' hta => ⟨.same, (InertLR ht U Γ₀).left_ty (hTyA a ha' hta).2⟩)
      (fun hm ha' hmem => ?_)
    obtain ⟨h1, h2, h3⟩ := hVal hm ha' hmem
    exact ⟨(InertLR ht U Γ₀).left h1, h2, (InertLR ht U Γ₀).left h3⟩

theorem InertLR.SubstWF.symm {t : Theory} {ht : PropStructTheory t} {U : Nat} {Γ₀ Γ : List LocalDecl}
    {σ σ' : Subst} {ρ : Valuation} (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ) :
    InertLR.SubstWF ht U Γ₀ σ' σ Γ ρ := by
  induction W with
  | nil σ => exact .nil σ
  | cons_cdecl _ ha hp hA h0 ih =>
    have hbot_p : TypePath t U .safe Γ₀ (esubst _ _) (esubst _ _) :=
      ((h0.2 (WShape.bot (n := 0)) (.bot (TShape.bot_le _))).1 WShape.HasType.bot_sort).1
    refine .cons_cdecl ih ha hp hA
      ⟨hbot_p.cast h0.1.symm, fun a ha' => ⟨fun hta => ?_, fun hM hmem => ?_⟩⟩
    · obtain ⟨pAA, hty⟩ := (h0.2 a ha').1 hta
      exact ⟨pAA.symm, (InertLR ht U Γ₀).symm_ty hty⟩
    · obtain ⟨_, hty⟩ := (h0.2 a ha').1 hmem.isType
      exact (InertLR ht U Γ₀).conv hty ((InertLR ht U Γ₀).symm ((h0.2 a ha').2 hM hmem))
  | cons_ldecl _ hv_ty hA hv hx hx' hTyA hVal ih =>
    refine .cons_ldecl ih hv_ty hA hv hx' hx
      (fun a ha' hta =>
        let ⟨pAA, hty⟩ := hTyA a ha' hta
        ⟨pAA.symm, (InertLR ht U Γ₀).symm_ty hty⟩)
      (fun hm ha' hmem => ?_)
    obtain ⟨_, hty⟩ := hTyA _ ha' hmem.isType
    obtain ⟨h1, h2, h3⟩ := hVal hm ha' hmem
    refine ⟨(InertLR ht U Γ₀).conv hty ((InertLR ht U Γ₀).symm h1), ?_,
      (InertLR ht U Γ₀).conv hty ((InertLR ht U Γ₀).symm h3)⟩
    exact (InertLR ht U Γ₀).conv hty
      ((InertLR ht U Γ₀).trans ((InertLR ht U Γ₀).symm h1) ((InertLR ht U Γ₀).trans h2 h3))

theorem InertLR.SubstWF.bvar_ty {t : Theory} {ht : PropStructTheory t} {U : Nat} {Γ₀ Γ : List LocalDecl}
    {σ σ' : Subst} {ρ : Valuation} (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ)
    {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) {n : Nat} {a : WShape n}
    (hA : InertLE ρ a.T (stripExpr Γ A)) (ha : a.HasType WShape.type) :
    (InertLR ht U Γ₀).TyDefEq (esubst σ A) (esubst σ' A) a := by
  induction W generalizing i A with
  | nil _ => cases h
  | cons_cdecl _ _ _ _ h0 ih =>
    cases h with
    | zeroC => rw [lift_esubst_cons, lift_esubst_cons]; exact ((h0.2 a hA).1 ha).2
    | succ h' =>
      rw [stripExpr_lift_cdecl] at hA; rw [lift_esubst_cons, lift_esubst_cons]
      exact ih h' (InertLE.weak_iff.1 hA)
  | cons_ldecl _ _ _ _ _ _ hTyA _ ih =>
    cases h with
    | zeroL =>
      rw [stripExpr_lift_ldecl] at hA; rw [lift_esubst_cons, lift_esubst_cons]
      exact (hTyA a hA ha).2
    | succ h' =>
      rw [stripExpr_lift_ldecl] at hA; rw [lift_esubst_cons, lift_esubst_cons]
      exact ih h' hA

theorem InertLR.SubstWF.bvar {t : Theory} {ht : PropStructTheory t} {U : Nat} {Γ₀ Γ : List LocalDecl}
    {σ σ' : Subst} {ρ : Valuation} (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ)
    {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) {n : Nat} {m a : WShape n}
    (hM : InertLE ρ m.T (stripExpr Γ (.bvar i)))
    (hA : InertLE ρ a.T (stripExpr Γ A)) (hmem : m.HasType a) :
    (InertLR ht U Γ₀).DefEq (σ i) (σ' i) (esubst σ A) m a := by
  induction W generalizing i A with
  | nil _ => cases h
  | cons_cdecl _ _ _ _ h0 ih =>
    cases h with
    | zeroC =>
      rw [stripExpr_bvar_zero_cdecl] at hM; rw [lift_esubst_cons]
      exact (h0.2 a hA).2 hM hmem
    | succ h' =>
      rw [stripExpr_bvar_succ_cdecl] at hM; rw [stripExpr_lift_cdecl] at hA; rw [lift_esubst_cons]
      exact ih h' (InertLE.weak_iff.1 hM) (InertLE.weak_iff.1 hA)
  | cons_ldecl _ _ _ _ _ _ _ hVal ih =>
    cases h with
    | zeroL =>
      rw [stripExpr_bvar_zero_ldecl] at hM; rw [stripExpr_lift_ldecl] at hA; rw [lift_esubst_cons]
      exact (hVal hM hA hmem).1
    | succ h' =>
      rw [stripExpr_bvar_succ_ldecl] at hM; rw [stripExpr_lift_ldecl] at hA; rw [lift_esubst_cons]
      exact ih h' hM hA

theorem InertLR.SubstWF.bvarZeta {t : Theory} {ht : PropStructTheory t} {U : Nat} {Γ₀ Γ : List LocalDecl}
    {σ σ' : Subst} {ρ : Valuation} (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ)
    {i : Nat} {v A : Expr} (h : LocalValLookup Γ i v A) {n : Nat} {m a : WShape n}
    (hM : InertLE ρ m.T (stripExpr Γ (.bvar i)))
    (hA : InertLE ρ a.T (stripExpr Γ A)) (hmem : m.HasType a) :
    (InertLR ht U Γ₀).DefEq (σ i) (σ' i) (esubst σ A) m a ∧
    (InertLR ht U Γ₀).DefEq (σ i) (esubst σ v) (esubst σ A) m a ∧
    (InertLR ht U Γ₀).DefEq (esubst σ v) (esubst σ' v) (esubst σ A) m a := by
  induction W generalizing i v A with
  | nil _ => cases h
  | cons_cdecl _ _ _ _ _ ih =>
    cases h with
    | succ h' =>
      rw [stripExpr_bvar_succ_cdecl] at hM; rw [stripExpr_lift_cdecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons, lift_esubst_cons]
      exact ih h' (InertLE.weak_iff.1 hM) (InertLE.weak_iff.1 hA)
  | cons_ldecl _ _ _ _ _ _ _ hVal ih =>
    cases h with
    | zero =>
      rw [stripExpr_bvar_zero_ldecl] at hM; rw [stripExpr_lift_ldecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons, lift_esubst_cons]
      exact hVal hM hA hmem
    | succ h' =>
      rw [stripExpr_bvar_succ_ldecl] at hM; rw [stripExpr_lift_ldecl] at hA
      rw [lift_esubst_cons, lift_esubst_cons, lift_esubst_cons]
      exact ih h' hM hA

def InertLR.Adequate {t : Theory} (ht : PropStructTheory t) (U : Nat) (Γ₀ Γ : List LocalDecl)
    (ρ : Valuation) (M N A : Expr) {n : Nat} (m a : WShape n) : Prop :=
  (∀ {σ σ'}, InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ →
    (InertLR ht U Γ₀).DefEq (esubst σ M) (esubst σ' M) (esubst σ A) m a ∧
    (InertLR ht U Γ₀).DefEq (esubst σ N) (esubst σ' N) (esubst σ A) m a) ∧
  (∀ {σ}, InertLR.SubstWF ht U Γ₀ σ σ Γ ρ →
    (InertLR ht U Γ₀).DefEq (esubst σ M) (esubst σ N) (esubst σ A) m a)

def InertLR.AdequateTy {t : Theory} (ht : PropStructTheory t) (U : Nat) (Γ₀ Γ : List LocalDecl)
    (A : Expr) : Prop :=
  ∀ {ρ n} {a : WShape n},
    InertLE ρ a.T (stripExpr Γ A) → a.HasType WShape.type →
    ∀ {σ σ'}, InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ →
      (InertLR ht U Γ₀).TyDefEq (esubst σ A) (esubst σ' A) a

def InertLR.DerAdequate {t : Theory} (ht : PropStructTheory t) (U : Nat) (Γ₀ Γ : List LocalDecl)
    (M N A : Expr) : Prop :=
  (∀ {ρ n} {m a : WShape n},
    InertLE ρ m.T (stripExpr Γ M) →
    InertLE ρ a.T (stripExpr Γ A) →
    m.HasType a →
    InertLR.Adequate ht U Γ₀ Γ ρ M N A m a) ∧
  InertLR.AdequateTy ht U Γ₀ Γ A

theorem InertLR.Adequate.bot {t : Theory} {ht : PropStructTheory t} {U n : Nat}
    {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M N A : Expr} {a : WShape n}
    (ha : a.HasType WShape.type) : InertLR.Adequate ht U Γ₀ Γ ρ M N A WShape.bot a :=
  ⟨fun _ => ⟨(InertLR ht U Γ₀).bot ha, (InertLR ht U Γ₀).bot ha⟩, fun _ => (InertLR ht U Γ₀).bot ha⟩

theorem InertLR.Adequate.fits {t : Theory} {ht : PropStructTheory t} {U n : Nat}
    {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M N A : Expr} {m a : WShape n}
    (H : InertFits Γ ρ → InertLR.Adequate ht U Γ₀ Γ ρ M N A m a) :
    InertLR.Adequate ht U Γ₀ Γ ρ M N A m a :=
  ⟨fun W => (H W.fits).1 W, fun W => (H W.fits).2 W⟩

theorem InertLR.Adequate.fits_ctx {t : Theory} {ht : PropStructTheory t} {U n : Nat}
    {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M N A : Expr} {m a : WShape n}
    (H : InertFits Γ ρ → InertCtx t U Γ → InertLR.Adequate ht U Γ₀ Γ ρ M N A m a) :
    InertLR.Adequate ht U Γ₀ Γ ρ M N A m a :=
  ⟨fun W => (H W.fits W.toSubstCongr.ctx).1 W, fun W => (H W.fits W.toSubstCongr.ctx).2 W⟩

theorem InertLR.Adequate.symm {t : Theory} {ht : PropStructTheory t} {U n : Nat}
    {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M N A : Expr} {m a : WShape n}
    (h : InertLR.Adequate ht U Γ₀ Γ ρ M N A m a) : InertLR.Adequate ht U Γ₀ Γ ρ N M A m a :=
  ⟨fun W => (h.1 W).symm, fun W => (InertLR ht U Γ₀).symm (h.2 W)⟩

theorem InertLR.Adequate.trans {t : Theory} {ht : PropStructTheory t} {U n : Nat}
    {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {M₁ M₂ M₃ A : Expr} {m a : WShape n}
    (h1 : InertLR.Adequate ht U Γ₀ Γ ρ M₁ M₂ A m a)
    (h2 : InertLR.Adequate ht U Γ₀ Γ ρ M₂ M₃ A m a) :
    InertLR.Adequate ht U Γ₀ Γ ρ M₁ M₃ A m a :=
  ⟨fun W => ⟨(h1.1 W).1, (h2.1 W).2⟩, fun W => (InertLR ht U Γ₀).trans (h1.2 W) (h2.2 W)⟩

theorem InertLR.adequateTy_of_sort {t : Theory} {ht : PropStructTheory t} {U : Nat}
    {Γ₀ Γ : List LocalDecl} {A A' : Expr} {u : VLevel}
    (HA : Derives t U .safe Γ A A' (.sort u))
    (ihA : ∀ {ρ n} {m a : WShape n},
      InertLE ρ m.T (stripExpr Γ A) → InertLE ρ a.T (stripExpr Γ (.sort u)) →
      m.HasType a → InertLR.Adequate ht U Γ₀ Γ ρ A A' (.sort u) m a) :
    InertLR.AdequateTy ht U Γ₀ Γ A := by
  intro ρ n a ha hta σ σ' W
  obtain ⟨m', s', ham', hm'A, hs', htm'⟩ := (InertLE.sound ht HA (W.toSubstCongr.ctx.levelScope ht) W.fits).2 ha
  let K := max (max n m'.1) s'.1
  have hnK : n ≤ K := Nat.le_trans (Nat.le_max_left n m'.1) (Nat.le_max_left _ s'.1)
  have hmK : m'.1 ≤ K := Nat.le_trans (Nat.le_max_right n m'.1) (Nat.le_max_left _ s'.1)
  have hsK : s'.1 ≤ K := Nat.le_max_right _ s'.1
  let mK : WShape K := m'.2.lift K hmK
  let sK : WShape K := s'.2.lift K hsK
  have hmK_le : InertLE ρ mK.T (stripExpr Γ A) := hm'A.mono (TShape.lift_eqv hmK).2
  have hsK_le : InertLE ρ sK.T (.sort u) := by
    rw [stripExpr_sort] at hs'; exact hs'.mono (TShape.lift_eqv hsK).2
  have hmemK : mK.HasType sK := (TShape.HasType.def hmK hsK).1 htm'
  have hdef : (InertLR ht U Γ₀).DefEq (esubst σ A) (esubst σ' A) (.sort u) mK sK := by
    simpa [esubst] using ((ihA hmK_le (by rwa [stripExpr_sort]) hmemK).1 W).1
  exact InertLR.toValTy ht hnK (TShape.le_trans ham' (TShape.lift_eqv hmK).1) hta hsK_le hmemK hdef

theorem InertLR.adequateTy_of_sort_r {t : Theory} {ht : PropStructTheory t} {U : Nat}
    {Γ₀ Γ : List LocalDecl} {A A' : Expr} {u : VLevel}
    (HA : Derives t U .safe Γ A A' (.sort u))
    (ihA : ∀ {ρ n} {m a : WShape n},
      InertLE ρ m.T (stripExpr Γ A) → InertLE ρ a.T (stripExpr Γ (.sort u)) →
      m.HasType a → InertLR.Adequate ht U Γ₀ Γ ρ A A' (.sort u) m a) :
    InertLR.AdequateTy ht U Γ₀ Γ A' := by
  intro ρ n a ha' hta σ σ' W
  have ha := (InertLE.sound ht HA (W.toSubstCongr.ctx.levelScope ht) W.fits).1.2 ha'
  obtain ⟨m', s', ham', hm'A, hs', htm'⟩ := (InertLE.sound ht HA (W.toSubstCongr.ctx.levelScope ht) W.fits).2 ha
  let K := max (max n m'.1) s'.1
  have hnK : n ≤ K := Nat.le_trans (Nat.le_max_left n m'.1) (Nat.le_max_left _ s'.1)
  have hmK : m'.1 ≤ K := Nat.le_trans (Nat.le_max_right n m'.1) (Nat.le_max_left _ s'.1)
  have hsK : s'.1 ≤ K := Nat.le_max_right _ s'.1
  let mK : WShape K := m'.2.lift K hmK
  let sK : WShape K := s'.2.lift K hsK
  have hmK_le : InertLE ρ mK.T (stripExpr Γ A) := hm'A.mono (TShape.lift_eqv hmK).2
  have hsK_le : InertLE ρ sK.T (.sort u) := by
    rw [stripExpr_sort] at hs'; exact hs'.mono (TShape.lift_eqv hsK).2
  have hmemK : mK.HasType sK := (TShape.HasType.def hmK hsK).1 htm'
  have hdef : (InertLR ht U Γ₀).DefEq (esubst σ A') (esubst σ' A') (.sort u) mK sK := by
    simpa [esubst] using ((ihA hmK_le (by rwa [stripExpr_sort]) hmemK).1 W).2
  exact InertLR.toValTy ht hnK (TShape.le_trans ham' (TShape.lift_eqv hmK).1) hta hsK_le hmemK hdef

theorem InertLR.tyDefEq_of_sort_lr {t : Theory} {ht : PropStructTheory t} {U n : Nat}
    {Γ₀ Γ : List LocalDecl} {A A' : Expr} {u : VLevel} {ρ : Valuation} {σ : Subst} {a : WShape n}
    (HA : Derives t U .safe Γ A A' (.sort u))
    (ihA : ∀ {ρ n} {m a : WShape n},
      InertLE ρ m.T (stripExpr Γ A) → InertLE ρ a.T (stripExpr Γ (.sort u)) →
      m.HasType a → InertLR.Adequate ht U Γ₀ Γ ρ A A' (.sort u) m a)
    (ha : InertLE ρ a.T (stripExpr Γ A)) (hta : a.HasType WShape.type)
    (W : InertLR.SubstWF ht U Γ₀ σ σ Γ ρ) :
    (InertLR ht U Γ₀).TyDefEq (esubst σ A) (esubst σ A') a := by
  obtain ⟨m', s', ham', hm'A, hs', htm'⟩ := (InertLE.sound ht HA (W.toSubstCongr.ctx.levelScope ht) W.fits).2 ha
  let K := max (max n m'.1) s'.1
  have hnK : n ≤ K := Nat.le_trans (Nat.le_max_left n m'.1) (Nat.le_max_left _ s'.1)
  have hmK : m'.1 ≤ K := Nat.le_trans (Nat.le_max_right n m'.1) (Nat.le_max_left _ s'.1)
  have hsK : s'.1 ≤ K := Nat.le_max_right _ s'.1
  let mK : WShape K := m'.2.lift K hmK
  let sK : WShape K := s'.2.lift K hsK
  have hmK_le : InertLE ρ mK.T (stripExpr Γ A) := hm'A.mono (TShape.lift_eqv hmK).2
  have hsK_le : InertLE ρ sK.T (.sort u) := by
    rw [stripExpr_sort] at hs'; exact hs'.mono (TShape.lift_eqv hsK).2
  have hmemK : mK.HasType sK := (TShape.HasType.def hmK hsK).1 htm'
  have hdef : (InertLR ht U Γ₀).DefEq (esubst σ A) (esubst σ A') (.sort u) mK sK := by
    simpa [esubst] using (ihA hmK_le (by rwa [stripExpr_sort]) hmemK).2 W
  exact InertLR.toValTy ht hnK (TShape.le_trans ham' (TShape.lift_eqv hmK).1) hta hsK_le hmemK hdef

theorem InertLR.Adequate.cons_cdecl {t : Theory} {ht : PropStructTheory t} {U k : Nat}
    {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {A x x' : Expr} {u : VLevel} {σ σ' : Subst}
    {a₁ p : WShape k}
    (hTyA : InertLR.AdequateTy ht U Γ₀ Γ A)
    (hA : Derives t U .safe Γ A A (.sort u))
    (hp : p.HasType a₁)
    (hA₁ : InertLE ρ a₁.T (stripExpr Γ A))
    (hx : Derives t U .safe Γ₀ x x' (esubst σ A))
    (hv : (InertLR ht U Γ₀).DefEq x x' (esubst σ A) p a₁)
    (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ) :
    InertLR.SubstWF ht U Γ₀ (σ.cons x) (σ'.cons x') (.cdecl A :: Γ) (ρ.push p.T) := by
  refine .cons_cdecl W hA₁ (TShape.HasType.T_iff.2 hp) hA ⟨hx, fun {n} a' ha' => ?_⟩
  rw [stripExpr_lift_cdecl] at ha'
  have ha'w := InertLE.weak_iff.1 ha'
  refine ⟨fun hta => ⟨TypePath.one (W.toSubstCongr.congr hA), hTyA ha'w hta W⟩,
    fun {m'} hm' htm => ?_⟩
  let K := max k n
  have hkK : k ≤ K := Nat.le_max_left k n
  have hnK : n ≤ K := Nat.le_max_right k n
  have ht' := (WShape.HasType.lift_iff hnK).2 htm
  have hp' := (WShape.HasType.lift_iff hkK).2 hp
  have hle' : m'.lift K hnK ≤ p.lift K hkK := (TShape.LE.def hnK hkK).1 (InertLE.bvar_iff.1 hm')
  have hta₁ : (a₁.lift K hkK).HasType WShape.type := by
    simpa [WShape.type] using (WShape.HasType.lift_iff hkK).2 hp.isType
  have hta' : (a'.lift K hnK).HasType WShape.type := by
    simpa [WShape.type] using (WShape.HasType.lift_iff hnK).2 htm.isType
  have hcK : (a₁.lift K hkK).Compat (a'.lift K hnK) :=
    (TShape.Compat.def hkK hnK).1 (hA₁.compat ha'w)
  let aJ : WShape K := (a₁.lift K hkK).join (a'.lift K hnK) hcK
  have hj1 : a₁.lift K hkK ≤ aJ := WShape.join_le_l hcK
  have hj2 : a'.lift K hnK ≤ aJ := WShape.join_le_r hcK
  have hJ : aJ.HasType WShape.type := by
    have h := hta₁.join hcK (WShape.compat_refl _) hta'; rwa [WShape.sort_join_sort] at h
  have hJ_p := WShape.HasType.mono_r hj1 hJ hp'
  have hJ_m := WShape.HasType.mono_r hj2 hJ ht'
  have hTyJ := (InertLR ht U Γ₀).join_ty hcK hta₁ hta'
    ((InertLR.TyDefEq.lift ht hkK hp.isType).2 (hTyA hA₁ hp.isType W.left))
    ((InertLR.TyDefEq.lift ht hnK htm.isType).2 (hTyA ha'w htm.isType W.left))
  exact (InertLR.DefEq.lift ht hnK htm).1 <|
    (InertLR ht U Γ₀).mono_r_2 hj2 ht' hJ <|
    (InertLR ht U Γ₀).mono_l hle' hJ_m hJ_p <|
    (InertLR ht U Γ₀).mono_r_1 hj1 hp' hJ_p hTyJ <|
    (InertLR.DefEq.lift ht hkK hp).2 hv

theorem InertLR.Adequate.cons_ldecl {t : Theory} {ht : PropStructTheory t} {U : Nat}
    {Γ₀ Γ : List LocalDecl} {ρ : Valuation} {A v x x' : Expr} {u : VLevel} {σ σ' : Subst}
    (hTyA : InertLR.AdequateTy ht U Γ₀ Γ A)
    (hA : Derives t U .safe Γ A A (.sort u))
    (hv : Derives t U .safe Γ v v A)
    (hx : Derives t U .safe Γ₀ x (esubst σ v) (esubst σ A))
    (hx' : Derives t U .safe Γ₀ x' (esubst σ' v) (esubst σ' A))
    (hVal : ∀ {n : Nat} {m a : WShape n},
      InertLE ρ m.T (stripExpr Γ v) → InertLE ρ a.T (stripExpr Γ A) → m.HasType a →
      (InertLR ht U Γ₀).DefEq x x' (esubst σ A) m a ∧
      (InertLR ht U Γ₀).DefEq x (esubst σ v) (esubst σ A) m a ∧
      (InertLR ht U Γ₀).DefEq (esubst σ v) (esubst σ' v) (esubst σ A) m a)
    (W : InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ) :
    InertLR.SubstWF ht U Γ₀ (σ.cons x) (σ'.cons x') (.ldecl A v :: Γ) ρ :=
  .cons_ldecl W (InertLE.sound ht hv (W.toSubstCongr.ctx.levelScope ht) W.fits).2 hA hv hx hx'
    (fun _ ha hta => ⟨TypePath.one (W.toSubstCongr.congr hA), hTyA ha hta W⟩)
    hVal

theorem InertLR.defEq_of_tyDefEq {t : Theory} {ht : PropStructTheory t} {U n : Nat}
    {Γ₀ : List LocalDecl} {M N A : Expr} {m : WShape n} {r : Bool}
    (hp : ∃ l, TypePath t U .safe Γ₀ A (.sort l))
    (hty : (InertLR ht U Γ₀).TyDefEq M N m) :
    (InertLR ht U Γ₀).DefEq M N A m (WShape.sort r) := by
  cases n with
  | zero => rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | sort _ | nat => exact ⟨hp, hty⟩
  | succ _ => rcases m with ⟨sm, _⟩; cases sm with | bot => trivial | _ => exact ⟨hp, hty⟩

theorem InertLR.defEq_of_sort_le {t : Theory} {ht : PropStructTheory t} {U n : Nat}
    {Γ₀ : List LocalDecl} {M N A : Expr} {u : VLevel} {ρ : Valuation} {m a : WShape n}
    (hp : ∃ l, TypePath t U .safe Γ₀ A (.sort l))
    (ha : InertLE ρ a.T (.sort u))
    (hty : (InertLR ht U Γ₀).TyDefEq M N m) :
    (InertLR ht U Γ₀).DefEq M N A m a := by
  have hle : a ≤ WShape.sort (vlevelNonZero u) := by
    have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (InertLE.sort_le ha)
    dsimp only [WShape.T, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h
  rcases WShape.le_sort_iff.1 hle with rfl | rfl
  · cases n <;> trivial
  · exact InertLR.defEq_of_tyDefEq hp hty

theorem InertLR.tyDefEq_sort {t : Theory} {ht : PropStructTheory t} {U n : Nat} {Γ₀ : List LocalDecl}
    {l₁ l₂ : VLevel} {ρ : Valuation} {a : WShape n} (heq : l₁ ≈ l₂)
    (ha : InertLE ρ a.T (.sort l₁)) (_hta : a.HasType WShape.type) :
    (InertLR ht U Γ₀).TyDefEq (.sort l₁) (.sort l₂) a := by
  have hle : a ≤ WShape.sort (vlevelNonZero l₁) := by
    have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (InertLE.sort_le ha)
    dsimp only [WShape.T, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h
  rcases WShape.le_sort_iff.1 hle with rfl | rfl
  · cases n <;> trivial
  · exact (InertLR ht U Γ₀).sort_iff_ty.2 ⟨l₁, l₂, .rfl, .rfl, .same, .same, heq⟩

theorem InertLR.tyDefEq_forallE {t : Theory} {ht : PropStructTheory t} {U n : Nat} {Γ₀ : List LocalDecl}
    {ρ : Valuation} {A_syn B_syn A₁ B₁ A₂ B₂ : Expr} {u₁ v₁ u₂ v₂ : VLevel} {a : WShape n}
    (hA₁ : Derives t U .safe Γ₀ A₁ A₁ (.sort u₁))
    (hB₁ : Derives t U .safe (.cdecl A₁ :: Γ₀) B₁ B₁ (.sort v₁))
    (hA₂ : Derives t U .safe Γ₀ A₂ A₂ (.sort u₂))
    (hB₂ : Derives t U .safe (.cdecl A₂ :: Γ₀) B₂ B₂ (.sort v₂))
    (pA : TypePath t U .safe Γ₀ A₁ A₂)
    (pB : TypePath t U .safe (.cdecl A₁ :: Γ₀) B₁ B₂)
    (ha : InertLE ρ a.T (.forallE A_syn B_syn)) (hta : a.HasType WShape.type)
    (hdom : ∀ {k : Nat} {d : WShape k}, InertLE ρ d.T A_syn → d.HasType WShape.type →
      (InertLR ht U Γ₀).TyDefEq A₁ A₂ d)
    (hcod : ∀ {k : Nat} {d p c : WShape k} {x y : Expr},
      InertLE ρ d.T A_syn → p.HasType d → Derives t U .safe Γ₀ x y A₁ →
      (InertLR ht U Γ₀).DefEq x y A₁ p d →
      InertLE (ρ.push p.T) c.T B_syn → c.HasType WShape.type →
      (InertLR ht U Γ₀).TyDefEq (B₁.inst x) (B₁.inst y) c ∧
      (InertLR ht U Γ₀).TyDefEq (B₂.inst x) (B₂.inst y) c ∧
      (InertLR ht U Γ₀).TyDefEq (B₁.inst x) (B₂.inst x) c) :
    (InertLR ht U Γ₀).TyDefEq (.forallE A₁ B₁) (.forallE A₂ B₂) a := by
  cases n with
  | zero =>
    have hbot : a = WShape.bot := InertLE.forallE_shape_cases0 ha; subst hbot; trivial
  | succ k =>
    rcases InertLE.forallE_shape_casesS ha hta with rfl | ⟨d, f, rfl, htpi⟩
    · trivial
    · have hd_le := (InertLE.forallE_inv ha).1
      refine ⟨A₁, B₁, A₂, B₂, u₁, v₁, u₂, v₂, .rfl, .rfl, .same, .same, pA, pB,
        hA₁, hB₁, hA₂, hB₂, hdom hd_le (WShape.HasTypePi.isType_dom htpi), ?_, ?_⟩
      · intro x y p hp hxy hLR
        have h := hcod hd_le hp hxy hLR ((InertLE.forallE_inv' ha).2 p) (WShape.HasTypePi.app htpi p).toType
        exact ⟨h.1, h.2.1⟩
      · intro x p hp hx hLR
        exact (hcod hd_le hp hx hLR ((InertLE.forallE_inv' ha).2 p) (WShape.HasTypePi.app htpi p).toType).2.2

private theorem inert_inst_liftN1_bvar0 (e : Expr) (k : Nat) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    simp only [Expr.liftN, Lean4Lean.liftVar, Expr.inst, Expr.instVar]
    by_cases h1 : i < k + 1
    · rw [ite_eq_left h1]
      by_cases h2 : i < k
      · simp [h2]
      · have hik : i = k := by omega
        subst hik; simp
    · rw [ite_eq_right h1]
      have hlt : ¬ 1 + i < k := by omega
      have hne : 1 + i ≠ k := by omega
      simp [hlt, hne]
  | sort | const | lit => rfl
  | app _ _ ihf iha => simp [Expr.liftN, Expr.inst, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.liftN, Expr.inst, ihA, ihb]
  | forallE _ _ ihA ihB => simp [Expr.liftN, Expr.inst, ihA, ihB]
  | letE _ _ _ ihA ihv ihb => simp [Expr.liftN, Expr.inst, ihA, ihv, ihb]
  | proj _ _ _ ihe => simp [Expr.liftN, Expr.inst, ihe]

/-- Rank-stratified fundamental theorem of the inert logical relation:
every derivation in `belowTheory t rank r` is adequate in `InertLR ht U Γ₀`. -/
theorem InertLR.adequacy_below {t : Theory} (ht : PropStructTheory t)
    {rank : Name → Nat}
    (hrank : ∀ ⦃c ci U ls⦄,
      t.visible.lookup c = some ci → constAllowed .safe ci →
      (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      ∃ u, Derives (belowTheory t rank (rank c)) U .safe []
        (ci.type.instL ls) (ci.type.instL ls) (.sort u))
    {U : Nat} {Γ₀ : List LocalDecl} :
    ∀ (r : Nat) {Γ : List LocalDecl} {M N A : Expr},
      Derives (belowTheory t rank r) U .safe Γ M N A →
      InertLR.DerAdequate ht U Γ₀ Γ M N A := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih_rank =>
    intro Γ M N A h
    have hgrow : Grows (belowTheory t rank r) t := belowTheory_grows t rank r
    induction h with
    | @bvar Γ i A hv =>
      exact ⟨fun hM hA hmem =>
        ⟨fun W => ⟨W.bvar hv hM hA hmem, W.bvar hv hM hA hmem⟩,
         fun W => W.bvar hv hM hA hmem⟩,
        by intro _ _ _ hA hta _ _ W; exact W.bvar_ty hv hA hta⟩
    | @bvarZeta Γ i v A hv =>
      refine ⟨fun hM hA hmem => ?_,
        by intro _ _ _ hA hta _ _ W; exact W.bvar_ty (LocalValLookup.toTyLookup hv) hA hta⟩
      refine ⟨fun W => ?_, fun W => ?_⟩
      · obtain ⟨h1, _, h3⟩ := W.bvarZeta hv hM hA hmem; exact ⟨h1, h3⟩
      · exact (W.bvarZeta hv hM hA hmem).2.1
    | symm h1 ih =>
      refine ⟨fun hM hA hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_, ih.2⟩
      have hM' := (InertLE.sound ht (h1.weakenTheory hgrow) (hctx.levelScope ht) hfits).1.2 hM
      exact (ih.1 hM' hA hmem).symm
    | trans h1 _ ih1 ih2 =>
      refine ⟨fun hM hA hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_, ih1.2⟩
      have hM2 := (InertLE.sound ht (h1.weakenTheory hgrow) (hctx.levelScope ht) hfits).1.1 hM
      exact (ih1.1 hM hA hmem).trans (ih2.1 hM2 hA hmem)
    | sortDF _ _ heq =>
      refine ⟨fun {ρ n m a} hM hA hmem => ?_,
        by intro _ _ _ hA hta _ _ _; exact InertLR.tyDefEq_sort rfl hA hta⟩
      rw [stripExpr_sort] at hM hA
      have hm_ty : m.HasType WShape.type := by
        have hle : a ≤ WShape.sort true := by
          have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (InertLE.sort_le hA)
          rw [vlevelNonZero_succ] at h
          simpa [WShape.T, TShape.sort, WShape.lift_self, WShape.lift_sort] using h
        exact WShape.HasType.mono_r hle WShape.HasType.sort_type hmem
      refine ⟨fun _ => ⟨InertLR.defEq_of_sort_le ⟨_, .same⟩ hA (InertLR.tyDefEq_sort rfl hM hm_ty),
                        InertLR.defEq_of_sort_le ⟨_, .same⟩ hA (InertLR.tyDefEq_sort rfl (by
                          have hnz := vlevelNonZero_congr heq
                          exact InertLE.sort (ρ := ρ) (hnz ▸ InertLE.sort_le hM)) hm_ty)⟩,
              fun _ => InertLR.defEq_of_sort_le ⟨_, .same⟩ hA (InertLR.tyDefEq_sort heq hM hm_ty)⟩
    | @constDF Γ c ci ls₁ ls₂ hit hsafe _ wfl _ len _ =>
      obtain ⟨hlt, hit_t⟩ := (belowTheory_visible_lookup_iff ht.revision rank r).1 hit
      obtain ⟨u, hTy⟩ := hrank hit_t hsafe wfl len
      have hTy_adeq := ih_rank (rank c) hlt hTy
      have hTy_nil : InertLR.AdequateTy ht U Γ₀ [] (ci.type.instL ls₁) :=
        InertLR.adequateTy_of_sort (hTy.weakenTheory (belowTheory_grows t rank (rank c))) hTy_adeq.1
      have hcl : (ci.type.instL ls₁).ClosedN 0 := (ht.closed.type_closed hit_t).instL _
      refine ⟨fun {ρ n m a} hM _ hmem => ?_, ?_⟩
      · rw [stripExpr_const] at hM
        have hm_bot : m = WShape.bot := TShape.le_bot.1 (InertLE.const_le hM)
        subst hm_bot; exact InertLR.Adequate.bot hmem.isType
      · intro ρ n a hA hta σ σ' _
        rw [stripExpr_closed hcl] at hA
        have hA_nil : InertLE Valuation.nil a.T (stripExpr [] (ci.type.instL ls₁)) := by
          rw [stripExpr_closed hcl]
          exact (InertLE.closed_iff (closedN_zetaErase hcl)).1 hA
        rw [closedN_esubst_zero hcl, closedN_esubst_zero hcl]
        simpa [esubst_id] using hTy_nil hA_nil hta (InertLR.SubstWF.nil Subst.id)
    | @appDF Γ f f' a a' A B hf ha ihf iha =>
      have hf_t := hf.weakenTheory hgrow
      have ha_t := ha.weakenTheory hgrow
      have hTyBa : InertLR.AdequateTy ht U Γ₀ Γ (B.inst a) := by
        intro ρ n aB haB htaB σ σ' W
        rw [stripExpr_inst_cdecl Γ A B a] at haB
        obtain ⟨x, hB, hx⟩ := InertLE.inst_iff.1 haB
        obtain ⟨x', dA, hxx', hx', hdA, htx'⟩ := (InertLE.sound ht ha_t (W.toSubstCongr.ctx.levelScope ht) W.fits).2 hx
        let K := max (max n x'.1) dA.1
        have hnK : n ≤ K := Nat.le_trans (Nat.le_max_left n x'.1) (Nat.le_max_left _ dA.1)
        have hxK : x'.1 ≤ K := Nat.le_trans (Nat.le_max_right n x'.1) (Nat.le_max_left _ dA.1)
        have hdK : dA.1 ≤ K := Nat.le_max_right _ dA.1
        let aBK : WShape K := aB.lift K hnK
        let xK : WShape K := x'.2.lift K hxK
        let dK : WShape K := dA.2.lift K hdK
        have htaBK : aBK.HasType WShape.type := by
          simpa [WShape.type] using (WShape.HasType.lift_iff hnK).2 htaB
        have htxK : xK.HasType dK := (TShape.HasType.def hxK hdK).1 htx'
        have hxK_le : InertLE ρ xK.T (stripExpr Γ a) := hx'.mono (TShape.lift_eqv hxK).2
        have hdK_le : InertLE ρ dK.T (stripExpr Γ A) := hdA.mono (TShape.lift_eqv hdK).2
        have hB_K : InertLE (ρ.push xK.T) aBK.T (stripExpr (.cdecl A :: Γ) B) :=
          (hB.mono (TShape.lift_eqv hnK).2).mono_l
            ((Valuation.LE.refl ρ).push (TShape.le_trans hxx' (TShape.lift_eqv hxK).1))
        let piS : WShape (K + 1) := WShape.forallE dK (WShapeFun.single xK aBK)
        have hpiS_le : InertLE ρ piS.T (stripExpr Γ (.forallE A B)) := by
          rw [stripExpr_forallE]; exact InertLE.forallE_single hdK_le htxK hB_K
        have hpiS_ty : piS.HasType WShape.type :=
          WShape.HasType.forallE_sort.2 (WShape.HasTypePi.of_forall (WShape.HasDom.single htxK) fun z _ => by
            by_cases hxz : xK ≤ z
            · rw [WShapeFun.app_single_ge hxz]; exact htaBK
            · rw [WShapeFun.app_single_not_ge hxz]; exact WShape.HasType.bot_sort)
        obtain ⟨B₁, F₁, B₂, F₂, _, _, _, _, rA, rB, _, _, _, _, _, _, _, _, _, hPi⟩ := ihf.2 hpiS_le hpiS_ty W
        have hEq1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
        injection hEq1 with hB1 hF1; subst hB1; subst hF1
        have hEq2 : Expr.forallE (esubst σ' A) (esubst σ'.lift B) = Expr.forallE B₂ F₂ := InertWHNF.forallE.whRedS rB
        injection hEq2 with hB2 hF2; subst hB2; subst hF2
        have ha_der := W.toSubstCongr.congr (der_left ha_t)
        have hxa_lr := ((iha.1 hxK_le hdK_le htxK).1 W).1
        have htr := (InertLR ht U Γ₀).trans_ty (hPi.1 htxK ha_der hxa_lr).1
          (hPi.2 htxK (der_right ha_der) ((InertLR ht U Γ₀).left ((InertLR ht U Γ₀).symm hxa_lr)))
        rw [WShapeFun.app_single_ge (WShape.le_refl xK)] at htr
        rw [esubst_inst, esubst_inst]
        exact (InertLR.TyDefEq.lift ht hnK htaB).1 htr
      refine ⟨fun {ρ n m aB} hM hA hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_, hTyBa⟩
      rw [stripExpr_app] at hM
      cases hM with
      | bot hb =>
        have hm_bot : m = WShape.bot := TShape.le_bot.1 hb
        subst hm_bot; exact InertLR.Adequate.bot hmem.isType
      | @app _ f_m a_m _ _ _ hf_m ha_m hle_m =>
        obtain ⟨g', pi', hfg', hg'f, hpi'AB, htg'⟩ := (InertLE.sound ht hf_t (hctx.levelScope ht) hfits).2 hf_m
        rcases pi' with ⟨r_pi, piW⟩
        cases r_pi with
        | zero =>
          rw [stripExpr_forallE] at hpi'AB
          have hpi_bot : piW = WShape.bot := InertLE.forallE_shape_cases0 hpi'AB
          subst hpi_bot
          have hg_bot : g' ≤ TShape.bot := htg'.bot_r (TShape.le_bot.2 rfl)
          have hm_bot : m = WShape.bot := TShape.le_bot.1 (TShape.le_trans hle_m (by
            have h := TShape.app_mono (TShape.le_trans hfg' hg_bot) (TShape.le_refl a_m)
            rwa [TShape.app_bot_l] at h))
          subst hm_bot; exact InertLR.Adequate.bot hmem.isType
        | succ k =>
          rw [stripExpr_forallE] at hpi'AB
          have hpiW_ty : piW.HasType WShape.type := by
            have h := (TShape.HasType.def (Nat.le_refl (k + 1)) (Nat.zero_le (k + 1))).1 htg'.isType
            dsimp only [WShape.T, TShape.type, TShape.sort] at h
            rwa [WShape.lift_self, WShape.lift_sort] at h
          rcases InertLE.forallE_shape_casesS hpi'AB hpiW_ty with rfl | ⟨d_pi, f_pi, rfl, _⟩
          · have hg_bot : g' ≤ TShape.bot := htg'.bot_r (TShape.le_bot.2 rfl)
            have hm_bot : m = WShape.bot := TShape.le_bot.1 (TShape.le_trans hle_m (by
              have h := TShape.app_mono (TShape.le_trans hfg' hg_bot) (TShape.le_refl a_m)
              rwa [TShape.app_bot_l] at h))
            subst hm_bot; exact InertLR.Adequate.bot hmem.isType
          · rcases TShape.HasType.forallE_inv htg' with hg_bot | ⟨ng, g_f, hnz_g, hg_eq, htm_g⟩
            · have hm_bot : m = WShape.bot := TShape.le_bot.1 (TShape.le_trans hle_m (by
                have h := TShape.app_mono (TShape.le_trans hfg' hg_bot) (TShape.le_refl a_m)
                rwa [TShape.app_bot_l] at h))
              subst hm_bot; exact InertLR.Adequate.bot hmem.isType
            · let K := max ng k
              have hngK : ng ≤ K := Nat.le_max_left ng k
              have hkK : k ≤ K := Nat.le_max_right ng k
              let gK : WShapeFun K := g_f.lift K hngK
              let hnzK : gK.val.NonZero := (WShapeFun.nonZero_lift_iff hngK).2 hnz_g
              let dK : WShape K := d_pi.lift K hkK
              let fK : WShapeFun K := f_pi.lift K hkK
              have htmK : WShape.HasTypeLam gK dK fK := htm_g
              have hgfK_ht : (WShape.lam gK hnzK).HasType (WShape.forallE dK fK) :=
                WShape.HasType.lam_forallE.2 htmK
              have hgK_le : InertLE ρ (WShape.lam gK hnzK).T (stripExpr Γ f) := by
                rw [hg_eq] at hg'f
                exact hg'f.mono (TShape.lift_eqv (x := WShape.lam g_f hnz_g) (Nat.succ_le_succ hngK)).2
              have hpiK_le : InertLE ρ (WShape.forallE dK fK).T (stripExpr Γ (.forallE A B)) := by
                rw [stripExpr_forallE]
                exact hpi'AB.mono (TShape.lift_eqv (x := WShape.forallE d_pi f_pi) (Nat.succ_le_succ hkK)).2
              obtain ⟨p, hp_le, hp_ty, happ_le⟩ := WShape.HasDom.elim_T htmK.2.1 a_m
              have hp_a : InertLE ρ p.T (stripExpr Γ a) := ha_m.mono hp_le
              have hdK_A : InertLE ρ dK.T (stripExpr Γ A) := by
                rw [stripExpr_forallE] at hpiK_le; exact (InertLE.forallE_inv hpiK_le).1
              have hfKp_B : InertLE ρ (fK.app p).T (stripExpr Γ (B.inst a)) := by
                rw [stripExpr_inst_cdecl Γ A B a]; rw [stripExpr_forallE] at hpiK_le
                exact (InertLE.forallE_inv hpiK_le).2 hp_a
              have hm_le_gp : m.T ≤ (gK.app p).T := by
                have h1 : f_m ≤ (WShape.lam gK hnzK).T := by
                  rw [hg_eq] at hfg'
                  exact TShape.le_trans hfg' (TShape.lift_eqv (x := WShape.lam g_f hnz_g) (Nat.succ_le_succ hngK)).1
                exact TShape.le_trans hle_m (TShape.le_trans (TShape.app_mono h1 (TShape.le_refl a_m))
                  (by
                    have hlam : WShape.lam' gK = WShape.lam gK hnzK := by unfold WShape.lam'; simp [hnzK]
                    rwa [hlam] at happ_le))
              have restrict_res : ∀ {σ₀ : Subst} {E1 E2 : Expr},
                  InertLR.SubstWF ht U Γ₀ σ₀ σ₀ Γ ρ →
                  (InertLR ht U Γ₀).DefEq E1 E2 (esubst σ₀ (B.inst a)) (gK.app p) (fK.app p) →
                  (InertLR ht U Γ₀).DefEq E1 E2 (esubst σ₀ (B.inst a)) m aB := by
                intro σ₀ E1 E2 W₀ hres
                let M := max n K
                have hnM : n ≤ M := Nat.le_max_left n K
                have hKM : K ≤ M := Nat.le_max_right n K
                have hcM : ((fK.app p).lift M hKM).Compat (aB.lift M hnM) :=
                  (TShape.Compat.def hKM hnM).1 (InertLE.compat hfKp_B hA)
                let aJ : WShape M := ((fK.app p).lift M hKM).join (aB.lift M hnM) hcM
                have hj1 : (fK.app p).lift M hKM ≤ aJ := WShape.join_le_l hcM
                have hj2 : aB.lift M hnM ≤ aJ := WShape.join_le_r hcM
                have hgp_ht := WShape.HasTypeLam.app htmK p
                have htaJ : aJ.HasType WShape.type := by
                  have h1 : ((fK.app p).lift M hKM).HasType WShape.type := by
                    simpa [WShape.type] using (WShape.HasType.lift_iff hKM).2 hgp_ht.isType
                  have h2 : (aB.lift M hnM).HasType WShape.type := by
                    simpa [WShape.type] using (WShape.HasType.lift_iff hnM).2 hmem.isType
                  have h := h1.join hcM (WShape.compat_refl _) h2; rwa [WShape.sort_join_sort] at h
                have hTyJ := (InertLR ht U Γ₀).join_ty hcM
                  (by simpa [WShape.type] using (WShape.HasType.lift_iff hKM).2 hgp_ht.isType)
                  (by simpa [WShape.type] using (WShape.HasType.lift_iff hnM).2 hmem.isType)
                  ((InertLR.TyDefEq.lift ht hKM hgp_ht.isType).2 (hTyBa hfKp_B hgp_ht.isType W₀))
                  ((InertLR.TyDefEq.lift ht hnM hmem.isType).2 (hTyBa hA hmem.isType W₀))
                have hml : m.lift M hnM ≤ (gK.app p).lift M hKM := (TShape.LE.def hnM hKM).1 hm_le_gp
                exact (InertLR.DefEq.lift ht hnM hmem).1 <|
                  (InertLR ht U Γ₀).mono_r_2 hj2 ((WShape.HasType.lift_iff hnM).2 hmem) htaJ <|
                  (InertLR ht U Γ₀).mono_l hml
                    (WShape.HasType.mono_r hj2 htaJ ((WShape.HasType.lift_iff hnM).2 hmem))
                    (WShape.HasType.mono_r hj1 htaJ ((WShape.HasType.lift_iff hKM).2 hgp_ht)) <|
                  (InertLR ht U Γ₀).mono_r_1 hj1 ((WShape.HasType.lift_iff hKM).2 hgp_ht)
                    (WShape.HasType.mono_r hj1 htaJ ((WShape.HasType.lift_iff hKM).2 hgp_ht)) hTyJ <|
                  (InertLR.DefEq.lift ht hKM hgp_ht).2 hres
              have hA_f := ihf.1 hgK_le hpiK_le hgfK_ht
              have hA_a := iha.1 hp_a hdK_A hp_ty
              refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
              · obtain ⟨B₁, F₁, _, _, rA, _, _, _, _, _, hLam⟩ := (hA_f.1 W).1
                have hEq1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
                injection hEq1 with hB1 hF1; subst hB1; subst hF1
                have ha_der := W.toSubstCongr.congr (der_left ha_t)
                have ha_lr := (hA_a.1 W).1
                have h1 := (hLam.1 hp_ty ha_der ha_lr).1
                have h2 := hLam.2 hp_ty (der_right ha_der) ((InertLR ht U Γ₀).left ((InertLR ht U Γ₀).symm ha_lr))
                have hTy_conv : (InertLR ht U Γ₀).TyDefEq ((esubst σ.lift B).inst (esubst σ' a))
                    ((esubst σ.lift B).inst (esubst σ a)) (fK.app p) := by
                  obtain ⟨B₁', F₁', _, _, _, _, _, _, rA', _, _, _, _, _, _, _, _, _, _, hPi'⟩ :=
                    ihf.2 hpiK_le hgfK_ht.isType W.left
                  have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := InertWHNF.forallE.whRedS rA'
                  injection e1 with eb1 ef1; subst eb1; subst ef1
                  exact (InertLR ht U Γ₀).symm_ty (hPi'.1 hp_ty ha_der ha_lr).1
                exact restrict_res W.left (by rw [esubst, esubst, esubst_inst]; exact (InertLR ht U Γ₀).trans h1 ((InertLR ht U Γ₀).conv hTy_conv h2))
              · obtain ⟨B₁, F₁, _, _, rA, _, _, _, _, _, hLam⟩ := (hA_f.1 W).2
                have hEq1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
                injection hEq1 with hB1 hF1; subst hB1; subst hF1
                have ha_der := W.toSubstCongr.congr (der_right ha_t)
                have ha_lr := (hA_a.1 W).2
                have h1 := (hLam.1 hp_ty ha_der ha_lr).1
                have h2 := hLam.2 hp_ty (der_right ha_der) ((InertLR ht U Γ₀).left ((InertLR ht U Γ₀).symm ha_lr))
                have hTy_aa' : (InertLR ht U Γ₀).TyDefEq ((esubst σ.lift B).inst (esubst σ a'))
                    ((esubst σ.lift B).inst (esubst σ a)) (fK.app p) := by
                  obtain ⟨B₁', F₁', _, _, _, _, _, _, rA', _, _, _, _, _, _, _, _, _, _, hPi'⟩ :=
                    ihf.2 hpiK_le hgfK_ht.isType W.left
                  have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := InertWHNF.forallE.whRedS rA'
                  injection e1 with eb1 ef1; subst eb1; subst ef1
                  exact (InertLR ht U Γ₀).symm_ty (hPi'.1 hp_ty (InertDerives.subst_self ht ha_t W.toSubstCongr.left) (hA_a.2 W.left)).1
                have hTy_a'a' : (InertLR ht U Γ₀).TyDefEq ((esubst σ.lift B).inst (esubst σ' a'))
                    ((esubst σ.lift B).inst (esubst σ a')) (fK.app p) := by
                  obtain ⟨B₁', F₁', _, _, _, _, _, _, rA', _, _, _, _, _, _, _, _, _, _, hPi'⟩ :=
                    ihf.2 hpiK_le hgfK_ht.isType W.left
                  have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := InertWHNF.forallE.whRedS rA'
                  injection e1 with eb1 ef1; subst eb1; subst ef1
                  exact (InertLR ht U Γ₀).symm_ty (hPi'.1 hp_ty ha_der ha_lr).1
                exact restrict_res W.left (by
                  rw [esubst, esubst, esubst_inst]
                  exact (InertLR ht U Γ₀).conv hTy_aa' ((InertLR ht U Γ₀).trans h1 ((InertLR ht U Γ₀).conv hTy_a'a' h2)))
              · obtain ⟨B₁, F₁, _, _, rA, _, _, _, _, _, hLam⟩ := hA_f.2 W
                have hEq1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
                injection hEq1 with hB1 hF1; subst hB1; subst hF1
                have ha_der := InertDerives.subst_self ht ha_t W.toSubstCongr.left
                have ha_lr := hA_a.2 W
                exact restrict_res W (by
                  rw [esubst, esubst, esubst_inst]
                  exact (InertLR ht U Γ₀).trans
                    (hLam.2 hp_ty (der_left ha_der) ((InertLR ht U Γ₀).left ha_lr))
                    (hLam.1 hp_ty ha_der ha_lr).2)
    | @lamDF Γ A A' u b b' B hA hb ihA ihb =>
      have hA_t := hA.weakenTheory hgrow
      have hb_t := hb.weakenTheory hgrow
      have hTyA : InertLR.AdequateTy ht U Γ₀ Γ A := InertLR.adequateTy_of_sort hA_t ihA.1
      have hTyPi : InertLR.AdequateTy ht U Γ₀ Γ (.forallE A B) := by
        intro ρ n a ha hta σ σ' W
        obtain ⟨v, hB⟩ := (InertCtx.cdecl W.toSubstCongr.ctx (der_left hA_t)).validity ht hb_t
        have hA1 := InertDerives.subst_self ht (der_left hA_t) W.toSubstCongr.left
        have hA2 := InertDerives.subst_self ht (der_left hA_t) W.toSubstCongr.right
        have hB1 := InertDerives.subst_self ht hB (W.toSubstCongr.left.lift_cdecl ht.closed)
        have hB2 := InertDerives.subst_self ht hB (W.toSubstCongr.right.lift_cdecl ht.closed)
        have pAA := TypePath.one (W.toSubstCongr.congr (der_left hA_t))
        have pBB := TypePath.one ((W.toSubstCongr.lift_cdecl ht (der_left hA_t)).congr hB)
        rw [stripExpr_forallE] at ha
        refine InertLR.tyDefEq_forallE hA1 hB1 hA2 hB2 pAA pBB ha hta (fun hd htd => hTyA hd htd W) ?_
        intro k d p c x y hd hp hxy hLR hc htc
        have hxy' := Derives.defeqDF (W.toSubstCongr.congr (der_left hA_t)) hxy
        have hLR' := (InertLR ht U Γ₀).conv (hTyA hd hp.isType W) hLR
        rw [inst_lift_cons, inst_lift_cons, inst_lift_cons, inst_lift_cons]
        exact ⟨ihb.2 hc htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd hxy hLR W.left),
               ihb.2 hc htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd hxy' hLR' W.symm.left),
               ihb.2 hc htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd (der_left hxy) ((InertLR ht U Γ₀).left hLR) W)⟩
      refine ⟨fun {ρ n m a} hM hA_s hmem => ?_, hTyPi⟩
      cases n with
      | zero =>
        rw [stripExpr_forallE] at hA_s
        have hbot : a = WShape.bot := InertLE.forallE_shape_cases0 hA_s
        subst hbot; exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
      | succ k =>
        rw [stripExpr_forallE] at hA_s
        rcases InertLE.forallE_shape_casesS hA_s hmem.isType with rfl | ⟨d, f, rfl, _⟩
        · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
        · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g, hnz, rfl, htm⟩
          · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
          · have hd_le := (InertLE.forallE_inv hA_s).1
            have hM' : InertLE ρ (WShape.lam' g).T (.lam (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) b)) := by
              unfold WShape.lam'; simp only [hnz, dite_true]; exact hM
            have beta_lhs : ∀ {σ₀ : Subst} {x : Expr},
                InertLR.SubstWF ht U Γ₀ σ₀ σ₀ Γ ρ → Derives t U .safe Γ₀ x x (esubst σ₀ A) →
                InertWHRedS Γ₀ (.app (esubst σ₀ (.lam A b)) x) (esubst (σ₀.cons x) b) ∧
                Derives t U .safe Γ₀ (.app (esubst σ₀ (.lam A b)) x) (esubst (σ₀.cons x) b) ((esubst σ₀.lift B).inst x) := by
              intro σ₀ x W₀ hx
              refine ⟨by rw [esubst, ← inst_lift_cons]; exact InertWHRedS.single .beta, ?_⟩
              rw [esubst, ← inst_lift_cons]
              exact Derives.beta (InertDerives.subst_self ht (der_left hb_t) (W₀.toSubstCongr.left.lift_cdecl ht.closed)) hx
            have beta_rhs : ∀ {σ₀ : Subst} {x : Expr},
                InertLR.SubstWF ht U Γ₀ σ₀ σ₀ Γ ρ → Derives t U .safe Γ₀ x x (esubst σ₀ A) →
                InertWHRedS Γ₀ (.app (esubst σ₀ (.lam A' b')) x) (esubst (σ₀.cons x) b') ∧
                Derives t U .safe Γ₀ (.app (esubst σ₀ (.lam A' b')) x) (esubst (σ₀.cons x) b') ((esubst σ₀.lift B).inst x) := by
              intro σ₀ x W₀ hx
              refine ⟨by rw [esubst, ← inst_lift_cons]; exact InertWHRedS.single .beta, ?_⟩
              have hAA' := InertDerives.subst_self ht hA_t W₀.toSubstCongr.left
              have hb'_c := (TypePath.one hAA').change_cdecl ht.closed
                (InertDerives.subst_self ht (der_right hb_t) (W₀.toSubstCongr.left.lift_cdecl ht.closed))
              rw [esubst, ← inst_lift_cons]
              exact Derives.beta hb'_c (Derives.defeqDF hAA' hx)
            refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
            · obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ :=
                hTyPi (by rwa [stripExpr_forallE]) hmem.isType W.left
              have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
              injection e1 with eb1 ef1; subst eb1; subst ef1
              have e1' : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := InertWHNF.forallE.whRedS rB
              injection e1' with eb1' ef1'; subst eb1'; subst ef1'
              refine ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
              · intro x y p hp hxy hLR_xy
                have hg_p := InertLE.lam_inv' hM' p
                have hf_p := (InertLE.forallE_inv' hA_s).2 p
                have hgp_ht := WShape.HasTypeLam.app htm p
                have W_l := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le hxy hLR_xy W.left
                have hxy' := Derives.defeqDF (W.toSubstCongr.congr (der_left hA_t)) hxy
                have hLR_xy' := (InertLR ht U Γ₀).conv (hTyA hd_le hp.isType W) hLR_xy
                have W_r := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le hxy' hLR_xy' W.symm.left
                obtain ⟨rl1, dl1⟩ := beta_lhs W.left (der_left hxy)
                obtain ⟨rl2, dl2⟩ := beta_lhs W.left (der_right hxy)
                have hB_xy := InertDerives.inst_congr_type hB₁ hxy hF₁
                have h1 := ((InertLR ht U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2
                  (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_l).1)
                obtain ⟨rr1, dr1⟩ := beta_lhs W.symm.left (der_left hxy')
                obtain ⟨rr2, dr2⟩ := beta_lhs W.symm.left (der_right hxy')
                have W_lr_x := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le (der_left hxy) ((InertLR ht U Γ₀).left hLR_xy) W
                have hTy_σ_σ' := (InertLR ht U Γ₀).symm_ty (ihb.2 hf_p hgp_ht.isType W_lr_x)
                have hr_inner' : (InertLR ht U Γ₀).DefEq (esubst (σ'.cons x) b) (esubst (σ'.cons y) b)
                    ((esubst σ.lift B).inst x) (g.app p) (f.app p) := by
                  rw [inst_lift_cons]; exact (InertLR ht U Γ₀).conv hTy_σ_σ' ((ihb.1 hg_p hf_p hgp_ht).1 W_r).1
                obtain ⟨v', hB'⟩ := (InertCtx.cdecl W.toSubstCongr.ctx (der_left hA_t)).validity ht hb_t
                have hB_r_xy := InertDerives.inst_congr_type
                  (InertDerives.subst_self ht (der_left hA_t) W.toSubstCongr.right) hxy'
                  (InertDerives.subst_self ht hB' (W.toSubstCongr.right.lift_cdecl ht.closed))
                have hB_r_eq : TypePath t U .safe Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) := by
                  rw [inst_lift_cons, inst_lift_cons]
                  exact (TypePath.one ((W.toSubstCongr.cons_cdecl ht (der_left hA_t) (der_left hxy)).congr hB')).symm
                exact ⟨h1, ((InertLR ht U Γ₀).whr rr1 (hB_r_eq.cast dr1)
                  rr2 (hB_r_eq.cast (Derives.defeqDF hB_r_xy.symm dr2))).2 hr_inner'⟩
              · intro x p hp hx hLR_x
                have hg_p := InertLE.lam_inv' hM' p
                have hf_p := (InertLE.forallE_inv' hA_s).2 p
                have hgp_ht := WShape.HasTypeLam.app htm p
                have W_lr := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le hx hLR_x W
                have hx' := Derives.defeqDF (W.toSubstCongr.congr (der_left hA_t)) hx
                obtain ⟨rl, dl⟩ := beta_lhs W.left hx
                obtain ⟨rr, dr⟩ := beta_lhs W.symm.left hx'
                have hB_r_eq : TypePath t U .safe Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) := by
                  obtain ⟨v', hB'⟩ := (InertCtx.cdecl W.toSubstCongr.ctx (der_left hA_t)).validity ht hb_t
                  rw [inst_lift_cons, inst_lift_cons]
                  exact (TypePath.one ((W.toSubstCongr.cons_cdecl ht (der_left hA_t) hx).congr hB')).symm
                exact ((InertLR ht U Γ₀).whr rl dl rr (hB_r_eq.cast dr)).2
                  (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_lr).1)
            · obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ :=
                hTyPi (by rwa [stripExpr_forallE]) hmem.isType W.left
              have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
              injection e1 with eb1 ef1; subst eb1; subst ef1
              have e1' : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := InertWHNF.forallE.whRedS rB
              injection e1' with eb1' ef1'; subst eb1'; subst ef1'
              refine ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
              · intro x y p hp hxy hLR_xy
                have hg_p := InertLE.lam_inv' hM' p
                have hf_p := (InertLE.forallE_inv' hA_s).2 p
                have hgp_ht := WShape.HasTypeLam.app htm p
                have W_l := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le hxy hLR_xy W.left
                have hxy' := Derives.defeqDF (W.toSubstCongr.congr (der_left hA_t)) hxy
                have hLR_xy' := (InertLR ht U Γ₀).conv (hTyA hd_le hp.isType W) hLR_xy
                have W_r := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le hxy' hLR_xy' W.symm.left
                obtain ⟨rl1, dl1⟩ := beta_rhs W.left (der_left hxy)
                obtain ⟨rl2, dl2⟩ := beta_rhs W.left (der_right hxy)
                have hB_xy := InertDerives.inst_congr_type hB₁ hxy hF₁
                have h1 := ((InertLR ht U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2
                  (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_l).2)
                obtain ⟨rr1, dr1⟩ := beta_rhs W.symm.left (der_left hxy')
                obtain ⟨rr2, dr2⟩ := beta_rhs W.symm.left (der_right hxy')
                have W_lr_x := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le (der_left hxy) ((InertLR ht U Γ₀).left hLR_xy) W
                have hTy_σ_σ' := (InertLR ht U Γ₀).symm_ty (ihb.2 hf_p hgp_ht.isType W_lr_x)
                have hr_inner' : (InertLR ht U Γ₀).DefEq (esubst (σ'.cons x) b') (esubst (σ'.cons y) b')
                    ((esubst σ.lift B).inst x) (g.app p) (f.app p) := by
                  rw [inst_lift_cons]; exact (InertLR ht U Γ₀).conv hTy_σ_σ' ((ihb.1 hg_p hf_p hgp_ht).1 W_r).2
                obtain ⟨v', hB'⟩ := (InertCtx.cdecl W.toSubstCongr.ctx (der_left hA_t)).validity ht hb_t
                have hB_r_xy := InertDerives.inst_congr_type
                  (InertDerives.subst_self ht (der_left hA_t) W.toSubstCongr.right) hxy'
                  (InertDerives.subst_self ht hB' (W.toSubstCongr.right.lift_cdecl ht.closed))
                have hB_r_eq : TypePath t U .safe Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) := by
                  rw [inst_lift_cons, inst_lift_cons]
                  exact (TypePath.one ((W.toSubstCongr.cons_cdecl ht (der_left hA_t) (der_left hxy)).congr hB')).symm
                exact ⟨h1, ((InertLR ht U Γ₀).whr rr1 (hB_r_eq.cast dr1)
                  rr2 (hB_r_eq.cast (Derives.defeqDF hB_r_xy.symm dr2))).2 hr_inner'⟩
              · intro x p hp hx hLR_x
                have hg_p := InertLE.lam_inv' hM' p
                have hf_p := (InertLE.forallE_inv' hA_s).2 p
                have hgp_ht := WShape.HasTypeLam.app htm p
                have W_lr := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le hx hLR_x W
                have hx' := Derives.defeqDF (W.toSubstCongr.congr (der_left hA_t)) hx
                obtain ⟨rl, dl⟩ := beta_rhs W.left hx
                obtain ⟨rr, dr⟩ := beta_rhs W.symm.left hx'
                have hB_r_eq : TypePath t U .safe Γ₀ ((esubst σ'.lift B).inst x) ((esubst σ.lift B).inst x) := by
                  obtain ⟨v', hB'⟩ := (InertCtx.cdecl W.toSubstCongr.ctx (der_left hA_t)).validity ht hb_t
                  rw [inst_lift_cons, inst_lift_cons]
                  exact (TypePath.one ((W.toSubstCongr.cons_cdecl ht (der_left hA_t) hx).congr hB')).symm
                exact ((InertLR ht U Γ₀).whr rl dl rr (hB_r_eq.cast dr)).2
                  (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_lr).2)
            · obtain ⟨B₁, F₁, B₁', F₁', u₁, v₁, _, _, rA, rB, pA, _, _, _, hB₁, hF₁, _, _, hValB₁, hPi₁⟩ :=
                hTyPi (by rwa [stripExpr_forallE]) hmem.isType W
              have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
              injection e1 with eb1 ef1; subst eb1; subst ef1
              have e1' : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := InertWHNF.forallE.whRedS rB
              injection e1' with eb1' ef1'; subst eb1'; subst ef1'
              refine ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
              · intro x y p hp hxy hLR_xy
                have hg_p := InertLE.lam_inv' hM' p
                have hf_p := (InertLE.forallE_inv' hA_s).2 p
                have hgp_ht := WShape.HasTypeLam.app htm p
                have W_xy := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le hxy hLR_xy W
                have hB_xy := InertDerives.inst_congr_type hB₁ hxy hF₁
                obtain ⟨rl1, dl1⟩ := beta_lhs W (der_left hxy)
                obtain ⟨rl2, dl2⟩ := beta_lhs W (der_right hxy)
                obtain ⟨rr1, dr1⟩ := beta_rhs W (der_left hxy)
                obtain ⟨rr2, dr2⟩ := beta_rhs W (der_right hxy)
                exact ⟨((InertLR ht U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2
                         (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_xy).1),
                       ((InertLR ht U Γ₀).whr rr1 dr1 rr2 (Derives.defeqDF hB_xy.symm dr2)).2
                         (by simpa [inst_lift_cons] using ((ihb.1 hg_p hf_p hgp_ht).1 W_xy).2)⟩
              · intro x p hp hx hLR_x
                have hg_p := InertLE.lam_inv' hM' p
                have hf_p := (InertLE.forallE_inv' hA_s).2 p
                have hgp_ht := WShape.HasTypeLam.app htm p
                have W_x := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd_le hx hLR_x W
                obtain ⟨rl, dl⟩ := beta_lhs W hx
                obtain ⟨rr, dr⟩ := beta_rhs W hx
                exact ((InertLR ht U Γ₀).whr rl dl rr dr).2
                  (by simpa [inst_lift_cons] using (ihb.1 hg_p hf_p hgp_ht).2 W_x)
    | @forallEDF Γ A A' u B B' v hA hB ihA ihB =>
      have hA_t := hA.weakenTheory hgrow
      have hB_t := hB.weakenTheory hgrow
      have hTyA : InertLR.AdequateTy ht U Γ₀ Γ A := InertLR.adequateTy_of_sort hA_t ihA.1
      have hTyA' : InertLR.AdequateTy ht U Γ₀ Γ A' := InertLR.adequateTy_of_sort_r hA_t ihA.1
      have hTyB : InertLR.AdequateTy ht U Γ₀ (.cdecl A :: Γ) B := InertLR.adequateTy_of_sort hB_t ihB.1
      have hTyB' : InertLR.AdequateTy ht U Γ₀ (.cdecl A :: Γ) B' := InertLR.adequateTy_of_sort_r hB_t ihB.1
      refine ⟨fun {ρ n m a} hM hA_s hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_,
        by intro _ _ _ hA_s hta _ _ _; exact InertLR.tyDefEq_sort rfl hA_s hta⟩
      rw [stripExpr_sort] at hA_s
      have ha_w : a ≤ WShape.sort (vlevelNonZero (u.imax v)) := by
        have h := (TShape.LE.def (Nat.le_refl n) (Nat.zero_le n)).1 (InertLE.sort_le hA_s)
        dsimp only [WShape.T, TShape.sort] at h; rwa [WShape.lift_self, WShape.lift_sort] at h
      have hm_ty : m.HasType WShape.type := by
        have h1 := WShape.HasType.mono_r ha_w WShape.HasType.sort_type hmem
        cases hr : vlevelNonZero (u.imax v)
        · rw [hr] at h1; exact WShape.HasType.toType h1
        · rw [hr] at h1; exact h1
      rw [stripExpr_forallE] at hM
      refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
      · have hA1 := InertDerives.subst_self ht (der_left hA_t) W.toSubstCongr.left
        have hA2 := InertDerives.subst_self ht (der_left hA_t) W.toSubstCongr.right
        have hB1 := InertDerives.subst_self ht (der_left hB_t) (W.toSubstCongr.left.lift_cdecl ht.closed)
        have hB2 := InertDerives.subst_self ht (der_left hB_t) (W.toSubstCongr.right.lift_cdecl ht.closed)
        have pAA := TypePath.one (W.toSubstCongr.congr (der_left hA_t))
        have pBB := TypePath.one ((W.toSubstCongr.lift_cdecl ht (der_left hA_t)).congr (der_left hB_t))
        refine InertLR.defEq_of_sort_le ⟨u.imax v, .same⟩ hA_s
          (InertLR.tyDefEq_forallE hA1 hB1 hA2 hB2 pAA pBB hM hm_ty (fun hd htd => hTyA hd htd W) ?_)
        intro k d p c x y hd hp hxy hLR hc htc
        have hxy' := Derives.defeqDF (W.toSubstCongr.congr (der_left hA_t)) hxy
        have hLR' := (InertLR ht U Γ₀).conv (hTyA hd hp.isType W) hLR
        rw [inst_lift_cons, inst_lift_cons, inst_lift_cons, inst_lift_cons]
        exact ⟨hTyB hc htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd hxy hLR W.left),
               hTyB hc htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd hxy' hLR' W.symm.left),
               hTyB hc htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd (der_left hxy) ((InertLR ht U Γ₀).left hLR) W)⟩
      · have hA1 := InertDerives.subst_self ht (der_right hA_t) W.toSubstCongr.left
        have hA2 := InertDerives.subst_self ht (der_right hA_t) W.toSubstCongr.right
        have hB1 := (TypePath.one (InertDerives.subst_self ht hA_t W.toSubstCongr.left)).change_cdecl ht.closed
          (InertDerives.subst_self ht (der_right hB_t) (W.toSubstCongr.left.lift_cdecl ht.closed))
        have hB2 := (TypePath.one (InertDerives.subst_self ht hA_t W.toSubstCongr.right)).change_cdecl ht.closed
          (InertDerives.subst_self ht (der_right hB_t) (W.toSubstCongr.right.lift_cdecl ht.closed))
        have pAA := TypePath.one (W.toSubstCongr.congr (der_right hA_t))
        have pBB := TypePath.one ((TypePath.one (InertDerives.subst_self ht hA_t W.toSubstCongr.left)).change_cdecl
          ht.closed ((W.toSubstCongr.lift_cdecl ht (der_left hA_t)).congr (der_right hB_t)))
        refine InertLR.defEq_of_sort_le ⟨u.imax v, .same⟩ hA_s
          (InertLR.tyDefEq_forallE hA1 hB1 hA2 hB2 pAA pBB hM hm_ty
            (fun hd htd => hTyA' ((InertLE.sound ht hA_t (hctx.levelScope ht) hfits).1.1 hd) htd W) ?_)
        intro k d p c x y hd hp hxy hLR hc htc
        have hAA_l := InertDerives.subst_self ht hA_t W.toSubstCongr.left
        have hTy_AA'_l := InertLR.tyDefEq_of_sort_lr hA_t ihA.1 hd hp.isType W.left
        have hxy_A := Derives.defeqDF hAA_l.symm hxy
        have hLR_A := (InertLR ht U Γ₀).conv ((InertLR ht U Γ₀).symm_ty hTy_AA'_l) hLR
        have hxy'_A := Derives.defeqDF (W.toSubstCongr.congr (der_left hA_t)) hxy_A
        have hLR'_A := (InertLR ht U Γ₀).conv (hTyA hd hp.isType W) hLR_A
        have hc' := (InertLE.sound ht hB_t ((InertCtx.cdecl hctx (der_left hA_t)).levelScope ht)
          (W.fits.cdecl hd (TShape.HasType.T_iff.2 hp))).1.1 hc
        rw [inst_lift_cons, inst_lift_cons, inst_lift_cons, inst_lift_cons]
        exact ⟨hTyB' hc' htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd hxy_A hLR_A W.left),
               hTyB' hc' htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd hxy'_A hLR'_A W.symm.left),
               hTyB' hc' htc (InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd (der_left hxy_A) ((InertLR ht U Γ₀).left hLR_A) W)⟩
      · have hA1 := InertDerives.subst_self ht (der_left hA_t) W.toSubstCongr.left
        have hA2 := InertDerives.subst_self ht (der_right hA_t) W.toSubstCongr.left
        have hB1 := InertDerives.subst_self ht (der_left hB_t) (W.toSubstCongr.left.lift_cdecl ht.closed)
        have hB2 := (TypePath.one (InertDerives.subst_self ht hA_t W.toSubstCongr.left)).change_cdecl ht.closed
          (InertDerives.subst_self ht (der_right hB_t) (W.toSubstCongr.left.lift_cdecl ht.closed))
        have pAA := TypePath.one (InertDerives.subst_self ht hA_t W.toSubstCongr.left)
        have pBB := TypePath.one (InertDerives.subst_self ht hB_t (W.toSubstCongr.left.lift_cdecl ht.closed))
        refine InertLR.defEq_of_sort_le ⟨u.imax v, .same⟩ hA_s
          (InertLR.tyDefEq_forallE hA1 hB1 hA2 hB2 pAA pBB hM hm_ty
            (fun hd htd => InertLR.tyDefEq_of_sort_lr hA_t ihA.1 hd htd W) ?_)
        intro k d p c x y hd hp hxy hLR hc htc
        have W_xy := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd hxy hLR W
        have W_x := InertLR.Adequate.cons_cdecl hTyA (der_left hA_t) hp hd (der_left hxy) ((InertLR ht U Γ₀).left hLR) W
        have hc' := (InertLE.sound ht hB_t ((InertCtx.cdecl hctx (der_left hA_t)).levelScope ht)
          (W.fits.cdecl hd (TShape.HasType.T_iff.2 hp))).1.1 hc
        rw [inst_lift_cons, inst_lift_cons, inst_lift_cons, inst_lift_cons]
        exact ⟨hTyB hc htc W_xy, hTyB' hc' htc W_xy, InertLR.tyDefEq_of_sort_lr hB_t ihB.1 hc htc W_x⟩
    | @defeqDF Γ A B u x y hAB hm ihAB ihm =>
      have hAB_t := hAB.weakenTheory hgrow
      refine ⟨fun hM hB hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_,
        InertLR.adequateTy_of_sort_r hAB_t ihAB.1⟩
      have hA := (InertLE.sound ht hAB_t (hctx.levelScope ht) hfits).1.2 hB
      have hsub := ihm.1 hM hA hmem
      refine ⟨fun W => ?_, fun W => ?_⟩
      · have hTyAB := InertLR.tyDefEq_of_sort_lr hAB_t ihAB.1 hA hmem.isType W.left
        exact ⟨(InertLR ht U Γ₀).conv hTyAB (hsub.1 W).1, (InertLR ht U Γ₀).conv hTyAB (hsub.1 W).2⟩
      · have hTyAB := InertLR.tyDefEq_of_sort_lr hAB_t ihAB.1 hA hmem.isType W
        exact (InertLR ht U Γ₀).conv hTyAB (hsub.2 W)
    | @beta Γ A b a B hb ha ihb iha =>
      have hb_t := hb.weakenTheory hgrow
      have ha_t := ha.weakenTheory hgrow
      have hTyBa : InertLR.AdequateTy ht U Γ₀ Γ (B.inst a) := by
        intro ρ n aB haB htaB σ σ' W
        rw [stripExpr_inst_cdecl Γ A B a] at haB
        obtain ⟨x, hB, hx⟩ := InertLE.inst_iff.1 haB
        obtain ⟨x', dA, hxx', hx', hdA, htx'⟩ := (InertLE.sound ht ha_t (W.toSubstCongr.ctx.levelScope ht) W.fits).2 hx
        let K := max x'.1 dA.1
        have hxK : x'.1 ≤ K := Nat.le_max_left _ _
        have hdK : dA.1 ≤ K := Nat.le_max_right _ _
        let xK : WShape K := x'.2.lift K hxK
        let dK : WShape K := dA.2.lift K hdK
        have htxK : xK.HasType dK := (TShape.HasType.def hxK hdK).1 htx'
        have hxK_le : InertLE ρ xK.T (stripExpr Γ a) := hx'.mono (TShape.lift_eqv hxK).2
        have hdK_le : InertLE ρ dK.T (stripExpr Γ A) := hdA.mono (TShape.lift_eqv hdK).2
        obtain ⟨u, hA⟩ := W.toSubstCongr.ctx.validity ht ha_t
        have W' := InertLR.Adequate.cons_cdecl iha.2 hA htxK hdK_le (W.toSubstCongr.congr ha_t)
          ((iha.1 hxK_le hdK_le htxK).1 W).1 W
        have hB' : InertLE (ρ.push xK.T) aB.T (stripExpr (.cdecl A :: Γ) B) :=
          hB.mono_l ((Valuation.LE.refl ρ).push (TShape.le_trans hxx' (TShape.lift_eqv hxK).1))
        rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
        exact ihb.2 hB' htaB W'
      refine ⟨fun {ρ n m aB} hM hA_s hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_, hTyBa⟩
      have hM_inst := (InertLE.sound ht (Derives.beta hb_t ha_t) (hctx.levelScope ht) hfits).1.1 hM
      rw [stripExpr_inst_cdecl Γ A b a] at hM_inst
      rw [stripExpr_inst_cdecl Γ A B a] at hA_s
      obtain ⟨x1, hb1, hx1⟩ := InertLE.inst_iff.1 hM_inst
      obtain ⟨x2, hB2, hx2⟩ := InertLE.inst_iff.1 hA_s
      have hc12 := InertLE.compat hx1 hx2
      obtain ⟨x', dA, hxJx', hx', hdA, htx'⟩ := (InertLE.sound ht ha_t (hctx.levelScope ht) hfits).2 (InertLE.join hx1 hx2)
      let K := max x'.1 dA.1
      have hxK : x'.1 ≤ K := Nat.le_max_left _ _
      have hdK : dA.1 ≤ K := Nat.le_max_right _ _
      let xK : WShape K := x'.2.lift K hxK
      let dK : WShape K := dA.2.lift K hdK
      have htxK : xK.HasType dK := (TShape.HasType.def hxK hdK).1 htx'
      have hxK_le : InertLE ρ xK.T (stripExpr Γ a) := hx'.mono (TShape.lift_eqv hxK).2
      have hdK_le : InertLE ρ dK.T (stripExpr Γ A) := hdA.mono (TShape.lift_eqv hdK).2
      have hb_K : InertLE (ρ.push xK.T) m.T (stripExpr (.cdecl A :: Γ) b) :=
        hb1.mono_l ((Valuation.LE.refl ρ).push
          (TShape.le_trans (TShape.join_le_l hc12) (TShape.le_trans hxJx' (TShape.lift_eqv hxK).1)))
      have hB_K : InertLE (ρ.push xK.T) aB.T (stripExpr (.cdecl A :: Γ) B) :=
        hB2.mono_l ((Valuation.LE.refl ρ).push
          (TShape.le_trans (TShape.join_le_r hc12) (TShape.le_trans hxJx' (TShape.lift_eqv hxK).1)))
      have h_beta_red : ∀ {σ₀ : Subst}, InertLR.SubstWF ht U Γ₀ σ₀ σ₀ Γ ρ →
          InertWHRedS Γ₀ (esubst σ₀ (.app (.lam A b) a)) (esubst σ₀ (b.inst a)) ∧
          Derives t U .safe Γ₀ (esubst σ₀ (.app (.lam A b) a)) (esubst σ₀ (b.inst a)) (esubst σ₀ (B.inst a)) := by
        intro σ₀ W₀
        refine ⟨by rw [esubst, esubst, esubst_inst]; exact InertWHRedS.single .beta, ?_⟩
        simpa [esubst, esubst_inst] using InertDerives.subst_self ht (Derives.beta hb_t ha_t) W₀.toSubstCongr.left
      refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
      · obtain ⟨u, hA_ty⟩ := W.toSubstCongr.ctx.validity ht ha_t
        have W' := InertLR.Adequate.cons_cdecl iha.2 hA_ty htxK hdK_le (W.toSubstCongr.congr ha_t)
          ((iha.1 hxK_le hdK_le htxK).1 W).1 W
        have hinner : (InertLR ht U Γ₀).DefEq (esubst σ (b.inst a)) (esubst σ' (b.inst a)) (esubst σ (B.inst a)) m aB := by
          rw [esubst_inst, esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons, inst_lift_cons]
          exact ((ihb.1 hb_K hB_K hmem).1 W').1
        obtain ⟨rl, dl⟩ := h_beta_red W.left
        obtain ⟨rr, dr⟩ := h_beta_red W.symm.left
        obtain ⟨v, hB_ty⟩ := W.toSubstCongr.ctx.validity ht (Derives.beta hb_t ha_t)
        have hB_eq := (TypePath.one (W.toSubstCongr.congr hB_ty)).symm
        exact ((InertLR ht U Γ₀).whr rl dl rr (hB_eq.cast dr)).2 hinner
      · obtain ⟨u, hA_ty⟩ := W.toSubstCongr.ctx.validity ht ha_t
        have W' := InertLR.Adequate.cons_cdecl iha.2 hA_ty htxK hdK_le (W.toSubstCongr.congr ha_t)
          ((iha.1 hxK_le hdK_le htxK).1 W).1 W
        rw [esubst_inst, esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons, inst_lift_cons]
        exact ((ihb.1 hb_K hB_K hmem).1 W').1
      · obtain ⟨u, hA_ty⟩ := W.toSubstCongr.ctx.validity ht ha_t
        have W' := InertLR.Adequate.cons_cdecl iha.2 hA_ty htxK hdK_le (W.toSubstCongr.congr ha_t)
          ((iha.1 hxK_le hdK_le htxK).1 W).1 W
        have hinner : (InertLR ht U Γ₀).DefEq (esubst σ (b.inst a)) (esubst σ (b.inst a)) (esubst σ (B.inst a)) m aB := by
          rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
          exact ((ihb.1 hb_K hB_K hmem).1 W').1
        obtain ⟨rl, dl⟩ := h_beta_red W
        exact ((InertLR ht U Γ₀).whr rl dl .rfl (der_right dl)).2 hinner
    | @eta Γ A B f hf ihf =>
      have hf_t := hf.weakenTheory hgrow
      refine ⟨fun {ρ n m a} hM hA_s hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_, ihf.2⟩
      have hMf := (InertLE.sound ht (Derives.eta hf_t) (hctx.levelScope ht) hfits).1.1 hM
      cases n with
      | zero =>
        rw [stripExpr_forallE] at hA_s
        have hbot : a = WShape.bot := InertLE.forallE_shape_cases0 hA_s
        subst hbot; exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
      | succ k =>
        rw [stripExpr_forallE] at hA_s
        rcases InertLE.forallE_shape_casesS hA_s hmem.isType with rfl | ⟨d, f_s, rfl, _⟩
        · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
        · rcases WShape.HasType.forallE_inv hmem with rfl | ⟨g, hnz, rfl, htm⟩
          · exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
          · have eta_red : ∀ {σ₀ : Subst} {x : Expr},
                InertLR.SubstWF ht U Γ₀ σ₀ σ₀ Γ ρ → Derives t U .safe Γ₀ x x (esubst σ₀ A) →
                InertWHRedS Γ₀ (.app (esubst σ₀ (.lam A (.app f.lift (.bvar 0)))) x) (.app (esubst σ₀ f) x) ∧
                Derives t U .safe Γ₀ (.app (esubst σ₀ (.lam A (.app f.lift (.bvar 0)))) x) (.app (esubst σ₀ f) x)
                  ((esubst σ₀.lift B).inst x) := by
              intro σ₀ x W₀ hx
              have hinst : (esubst σ₀.lift (.app f.lift (.bvar 0))).inst x = .app (esubst σ₀ f) x := by
                rw [esubst, lift_esubst, Expr.inst, Expr.inst_lift_self]
                simp [esubst, Subst.lift, Expr.inst, Expr.instVar, Expr.liftN_zero]
              refine ⟨by rw [esubst, ← hinst]; exact InertWHRedS.single .beta, ?_⟩
              have hbody : Derives t U .safe (.cdecl (esubst σ₀ A) :: Γ₀)
                  (.app (esubst σ₀ f).lift (.bvar 0)) (.app (esubst σ₀ f).lift (.bvar 0)) (esubst σ₀.lift B) := by
                have hf0 := InertDerives.subst_self ht hf_t W₀.toSubstCongr.left
                have hfw : Derives t U .safe (.cdecl (esubst σ₀ A) :: Γ₀) (esubst σ₀ f).lift (esubst σ₀ f).lift
                    (.forallE (esubst σ₀ A).lift ((esubst σ₀.lift B).liftN 1 1)) := by
                  simpa [esubst, Expr.lift, Expr.liftN] using hf0.weak ht.closed (.cdecl (esubst σ₀ A))
                have h0 : Derives t U .safe (.cdecl (esubst σ₀ A) :: Γ₀) (.bvar 0) (.bvar 0) (esubst σ₀ A).lift :=
                  .bvar .zeroC
                simpa [Expr.inst, inert_inst_liftN1_bvar0] using Derives.appDF hfw h0
              have hbody' : Derives t U .safe (.cdecl (esubst σ₀ A) :: Γ₀)
                  (esubst σ₀.lift (.app f.lift (.bvar 0))) (esubst σ₀.lift (.app f.lift (.bvar 0)))
                  (esubst σ₀.lift B) := by simpa [esubst, Subst.lift, lift_esubst] using hbody
              rw [esubst, ← hinst]; exact Derives.beta hbody' hx
            have hA_f := ihf.1 hMf (by rwa [stripExpr_forallE]) hmem
            refine ⟨fun {σ σ'} W => ⟨?_, (hA_f.1 W).1⟩, fun {σ} W => ?_⟩
            · obtain ⟨B₁, F₁, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, hLam⟩ := (hA_f.1 W).1
              have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
              injection e1 with eb1 ef1; subst eb1; subst ef1
              refine ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
              · intro x y p hp hxy hLR_xy
                obtain ⟨h1, h2⟩ := hLam.1 hp hxy hLR_xy
                have hB_xy := InertDerives.inst_congr_type hB₁ hxy hF₁
                obtain ⟨rl1, dl1⟩ := eta_red W.left (der_left hxy)
                obtain ⟨rl2, dl2⟩ := eta_red W.left (der_right hxy)
                obtain ⟨B₁', F₁', B₂', F₂', _, _, _, _, rA', rB', _, _, pB', pF', _, _, _, _, _, _⟩ :=
                  ihf.2 (by rwa [stripExpr_forallE]) hmem.isType W
                have ea1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := InertWHNF.forallE.whRedS rA'
                have ea2 : Expr.forallE (esubst σ' A) (esubst σ'.lift B) = Expr.forallE B₂' F₂' := InertWHNF.forallE.whRedS rB'
                injection ea1 with h1' h1f; injection ea2 with h2' h2f; subst h1'; subst h1f; subst h2'; subst h2f
                have hxy' := pB'.cast hxy
                obtain ⟨rr1, dr1⟩ := eta_red W.symm.left (der_left hxy')
                obtain ⟨rr2, dr2⟩ := eta_red W.symm.left (der_right hxy')
                have hB_x := (InertTypePath.supply_cdecl ht pF' (der_left hxy)).symm
                have hB_y := (InertTypePath.supply_cdecl ht pF' (der_right hxy)).symm
                exact ⟨((InertLR ht U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2 h1,
                       ((InertLR ht U Γ₀).whr rr1 (hB_x.cast dr1) rr2 (Derives.defeqDF hB_xy.symm (hB_y.cast dr2))).2 h2⟩
              · intro x p hp hx hLR_x
                obtain ⟨B₁', F₁', B₂', F₂', _, _, _, _, rA', rB', _, _, pB', pF', _, _, _, _, _, _⟩ :=
                  ihf.2 (by rwa [stripExpr_forallE]) hmem.isType W
                have ea1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁' F₁' := InertWHNF.forallE.whRedS rA'
                have ea2 : Expr.forallE (esubst σ' A) (esubst σ'.lift B) = Expr.forallE B₂' F₂' := InertWHNF.forallE.whRedS rB'
                injection ea1 with h1' h1f; injection ea2 with h2' h2f; subst h1'; subst h1f; subst h2'; subst h2f
                obtain ⟨rl, dl⟩ := eta_red W.left hx
                obtain ⟨rr, dr⟩ := eta_red W.symm.left (pB'.cast hx)
                have hB_x := (InertTypePath.supply_cdecl ht pF' hx).symm
                exact ((InertLR ht U Γ₀).whr rl dl rr (hB_x.cast dr)).2 (hLam.2 hp hx hLR_x)
            · obtain ⟨B₁, F₁, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, hLam⟩ := hA_f.2 W
              have e1 : Expr.forallE (esubst σ A) (esubst σ.lift B) = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS rA
              injection e1 with eb1 ef1; subst eb1; subst ef1
              refine ⟨esubst σ A, esubst σ.lift B, u₁, v₁, rA, pA, hB₁, hValB₁, hF₁, hPi₁, ?_, ?_⟩
              · intro x y p hp hxy hLR_xy
                obtain ⟨h1, h2⟩ := hLam.1 hp hxy hLR_xy
                have hB_xy := InertDerives.inst_congr_type hB₁ hxy hF₁
                obtain ⟨rl1, dl1⟩ := eta_red W (der_left hxy)
                obtain ⟨rl2, dl2⟩ := eta_red W (der_right hxy)
                exact ⟨((InertLR ht U Γ₀).whr rl1 dl1 rl2 (Derives.defeqDF hB_xy.symm dl2)).2 h1, h2⟩
              · intro x p hp hx hLR_x
                obtain ⟨rl, dl⟩ := eta_red W hx
                exact ((InertLR ht U Γ₀).whr rl dl .rfl (der_right dl)).2 (hLam.2 hp hx hLR_x)
    | @proofIrrel Γ P p q hP hp _ _ ihp _ =>
      have hP_t := hP.weakenTheory hgrow
      have hp_t := hp.weakenTheory hgrow
      refine ⟨fun {ρ n m a} hM _ hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_, ihp.2⟩
      obtain ⟨m', a', hmm', _, haP, htm'⟩ := (InertLE.sound ht hp_t (hctx.levelScope ht) hfits).2 hM
      obtain ⟨a'', s, haa'', _, hs0, hta''⟩ := (InertLE.sound ht hP_t (hctx.levelScope ht) hfits).2 haP
      rw [stripExpr_sort] at hs0
      have ha''_prop : a''.HasType (TShape.sort false) := by
        have hle := InertLE.sort_le hs0; rw [vlevelNonZero_zero] at hle
        exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta''
      have hm'_a'' : m'.HasType a'' := TShape.HasType.mono_r haa'' ha''_prop.toType htm'
      have hm_bot : m = WShape.bot := TShape.le_bot.1 (TShape.le_trans hmm' (ha''_prop.proofIrrel hm'_a''))
      subst hm_bot; exact InertLR.Adequate.bot hmem.isType
    | delta hit _ hval =>
      have hnone := ht.no_delta ((belowTheory_visible_lookup_iff ht.revision rank r).1 hit).2
      rw [hval] at hnone; cases hnone
    | extra law => exact (ht.no_equations _ (hgrow.laws law)).elim
    | @letDF Γ A A' u v v' b b' B hA hv hb ihA ihv ihb =>
      have hA_t := hA.weakenTheory hgrow
      have hv_t := hv.weakenTheory hgrow
      have hb_t := hb.weakenTheory hgrow
      have hTyA : InertLR.AdequateTy ht U Γ₀ Γ A := InertLR.adequateTy_of_sort hA_t ihA.1
      have mkW_v : ∀ {ρ σ σ'}, InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ →
          InertLR.SubstWF ht U Γ₀ (σ.cons (esubst σ v)) (σ'.cons (esubst σ' v)) (.ldecl A v :: Γ) ρ :=
        fun W => InertLR.Adequate.cons_ldecl hTyA (der_left hA_t) (der_left hv_t)
          (InertDerives.subst_self ht (der_left hv_t) W.toSubstCongr.left)
          (InertDerives.subst_self ht (der_left hv_t) W.toSubstCongr.right)
          (fun hm ha hmem =>
            ⟨((ihv.1 hm ha hmem).1 W).1, ((ihv.1 hm ha hmem).1 W.left).1, ((ihv.1 hm ha hmem).1 W).1⟩) W
      have mkW_v' : ∀ {ρ σ σ'}, InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ →
          InertLR.SubstWF ht U Γ₀ (σ.cons (esubst σ v')) (σ'.cons (esubst σ' v')) (.ldecl A v :: Γ) ρ :=
        fun W => InertLR.Adequate.cons_ldecl hTyA (der_left hA_t) (der_left hv_t)
          (InertDerives.subst_self ht hv_t.symm W.toSubstCongr.left)
          (InertDerives.subst_self ht hv_t.symm W.toSubstCongr.right)
          (fun hm ha hmem =>
            ⟨((ihv.1 hm ha hmem).1 W).2, (InertLR ht U Γ₀).symm ((ihv.1 hm ha hmem).2 W.left),
             ((ihv.1 hm ha hmem).1 W).1⟩) W
      have mkW_vv' : ∀ {ρ σ}, InertLR.SubstWF ht U Γ₀ σ σ Γ ρ →
          InertLR.SubstWF ht U Γ₀ (σ.cons (esubst σ v)) (σ.cons (esubst σ v')) (.ldecl A v :: Γ) ρ :=
        fun W => InertLR.Adequate.cons_ldecl hTyA (der_left hA_t) (der_left hv_t)
          (InertDerives.subst_self ht (der_left hv_t) W.toSubstCongr.left)
          (InertDerives.subst_self ht hv_t.symm W.toSubstCongr.left)
          (fun hm ha hmem =>
            ⟨(ihv.1 hm ha hmem).2 W, ((ihv.1 hm ha hmem).1 W).1, ((ihv.1 hm ha hmem).1 W).1⟩) W
      have hTyBv : InertLR.AdequateTy ht U Γ₀ Γ (B.inst v) := by
        intro ρ n a ha hta σ σ' W
        rw [← stripExpr_inst_ldecl Γ A v B] at ha
        rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
        exact ihb.2 ha hta (mkW_v W)
      refine ⟨fun {ρ n m a} hM hA_s hmem => ?_, hTyBv⟩
      rw [stripExpr_letE] at hM; rw [← stripExpr_inst_ldecl Γ A v B] at hA_s
      have zeta_l : ∀ {σ₀ : Subst}, InertLR.SubstWF ht U Γ₀ σ₀ σ₀ Γ ρ →
          InertWHRedS Γ₀ (esubst σ₀ (.letE A v b)) (esubst (σ₀.cons (esubst σ₀ v)) b) ∧
          Derives t U .safe Γ₀ (esubst σ₀ (.letE A v b)) (esubst (σ₀.cons (esubst σ₀ v)) b) (esubst σ₀ (B.inst v)) := by
        intro σ₀ W₀
        refine ⟨by rw [esubst, ← inst_lift_cons]; exact InertWHRedS.single .zeta, ?_⟩
        rw [esubst, ← inst_lift_cons, esubst_inst]
        exact Derives.zeta (InertDerives.subst_self ht (der_left hv_t) W₀.toSubstCongr.left)
          (InertDerives.subst_self ht (der_left hb_t) (W₀.toSubstCongr.left.lift_ldecl ht.closed))
      have zeta_r : ∀ {σ₀ : Subst}, InertLR.SubstWF ht U Γ₀ σ₀ σ₀ Γ ρ →
          InertWHRedS Γ₀ (esubst σ₀ (.letE A' v' b')) (esubst (σ₀.cons (esubst σ₀ v')) b') ∧
          Derives t U .safe Γ₀ (esubst σ₀ (.letE A' v' b')) (esubst (σ₀.cons (esubst σ₀ v')) b')
            (esubst (σ₀.cons (esubst σ₀ v')) B) := by
        intro σ₀ W₀
        refine ⟨by rw [esubst, ← inst_lift_cons]; exact InertWHRedS.single .zeta, ?_⟩
        have hAA' := InertDerives.subst_self ht hA_t W₀.toSubstCongr.left
        have hvv' := InertDerives.subst_self ht hv_t W₀.toSubstCongr.left
        have hb' := InertDerives.change_ldecl ht hAA' hvv'
          (InertDerives.subst_self ht (der_right hb_t) (W₀.toSubstCongr.left.lift_ldecl ht.closed))
        rw [esubst, ← inst_lift_cons, ← inst_lift_cons]
        exact Derives.zeta (Derives.defeqDF hAA' (der_right hvv')) hb'
      refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
      · obtain ⟨rl, dl⟩ := zeta_l W.left
        obtain ⟨rr, dr⟩ := zeta_l W.symm.left
        have hB_eq : TypePath t U .safe Γ₀ (esubst σ' (B.inst v)) (esubst σ (B.inst v)) := by
          obtain ⟨w, hB_ty⟩ := (InertCtx.ldecl W.toSubstCongr.ctx (der_left hA_t) (der_left hv_t)).validity ht hb_t
          rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
          exact (TypePath.one ((mkW_v W).toSubstCongr.congr hB_ty)).symm
        exact ((InertLR ht U Γ₀).whr rl dl rr (hB_eq.cast dr)).2
          (by rw [esubst_inst, inst_lift_cons]; exact ((ihb.1 hM hA_s hmem).1 (mkW_v W)).1)
      · obtain ⟨rl, dl⟩ := zeta_r W.left
        obtain ⟨rr, dr⟩ := zeta_r W.symm.left
        have hB_l : TypePath t U .safe Γ₀ (esubst (σ.cons (esubst σ v')) B) (esubst σ (B.inst v)) := by
          obtain ⟨w, hB_ty⟩ := (InertCtx.ldecl W.toSubstCongr.ctx (der_left hA_t) (der_left hv_t)).validity ht hb_t
          rw [esubst_inst, inst_lift_cons]
          exact (TypePath.one ((mkW_vv' W.left).toSubstCongr.congr hB_ty)).symm
        have hB_r : TypePath t U .safe Γ₀ (esubst (σ'.cons (esubst σ' v')) B) (esubst σ (B.inst v)) := by
          obtain ⟨w, hB_ty⟩ := (InertCtx.ldecl W.toSubstCongr.ctx (der_left hA_t) (der_left hv_t)).validity ht hb_t
          rw [esubst_inst, inst_lift_cons]
          exact (TypePath.one ((mkW_v' W).toSubstCongr.congr hB_ty)).symm.trans
            (TypePath.one ((mkW_vv' W.left).toSubstCongr.congr hB_ty)).symm
        have hTy_v'v : (InertLR ht U Γ₀).TyDefEq (esubst (σ.cons (esubst σ v')) B) (esubst σ (B.inst v)) a := by
          rw [esubst_inst, inst_lift_cons]
          exact (InertLR ht U Γ₀).symm_ty (ihb.2 hA_s hmem.isType (mkW_vv' W.left))
        exact ((InertLR ht U Γ₀).whr rl (hB_l.cast dl) rr (hB_r.cast dr)).2
          ((InertLR ht U Γ₀).conv hTy_v'v ((ihb.1 hM hA_s hmem).1 (mkW_v' W)).2)
      · obtain ⟨rl, dl⟩ := zeta_l W
        obtain ⟨rr, dr⟩ := zeta_r W
        have hB_r : TypePath t U .safe Γ₀ (esubst (σ.cons (esubst σ v')) B) (esubst σ (B.inst v)) := by
          obtain ⟨w, hB_ty⟩ := (InertCtx.ldecl W.toSubstCongr.ctx (der_left hA_t) (der_left hv_t)).validity ht hb_t
          rw [esubst_inst, inst_lift_cons]
          exact (TypePath.one ((mkW_vv' W).toSubstCongr.congr hB_ty)).symm
        exact ((InertLR ht U Γ₀).whr rl dl rr (hB_r.cast dr)).2
          ((InertLR ht U Γ₀).trans
            (by rw [esubst_inst, inst_lift_cons]; exact (ihb.1 hM hA_s hmem).2 (mkW_v W))
            (by rw [esubst_inst, inst_lift_cons]; exact ((ihb.1 hM hA_s hmem).1 (mkW_vv' W)).2))
    | @zeta Γ A v b B hv hb ihv ihb =>
      have hv_t := hv.weakenTheory hgrow
      have hb_t := hb.weakenTheory hgrow
      have mkW_v : ∀ {ρ σ σ'}, InertLR.SubstWF ht U Γ₀ σ σ' Γ ρ →
          InertLR.SubstWF ht U Γ₀ (σ.cons (esubst σ v)) (σ'.cons (esubst σ' v)) (.ldecl A v :: Γ) ρ := by
        intro ρ σ σ' W
        obtain ⟨u, hA_ty⟩ := W.toSubstCongr.ctx.validity ht hv_t
        exact InertLR.Adequate.cons_ldecl ihv.2 hA_ty hv_t
          (InertDerives.subst_self ht hv_t W.toSubstCongr.left)
          (InertDerives.subst_self ht hv_t W.toSubstCongr.right)
          (fun hm ha hmem =>
            ⟨((ihv.1 hm ha hmem).1 W).1, ((ihv.1 hm ha hmem).1 W.left).1, ((ihv.1 hm ha hmem).1 W).1⟩) W
      have hTyBv : InertLR.AdequateTy ht U Γ₀ Γ (B.inst v) := by
        intro ρ n a ha hta σ σ' W
        rw [← stripExpr_inst_ldecl Γ A v B] at ha
        rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
        exact ihb.2 ha hta (mkW_v W)
      refine ⟨fun {ρ n m a} hM hA_s hmem => ?_, hTyBv⟩
      rw [stripExpr_letE] at hM; rw [← stripExpr_inst_ldecl Γ A v B] at hA_s
      have zeta_red : ∀ {σ₀ : Subst}, InertLR.SubstWF ht U Γ₀ σ₀ σ₀ Γ ρ →
          InertWHRedS Γ₀ (esubst σ₀ (.letE A v b)) (esubst σ₀ (b.inst v)) ∧
          Derives t U .safe Γ₀ (esubst σ₀ (.letE A v b)) (esubst σ₀ (b.inst v)) (esubst σ₀ (B.inst v)) := by
        intro σ₀ W₀
        refine ⟨by rw [esubst, esubst_inst]; exact InertWHRedS.single .zeta, ?_⟩
        simpa [esubst, esubst_inst] using InertDerives.subst_self ht (Derives.zeta hv_t hb_t) W₀.toSubstCongr.left
      refine ⟨fun {σ σ'} W => ⟨?_, ?_⟩, fun {σ} W => ?_⟩
      · obtain ⟨rl, dl⟩ := zeta_red W.left
        obtain ⟨rr, dr⟩ := zeta_red W.symm.left
        have hB_eq : TypePath t U .safe Γ₀ (esubst σ' (B.inst v)) (esubst σ (B.inst v)) := by
          obtain ⟨u, hA_ty⟩ := W.toSubstCongr.ctx.validity ht hv_t
          obtain ⟨w, hB_ty⟩ := (InertCtx.ldecl W.toSubstCongr.ctx hA_ty hv_t).validity ht hb_t
          rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
          exact (TypePath.one ((mkW_v W).toSubstCongr.congr hB_ty)).symm
        exact ((InertLR ht U Γ₀).whr rl dl rr (hB_eq.cast dr)).2
          (by rw [esubst_inst, esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons, inst_lift_cons]
              exact ((ihb.1 hM hA_s hmem).1 (mkW_v W)).1)
      · rw [esubst_inst, esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons, inst_lift_cons]
        exact ((ihb.1 hM hA_s hmem).1 (mkW_v W)).1
      · obtain ⟨rl, dl⟩ := zeta_red W
        exact ((InertLR ht U Γ₀).whr rl dl .rfl (der_right dl)).2
          (by rw [esubst_inst, esubst_inst, inst_lift_cons, inst_lift_cons]
              exact ((ihb.1 hM hA_s hmem).1 (mkW_v W)).1)
    | natLitDF =>
      refine ⟨fun {ρ n m a} hM _ hmem => ?_, by
        intro _ n a hA _ _ _ _
        rw [stripExpr_const] at hA
        have ha_bot : a = WShape.bot := TShape.le_bot.1 (InertLE.const_le hA)
        subst ha_bot; cases n <;> trivial⟩
      rw [stripExpr_natLit] at hM
      have hm_bot : m = WShape.bot := TShape.le_bot.1 (InertLE.natToPeano_le _ hM)
      subst hm_bot; exact InertLR.Adequate.bot hmem.isType
    | strLitDF rev =>
      change t.revision = .v436 at rev
      rw [ht.revision] at rev; cases rev
    | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfield _ _ _ _ _ ihField =>
      refine ⟨fun {ρ n m a} hM _ hmem => ?_,
        InertLR.adequateTy_of_sort (hfield.weakenTheory hgrow) ihField.1⟩
      rw [stripExpr_proj] at hM
      have hm_bot : m = WShape.bot := TShape.le_bot.1 (InertLE.proj_le hM)
      subst hm_bot; exact InertLR.Adequate.bot hmem.isType
    | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihVal =>
      refine ⟨fun {ρ n m a} hM _ hmem => ?_, ihVal.2⟩
      rw [stripExpr_proj] at hM
      have hm_bot : m = WShape.bot := TShape.le_bot.1 (InertLE.proj_le hM)
      subst hm_bot; exact InertLR.Adequate.bot hmem.isType
    | structEta _ _ _ _ _ _ hObj _ ihObj _ =>
      have hObj_t := hObj.weakenTheory hgrow
      refine ⟨fun {ρ n m a} hM _ hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_, ihObj.2⟩
      obtain ⟨m', a', hmm', _, ha, htm'⟩ := (InertLE.sound ht hObj_t (hctx.levelScope ht) hfits).2 hM
      rw [stripExpr_appN, stripExpr_const] at ha
      have hm_bot : m = WShape.bot :=
        TShape.le_bot.1 (TShape.le_trans hmm' (htm'.bot_r (InertLE.appN_const_le ha)))
      subst hm_bot; exact InertLR.Adequate.bot hmem.isType
    | @unique Γ A x y _ hx _ hg ihx _ _ =>
      have hx_t := hx.weakenTheory hgrow
      have hg_t := hg.weakenTheory hgrow
      refine ⟨fun {ρ n m a} hM _ hmem => InertLR.Adequate.fits_ctx fun hfits hctx => ?_, ihx.2⟩
      have hΓ := hctx.levelScope ht
      have hA_wf : A.LevelWF U := ((hx_t.forget (fun _ => ht.closed)).levelScope hΓ).2.2
      have hΓ2 : ∀ d ∈ GenericPair.context Γ A, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨levelWF_liftN hA_wf, List.forall_mem_cons.mpr ⟨hA_wf, hΓ⟩⟩
      obtain ⟨m', a', hmm', _, haA, htm'⟩ := (InertLE.sound ht hx_t hΓ hfits).2 hM
      have W1 : InertFits (.cdecl A :: Γ) (ρ.push m') := hfits.cdecl haA htm'
      have haA1 : InertLE (ρ.push m') a' (stripExpr (.cdecl A :: Γ) A.lift) := by
        rw [stripExpr_lift_cdecl]; exact haA.weak
      have W2 : InertFits (GenericPair.context Γ A) ((ρ.push m').push TShape.bot) :=
        W1.cdecl haA1 (TShape.HasType.bot_iff.2 htm'.isType)
      have hb1 : InertLE ((ρ.push m').push TShape.bot) m'
          (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
        dsimp only [GenericPair.context]
        rw [stripExpr_bvar_succ_cdecl, stripExpr_bvar_zero_cdecl]
        exact .bvar (TShape.le_refl m')
      have hb0 := (InertLE.sound ht hg_t hΓ2 W2).1.1 hb1
      dsimp only [GenericPair.context] at hb0
      rw [stripExpr_bvar_zero_cdecl] at hb0
      have hm_bot : m = WShape.bot := TShape.le_bot.1 (TShape.le_trans hmm' (InertLE.bvar_iff.1 hb0))
      subst hm_bot; exact InertLR.Adequate.bot hmem.isType

/-- Full adequacy theorem for every `PropStructTheory t`. -/
theorem InertLR.adequacy {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ₀ Γ : List LocalDecl}
    {M N A : Expr} (h : Derives t U .safe Γ M N A) : InertLR.DerAdequate ht U Γ₀ Γ M N A := by
  obtain ⟨rank, bound, hbound, hrank, _⟩ := ht.ranked
  exact InertLR.adequacy_below ht hrank bound (h.weakenTheory (ht.grows_below_bound hbound))

private def inertShiftSub (k : Nat) : Subst := fun i => .bvar (i + k)

private theorem inertShiftSub_zero : inertShiftSub 0 = Subst.id := by
  funext i; simp [inertShiftSub, Subst.id]

private theorem inertShiftSub_cons (k : Nat) :
    (inertShiftSub (k + 1)).cons (.bvar k) = inertShiftSub k := by
  funext i; cases i with
  | zero => simp [Subst.cons, inertShiftSub]
  | succ j => simp [Subst.cons, inertShiftSub]; omega

private theorem esubst_inertShiftSub (k : Nat) (e : Expr) :
    esubst (inertShiftSub k) e = e.liftN k := by
  rw [liftN_eq_esubst, Subst.liftAt_zero]
  apply esubst_congr; intro i; simp [inertShiftSub, Subst.shift]

private theorem inert_localTyLookup_append_cdecl (Δ Γ : List LocalDecl) (A : Expr) :
    LocalTyLookup (Δ ++ (.cdecl A :: Γ)) Δ.length (A.liftN (Δ.length + 1)) := by
  induction Δ with
  | nil => exact .zeroC
  | cons d Δ' ih =>
    simpa [Expr.lift, Expr.liftN_liftN_merge _ (Δ'.length + 1) 1 0 0 (Nat.zero_le _) (Nat.zero_le _)]
      using LocalTyLookup.succ (d := d) ih

private theorem inert_localValLookup_append_ldecl (Δ Γ : List LocalDecl) (A v : Expr) :
    LocalValLookup (Δ ++ (.ldecl A v :: Γ)) Δ.length (v.liftN (Δ.length + 1)) (A.liftN (Δ.length + 1)) := by
  induction Δ with
  | nil => exact .zero
  | cons d Δ' ih =>
    simpa [Expr.lift, Expr.liftN_liftN_merge _ (Δ'.length + 1) 1 0 0 (Nat.zero_le _) (Nat.zero_le _)]
      using LocalValLookup.succ (d := d) ih

private theorem InertLR.SubstWF.shift {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    ∀ (Δ : List LocalDecl),
      InertLR.SubstWF ht U (Δ ++ Γ) (inertShiftSub Δ.length) (inertShiftSub Δ.length) Γ Valuation.nil := by
  induction hctx with
  | nil => intro Δ; exact .nil (inertShiftSub Δ.length)
  | @cdecl Γ A u _ hA ih =>
    intro Δ
    have hlen : (Δ ++ [LocalDecl.cdecl A]).length = Δ.length + 1 := by simp
    have happ : (Δ ++ [LocalDecl.cdecl A]) ++ Γ = Δ ++ (.cdecl A :: Γ) := by simp
    have Wtail : InertLR.SubstWF ht U (Δ ++ (.cdecl A :: Γ))
        (inertShiftSub (Δ.length + 1)) (inertShiftSub (Δ.length + 1)) Γ Valuation.nil := by
      have h := ih (Δ ++ [LocalDecl.cdecl A]); rwa [hlen, happ] at h
    have hTyA : InertLR.AdequateTy ht U (Δ ++ (.cdecl A :: Γ)) Γ A :=
      InertLR.adequateTy_of_sort hA (InertLR.adequacy ht hA).1
    have hvar : Derives t U .safe (Δ ++ (.cdecl A :: Γ)) (.bvar Δ.length) (.bvar Δ.length)
        (esubst (inertShiftSub (Δ.length + 1)) A) := by
      rw [esubst_inertShiftSub]; exact Derives.bvar (inert_localTyLookup_append_cdecl Δ Γ A)
    have hpush : Valuation.nil.push (WShape.bot (n := 0)).T = Valuation.nil := by
      funext i; cases i <;> rfl
    have W' := InertLR.Adequate.cons_cdecl hTyA hA
      (WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0)))
      (.bot (TShape.le_refl _)) hvar ((InertLR ht U (Δ ++ (.cdecl A :: Γ))).bot WShape.HasType.bot_sort) Wtail
    rwa [inertShiftSub_cons, hpush] at W'
  | @ldecl Γ A v u _ hA hv ih =>
    intro Δ
    have hlen : (Δ ++ [LocalDecl.ldecl A v]).length = Δ.length + 1 := by simp
    have happ : (Δ ++ [LocalDecl.ldecl A v]) ++ Γ = Δ ++ (.ldecl A v :: Γ) := by simp
    have Wtail : InertLR.SubstWF ht U (Δ ++ (.ldecl A v :: Γ))
        (inertShiftSub (Δ.length + 1)) (inertShiftSub (Δ.length + 1)) Γ Valuation.nil := by
      have h := ih (Δ ++ [LocalDecl.ldecl A v]); rwa [hlen, happ] at h
    have hTyA : InertLR.AdequateTy ht U (Δ ++ (.ldecl A v :: Γ)) Γ A :=
      InertLR.adequateTy_of_sort hA (InertLR.adequacy ht hA).1
    have hval : LocalValLookup (Δ ++ (.ldecl A v :: Γ)) Δ.length
        (esubst (inertShiftSub (Δ.length + 1)) v) (esubst (inertShiftSub (Δ.length + 1)) A) := by
      rw [esubst_inertShiftSub, esubst_inertShiftSub]
      exact inert_localValLookup_append_ldecl Δ Γ A v
    have hder := Derives.bvarZeta (t := t) (U := U) (safety := .safe) hval
    have hred := InertWHRedS.single (.bvarZeta hval)
    have W' := InertLR.Adequate.cons_ldecl hTyA hA hv hder hder (fun hm ha hmem => by
      have hvv := ((InertLR.adequacy ht hv).1 hm ha hmem).2 Wtail
      exact ⟨((InertLR ht U _).whr hred hder hred hder).2 hvv,
             ((InertLR ht U _).whr hred hder .rfl (der_right hder)).2 hvv,
             hvv⟩) Wtail
    rwa [inertShiftSub_cons] at W'

theorem InertLR.SubstWF.id {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    (hctx : InertCtx t U Γ) :
    InertLR.SubstWF ht U Γ Subst.id Subst.id Γ Valuation.nil := by
  have h := InertLR.SubstWF.shift ht hctx []
  simpa [inertShiftSub_zero] using h

/-! ## 5. Pure-`Spec` conversion inversion for every `PropStructTheory t` and `InertTheory t` -/

inductive InertPathNE (t : Theory) (U : Nat) (Γ : List LocalDecl) : Expr → Expr → Prop where
  | one {A B : Expr} {u : VLevel} : Derives t U .safe Γ A B (.sort u) → InertPathNE t U Γ A B
  | trans {A B C : Expr} : InertPathNE t U Γ A B → InertPathNE t U Γ B C → InertPathNE t U Γ A C

theorem InertPath.cases_eq_or_ne {t : Theory} {U : Nat} {Γ : List LocalDecl} {A B : Expr}
    (p : TypePath t U .safe Γ A B) : A = B ∨ InertPathNE t U Γ A B := by
  induction p with
  | same => exact Or.inl rfl
  | next _ h ih =>
    rcases ih with rfl | h1
    · exact Or.inr (.one h)
    · exact Or.inr (.trans h1 (.one h))

theorem InertPathNE.interp_iff {t : Theory} (ht : PropStructTheory t) {U : Nat} {Γ : List LocalDecl}
    {ρ : Valuation} {A B : Expr} (hctx : InertCtx t U Γ) (hfits : InertFits Γ ρ)
    (p : InertPathNE t U Γ A B) :
    ∀ {a : TShape}, InertLE ρ a (stripExpr Γ A) ↔ InertLE ρ a (stripExpr Γ B) := by
  induction p with
  | one h => exact (InertLE.sound ht h (hctx.levelScope ht) hfits).1
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem InertPathNE.tyDefEq {t : Theory} (ht : PropStructTheory t) {U n : Nat} {Γ : List LocalDecl}
    {A B : Expr} {a : WShape n} (hctx : InertCtx t U Γ) (p : InertPathNE t U Γ A B)
    (hA : InertLE Valuation.nil a.T (stripExpr Γ A)) (hta : a.HasType WShape.type) :
    (InertLR ht U Γ).TyDefEq A B a := by
  induction p with
  | one h =>
    have hty := InertLR.tyDefEq_of_sort_lr h (InertLR.adequacy ht h).1 hA hta (InertLR.SubstWF.id ht hctx)
    simpa [esubst_id] using hty
  | trans p₁ _ ih₁ ih₂ =>
    exact (InertLR ht U Γ).trans_ty (ih₁ hA) (ih₂ ((p₁.interp_iff ht hctx (hctx.fits ht)).1 hA))

/-- Sort inversion for every `PropStructTheory t`. -/
public theorem propStruct_sort_inv {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ : List LocalDecl} {l m : VLevel} (hctx : InertCtx t U Γ)
    (p : TypePath t U .safe Γ (.sort l) (.sort m)) :
    l ≈ m := by
  rcases InertPath.cases_eq_or_ne p with h | hne
  · injection h with hlm; subst hlm; rfl
  · have hty : (InertLR ht U Γ).TyDefEq (.sort l) (.sort m) (WShape.sort (n := 0) (vlevelNonZero l)) :=
      hne.tyDefEq ht hctx (.sort (TShape.le_refl _)) WShape.HasType.sort_type
    obtain ⟨l₁, l₂, r1, r2, _, _, hle⟩ := hty
    have e1 : Expr.sort l = Expr.sort l₁ := InertWHNF.sort.whRedS r1
    have e2 : Expr.sort m = Expr.sort l₂ := InertWHNF.sort.whRedS r2
    injection e1 with h1; injection e2 with h2; subst h1; subst h2; exact hle

/-- Product inversion for every `PropStructTheory t`. -/
public theorem propStruct_forallE_inv {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ : List LocalDecl} {A B C D : Expr} (hctx : InertCtx t U Γ)
    (p : TypePath t U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath t U .safe Γ A C ∧ TypePath t U .safe (.cdecl A :: Γ) B D := by
  rcases InertPath.cases_eq_or_ne p with h | hne
  · injection h with h1 h2; subst h1; subst h2; exact ⟨.same, .same⟩
  · let a0 : WShape 1 := WShape.forallE (WShape.bot (n := 0)) (WShapeFun.bot (n := 0))
    have hdom : WShape.HasDom (WShapeFun.bot (n := 0)) (WShape.bot (n := 0)) := fun x y hmem => by
      cases hmem with
      | head => exact ⟨Shape.bot, Shape.bot, .head _, Shape.le_refl _, Shape.le_refl _,
          WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0))⟩
      | tail _ h => cases h
    have ha0_le : InertLE Valuation.nil a0.T (stripExpr Γ (.forallE A B)) := by
      rw [stripExpr_forallE]
      refine .forallE (.bot (TShape.le_refl _)) (.bot (TShape.le_refl _)) hdom (fun _ _ => ?_) (TShape.le_refl _)
      exact .bot (TShape.le_bot.2 rfl)
    have ha0_ty : a0.HasType WShape.type :=
      WShape.HasType.forallE_sort.2 (WShape.HasTypePi.of_forall hdom fun _ _ => WShape.HasType.bot_sort)
    have hty : (InertLR ht U Γ).TyDefEq (.forallE A B) (.forallE C D) a0 :=
      hne.tyDefEq ht hctx ha0_le ha0_ty
    obtain ⟨B₁, F₁, B₂, F₂, _, _, _, _, r1, r2, _, _, pB, pF, _, _, _, _, _, _⟩ := hty
    have e1 : Expr.forallE A B = Expr.forallE B₁ F₁ := InertWHNF.forallE.whRedS r1
    have e2 : Expr.forallE C D = Expr.forallE B₂ F₂ := InertWHNF.forallE.whRedS r2
    injection e1 with hb1 hf1; injection e2 with hb2 hf2
    subst hb1; subst hf1; subst hb2; subst hf2
    exact ⟨pB, pF⟩

/-- Disjointness of sorts and products for every `PropStructTheory t`. -/
public theorem propStruct_sort_forallE_false {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ : List LocalDecl} {l : VLevel} {A B : Expr} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) (.forallE A B) := by
  intro p
  rcases InertPath.cases_eq_or_ne p with h | hne
  · cases h
  · have hty : (InertLR ht U Γ).TyDefEq (.sort l) (.forallE A B) (WShape.sort (n := 0) (vlevelNonZero l)) :=
      hne.tyDefEq ht hctx (.sort (TShape.le_refl _)) WShape.HasType.sort_type
    obtain ⟨_, _, _, r2, _, _, _⟩ := hty
    have h := InertWHNF.forallE.whRedS r2
    cases h

/-- Disjointness of products and constant-headed applications for every `PropStructTheory t`. -/
public theorem propStruct_forallE_appN_const_false {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ : List LocalDecl} {A B : Expr} {tn : Name} {ls : List VLevel} {xs : List Expr}
    (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.forallE A B) ((Expr.const tn ls).appN xs) := by
  intro p
  rcases InertPath.cases_eq_or_ne p with h | hne
  · have hne_app : ∀ (f : Expr) (ys : List Expr), (∀ A' B', f ≠ .forallE A' B') →
        ∀ A' B', f.appN ys ≠ .forallE A' B' := by
      intro f ys
      induction ys generalizing f with
      | nil => exact fun hf A' B' => hf A' B'
      | cons y ys ih => exact fun _ => ih (.app f y) (fun _ _ h => by cases h)
    exact hne_app (.const tn ls) xs (fun _ _ h => by cases h) A B h.symm
  · let a0 : WShape 1 := WShape.forallE (WShape.bot (n := 0)) (WShapeFun.bot (n := 0))
    have hdom : WShape.HasDom (WShapeFun.bot (n := 0)) (WShape.bot (n := 0)) := fun x y hmem => by
      cases hmem with
      | head => exact ⟨Shape.bot, Shape.bot, .head _, Shape.le_refl _, Shape.le_refl _,
          WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0))⟩
      | tail _ h => cases h
    have ha0_le : InertLE Valuation.nil a0.T (stripExpr Γ (.forallE A B)) := by
      rw [stripExpr_forallE]
      refine .forallE (.bot (TShape.le_refl _)) (.bot (TShape.le_refl _)) hdom (fun _ _ => ?_) (TShape.le_refl _)
      exact .bot (TShape.le_bot.2 rfl)
    have hconst_le : InertLE Valuation.nil a0.T (stripExpr Γ ((Expr.const tn ls).appN xs)) :=
      (hne.interp_iff ht hctx (hctx.fits ht)).1 ha0_le
    rw [stripExpr_appN, stripExpr_const] at hconst_le
    have hbot : a0 = WShape.bot := TShape.le_bot.1 (InertLE.appN_const_le hconst_le)
    have hval := congrArg Subtype.val hbot
    cases hval

/-- Disjointness of sorts and constant-headed applications for every `PropStructTheory t`. -/
public theorem propStruct_sort_appN_const_false {t : Theory} (ht : PropStructTheory t) {U : Nat}
    {Γ : List LocalDecl} {l : VLevel} {tn : Name} {ls : List VLevel} {xs : List Expr}
    (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) ((Expr.const tn ls).appN xs) := by
  intro p
  rcases InertPath.cases_eq_or_ne p with h | hne
  · have hne_app : ∀ (f : Expr) (ys : List Expr), (∀ l', f ≠ .sort l') →
        ∀ l', f.appN ys ≠ .sort l' := by
      intro f ys
      induction ys generalizing f with
      | nil => exact fun hf l' => hf l'
      | cons y ys ih => exact fun _ => ih (.app f y) (fun _ h => by cases h)
    exact hne_app (.const tn ls) xs (fun _ h => by cases h) l h.symm
  · let a0 : WShape 0 := WShape.sort (n := 0) (vlevelNonZero l)
    have ha0_le : InertLE Valuation.nil a0.T (stripExpr Γ (.sort l)) := by
      rw [stripExpr_sort]; exact .sort (TShape.le_refl _)
    have hconst_le : InertLE Valuation.nil a0.T (stripExpr Γ ((Expr.const tn ls).appN xs)) :=
      (hne.interp_iff ht hctx (hctx.fits ht)).1 ha0_le
    rw [stripExpr_appN, stripExpr_const] at hconst_le
    have hbot : a0 = WShape.bot := TShape.le_bot.1 (InertLE.appN_const_le hconst_le)
    have hval := congrArg Subtype.val hbot
    cases hval

/-- Sort inversion for every `InertTheory t`. -/
public theorem inert_sort_inv {t : Theory} (ht : InertTheory t) {U : Nat} {Γ : List LocalDecl}
    {l m : VLevel} (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.sort l) (.sort m)) :
    l ≈ m :=
  propStruct_sort_inv ht.toPropStruct hctx p

/-- Product inversion for every `InertTheory t`. -/
public theorem inert_forallE_inv {t : Theory} (ht : InertTheory t) {U : Nat} {Γ : List LocalDecl}
    {A B C D : Expr} (hctx : InertCtx t U Γ)
    (p : TypePath t U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath t U .safe Γ A C ∧ TypePath t U .safe (.cdecl A :: Γ) B D :=
  propStruct_forallE_inv ht.toPropStruct hctx p

/-- Disjointness of sorts and products for every `InertTheory t`. -/
public theorem inert_sort_forallE_false {t : Theory} (ht : InertTheory t) {U : Nat}
    {Γ : List LocalDecl} {l : VLevel} {A B : Expr} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) (.forallE A B) :=
  propStruct_sort_forallE_false ht.toPropStruct hctx

/-- Disjointness of products and constant-headed applications for every `InertTheory t`. -/
public theorem inert_forallE_appN_const_false {t : Theory} (ht : InertTheory t) {U : Nat}
    {Γ : List LocalDecl} {A B : Expr} {tn : Name} {ls : List VLevel} {xs : List Expr}
    (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.forallE A B) ((Expr.const tn ls).appN xs) :=
  propStruct_forallE_appN_const_false ht.toPropStruct hctx

/-- Disjointness of sorts and constant-headed applications for every `InertTheory t`. -/
public theorem inert_sort_appN_const_false {t : Theory} (ht : InertTheory t) {U : Nat}
    {Γ : List LocalDecl} {l : VLevel} {tn : Name} {ls : List VLevel} {xs : List Expr}
    (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) ((Expr.const tn ls).appN xs) :=
  propStruct_sort_appN_const_false ht.toPropStruct hctx

end Mettapedia.Languages.Lean.Spec.InertShapeInversion
