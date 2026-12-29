module

public import Mettapedia.Languages.Lean.Spec.EqualityIndexed
public import Mettapedia.Languages.Lean.Spec.EqualityHeads
public import Mettapedia.Languages.Lean.Spec.PropStructInversion
public import Mettapedia.Languages.Lean.Spec.QuotEqualityModel
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyAgreement

/-!
# Finite observation models for `Eq` + `Prop`-field structures (`Iff`)

A pure-`Spec` leaf extending the `Eq.rec`-supported finite-shape models
(`WithRec` and `EqualitySupport.Indexed`) to checked `.v438` theories with
genuine `Prop`-field projections (`t.allow Features.projections tn = true`)
and genuine structure eta (`t.allow Features.eta tn = true`), preserving all
actual permissions and reusing `ShapeSoundCore.LE_InterpWith.sound_of_ranked`
with zero duplicated soundness induction.

Contents:
1. **`PropStructModel C t` & transferable boundary:**
   Replaces `ShapeCalculus.Model`'s `noProject`/`noExpand` with ranked
   `Prop`-field formation and `single_ctor_bot`, exposing `of_model`, `sound`,
   `sound_ctx`, `fits`, `proof_zero`, `unique_zero`, `proj_zero`, `eta_zero`,
   and `proj_field_prop`, plus generic adjoining combinators
   `PropStructFragment.adjoin` (`WithRec`) and `PropStructFragment.install`
   (`Indexed`).
2. **Active `Iff.rec` finite-shape model (`WithIffRec C`):**
   Interprets `Iff.rec.{u}` and `iffIotaEqn` via `ProjectionShapes.Point.realize`
   with `IffBound` and `TShape.compat_of_isPiAt (d := 5)`, keeping `Iff` and
   `Iff.intro` strictly `⊥` and composing with `EqualityModel.Independent`,
   `WithRec`, `Indexed`, `naturals`, and `QuotConst`.
3. **Real checked `Eq + Iff` histories (preserving actual permissions):**
   - `eqIffProjEta` / `iffProjEtaEq` (`large = false, projections = true, eta = true`,
     0 extra equations — only `eqIotaEqn`, immediately drop-in for `SortObservation`),
     with both-order `Agreement`, genuine `Derives` structure-eta witness,
     and both `WithRec empty` and `Indexed empty` `PropStructModel`s.
   - `eqIffFull` / `iffFullEq` (full Prelude `dataRecord`: `large = true,
     projections = true, eta = true`, active `eqIotaEqn` + active `iffIotaEqn`),
     with both-order `Agreement` and `WithRec (WithIffRec empty)` /
     `Indexed (WithIffRec empty)` `PropStructModel`s.
   - Combined `Eq + Nat + Quot + Iff` (`allFourProjEta` and `allFourFull`) with
     both `WithRec` and `Indexed` `PropStructModel`s and concrete semantic
     head-disjointness corollaries (`Prop ≠ Type`, `Sort ≠ Nat`, `Sort ≠ Quot`).
4. **Negative controls:**
   - Incompatible `Iff` permissions (`iffProjEta` vs `iffRequest`): no common
     `Grows` upper bound.
   - Tightness of the `Prop`-field hypothesis: `∀ C, ¬ PropStructModel C wrapProjTheory`
     (via `PropStructInversion.wrapProj_projBeta`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EqualityPropStructModel

open NatWeakHead NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes EqualityModel
open EqualitySupport QuotShapeAlgebra PropStructInversion
open InertShapeInversion (belowTheory belowTheory_grows telPrefix)
open LE_InterpWith (InterpTypedWith FitsWith)
open Revision (Theory Derives Grows History Step addFamily family_equations)
open Revision.Layout (Request data)
open Revision.HistoryControls (admitted equality)
open Revision.Controls (eqNew dataRecord)
open ShapeLogRelCore (SafeCtx)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. `PropStructModel` and transferable boundary -/

/-- Ranked `Prop`-field formation witness for every projecting single-constructor
structure in `t`, matching the rank interface of `ShapeSoundCore.LE_InterpWith.sound_of_ranked`. -/
def PropFieldRanked (t : Theory) : Prop :=
  ∃ (rank : Name → Nat) (bound : Nat),
    (∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) ∧
    ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i⦄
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
        (.sort .zero)

/-- Ranked finite-shape model admitting genuine `Prop`-field projections and
structure eta while reusing `ShapeSoundCore.LE_InterpWith.sound_of_ranked`. -/
structure PropStructModel (C : Constant) (t : Theory) : Prop where
  lower : Lower C
  joined : Directed C
  levels : Respects C
  revision : t.revision = .v438
  closed : EnvClosed t.visible t.equations
  noDelta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  constants : Declared C t
  equations : Active C t
  single_ctor_bot :
    ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, C m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, C m ctorNm ls → m ≤ TShape.bot)
  ranked : PropFieldRanked t

/-- Every existing `ShapeCalculus.Model` (with projections and eta off) embeds
directly into `PropStructModel`. -/
public theorem PropStructModel.of_model {C : Constant} {t : Theory} (M : Model C t) :
    PropStructModel C t where
  lower := M.lower
  joined := M.joined
  levels := M.levels
  revision := M.revision
  closed := M.closed
  noDelta := M.noDelta
  constants := M.constants
  equations := M.equations
  single_ctor_bot := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ grant _ _ => by
    rw [M.noExpand] at grant; cases grant
  ranked := ⟨fun _ => 0, 1, fun _ _ _ => Nat.zero_lt_one,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ grant _ _ _ _ _ _ => by
      rw [M.noProject] at grant; cases grant⟩

/-- Soundness of `PropStructModel` directly via `ShapeSoundCore.LE_InterpWith.sound_of_ranked`
with zero duplicated induction. -/
public theorem PropStructModel.sound {C : Constant} {t : Theory}
    (M : PropStructModel C t) {U : Nat} {Γ : List LocalDecl} {ρ : Valuation} {X Y A : Expr}
    (h : Derives t U .safe Γ X Y A) (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (fit : FitsWith C Γ ρ) :
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ X) ↔ LE_InterpWith C ρ m (stripExpr Γ Y)) ∧
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ X) →
      InterpTypedWith C ρ m (stripExpr Γ X) (stripExpr Γ A)) := by
  obtain ⟨rank, bound, hlt, hprop⟩ := M.ranked
  refine ShapeSoundCore.LE_InterpWith.sound_of_ranked M.revision M.closed M.noDelta
    M.lower M.joined rank bound hlt ?_ ?_ M.single_ctor_bot hprop h scope fit
  · intro _ _ c ci ls us _ hit _ _ _ _ len same
    rw [stripExpr_closed ((M.closed.type_closed hit).instL _)]
    refine ⟨fun {_} => M.levels.observations (.const c same), fun obs => ?_⟩
    cases obs with
    | bot low => exact InterpTypedWith.bot low
    | const h => exact M.constants hit len h
  · intro _ _ df ls σ law _ _ _ _ _ len
    obtain ⟨cl, cr, ct⟩ := M.closed.eqn_closed law
    rw [stripExpr_closed (cl.instL _), stripExpr_closed (cr.instL _), stripExpr_closed (ct.instL _)]
    exact ⟨fun {m} => (M.equations law len σ m).1, fun {m} => (M.equations law len σ m).2⟩

public theorem PropStructModel.sound_ctx {C : Constant} {t : Theory}
    (M : PropStructModel C t) {U : Nat} {Γ : List LocalDecl} {ρ : Valuation} {X Y A : Expr}
    (ctx : SafeCtx t U Γ) (h : Derives t U .safe Γ X Y A) (fit : FitsWith C Γ ρ) :
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ X) ↔ LE_InterpWith C ρ m (stripExpr Γ Y)) ∧
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ X) →
      InterpTypedWith C ρ m (stripExpr Γ X) (stripExpr Γ A)) :=
  M.sound h (ShapeSoundCore.InertCtx.levelScope_of_closed M.closed (ShapeCalculus.context ctx)) fit

public theorem PropStructModel.fits {C : Constant} {t : Theory}
    (M : PropStructModel C t) {U : Nat} {Γ : List LocalDecl} (ctx : SafeCtx t U Γ) :
    FitsWith C Γ Valuation.nil :=
  ShapeSoundCore.LE_InterpWith.ctx_fits_of_sound M.closed
    (fun h scope fit _ observed => (M.sound h scope fit).2 observed) (ShapeCalculus.context ctx)

public theorem PropStructModel.proof_zero {C : Constant} {t : Theory}
    (M : PropStructModel C t) {U : Nat} {Γ : List LocalDecl} {ρ : Valuation}
    {x A : Expr} {m : TShape} (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (W : FitsWith C Γ ρ) (hp : Derives t U .safe Γ A A (.sort .zero))
    (hx : Derives t U .safe Γ x x A) (seen : LE_InterpWith C ρ m (stripExpr Γ x)) :
    m ≤ TShape.bot := by
  obtain ⟨f, a, le, _, ha, hf⟩ := (M.sound hx scope W).2 seen
  obtain ⟨b, above, _, prop⟩ := InterpTypedWith.hsort'
    (fun h => by simpa only [stripExpr_sort] using (M.sound hp scope W).2 h) ha
  rw [vlevelNonZero_zero] at prop
  exact TShape.le_trans le (prop.proofIrrel (TShape.HasType.mono_r above prop.toType hf))

public theorem PropStructModel.unique_zero {C : Constant} {t : Theory}
    (M : PropStructModel C t) {U : Nat} {Γ : List LocalDecl} {ρ : Valuation}
    {x A : Expr} {m : TShape} (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (W : FitsWith C Γ ρ)
    (pair : Derives t U .safe (GenericPair.context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2))
    (hx : Derives t U .safe Γ x x A) (seen : LE_InterpWith C ρ m (stripExpr Γ x)) :
    m ≤ TShape.bot := by
  have wf : A.LevelWF U := ((hx.forget (fun _ => M.closed)).levelScope scope).2.2
  have both : ∀ d ∈ GenericPair.context Γ A, LocalDecl.LevelWF U d :=
    List.forall_mem_cons.mpr ⟨(Expr.levelWF_liftN _ _ _).mpr wf,
      List.forall_mem_cons.mpr ⟨wf, scope⟩⟩
  obtain ⟨f, a, le, _, ha, hf⟩ := (M.sound hx scope W).2 seen
  have arg : LE_InterpWith C (ρ.push f) a (stripExpr (.cdecl A :: Γ) A.lift) := by
    rw [stripExpr_lift_cdecl]
    exact ha.weak
  have test : FitsWith C (GenericPair.context Γ A) ((ρ.push f).push TShape.bot) :=
    (W.cdecl ha hf).cdecl arg (TShape.HasType.bot_iff.mpr hf.isType)
  have left : LE_InterpWith C ((ρ.push f).push TShape.bot) f
      (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
    unfold GenericPair.context
    rw [stripExpr_bvar_succ_cdecl, stripExpr_bvar_zero_cdecl]
    exact .bvar (TShape.le_refl f)
  have right := (M.sound pair both test).1.mp left
  unfold GenericPair.context at right
  rw [stripExpr_bvar_zero_cdecl] at right
  exact TShape.le_trans le (LE_InterpWith.bvar_iff.mp right)

private theorem stripExpr_proj_eq (Γ : List LocalDecl) (tn : Name) (i : Nat) (e : Expr) :
    stripExpr Γ (.proj tn i e) = .proj tn i (stripExpr Γ e) := by
  simp [stripExpr, zetaErase, esubst]

private theorem stripExpr_appN_eq (Γ : List LocalDecl) (f : Expr) (xs : List Expr) :
    stripExpr Γ (f.appN xs) = (stripExpr Γ f).appN (xs.map (stripExpr Γ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => rw [Expr.appN, List.map_cons, Expr.appN, ih, stripExpr_app]

/-- Every primitive projection observation is bounded by `⊥`. Directly closes both
`projDF` and `projBeta` in downstream `Related` / `SortSoundness` inductions. -/
public theorem PropStructModel.proj_zero {C : Constant} {t : Theory}
    (_M : PropStructModel C t) {Γ : List LocalDecl} {ρ : Valuation} {m : TShape}
    {tn : Name} {i : Nat} {e : Expr}
    (seen : LE_InterpWith C ρ m (stripExpr Γ (.proj tn i e))) :
    m ≤ TShape.bot := by
  rw [stripExpr_proj_eq] at seen
  exact LE_InterpWith.proj_le seen

private theorem appN_const_le_bot_of_le_bot {C : Constant} {ρ : Valuation} {c : Name}
    {ls : List VLevel} (hbot : ∀ ⦃m⦄, C m c ls → m ≤ TShape.bot)
    (args : List Expr) {m : TShape} (hm : LE_InterpWith C ρ m ((Expr.const c ls).appN args)) :
    m ≤ TShape.bot := by
  obtain ⟨g, xs, hg, _, hle⟩ := spine_inv hm
  cases hg with
  | bot hb => exact TShape.le_trans hle (by simpa [feed_bot] using feed_mono hb xs)
  | const hc => exact TShape.le_trans hle (by simpa [feed_bot] using feed_mono (hbot hc) xs)

/-- Both sides of a permitted `structEta` judgment are bounded by `⊥`. Directly closes
`structEta` in downstream `Related` / `SortSoundness` inductions without `noExpand`. -/
public theorem PropStructModel.eta_zero {C : Constant} {t : Theory}
    (M : PropStructModel C t) {U : Nat} {Γ : List LocalDecl} {ρ : Valuation}
    {tn : Name} {indU : Nat} {T : Expr} {nP nI nN : Nat} {allNms : List Name}
    {isRec isRefl uInd : Bool} {ctorNm : Name} {ctorU nF : Nat} {uCtor : Bool}
    {ΔC : List Expr} {BC : Expr} {ls : List VLevel} {params : List Expr} {e : Expr}
    (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d) (fit : FitsWith C Γ ρ)
    (grant : t.allow Features.eta tn = true)
    (hl : t.visible.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hlc : t.visible.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (he : Derives t U .safe Γ e e ((Expr.const tn ls).appN params)) :
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ e) → m ≤ TShape.bot) ∧
    (∀ {m}, LE_InterpWith C ρ m
      (stripExpr Γ ((Expr.const ctorNm ls).appN
        (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))) → m ≤ TShape.bot) := by
  obtain ⟨htn_bot, hct_bot⟩ := M.single_ctor_bot grant hl hlc
  constructor
  · intro m hm
    obtain ⟨m', a, hmm', _, ha, htm'⟩ := (M.sound he scope fit).2 hm
    rw [stripExpr_appN_eq, stripExpr_const] at ha
    exact TShape.le_trans hmm' (htm'.bot_r (appN_const_le_bot_of_le_bot (fun _ hc => htn_bot hc) _ ha))
  · intro m hm
    rw [stripExpr_appN_eq, stripExpr_const] at hm
    exact appN_const_le_bot_of_le_bot (fun _ hc => hct_bot hc) _ hm

/-- Every projected field of a projecting single-constructor structure in `t` is formed
at `.sort .zero` (`Prop`) in `t`. -/
public theorem PropStructModel.proj_field_prop {C : Constant} {t : Theory}
    (M : PropStructModel C t)
    {tn : Name} {indU : Nat} {T : Expr} {nP nI nN : Nat} {allNms : List Name}
    {isRec isRefl uInd : Bool} {ctorNm : Name} {ctorU nF : Nat} {uCtor : Bool}
    {U : Nat} {ls : List VLevel} {i : Nat} {ΔC : List Expr} {BC : Expr}
    (grant : t.allow Features.projections tn = true)
    (hl : t.visible.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hlc : t.visible.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΔC : ΔC.length = nP + nF) (hi : i < nF)
    (hwf : ∀ l ∈ ls, l.WF U) (hlen : ls.length = ctorU) :
    (Expr.forallTel ΔC BC).LevelWF ctorU ∧
    Derives t U .safe
      (telPrefix (ΔC.map (·.instL ls)) (nP + i))
      ((ΔC[nP + i]'(by omega)).instL ls)
      ((ΔC[nP + i]'(by omega)).instL ls)
      (.sort .zero) := by
  obtain ⟨rank, _, _, hprop⟩ := M.ranked
  obtain ⟨hlwf, hder⟩ := hprop grant hl hlc hΔC hi hwf hlen
  exact ⟨hlwf, hder.weakenTheory (belowTheory_grows t rank (rank ctorNm))⟩

/-- Ranked theory fragment extending `EqualityModel.base` while permitting genuine
`Prop`-field projections and structure eta. -/
structure PropStructFragment (t : Theory) : Prop where
  extendsEq : Grows base t
  closed : EnvClosed t.visible t.equations
  noDelta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  ranked : PropFieldRanked t

private theorem eqRec_not_induct {t : Theory} (more : Grows base t)
    {indU nP nI nN : Nat} {T : Expr} {allNms ctors : List Name} {isRec isRefl uInd : Bool}
    (h : t.visible.lookup (recName eqName) =
      some (.inductInfo (recName eqName) indU T nP nI nN allNms ctors isRec isRefl uInd)) :
    False := by
  have hrec := more.visible.lookup base_header
  rw [h] at hrec
  cases hrec

private theorem eqRec_not_ctor {t : Theory} (more : Grows base t)
    {ctorU nP nF : Nat} {T : Expr} {tn : Name} {cidx : Nat} {uCtor : Bool}
    (h : t.visible.lookup (recName eqName) =
      some (.ctorInfo (recName eqName) ctorU T tn cidx nP nF uCtor)) :
    False := by
  have hrec := more.visible.lookup base_header
  rw [h] at hrec
  cases hrec

/-- Adjoin `Eq.iota` via `WithRec C` to any `PropStructFragment` whose base `C` is
`Independent` on `old` and assigns `≤ ⊥` to eta-enabled single-constructor structures. -/
public theorem PropStructFragment.adjoin {C : Constant} {old t : Theory}
    (prior : Independent C old) (more : Grows old t) (h : PropStructFragment t)
    (laws : ∀ ⦃law⦄, t.equations law → law = eqIotaEqn ∨ old.equations law)
    (hbot : ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, C m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, C m ctorNm ls → m ≤ TShape.bot)) :
    PropStructModel (WithRec C) t where
  lower := EqualityShapes.lower prior.lower
  joined := EqualityShapes.directed prior.lower prior.joined
  levels := EqualityShapes.respects prior.levels
  revision := h.extendsEq.revision.symm
  closed := h.closed
  noDelta := h.noDelta
  constants := EqualityModel.declared h.extendsEq (by
    intro c ci ls lookup len ρ m supported
    obtain ⟨ci', stored⟩ := prior.resident supported
    have := Option.some.inj (lookup.symm.trans (more.visible.lookup stored))
    subst ci'
    refine retain (C := C) ?_ (prior.constants stored len supported)
    intro x n us sub
    apply WithRec.old _ sub
    rintro rfl
    exact prior.fresh x us sub)
  equations := by
    intro law ls yes len ρ
    rcases laws yes with rfl | earlier
    · exact iota_at prior.lower prior.joined prior.inert len ρ
    · obtain ⟨l, r, a⟩ := prior.free earlier ls
      exact preserves l r a (prior.equations earlier len ρ)
  single_ctor_bot := by
    intro tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC
      grant hl hlc
    obtain ⟨htn, hct⟩ := hbot grant hl hlc
    refine ⟨?_, ?_⟩
    · intro m ls hm
      cases hm with
      | old _ hc => exact htn hc
      | recursor => exact (eqRec_not_induct h.extendsEq hl).elim
    · intro m ls hm
      cases hm with
      | old _ hc => exact hct hc
      | recursor => exact (eqRec_not_ctor h.extendsEq hlc).elim
  ranked := h.ranked

/-- Adjoin typed diagonal `Eq.iota` via `EqualitySupport.Indexed C` to any
`PropStructFragment` whose base `C` is `Independent` on `old` and assigns `≤ ⊥` to
eta-enabled single-constructor structures. -/
public theorem PropStructFragment.install {C : Constant} {old t : Theory}
    (prior : Independent C old) (more : Grows old t) (h : PropStructFragment t)
    (laws : ∀ ⦃law⦄, t.equations law → law = eqIotaEqn ∨ old.equations law)
    (hbot : ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, C m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, C m ctorNm ls → m ≤ TShape.bot)) :
    PropStructModel (Indexed C) t := by
  have keep : ∀ {m c ls}, C m c ls → Indexed C m c ls := by
    intro m c ls supported
    apply Indexed.old _ supported
    rintro rfl
    exact prior.fresh m ls supported
  refine ⟨EqualitySupport.lower prior.lower, EqualitySupport.directed prior.lower prior.joined,
    EqualitySupport.levels prior.levels, h.extendsEq.revision.symm, h.closed, h.noDelta,
    ?_, ?_, ?_, h.ranked⟩
  · intro c ci ls lookup len ρ m seen
    cases seen with
    | old _ oldRead =>
      obtain ⟨_, stored⟩ := prior.resident oldRead
      cases Option.some.inj (lookup.symm.trans (more.visible.lookup stored))
      exact retain keep (prior.constants stored len oldRead)
    | @recursor v u m graph =>
      cases Option.some.inj (lookup.symm.trans (h.extendsEq.visible.lookup base_header))
      exact EqualitySupport.typed (C := C) (v := v) (u := u) (.recursor graph)
  · intro law ls yes len ρ
    rcases laws yes with rfl | earlier
    · change ls.length = 2 at len
      match ls with
      | [v, u] => exact EqualitySupport.iota prior.lower prior.joined prior.inert ρ v u
      | [] | [_] | _ :: _ :: _ :: _ => simp at len
    obtain ⟨l, r, _⟩ := prior.free earlier ls
    intro m
    obtain ⟨eq, ok⟩ := prior.equations earlier len ρ m
    exact ⟨(EqualitySupport.unchanged l).trans (eq.trans (EqualitySupport.unchanged r).symm),
      fun obs => retain keep (ok ((EqualitySupport.unchanged l).mp obs))⟩
  · intro tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC
      grant hl hlc
    obtain ⟨htn, hct⟩ := hbot grant hl hlc
    refine ⟨?_, ?_⟩
    · intro m ls hm
      cases hm with
      | old _ hc => exact htn hc
      | recursor => exact (eqRec_not_induct h.extendsEq hl).elim
    · intro m ls hm
      cases hm with
      | old _ hc => exact hct hc
      | recursor => exact (eqRec_not_ctor h.extendsEq hlc).elim

/-! ## 2. Finite-shape interpretation `WithIffRec C` for active `Iff.rec` (`iffIotaEqn`) -/

/-- Upper bound for `Iff.rec.{u} a b P f h`: its observable result never exceeds
applying the minor premise `f` to `(⊥, ⊥)`. -/
def IffBound (g : TShape) : Prop :=
  ∀ a b p f h : TShape, feed g [a, b, p, f, h] ≤ TShape.app (TShape.app f TShape.bot) TShape.bot

theorem IffBound.lower {g₁ g₂ : TShape} (hg : IffBound g₂) (le : g₁ ≤ g₂) : IffBound g₁ :=
  fun a b p f h => TShape.le_trans (feed_mono le [a, b, p, f, h]) (hg a b p f h)

theorem IffBound.bottom : IffBound TShape.bot := by
  intro a b p f h
  rw [feed_bot]
  exact TShape.bot_le _

theorem IffBound.compat {g₁ g₂ a₁ a₂ : TShape}
    (h₁ : IffBound g₁) (h₂ : IffBound g₂)
    (pi₁ : TShape.IsPiAt 5 a₁) (pi₂ : TShape.IsPiAt 5 a₂)
    (t₁ : g₁.HasType a₁) (t₂ : g₂.HasType a₂) : g₁.Compat g₂ :=
  TShape.compat_of_isPiAt pi₁ pi₂ t₁ t₂ fun xs hlen => by
    match xs with
    | [a, b, p, f, h] =>
      exact (TShape.compat_refl _).mono (h₁ a b p f h) (h₂ a b p f h)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen

theorem IffBound.join {g₁ g₂ : TShape} (h₁ : IffBound g₁) (h₂ : IffBound g₂)
    (hc : g₁.Compat g₂) : IffBound (TShape.join g₁ g₂ hc) :=
  fun a b p f h => feed_join hc [a, b, p, f, h] (h₁ a b p f h) (h₂ a b p f h)

/-- A finite-shape graph justifying an observation of `Iff.rec.{u}`. -/
def IffRecGraph (C : Constant) (u : VLevel) (m : TShape) : Prop :=
  ∃ g t, m ≤ g ∧ g.HasType t ∧ LE_InterpWith C Valuation.nil t (iffRecType.instL [u]) ∧ IffBound g

/-- Adjoin a finite-shape interpretation of `Iff.rec.{u}` to any constant predicate `C`.
`Iff` and `Iff.intro` remain untouched (and `⊥` whenever `C` does not interpret them). -/
inductive WithIffRec (C : Constant) : TShape → Name → List VLevel → Prop where
  | old {m c ls} : c ≠ recName iffName → C m c ls → WithIffRec C m c ls
  | recursor {u m} : IffRecGraph C u m → WithIffRec C m (recName iffName) [u]

private theorem iffRecType_eq :
    iffRecType =
      .forallE (.sort .zero) (.forallE (.sort .zero)
        (.forallE (.forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort (.param 0)))
          (.forallE (.forallE (.forallE (.bvar 2) (.bvar 2))
            (.forallE (.forallE (.bvar 2) (.bvar 4))
              (.app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))))
            (.forallE ((Expr.const iffName []).appN [.bvar 3, .bvar 2])
              (.app (.bvar 2) (.bvar 0)))))) := rfl

private theorem iffRecType_arity (u : VLevel) : arityOf (iffRecType.instL [u]) = 5 := by
  rw [iffRecType_eq]; rfl

private theorem iffRecType_closed (u : VLevel) : (iffRecType.instL [u]).ClosedN 0 :=
  Expr.ClosedN.instL (by rw [iffRecType_eq]; decide : iffRecType.ClosedN 0) [u]

private theorem iffRecType_free (u : VLevel) :
    (iffRecType.instL [u]).mentions [recName iffName] = false := by
  rw [Expr.mentions_instL, iffRecType_eq]; decide

private theorem iffRecType_congr {C : Constant} {u v : VLevel} (huv : u ≈ v)
    {ρ : Valuation} {m : TShape} :
    LE_InterpWith C ρ m (iffRecType.instL [u]) ↔ LE_InterpWith C ρ m (iffRecType.instL [v]) := by
  have hnz : vlevelNonZero u = vlevelNonZero v := vlevelNonZero_congr huv
  have hbody : ∀ {σ : Valuation} {k : TShape},
      LE_InterpWith C σ k (.sort u) ↔ LE_InterpWith C σ k (.sort v) := by
    intro σ k
    constructor
    · intro h; cases h with
      | bot low => exact .bot low
      | sort le => exact .sort (by rw [← hnz]; exact le)
    · intro h; cases h with
      | bot low => exact .bot low
      | sort le => exact .sort (by rw [hnz]; exact le)
  have hcongr_pi : ∀ {σ : Valuation} {k : TShape} {A₁ A₂ B₁ B₂ : Expr},
      (∀ {τ x}, LE_InterpWith C τ x A₁ ↔ LE_InterpWith C τ x A₂) →
      (∀ {τ x}, LE_InterpWith C τ x B₁ ↔ LE_InterpWith C τ x B₂) →
      (LE_InterpWith C σ k (.forallE A₁ B₁) ↔ LE_InterpWith C σ k (.forallE A₂ B₂)) := by
    intro σ k A₁ A₂ B₁ B₂ hA hB
    constructor
    · intro h; cases h with
      | bot low => exact .bot low
      | forallE d₁ d₂ hd hb le =>
        exact .forallE (hA.1 d₁) (hA.1 d₂) hd (fun x hx => hB.1 (hb x hx)) le
    · intro h; cases h with
      | bot low => exact .bot low
      | forallE d₁ d₂ hd hb le =>
        exact .forallE (hA.2 d₁) (hA.2 d₂) hd (fun x hx => hB.2 (hb x hx)) le
  rw [iffRecType_eq]
  simp only [Expr.instL, Expr.appN, VLevel.inst, List.getD, List.getElem?_cons_zero]
  refine hcongr_pi Iff.rfl (hcongr_pi Iff.rfl
    (hcongr_pi (hcongr_pi Iff.rfl hbody) (hcongr_pi Iff.rfl (hcongr_pi Iff.rfl Iff.rfl))))

public theorem WithIffRec.lower {C : Constant} (lo : Lower C) : Lower (WithIffRec C) := by
  intro m n c ls le h
  cases h with
  | old ne hc => exact .old ne (lo le hc)
  | recursor hr =>
    obtain ⟨g, t, mg, gt, ht, bd⟩ := hr
    exact .recursor ⟨g, t, TShape.le_trans le mg, gt, ht, bd⟩

public theorem WithIffRec.directed {C : Constant} (lo : Lower C) (jo : Directed C) :
    Directed (WithIffRec C) := by
  intro m n c ls left right
  cases left with
  | old ne a =>
    cases right with
    | old _ b =>
      obtain ⟨ok, eq⟩ := jo a b
      exact ⟨ok, eq.imp_right (.old ne)⟩
    | recursor => exact (ne rfl).elim
  | recursor hr₁ =>
    obtain ⟨g₁, t₁, le₁, gt₁, ht₁, bd₁⟩ := hr₁
    cases right with
    | old ne => exact (ne rfl).elim
    | recursor hr₂ =>
      obtain ⟨g₂, t₂, le₂, gt₂, ht₂, bd₂⟩ := hr₂
      have pi₁ : TShape.IsPiAt 5 t₁ := by rw [← iffRecType_arity]; exact leading lo ht₁
      have pi₂ : TShape.IsPiAt 5 t₂ := by rw [← iffRecType_arity]; exact leading lo ht₂
      have hc := bd₁.compat bd₂ pi₁ pi₂ gt₁ gt₂
      obtain ⟨dom, typeObs⟩ := LE_InterpWith.compat_join lo jo (Valuation.LE.refl _) ht₁ ht₂
      exact ⟨hc.mono le₁ le₂, Or.inr (.recursor ⟨TShape.join g₁ g₂ hc, TShape.join t₁ t₂ dom,
        TShape.join_lub _ (TShape.le_trans le₁ (TShape.join_le_l hc))
          (TShape.le_trans le₂ (TShape.join_le_r hc)),
        TShape.HasType.join hc dom gt₁ gt₂, typeObs, bd₁.join bd₂ hc⟩)⟩

public theorem WithIffRec.respects {C : Constant} (resp : Respects C) :
    Respects (WithIffRec C) := by
  intro m c us vs same h
  cases h with
  | old ne hc => exact .old ne (resp same hc)
  | recursor hr =>
    obtain ⟨g, t, le, gt, ht, bd⟩ := hr
    cases same with
    | cons huv tail =>
      cases tail
      exact .recursor ⟨g, t, le, gt, (iffRecType_congr huv).1 ht, bd⟩

public theorem WithIffRec.before {C : Constant} {ρ : Valuation} {m : TShape} {e : Expr}
    (free : e.mentions [recName iffName] = false)
    (obs : LE_InterpWith (WithIffRec C) ρ m e) : LE_InterpWith C ρ m e := by
  refine restrict (c := recName iffName) ?_ free obs
  intro _ _ _ ne h
  cases h with
  | old _ hc => exact hc
  | recursor => exact (ne rfl).elim

public theorem WithIffRec.unchanged {C : Constant} {ρ : Valuation} {m : TShape} {e : Expr}
    (free : e.mentions [recName iffName] = false) :
    LE_InterpWith (WithIffRec C) ρ m e ↔ LE_InterpWith C ρ m e :=
  ⟨before free, restrict (c := recName iffName) (fun _ _ _ ne h => .old ne h) free⟩

public theorem WithIffRec.typed {C : Constant} {ρ : Valuation} {u : VLevel} {m : TShape}
    (seen : WithIffRec C m (recName iffName) [u]) :
    InterpTypedWith (WithIffRec C) ρ m (.const (recName iffName) [u])
      (zetaErase (iffRecType.instL [u])) := by
  cases seen with
  | old ne => exact (ne rfl).elim
  | recursor hr =>
    obtain ⟨g, t, le, gt, ht, bd⟩ := hr
    have hze : zetaErase (iffRecType.instL [u]) = iffRecType.instL [u] := by
      rw [iffRecType_eq]; rfl
    rw [hze]
    refine ⟨g, t, le, .const (.recursor ⟨g, t, TShape.le_refl _, gt, ht, bd⟩), ?_, gt⟩
    exact (unchanged (iffRecType_free u)).2 ((LE_InterpWith.closed_iff (iffRecType_closed u)).1 ht)

/-- Any inhabitant of an implication `a → b` between two `Prop` shapes is bounded by `⊥`. -/
private theorem prop_arrow_le_bot {C : Constant} (lo : Lower C) (jo : Directed C)
    {ρ : Valuation} {d mp : TShape} {i j : Nat}
    (ha : (ρ i).HasType (TShape.sort false))
    (hb : (ρ j).HasType (TShape.sort false))
    (hd : LE_InterpWith C ρ d (.forallE (.bvar i) (.bvar (j + 1))))
    (hmp : mp.HasType d) : mp ≤ TShape.bot := by
  have hty : InterpTypedWith C ρ d (.forallE (.bvar i) (.bvar (j + 1))) (.sort (.imax .zero .zero)) := by
    refine LE_InterpWith.sound_forallE lo jo (u := .zero) (v := .zero) ?_ ?_ hd
    · intro a hle
      exact ⟨ρ i, LE_InterpWith.bvar_iff.1 hle, .bvar (TShape.le_refl _),
        by simpa [vlevelNonZero_zero] using ha⟩
    · intro a x _ _ e he
      have hle_e : e ≤ (ρ.push x) (j + 1) := LE_InterpWith.bvar_iff.1 he
      exact ⟨ρ j, TShape.sort false, hle_e, .bvar (TShape.le_refl _),
        .sort (by rw [vlevelNonZero_zero]; exact TShape.le_refl _), hb⟩
  obtain ⟨d', s, hdd', _, hs, htd'⟩ := hty
  have hsle : s ≤ TShape.sort false := by
    have := LE_InterpWith.sort_le hs
    simpa [vlevelNonZero_imax, vlevelNonZero_zero] using this
  have hd'_prop : d'.HasType (TShape.sort false) :=
    TShape.HasType.mono_r hsle TShape.HasType.sort_type htd'
  exact hd'_prop.proofIrrel (TShape.HasType.mono_r hdd' hd'_prop.toType hmp)

private theorem iffRec_bound {C : Constant} {ρ : Valuation} {u : VLevel} {m : TShape}
    (seen : LE_InterpWith (WithIffRec C) ρ m (.const (recName iffName) [u])) : IffBound m := by
  cases seen with
  | bot low => exact IffBound.bottom.lower low
  | const hc =>
    cases hc with
    | old ne => exact (ne rfl).elim
    | recursor hr =>
      obtain ⟨g, _, le, _, _, bd⟩ := hr
      exact bd.lower le

private def iffMotive (u : VLevel) : Expr :=
  .forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort u)

private def iffMinorTy : Expr :=
  .forallE (.forallE (.bvar 2) (.bvar 2))
    (.forallE (.forallE (.bvar 2) (.bvar 4))
      (.app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0])))

private def iffRedex (u : VLevel) : Expr :=
  (Expr.const (recName iffName) [u]).appN
    [.bvar 5, .bvar 4, .bvar 3, .bvar 2,
     (Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]]

private def iffRhsBody : Expr :=
  .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)

private def iffResBody : Expr :=
  .app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0])

private theorem iffMotive_closed (u : VLevel) : (iffMotive u).ClosedN 2 := by
  simp [iffMotive, Expr.appN, Expr.ClosedN]

private theorem iffMotive_free (u : VLevel) : (iffMotive u).mentions [recName iffName] = false := by
  simp only [iffMotive, Expr.appN, Expr.mentions, Bool.or_false]
  decide

private theorem iffMinorTy_closed : iffMinorTy.ClosedN 3 := by
  simp [iffMinorTy, Expr.appN, Expr.ClosedN]

private theorem iffMinorTy_free : iffMinorTy.mentions [recName iffName] = false := by
  unfold iffMinorTy; decide

private theorem iff_open_sound {C : Constant} (lo : Lower C) (jo : Directed C)
    (hIntro : ∀ s ls, ¬ C s iffIntroName ls)
    {ρ : Valuation} {u : VLevel}
    {A a B b P p F f MP mp MPR mpr : TShape}
    (ha : LE_InterpWith (WithIffRec C) ρ A (.sort .zero)) (hα : a.HasType A)
    (hb : LE_InterpWith (WithIffRec C) (ρ.push a) B (.sort .zero)) (hβ : b.HasType B)
    (hp : LE_InterpWith (WithIffRec C) ((ρ.push a).push b) P (iffMotive u)) (hπ : p.HasType P)
    (hf : LE_InterpWith (WithIffRec C) (((ρ.push a).push b).push p) F iffMinorTy) (hφ : f.HasType F)
    (hmpTy : LE_InterpWith (WithIffRec C) ((((ρ.push a).push b).push p).push f) MP
      (.forallE (.bvar 3) (.bvar 3))) (hmp : mp.HasType MP)
    (hmprTy : LE_InterpWith (WithIffRec C) (((((ρ.push a).push b).push p).push f).push mp) MPR
      (.forallE (.bvar 3) (.bvar 5))) (hmpr : mpr.HasType MPR) :
    EquationAt (WithIffRec C) ((((((ρ.push a).push b).push p).push f).push mp).push mpr)
      (iffRedex u) iffRhsBody iffResBody := by
  let lo' := WithIffRec.lower lo
  let jo' := WithIffRec.directed lo jo
  let σ := (((((ρ.push a).push b).push p).push f).push mp).push mpr
  have ha_prop : a.HasType (TShape.sort false) :=
    TShape.HasType.mono_r (by simpa [vlevelNonZero_zero] using LE_InterpWith.sort_le ha)
      TShape.HasType.sort_type hα
  have hb_prop : b.HasType (TShape.sort false) :=
    TShape.HasType.mono_r (by simpa [vlevelNonZero_zero] using LE_InterpWith.sort_le hb)
      TShape.HasType.sort_type hβ
  have hmp_bot : mp ≤ TShape.bot :=
    prop_arrow_le_bot lo' jo' (i := 3) (j := 2) ha_prop hb_prop hmpTy hmp
  have hmpr_bot : mpr ≤ TShape.bot :=
    prop_arrow_le_bot lo' jo' (i := 3) (j := 4) hb_prop ha_prop hmprTy hmpr
  have hp_C : LE_InterpWith C ((Valuation.nil.push a).push b) P (iffMotive u) :=
    LE_InterpWith.closed_eq (iffMotive_closed u) (by
      intro i hi; match i with | 0 | 1 => rfl | _ + 2 => omega)
      (WithIffRec.before (iffMotive_free u) hp)
  have hf_C : LE_InterpWith C (((Valuation.nil.push a).push b).push p) F iffMinorTy :=
    LE_InterpWith.closed_eq iffMinorTy_closed (by
      intro i hi; match i with | 0 | 1 | 2 => rfl | _ + 3 => omega)
      (WithIffRec.before iffMinorTy_free hf)
  have hbot_ty : TShape.bot.HasType TShape.bot :=
    TShape.HasType.bot_iff.mpr (TShape.HasType.bot_iff.mpr TShape.HasType.sort_type)
  have hbot_le_mp : TShape.bot ≤ mp := TShape.bot_le _
  have hbot_le_mpr : TShape.bot ≤ mpr := TShape.bot_le _
  have hF_at_σ : LE_InterpWith C σ F (iffMinorTy.liftN 3 0) := by
    have h1 := (WithIffRec.before iffMinorTy_free hf).weak (x := f)
    have h2 := h1.weak (x := mp)
    have h3 := h2.weak (x := mpr)
    have hEq : ((iffMinorTy.lift).lift).lift = iffMinorTy.liftN 3 0 := by
      simp [iffMinorTy, Expr.lift, Expr.liftN, Expr.appN]
    rwa [hEq] at h3
  have hstep1 : ∀ {k}, LE_InterpWith C σ k (.app (.bvar 2) (.bvar 1)) →
      InterpTypedWith C σ k (.app (.bvar 2) (.bvar 1))
        ((Expr.forallE (.forallE (.bvar 5) (.bvar 7))
          (.app (.bvar 5) ((Expr.const iffIntroName []).appN [.bvar 7, .bvar 6, .bvar 1, .bvar 0]))).inst (.bvar 1)) := by
    intro k hk
    refine LE_InterpWith.sound_app lo (F := .bvar 2) (X := .bvar 1)
      (A := .forallE (.bvar 5) (.bvar 5)) ?_ hk
    intro k' hk'
    exact ⟨f, F, LE_InterpWith.bvar_iff.1 hk', .bvar (TShape.le_refl _), hF_at_σ, hφ⟩
  have hstep2 : ∀ {k}, LE_InterpWith C σ k iffRhsBody →
      InterpTypedWith C σ k iffRhsBody iffResBody := by
    intro k hk
    have h := LE_InterpWith.sound_app lo (F := .app (.bvar 2) (.bvar 1)) (X := .bvar 0)
      (A := .forallE (.bvar 4) (.bvar 6))
      (B := .app (.bvar 4) ((Expr.const iffIntroName []).appN [.bvar 6, .bvar 5, .bvar 2, .bvar 0]))
      (fun h' => by simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] using hstep1 h') hk
    unfold iffRhsBody
    simpa [iffResBody, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] using h
  have hrhs_of_lhs : ∀ {m}, LE_InterpWith (WithIffRec C) σ m (iffRedex u) →
      LE_InterpWith (WithIffRec C) σ m iffRhsBody := by
    intro m hm
    obtain ⟨g, xs, hg, hxs, hle⟩ := spine_inv hm
    match xs, hxs with
    | [a', b', p', f', s'], .cons _ (.cons _ (.cons _ (.cons hf' (.cons _ .nil)))) =>
      have hbd := iffRec_bound hg a' b' p' f' s'
      have hf'_le : f' ≤ f := LE_InterpWith.bvar_iff.1 hf'
      have htot : m ≤ TShape.app (TShape.app f mp) mpr :=
        TShape.le_trans hle (TShape.le_trans hbd
          (TShape.app_mono (TShape.app_mono hf'_le hbot_le_mp) hbot_le_mpr))
      exact .app (.app (.bvar (TShape.le_refl _)) (.bvar (TShape.le_refl _)) (TShape.le_refl _))
        (.bvar (TShape.le_refl _)) htot
  have hlhs_and_ty_of_rhs : ∀ {m}, LE_InterpWith (WithIffRec C) σ m iffRhsBody →
      LE_InterpWith (WithIffRec C) σ m (iffRedex u) ∧
      InterpTypedWith (WithIffRec C) σ m (iffRedex u) iffResBody := by
    intro m hm
    have hm_C : LE_InterpWith C σ m iffRhsBody := WithIffRec.before (by decide) hm
    obtain ⟨v, Z, hmv, hv_rhs, hZ_res, hvZ⟩ := hstep2 hm_C
    obtain ⟨u₁, u₂, hu₁, hu₂, hv_le⟩ := app_inv hv_rhs
    obtain ⟨f', u₁', hf', hu₁', hu₁_le⟩ := app_inv hu₁
    have hv_bound : v ≤ TShape.app (TShape.app f TShape.bot) TShape.bot :=
      TShape.le_trans hv_le (TShape.app_mono
        (TShape.le_trans hu₁_le (TShape.app_mono (LE_InterpWith.bvar_iff.1 hf')
          (TShape.le_trans (LE_InterpWith.bvar_iff.1 hu₁') hmp_bot)))
        (TShape.le_trans (LE_InterpWith.bvar_iff.1 hu₂) hmpr_bot))
    obtain ⟨p', q', hp', hq', hZ_le⟩ := app_inv hZ_res
    have hq'_bot : q' ≤ TShape.bot :=
      LE_InterpWith.appN_const_bot (c := iffIntroName) (ls := []) (fun s => hIntro s [])
        [.bvar 5, .bvar 4, .bvar 1, .bvar 0] hq'
    have hZ_bound : Z ≤ TShape.app p TShape.bot :=
      TShape.le_trans hZ_le (TShape.app_mono (LE_InterpWith.bvar_iff.1 hp') hq'_bot)
    have hPoint : Point C Valuation.nil (iffRecType.instL [u]) [a, b, p, f, TShape.bot] v := by
      have ha' : LE_InterpWith C Valuation.nil A (.sort .zero) := .sort (LE_InterpWith.sort_le ha)
      have hb' : LE_InterpWith C (Valuation.nil.push a) B (.sort .zero) :=
        .sort (LE_InterpWith.sort_le hb)
      have hRes : LE_InterpWith C (((((Valuation.nil.push a).push b).push p).push f).push TShape.bot)
          Z (.app (.bvar 2) (.bvar 0)) :=
        .app (.bvar (TShape.le_refl _)) (.bvar (TShape.le_refl _)) hZ_bound
      rw [iffRecType_eq]
      simp only [Expr.instL, Expr.appN, VLevel.inst, List.getD, List.getElem?_cons_zero]
      exact .arg ha' hα (.arg hb' hβ (.arg hp_C hπ (.arg hf_C hφ
        (.arg (.bot (TShape.le_refl _)) hbot_ty (.answer hRes hvZ)))))
    obtain ⟨g, U, hU, hgU, hv_feed, hupper⟩ := hPoint.realize lo
    have hgb : IffBound g := by
      intro a₁ b₁ p₁ f₁ s₁
      rcases hupper [a₁, b₁, p₁, f₁, s₁] rfl with hlow | ⟨hle, hle_v⟩
      · exact TShape.le_trans hlow (TShape.bot_le _)
      · have hff₁ : f ≤ f₁ := by
          cases hle with
          | cons _ hle => cases hle with
          | cons _ hle => cases hle with
          | cons _ hle => cases hle with
          | cons hff₁ _ => exact hff₁
        exact TShape.le_trans hle_v (TShape.le_trans hv_bound
          (TShape.app_mono (TShape.app_mono hff₁ (TShape.le_refl _)) (TShape.le_refl _)))
    have hgraph : IffRecGraph C u g := ⟨g, U, TShape.le_refl _, hgU, hU, hgb⟩
    have hargs : List.Forall₂ (LE_InterpWith (WithIffRec C) σ)
        [a, b, p, f, TShape.bot]
        [.bvar 5, .bvar 4, .bvar 3, .bvar 2,
          (Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]] :=
      .cons (.bvar (TShape.le_refl _))
        (.cons (.bvar (TShape.le_refl _))
          (.cons (.bvar (TShape.le_refl _))
            (.cons (.bvar (TShape.le_refl _))
              (.cons (.bot (TShape.le_refl _)) .nil))))
    have hv_lhs : LE_InterpWith (WithIffRec C) σ v (iffRedex u) :=
      spine lo' (.const (.recursor hgraph)) hargs hv_feed
    refine ⟨hv_lhs.mono lo' hmv,
      ⟨v, Z, hmv, hv_lhs, (WithIffRec.unchanged (by unfold iffResBody; decide)).2 hZ_res, hvZ⟩⟩
  intro m
  exact ⟨⟨hrhs_of_lhs, fun h => (hlhs_and_ty_of_rhs h).1⟩,
    fun h => (hlhs_and_ty_of_rhs (hrhs_of_lhs h)).2⟩

public theorem WithIffRec.iffIota_at {C : Constant} (lo : Lower C) (jo : Directed C)
    (hIntro : ∀ s ls, ¬ C s iffIntroName ls)
    {ls : List VLevel} (len : ls.length = iffIotaEqn.uvars) (ρ : Valuation) :
    EquationAt (WithIffRec C) ρ (zetaErase (iffIotaEqn.lhs.instL ls))
      (zetaErase (iffIotaEqn.rhs.instL ls)) (zetaErase (iffIotaEqn.type.instL ls)) := by
  change ls.length = 1 at len
  match ls with
  | [u] =>
    have lo' := WithIffRec.lower lo
    have jo' := WithIffRec.directed lo jo
    have hzL : zetaErase (iffIotaEqn.lhs.instL [u]) =
        .lam (.sort .zero) (.lam (.sort .zero) (.lam (iffMotive u) (.lam iffMinorTy
          (.lam (.forallE (.bvar 3) (.bvar 3)) (.lam (.forallE (.bvar 3) (.bvar 5)) (iffRedex u)))))) := by
      unfold iffIotaEqn iffMotive iffMinorTy iffRedex; rfl
    have hzR : zetaErase (iffIotaEqn.rhs.instL [u]) =
        .lam (.sort .zero) (.lam (.sort .zero) (.lam (iffMotive u) (.lam iffMinorTy
          (.lam (.forallE (.bvar 3) (.bvar 3)) (.lam (.forallE (.bvar 3) (.bvar 5)) iffRhsBody))))) := by
      unfold iffIotaEqn iffMotive iffMinorTy iffRhsBody; rfl
    have hzT : zetaErase (iffIotaEqn.type.instL [u]) =
        .forallE (.sort .zero) (.forallE (.sort .zero) (.forallE (iffMotive u) (.forallE iffMinorTy
          (.forallE (.forallE (.bvar 3) (.bvar 3)) (.forallE (.forallE (.bvar 3) (.bvar 5)) iffResBody))))) := by
      unfold iffIotaEqn iffMotive iffMinorTy iffResBody; rfl
    rw [hzL, hzR, hzT]
    refine EquationAt.abstractOne lo' jo' fun ha hα =>
      EquationAt.abstractOne lo' jo' fun hb hβ =>
        EquationAt.abstractOne lo' jo' fun hp hπ =>
          EquationAt.abstractOne lo' jo' fun hf hφ =>
            EquationAt.abstractOne lo' jo' fun hmpTy hmp =>
              EquationAt.abstractOne lo' jo' fun hmprTy hmpr => ?_
    exact iff_open_sound lo jo hIntro ha hα hb hβ hp hπ hf hφ hmpTy hmp hmprTy hmpr
  | [] | _ :: _ :: _ => simp at len

private theorem name_ne_of_eqB_false {a b : Name} (h : nameEqB a b = false) : a ≠ b :=
  fun heq => by rw [nameEqB_iff.mpr heq] at h; cases h

/-- Lift any `Independent C old` (whose `C` avoids `Iff.intro` and `Iff.rec`, and whose
equations do not mention `Iff.rec`) into `Independent (WithIffRec C) t_iff` on any theory
`t_iff` growing from `old` with `Iff.rec` visible and equations `⊆ {iffIotaEqn} ∪ old.equations`. -/
public theorem WithIffRec.independent {C : Constant} {old t : Theory}
    (prior : Independent C old) (more : Grows old t)
    (hrec : t.visible.lookup (recName iffName) = some iffRecInfo)
    (hfreshIff : ∀ m ls, ¬ C m (recName iffName) ls)
    (hIntro : ∀ m ls, ¬ C m iffIntroName ls)
    (hlaws : ∀ ⦃law⦄, t.equations law → law = iffIotaEqn ∨ old.equations law)
    (hfreeIff : ∀ ⦃law⦄, old.equations law → ∀ ls,
      (zetaErase (law.lhs.instL ls)).mentions [recName iffName] = false ∧
      (zetaErase (law.rhs.instL ls)).mentions [recName iffName] = false ∧
      (zetaErase (law.type.instL ls)).mentions [recName iffName] = false) :
    Independent (WithIffRec C) t where
  lower := WithIffRec.lower prior.lower
  joined := WithIffRec.directed prior.lower prior.joined
  levels := WithIffRec.respects prior.levels
  fresh := by
    intro m ls h
    generalize hnm : recName eqName = c at h
    cases h with
    | old _ hc => subst hnm; exact prior.fresh m ls hc
    | recursor => exact absurd hnm (name_ne_of_eqB_false (by decide))
  inert := by
    intro m ls h
    generalize hnm : eqReflName = c at h
    cases h with
    | old _ hc => subst hnm; exact prior.inert m ls hc
    | recursor => exact absurd hnm (name_ne_of_eqB_false (by decide))
  resident := by
    intro m c ls h
    cases h with
    | old _ hc =>
      obtain ⟨ci, hit⟩ := prior.resident hc
      exact ⟨ci, more.visible.lookup hit⟩
    | recursor => exact ⟨iffRecInfo, hrec⟩
  constants := by
    intro c ci ls hit len ρ m h
    cases h with
    | old _ hc =>
      obtain ⟨ci', hit_old⟩ := prior.resident hc
      cases Option.some.inj (hit.symm.trans (more.visible.lookup hit_old))
      refine retain (C := C) (D := WithIffRec C) ?_ (prior.constants hit_old len hc)
      intro x n us sub
      apply WithIffRec.old _ sub
      rintro rfl
      exact hfreshIff x us sub
    | recursor graph =>
      cases Option.some.inj (hit.symm.trans hrec)
      exact WithIffRec.typed (.recursor graph)
  equations := by
    intro law ls yes len ρ
    rcases hlaws yes with rfl | earlier
    · exact WithIffRec.iffIota_at prior.lower prior.joined hIntro len ρ
    · obtain ⟨l, r, _⟩ := hfreeIff earlier ls
      intro m
      obtain ⟨eq, ok⟩ := prior.equations earlier len ρ m
      have keep : ∀ {m c ls}, C m c ls → WithIffRec C m c ls := fun hc =>
        .old (fun heq => by subst heq; exact hfreshIff _ _ hc) hc
      exact ⟨(WithIffRec.unchanged l).trans (eq.trans (WithIffRec.unchanged r).symm),
        fun obs => retain keep (ok ((WithIffRec.unchanged l).1 obs))⟩
  free := by
    intro law yes ls
    rcases hlaws yes with rfl | earlier
    · rw [zetaErase_instL, zetaErase_instL, zetaErase_instL,
        Expr.mentions_instL, Expr.mentions_instL, Expr.mentions_instL]
      unfold iffIotaEqn; decide
    · exact prior.free earlier ls

/-! ## 3. Shared `Iff` `Prop`-field helper and real checked `Eq + Iff` histories -/

/-- `Iff` features with genuine projections and structure eta, and `large = false`
(zero extra computation equations). -/
def iffSmallFeat : Features := { dataRecord with large := false }

/-- Checked `.v438` request for `Iff` with `projections = true`, `eta = true`, and
`large = false` (`computations = []`). -/
def iffProjEta : Request :=
  ⟨StdAxioms.iffDecl, false, some [iffSmallFeat], data StdAxioms.iffDecl false,
    [(Recursors.declared iffSmallFeat).record StdAxioms.iffDecl false 0]⟩

/-- The standalone checked theory `admitted iffProjEta`. -/
abbrev iffProjEtaTheory : Theory := admitted iffProjEta

/-- `Eq` followed by `iffProjEta` (only `eqIotaEqn`, genuine `Iff` projections + eta). -/
abbrev eqIffProjEta : Theory := addFamily base iffProjEta

/-- `iffProjEta` followed by `Eq` (reverse installation order). -/
abbrev iffProjEtaEq : Theory := addFamily iffProjEtaTheory eqNew

/-- `Eq` followed by full Prelude `iffRequest` (`dataRecord`: `eqIotaEqn` + `iffIotaEqn`,
genuine `Iff` projections + eta). -/
abbrev eqIffFull : Theory := addFamily base iffRequest

/-- Full Prelude `iffRequest` followed by `Eq` (reverse installation order). -/
abbrev iffFullEq : Theory := addFamily iffTheory eqNew

/-- `Eq + Nat + Quot + Iff (projections + eta, large = false)`: 4 active laws. -/
abbrev allFourProjEta : Theory := addFamily QuotEqualityModel.forwardQuot iffProjEta

/-- `Eq + Nat + Quot + Iff (full dataRecord)`: all 5 active laws (`eqIotaEqn`, `iffIotaEqn`,
`quotEqn`, `natRecZeroEq`, `natRecSuccEq`) plus genuine `Iff` projections and eta. -/
abbrev allFourFull : Theory := addFamily QuotEqualityModel.forwardQuot iffRequest

private theorem history_grows_empty {p : AxiomPolicy} {t : Theory} (h : History p t) :
    Grows Theory.empty t := by
  induction h with
  | empty => exact Grows.refl _
  | step hprev hstep ih => exact ih.trans (hstep.preserves hprev.valid).1

private theorem table (r : Request) :
    admitted r = { admitted r with env := r.records.foldl Check.extendN Env.empty } := by
  rw [Check.extendN_eq]; rfl

set_option maxHeartbeats 1800000 in
public theorem check_iffProjEta_empty :
    Revision.Core.checkBlock .standard Theory.empty [] 60 iffProjEta = true := by
  decide +kernel

set_option maxHeartbeats 1800000 in
public theorem check_iffProjEta_base :
    Revision.Core.checkBlock .standard base [] 60 iffProjEta = true := by
  rw [show base = _ from table eqNew]
  decide +kernel

set_option maxHeartbeats 1800000 in
public theorem check_eq_iffProjEta :
    Revision.Core.checkBlock .standard iffProjEtaTheory [] 60 eqNew = true := by
  rw [show iffProjEtaTheory = _ from table iffProjEta]
  decide +kernel

set_option maxHeartbeats 1800000 in
public theorem check_iffFull_base :
    Revision.Core.checkBlock .standard base [] 60 iffRequest = true := by
  rw [show base = _ from table eqNew]
  decide +kernel

set_option maxHeartbeats 1800000 in
public theorem check_eq_iffFull :
    Revision.Core.checkBlock .standard iffTheory [] 60 eqNew = true := by
  rw [show iffTheory = _ from table iffRequest]
  decide +kernel

private theorem forwardQuot_table :
    QuotEqualityModel.forwardQuot =
      { QuotEqualityModel.forwardQuot with
        env :=
          { (Revision.quotientConstants .v438).foldl Check.extendN
              (Revision.HistoryControls.largeNat.records.foldl Check.extendN
                (eqNew.records.foldl Check.extendN Env.empty)) with
            quotInit := true } } := by
  change ({ QuotEqualityModel.forwardQuot with
    env := { (Revision.quotientConstants .v438).foldl Env.extend
      (Revision.HistoryControls.largeNat.records.foldl Env.extend
        (eqNew.records.foldl Env.extend Env.empty)) with quotInit := true } }) = _
  rw [← Check.extendN_eq]

set_option maxHeartbeats 2400000 in
public theorem check_iffProjEta_forwardQuot :
    Revision.Core.checkBlock .standard QuotEqualityModel.forwardQuot [] 60 iffProjEta = true := by
  rw [forwardQuot_table]
  decide +kernel

set_option maxHeartbeats 2400000 in
public theorem check_iffFull_forwardQuot :
    Revision.Core.checkBlock .standard QuotEqualityModel.forwardQuot [] 60 iffRequest = true := by
  rw [forwardQuot_table]
  decide +kernel

/-! ### Histories, order agreement, permissions, and active laws -/

public theorem iffProjEta_history : History .standard iffProjEtaTheory :=
  History.empty.step (EqualityModel.Order.checked Theory.init check_iffProjEta_empty).2

public theorem eqIffProjEta_history : History .standard eqIffProjEta :=
  EqualityModel.Order.base_history.step
    (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffProjEta_base).2

public theorem iffProjEtaEq_history : History .standard iffProjEtaEq :=
  iffProjEta_history.step
    (EqualityModel.Order.checked iffProjEta_history.valid check_eq_iffProjEta).2

public theorem agreement_projEta :
    Revision.FamilyAgreement.Agreement eqIffProjEta iffProjEtaEq :=
  Revision.FamilyAgreement.both_orders Theory.init
    (EqualityModel.Order.checked Theory.init equality).1
    (EqualityModel.Order.checked Theory.init check_iffProjEta_empty).1
    EqualityModel.Order.base_history.valid iffProjEta_history.valid
    (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffProjEta_base).1
    (EqualityModel.Order.checked iffProjEta_history.valid check_eq_iffProjEta).1

public theorem holds_in_both_projEta {U : Nat} {s : DefinitionSafety}
    {Γ : List LocalDecl} {x y T : Expr} :
    Derives eqIffProjEta U s Γ x y T ↔ Derives iffProjEtaEq U s Γ x y T :=
  agreement_projEta.same

public theorem eqIffFull_history : History .standard eqIffFull :=
  EqualityModel.Order.base_history.step
    (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffFull_base).2

public theorem iffFullEq_history : History .standard iffFullEq :=
  iffTheory_history.step
    (EqualityModel.Order.checked iffTheory_history.valid check_eq_iffFull).2

private theorem check_iffFull_empty :
    Revision.Core.checkBlock .standard Theory.empty [] 60 iffRequest = true := by
  decide +kernel

public theorem agreement_full :
    Revision.FamilyAgreement.Agreement eqIffFull iffFullEq :=
  Revision.FamilyAgreement.both_orders Theory.init
    (EqualityModel.Order.checked Theory.init equality).1
    (EqualityModel.Order.checked Theory.init check_iffFull_empty).1
    EqualityModel.Order.base_history.valid iffTheory_history.valid
    (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffFull_base).1
    (EqualityModel.Order.checked iffTheory_history.valid check_eq_iffFull).1

public theorem holds_in_both_full {U : Nat} {s : DefinitionSafety}
    {Γ : List LocalDecl} {x y T : Expr} :
    Derives eqIffFull U s Γ x y T ↔ Derives iffFullEq U s Γ x y T :=
  agreement_full.same

public theorem allFourProjEta_history : History .standard allFourProjEta :=
  QuotEqualityModel.forwardQuot_history.step
    (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
      check_iffProjEta_forwardQuot).2

public theorem allFourFull_history : History .standard allFourFull :=
  QuotEqualityModel.forwardQuot_history.step
    (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
      check_iffFull_forwardQuot).2

public theorem eqIffProjEta_from_eq : Grows base eqIffProjEta :=
  ((EqualityModel.Order.checked EqualityModel.Order.base_history.valid
    check_iffProjEta_base).2.preserves EqualityModel.Order.base_history.valid).1

public theorem eqIffFull_from_eq : Grows base eqIffFull :=
  ((EqualityModel.Order.checked EqualityModel.Order.base_history.valid
    check_iffFull_base).2.preserves EqualityModel.Order.base_history.valid).1

public theorem iffFullEq_from_iff : Grows iffTheory iffFullEq :=
  ((EqualityModel.Order.checked iffTheory_history.valid
    check_eq_iffFull).2.preserves iffTheory_history.valid).1

public theorem eqIffFull_from_iff : Grows iffTheory eqIffFull :=
  iffFullEq_from_iff.trans agreement_full.backward

public theorem allFourProjEta_from_forwardQuot :
    Grows QuotEqualityModel.forwardQuot allFourProjEta :=
  ((EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
    check_iffProjEta_forwardQuot).2.preserves QuotEqualityModel.forwardQuot_history.valid).1

public theorem allFourFull_from_forwardQuot :
    Grows QuotEqualityModel.forwardQuot allFourFull :=
  ((EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
    check_iffFull_forwardQuot).2.preserves QuotEqualityModel.forwardQuot_history.valid).1

private theorem iffProjEta_index (n : Name) :
    iffProjEta.lookup n = if nameEqB iffName n then some iffSmallFeat else none := by
  change Option.map Prod.snd
    (List.find? (fun p => nameEqB p.1.name n) [(StdAxioms.iffDecl.types[0], iffSmallFeat)]) = _
  simp only [List.find?]
  change Option.map Prod.snd
    (match nameEqB iffName n with
     | true => some (StdAxioms.iffDecl.types[0], iffSmallFeat)
     | false => none) = _
  cases nameEqB iffName n <;> rfl

private theorem iffRequest_index (n : Name) :
    iffRequest.lookup n = if nameEqB iffName n then some dataRecord else none := by
  change Option.map Prod.snd
    (List.find? (fun p => nameEqB p.1.name n) [(StdAxioms.iffDecl.types[0], dataRecord)]) = _
  simp only [List.find?]
  change Option.map Prod.snd
    (match nameEqB iffName n with
     | true => some (StdAxioms.iffDecl.types[0], dataRecord)
     | false => none) = _
  cases nameEqB iffName n <;> rfl

private theorem addFamily_allow_iff {t : Theory} {r : Request} {f : Features}
    (hrev : t.revision = .v438)
    (hidx : ∀ n, r.lookup n = if nameEqB iffName n then some f else none)
    (ht : ∀ n, t.allow Features.projections n = false ∧ t.allow Features.eta n = false)
    (hproj : f.projections = true) (heta : f.eta = true) :
    (∀ n, (addFamily t r).allow Features.projections n = nameEqB iffName n) ∧
    (∀ n, (addFamily t r).allow Features.eta n = nameEqB iffName n) := by
  constructor <;> intro n
  · unfold Theory.allow
    have hrev' : (addFamily t r).revision = .v438 := hrev
    rw [hrev']
    change (false || Option.any Features.projections (r.extend t.index n)) = _
    unfold Request.extend
    rw [hidx n]
    cases h : nameEqB iffName n
    · have h1 := (ht n).1
      unfold Theory.allow at h1
      rw [hrev] at h1
      simpa using h1
    · simp [hproj]
  · unfold Theory.allow
    have hrev' : (addFamily t r).revision = .v438 := hrev
    rw [hrev']
    change (false || Option.any Features.eta (r.extend t.index n)) = _
    unfold Request.extend
    rw [hidx n]
    cases h : nameEqB iffName n
    · have h1 := (ht n).2
      unfold Theory.allow at h1
      rw [hrev] at h1
      simpa using h1
    · simp [heta]

public theorem eqIffProjEta_permissions :
    eqIffProjEta.allow Features.projections iffName = true ∧
    eqIffProjEta.allow Features.eta iffName = true ∧
    eqIffProjEta.allow Features.projections eqName = false ∧
    eqIffProjEta.allow Features.eta eqName = false := by
  have h := addFamily_allow_iff rfl iffProjEta_index base_flags rfl rfl
  exact ⟨by rw [h.1]; decide, by rw [h.2]; decide, by rw [h.1]; decide, by rw [h.2]; decide⟩

public theorem eqIffFull_permissions :
    eqIffFull.allow Features.projections iffName = true ∧
    eqIffFull.allow Features.eta iffName = true ∧
    eqIffFull.allow Features.projections eqName = false ∧
    eqIffFull.allow Features.eta eqName = false := by
  have h := addFamily_allow_iff rfl iffRequest_index base_flags rfl rfl
  exact ⟨by rw [h.1]; decide, by rw [h.2]; decide, by rw [h.1]; decide, by rw [h.2]; decide⟩

public theorem allFourProjEta_permissions :
    allFourProjEta.allow Features.projections iffName = true ∧
    allFourProjEta.allow Features.eta iffName = true ∧
    allFourProjEta.allow Features.projections eqName = false ∧
    allFourProjEta.allow Features.eta eqName = false := by
  have hfq : ∀ n, QuotEqualityModel.forwardQuot.allow Features.projections n = false ∧
      QuotEqualityModel.forwardQuot.allow Features.eta n = false :=
    fun n => ⟨QuotEqualityModel.forwardQuot_fragment.noProject n,
      QuotEqualityModel.forwardQuot_fragment.noExpand n⟩
  have h := addFamily_allow_iff rfl iffProjEta_index hfq rfl rfl
  exact ⟨by rw [h.1]; decide, by rw [h.2]; decide, by rw [h.1]; decide, by rw [h.2]; decide⟩

public theorem allFourFull_permissions :
    allFourFull.allow Features.projections iffName = true ∧
    allFourFull.allow Features.eta iffName = true ∧
    allFourFull.allow Features.projections eqName = false ∧
    allFourFull.allow Features.eta eqName = false := by
  have hfq : ∀ n, QuotEqualityModel.forwardQuot.allow Features.projections n = false ∧
      QuotEqualityModel.forwardQuot.allow Features.eta n = false :=
    fun n => ⟨QuotEqualityModel.forwardQuot_fragment.noProject n,
      QuotEqualityModel.forwardQuot_fragment.noExpand n⟩
  have h := addFamily_allow_iff rfl iffRequest_index hfq rfl rfl
  exact ⟨by rw [h.1]; decide, by rw [h.2]; decide, by rw [h.1]; decide, by rw [h.2]; decide⟩

private theorem iffProjEta_computations_nil : iffProjEta.computations = [] := rfl
private theorem iffRequest_computations_eq : iffRequest.computations = [iffIotaEqn] := rfl

private theorem iffRequest_active_eq (idx : Name → Option Features) :
    iffRequest.active (iffRequest.extend idx) = [(iffName, iffIotaEqn)] := by
  have h1 : iffRequest.extend idx iffName = some dataRecord := by
    unfold Request.extend; rw [iffRequest_index]; rfl
  have htagged : iffRequest.tagged = [(iffName, iffIotaEqn)] := rfl
  unfold Request.active
  rw [htagged]
  simp only [List.filter]
  have hus : Request.usable (iffRequest.extend idx) (iffName, iffIotaEqn) = true := by
    unfold Request.usable
    rw [h1]
    rfl
  rw [hus]

public theorem eqIffProjEta_laws {law : Equation} :
    eqIffProjEta.equations law ↔ law = eqIotaEqn := by
  constructor
  · intro active
    rcases (family_equations EqualityModel.Order.base_history.valid
      (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffProjEta_base).1
      eqIffProjEta_history.valid).mp active with earlier | fresh
    · exact base_law.mp earlier
    · obtain ⟨pair, member, rfl⟩ := List.mem_map.mp fresh
      have present := Request.member member
      rw [iffProjEta_computations_nil] at present
      cases present
  · rintro rfl
    exact eqIffProjEta_from_eq.laws (base_law.mpr rfl)

public theorem iffProjEtaEq_laws {law : Equation} :
    iffProjEtaEq.equations law ↔ law = eqIotaEqn :=
  ⟨fun h => eqIffProjEta_laws.mp (agreement_projEta.backward.laws h),
   fun h => agreement_projEta.forward.laws (eqIffProjEta_laws.mpr h)⟩

public theorem iffTheory_laws {law : Equation} :
    iffTheory.equations law ↔ law = iffIotaEqn := by
  have hreg := iffRequest_active_eq Theory.empty.index
  constructor
  · rintro ⟨_, prior | ⟨_, _, used⟩, _⟩
    · contradiction
    · rw [hreg] at used
      exact (Prod.mk.inj (List.mem_singleton.mp used)).2
  · rintro rfl
    exact ⟨.recursor iffName, .inr ⟨_, rfl, by rw [hreg]; exact List.mem_cons_self⟩, rfl, by decide⟩

public theorem eqIffFull_laws {law : Equation} :
    eqIffFull.equations law ↔ law = eqIotaEqn ∨ law = iffIotaEqn := by
  constructor
  · intro active
    rcases (family_equations EqualityModel.Order.base_history.valid
      (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffFull_base).1
      eqIffFull_history.valid).mp active with earlier | fresh
    · exact .inl (base_law.mp earlier)
    · obtain ⟨pair, member, rfl⟩ := List.mem_map.mp fresh
      have present := Request.member member
      rw [iffRequest_computations_eq] at present
      exact .inr (List.mem_singleton.mp present)
  · rintro (rfl | rfl)
    · exact eqIffFull_from_eq.laws (base_law.mpr rfl)
    · exact eqIffFull_from_iff.laws (iffTheory_laws.mpr rfl)

public theorem iffFullEq_laws {law : Equation} :
    iffFullEq.equations law ↔ law = eqIotaEqn ∨ law = iffIotaEqn :=
  ⟨fun h => eqIffFull_laws.mp (agreement_full.backward.laws h),
   fun h => agreement_full.forward.laws (eqIffFull_laws.mpr h)⟩

public theorem allFourProjEta_laws {law : Equation} :
    allFourProjEta.equations law ↔
      law = eqIotaEqn ∨ law = natRecZeroEq ∨ law = natRecSuccEq ∨ law = quotEqn := by
  constructor
  · intro active
    rcases (family_equations QuotEqualityModel.forwardQuot_history.valid
      (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
        check_iffProjEta_forwardQuot).1
      allFourProjEta_history.valid).mp active with earlier | fresh
    · exact QuotEqualityModel.forwardQuot_laws.mp earlier
    · obtain ⟨pair, member, rfl⟩ := List.mem_map.mp fresh
      have present := Request.member member
      rw [iffProjEta_computations_nil] at present
      cases present
  · intro h
    exact allFourProjEta_from_forwardQuot.laws (QuotEqualityModel.forwardQuot_laws.mpr h)

public theorem allFourFull_laws {law : Equation} :
    allFourFull.equations law ↔
      law = eqIotaEqn ∨ law = iffIotaEqn ∨ law = natRecZeroEq ∨ law = natRecSuccEq ∨ law = quotEqn := by
  constructor
  · intro active
    rcases (family_equations QuotEqualityModel.forwardQuot_history.valid
      (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
        check_iffFull_forwardQuot).1
      allFourFull_history.valid).mp active with earlier | fresh
    · rcases QuotEqualityModel.forwardQuot_laws.mp earlier with h | h
      · exact .inl h
      · exact .inr (.inr h)
    · obtain ⟨pair, member, rfl⟩ := List.mem_map.mp fresh
      have present := Request.member member
      rw [iffRequest_computations_eq] at present
      exact .inr (.inl (List.mem_singleton.mp present))
  · rintro (rfl | rfl | hrest)
    · exact allFourFull_from_forwardQuot.laws (QuotEqualityModel.forwardQuot_laws.mpr (.inl rfl))
    · exact ⟨.recursor iffName,
        .inr ⟨_, rfl, by rw [iffRequest_active_eq]; exact List.mem_cons_self⟩,
        rfl, by
          unfold Theory.allow
          change (false || Option.any Features.large (iffRequest.extend QuotEqualityModel.forwardQuot.index iffName)) = true
          unfold Request.extend; rw [iffRequest_index]; rfl⟩
    · exact allFourFull_from_forwardQuot.laws (QuotEqualityModel.forwardQuot_laws.mpr (.inr hrest))

/-! ### Generic `Iff` `Prop`-field proof (zero rank overhead!) and opaque-records helpers -/

private theorem addFamily_opaque {t : Theory} {r : Request} (hrev : t.revision = .v438)
    (ht : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none)
    (hr : ∀ i ∈ r.records, i.hideProof.deltaValue? = none)
    {c : Name} {ci : ConstInfo} (hit : (addFamily t r).visible.lookup c = some ci) :
    ci.deltaValue? = none := by
  have hrev' : (addFamily t r).revision = .v438 := hrev
  rw [Theory.visible, hrev'] at hit
  change ((r.records.foldl Env.extend t.env).lookup c).map ConstInfo.hideProof = some ci at hit
  obtain ⟨entry, h, rfl⟩ := Option.map_eq_some_iff.mp hit
  rcases Env.lookup_foldl_extend h with ⟨mem, rfl⟩ | prior
  · exact hr entry mem
  · apply ht
    rw [Theory.visible, hrev]
    change (t.env.lookup c).map ConstInfo.hideProof = _
    rw [prior]; rfl

private theorem iffProjEta_records_opaque :
    ∀ i ∈ iffProjEta.records, i.hideProof.deltaValue? = none := by
  change ∀ i ∈ [_, _, _], _
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl) <;> rfl

private theorem iffRequest_records_opaque :
    ∀ i ∈ iffRequest.records, i.hideProof.deltaValue? = none := by
  change ∀ i ∈ [_, _, _], _
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl) <;> rfl

private theorem addFamily_iff_lookups {t : Theory} {r : Request} (hrev : t.revision = .v438)
    (hmem1 : iffIndInfo ∈ r.records) (hmem2 : iffIntroInfo ∈ r.records)
    (hdist : (r.records.map ConstInfo.name).Nodup) :
    (addFamily t r).visible.lookup iffName = some iffIndInfo ∧
    (addFamily t r).visible.lookup iffIntroName = some iffIntroInfo := by
  have hrev' : (addFamily t r).revision = .v438 := hrev
  refine ⟨?_, ?_⟩
  · rw [Theory.visible, hrev']
    change ((r.records.foldl Env.extend t.env).lookup iffIndInfo.name).map ConstInfo.hideProof = some iffIndInfo
    rw [Env.lookup_foldl_extend_of_mem hdist hmem1]; rfl
  · rw [Theory.visible, hrev']
    change ((r.records.foldl Env.extend t.env).lookup iffIntroInfo.name).map ConstInfo.hideProof = some iffIntroInfo
    rw [Env.lookup_foldl_extend_of_mem hdist hmem2]; rfl

private theorem iffProjEta_mem_ind : iffIndInfo ∈ iffProjEta.records := .head _
private theorem iffProjEta_mem_intro : iffIntroInfo ∈ iffProjEta.records := .tail _ (.head _)
private theorem iffRequest_mem_ind : iffIndInfo ∈ iffRequest.records := .head _
private theorem iffRequest_mem_intro : iffIntroInfo ∈ iffRequest.records := .tail _ (.head _)
private theorem iffRequest_mem_rec : iffRecInfo ∈ iffRequest.records := .tail _ (.tail _ (.head _))

private theorem addFamily_iffRec_lookup {t : Theory} (hrev : t.revision = .v438)
    (hdist : (iffRequest.records.map ConstInfo.name).Nodup) :
    (addFamily t iffRequest).visible.lookup (recName iffName) = some iffRecInfo := by
  have hrev' : (addFamily t iffRequest).revision = .v438 := hrev
  rw [Theory.visible, hrev']
  change ((iffRequest.records.foldl Env.extend t.env).lookup iffRecInfo.name).map ConstInfo.hideProof = some iffRecInfo
  rw [Env.lookup_foldl_extend_of_mem hdist iffRequest_mem_rec]; rfl

private theorem arrow_prop_der {t : Theory} {U : Nat} {Γ : List LocalDecl} {A B : Expr}
    (ha : Derives t U .safe Γ A A (.sort .zero))
    (hb : Derives t U .safe (.cdecl A :: Γ) B B (.sort .zero)) :
    Derives t U .safe Γ (.forallE A B) (.forallE A B) (.sort .zero) :=
  .defeqDF (.sortDF (l := .imax .zero .zero) (l' := .zero) ⟨trivial, trivial⟩ trivial VLevel.imax_zero)
    (.forallEDF ha hb)

/-- Universal `Prop`-field proof for any `.v438` closed theory `t` whose sole projecting
inductive is `Iff` (with `iffIndInfo` and `iffIntroInfo` visible). Because `Iff.intro`'s
two fields `a → b` and `b → a` mention zero constants, they are formed at `.sort .zero`
in `belowTheory t (fun _ => 0) 0` directly. -/
private theorem iff_only_ranked {t : Theory} (hrev : t.revision = .v438)
    (hclosed : EnvClosed t.visible t.equations)
    (honly : ∀ n, t.allow Features.projections n = nameEqB iffName n)
    (hl_ind : t.visible.lookup iffName = some iffIndInfo)
    (hl_ctor : t.visible.lookup iffIntroName = some iffIntroInfo) :
    PropFieldRanked t := by
  refine ⟨fun _ => 0, 1, fun _ _ _ => Nat.zero_lt_one, ?_⟩
  intro tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i ΔC BC
    grant hl hlc hΔC hi _ hls
  rw [honly tn] at grant
  have htn : tn = iffName := (nameEqB_iff.mp grant).symm
  subst htn
  have h1 := Option.some.inj (hl.symm.trans hl_ind)
  cases h1
  have h2 := Option.some.inj (hlc.symm.trans hl_ctor)
  injection h2 with _ hctorU htyEq _ _ _ hnF _
  subst hctorU; subst hnF
  cases ls with
  | cons _ _ => cases hls
  | nil =>
    have hΔC_eq : ΔC = [.sort .zero, .sort .zero, .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)] := by
      change ΔC.length = 4 at hΔC
      match ΔC with
      | [x₁, x₂, x₃, x₄] =>
        simp only [Expr.forallTel] at htyEq
        change Expr.forallE x₁ (Expr.forallE x₂ (Expr.forallE x₃ (Expr.forallE x₄ BC))) =
          .forallE (.sort .zero) (.forallE (.sort .zero)
            (.forallE (.forallE (.bvar 1) (.bvar 1))
              (.forallE (.forallE (.bvar 1) (.bvar 3))
                ((Expr.const iffName []).appN [.bvar 3, .bvar 2])))) at htyEq
        injection htyEq with e1 htyEq; injection htyEq with e2 htyEq
        injection htyEq with e3 htyEq; injection htyEq with e4 _
        subst e1; subst e2; subst e3; subst e4; rfl
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hΔC
    subst hΔC_eq
    have hcl0 : EnvClosed (belowTheory t (fun _ => 0) 0).visible
        (belowTheory t (fun _ => 0) 0).equations :=
      ShapeSoundCore.below_closed_of_closed hrev hclosed (fun _ => 0) 0
    refine ⟨by rw [htyEq]; change Expr.LevelWF 0 iffIntroInfo.type; decide, ?_⟩
    have hi2 : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    rcases hi2 with rfl | rfl
    · change Derives (belowTheory t (fun _ => 0) 0) U .safe
        [.cdecl (.sort .zero), .cdecl (.sort .zero)]
        (.forallE (.bvar 1) (.bvar 1)) (.forallE (.bvar 1) (.bvar 1)) (.sort .zero)
      have ha : Derives (belowTheory t (fun _ => 0) 0) U .safe
          [.cdecl (.sort .zero), .cdecl (.sort .zero)] (.bvar 1) (.bvar 1) (.sort .zero) := by
        simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory t (fun _ => 0) 0)
          (U := U) (safety := .safe) (Γ := [.cdecl (.sort .zero), .cdecl (.sort .zero)]) (.succ .zeroC)
      have hb : Derives (belowTheory t (fun _ => 0) 0) U .safe
          [.cdecl (.sort .zero), .cdecl (.sort .zero)] (.bvar 0) (.bvar 0) (.sort .zero) := by
        simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory t (fun _ => 0) 0)
          (U := U) (safety := .safe) (Γ := [.cdecl (.sort .zero), .cdecl (.sort .zero)]) .zeroC
      exact arrow_prop_der ha
        (by simpa [Expr.lift, Expr.liftN] using hb.weak hcl0 (.cdecl (.bvar 1)))
    · change Derives (belowTheory t (fun _ => 0) 0) U .safe
        [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)]
        (.forallE (.bvar 1) (.bvar 3)) (.forallE (.bvar 1) (.bvar 3)) (.sort .zero)
      have ha : Derives (belowTheory t (fun _ => 0) 0) U .safe
          [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)]
          (.bvar 2) (.bvar 2) (.sort .zero) := by
        simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory t (fun _ => 0) 0)
          (U := U) (safety := .safe)
          (Γ := [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)])
          (.succ (.succ .zeroC))
      have hb : Derives (belowTheory t (fun _ => 0) 0) U .safe
          [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)]
          (.bvar 1) (.bvar 1) (.sort .zero) := by
        simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory t (fun _ => 0) 0)
          (U := U) (safety := .safe)
          (Γ := [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)])
          (.succ .zeroC)
      exact arrow_prop_der hb
        (by simpa [Expr.lift, Expr.liftN] using ha.weak hcl0 (.cdecl (.bvar 1)))

/-! ### Control A: `Eq + Iff (projections = true, eta = true, large = false)` — only `eqIotaEqn` -/

public theorem eqIffProjEta_fragment : PropStructFragment eqIffProjEta where
  extendsEq := eqIffProjEta_from_eq
  closed := eqIffProjEta_history.valid.hidden
  noDelta := fun _ _ hit => addFamily_opaque rfl (fun _ _ h => base_opaque h) iffProjEta_records_opaque hit
  ranked := by
    have hlook := addFamily_iff_lookups (t := base) rfl iffProjEta_mem_ind iffProjEta_mem_intro
      (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffProjEta_base).1.distinct
    exact iff_only_ranked rfl eqIffProjEta_history.valid.hidden
      (addFamily_allow_iff rfl iffProjEta_index base_flags rfl rfl).1 hlook.1 hlook.2

public theorem iffProjEtaEq_fragment : PropStructFragment iffProjEtaEq where
  extendsEq := eqIffProjEta_from_eq.trans agreement_projEta.forward
  closed := iffProjEtaEq_history.valid.hidden
  noDelta := fun _ _ hit => eqIffProjEta_fragment.noDelta (agreement_projEta.backward.visible.lookup hit)
  ranked := by
    have hlook := addFamily_iff_lookups (t := base) rfl iffProjEta_mem_ind iffProjEta_mem_intro
      (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffProjEta_base).1.distinct
    exact iff_only_ranked rfl iffProjEtaEq_history.valid.hidden
      (fun n => by rw [← agreement_projEta.allow]; exact (addFamily_allow_iff rfl iffProjEta_index base_flags rfl rfl).1 n)
      (agreement_projEta.forward.visible.lookup hlook.1)
      (agreement_projEta.forward.visible.lookup hlook.2)

private theorem empty_single_ctor_bot {t : Theory} :
    ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, EqualityModel.empty m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, EqualityModel.empty m ctorNm ls → m ≤ TShape.bot) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩

/-- `WithRec empty` `PropStructModel` on `eqIffProjEta` (active `Eq.iota`, genuine `Iff`
projections and structure eta, zero extra equations). -/
public theorem eqIffProjEta_withRec : PropStructModel (WithRec EqualityModel.empty) eqIffProjEta :=
  eqIffProjEta_fragment.adjoin empty_independent
    (history_grows_empty eqIffProjEta_history)
    (fun _ law => .inl (eqIffProjEta_laws.mp law)) empty_single_ctor_bot

/-- Typed diagonal `EqualitySupport.Indexed empty` `PropStructModel` on `eqIffProjEta`. -/
public theorem eqIffProjEta_indexed : PropStructModel (Indexed EqualityModel.empty) eqIffProjEta :=
  eqIffProjEta_fragment.install empty_independent
    (history_grows_empty eqIffProjEta_history)
    (fun _ law => .inl (eqIffProjEta_laws.mp law)) empty_single_ctor_bot

public theorem iffProjEtaEq_withRec : PropStructModel (WithRec EqualityModel.empty) iffProjEtaEq :=
  iffProjEtaEq_fragment.adjoin empty_independent
    (history_grows_empty iffProjEtaEq_history)
    (fun _ law => .inl (iffProjEtaEq_laws.mp law)) empty_single_ctor_bot

public theorem iffProjEtaEq_indexed : PropStructModel (Indexed EqualityModel.empty) iffProjEtaEq :=
  iffProjEtaEq_fragment.install empty_independent
    (history_grows_empty iffProjEtaEq_history)
    (fun _ law => .inl (iffProjEtaEq_laws.mp law)) empty_single_ctor_bot

/-- Genuine `structEta` derivation inside `eqIffProjEta` (witnessing active `eta = true`
and `projections = true` for `Iff` alongside active `Eq.iota`). -/
public theorem eqIffProjEta_structEta {U : Nat} :
    let Γ : List LocalDecl :=
      [.cdecl ((Expr.const iffName []).appN [.bvar 1, .bvar 0]),
       .cdecl (.sort .zero), .cdecl (.sort .zero)]
    Derives eqIffProjEta U .safe Γ
      (.bvar 0)
      ((Expr.const iffIntroName []).appN [.bvar 2, .bvar 1, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])
      ((Expr.const iffName []).appN [.bvar 2, .bvar 1]) := by
  intro Γ
  have hlook := addFamily_iff_lookups (t := base) rfl iffProjEta_mem_ind iffProjEta_mem_intro
    (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffProjEta_base).1.distinct
  have hcl := eqIffProjEta_history.valid.hidden
  have hI_at : ∀ Δ, Derives eqIffProjEta U .safe Δ (.const iffName []) (.const iffName [])
      (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) := fun Δ => by
    simpa [iffIndInfo, ConstInfo.type, Block.typeInfo, StdAxioms.iffDecl, Expr.instL, VLevel.inst] using
      Derives.constDF (t := eqIffProjEta) (U := U) (safety := .safe) (Γ := Δ)
        hlook.1 (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
  have hC_at : Derives eqIffProjEta U .safe Γ (.const iffIntroName []) (.const iffIntroName [])
      (.forallE (.sort .zero) (.forallE (.sort .zero)
        (.forallE (.forallE (.bvar 1) (.bvar 1))
          (.forallE (.forallE (.bvar 1) (.bvar 3))
            ((Expr.const iffName []).appN [.bvar 3, .bvar 2]))))) :=
    Derives.constDF (t := eqIffProjEta) (U := U) (safety := .safe) (Γ := Γ)
      hlook.2 (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
  have ha : Derives eqIffProjEta U .safe Γ (.bvar 2) (.bvar 2) (.sort .zero) := by
    simpa [Γ, Expr.lift, Expr.liftN] using Derives.bvar (t := eqIffProjEta) (U := U) (safety := .safe)
      (Γ := Γ) (.succ (.succ .zeroC))
  have hb : Derives eqIffProjEta U .safe Γ (.bvar 1) (.bvar 1) (.sort .zero) := by
    simpa [Γ, Expr.lift, Expr.liftN] using Derives.bvar (t := eqIffProjEta) (U := U) (safety := .safe)
      (Γ := Γ) (.succ .zeroC)
  have hs : Derives eqIffProjEta U .safe Γ (.bvar 0) (.bvar 0)
      ((Expr.const iffName []).appN [.bvar 2, .bvar 1]) := by
    simpa [Γ, Expr.lift, Expr.liftN, Expr.appN] using Derives.bvar (t := eqIffProjEta) (U := U)
      (safety := .safe) (Γ := Γ) .zeroC
  have hIffTy : Derives eqIffProjEta U .safe Γ
      ((Expr.const iffName []).appN [.bvar 2, .bvar 1])
      ((Expr.const iffName []).appN [.bvar 2, .bvar 1]) (.sort .zero) := by
    have h1 := Derives.appDF (hI_at Γ) ha
    have h2 := Derives.appDF (by simpa [Expr.inst] using h1) hb
    simpa [Expr.appN, Expr.inst] using h2
  have hmpTy : Derives eqIffProjEta U .safe Γ (.forallE (.bvar 2) (.bvar 2))
      (.forallE (.bvar 2) (.bvar 2)) (.sort .zero) :=
    arrow_prop_der ha (by simpa [Expr.lift, Expr.liftN] using hb.weak hcl (.cdecl (.bvar 2)))
  have hmprTy : Derives eqIffProjEta U .safe Γ (.forallE (.bvar 1) (.bvar 3))
      (.forallE (.bvar 1) (.bvar 3)) (.sort .zero) :=
    arrow_prop_der hb (by simpa [Expr.lift, Expr.liftN] using ha.weak hcl (.cdecl (.bvar 1)))
  let b0 : Expr := .forallE (.sort .zero)
    (.forallE (.forallE (.bvar 1) (.bvar 1))
      (.forallE (.forallE (.bvar 1) (.bvar 3)) ((Expr.const iffName []).appN [.bvar 3, .bvar 2])))
  let c0 : Expr := .forallE (.sort .zero) b0
  let b1 : Expr := .forallE (.forallE (.bvar 3) (.bvar 1))
    (.forallE (.forallE (.bvar 1) (.bvar 5)) ((Expr.const iffName []).appN [.bvar 5, .bvar 2]))
  let c1 : Expr := .forallE (.sort .zero) b1
  let b2 : Expr := .forallE (.forallE (.bvar 2) (.bvar 4))
    ((Expr.const iffName []).appN [.bvar 4, .bvar 3])
  let c2 : Expr := .forallE (.forallE (.bvar 2) (.bvar 2)) b2
  let c3 : Expr := .forallE (.forallE (.bvar 1) (.bvar 3))
    ((Expr.const iffName []).appN [.bvar 3, .bvar 2])
  have hProj0 : Derives eqIffProjEta U .safe Γ (.proj iffName 0 (.bvar 0))
      (.proj iffName 0 (.bvar 0)) (.forallE (.bvar 2) (.bvar 2)) := by
    refine Derives.projLiteral (tn := iffName) (ΓT := [.sort .zero, .sort .zero])
      (ΔC := [.sort .zero, .sort .zero, .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)])
      (lT := .zero) (BC := (Expr.const iffName []).appN [.bvar 3, .bvar 2]) (ls := [])
      (params := [.bvar 2, .bvar 1]) (indices := []) (rTys := [c0, c1, c2])
      (stepDoms := [.sort .zero, .sort .zero]) (stepBodies := [b0, b1])
      (finalBody := b2) (fieldLvl := .zero)
      eqIffProjEta_permissions.1 hlook.1 hlook.2 rfl rfl (by decide) rfl rfl rfl rfl
      (by intro _ hm; cases hm) (by decide) hIffTy hs rfl rfl rfl rfl ?_ ?_ ?_ rfl hmpTy
      (fun _ h => h)
    · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro j hge; omega
  have hProj1 : Derives eqIffProjEta U .safe Γ (.proj iffName 1 (.bvar 0))
      (.proj iffName 1 (.bvar 0)) (.forallE (.bvar 1) (.bvar 3)) := by
    refine Derives.projLiteral (tn := iffName) (ΓT := [.sort .zero, .sort .zero])
      (ΔC := [.sort .zero, .sort .zero, .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)])
      (lT := .zero) (BC := (Expr.const iffName []).appN [.bvar 3, .bvar 2]) (ls := [])
      (params := [.bvar 2, .bvar 1]) (indices := []) (rTys := [c0, c1, c2, c3])
      (stepDoms := [.sort .zero, .sort .zero, .forallE (.bvar 2) (.bvar 2)])
      (stepBodies := [b0, b1, b2])
      (finalBody := (Expr.const iffName []).appN [.bvar 3, .bvar 2])
      (fieldLvl := .zero)
      eqIffProjEta_permissions.1 hlook.1 hlook.2 rfl rfl (by decide) rfl rfl rfl rfl
      (by intro _ hm; cases hm) (by decide) hIffTy hs rfl rfl rfl rfl ?_ ?_ ?_ rfl hmprTy
      (fun _ h => h)
    · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    · intro j hge _ hhas
      match j with
      | ⟨2, _⟩ => simp [b2, Expr.hasLooseBVar, Expr.appN] at hhas
  have hRhs : Derives eqIffProjEta U .safe Γ
      ((Expr.const iffIntroName []).appN [.bvar 2, .bvar 1, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])
      ((Expr.const iffIntroName []).appN [.bvar 2, .bvar 1, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])
      ((Expr.const iffName []).appN [.bvar 2, .bvar 1]) := by
    have a1 := Derives.appDF hC_at ha
    have a2 := Derives.appDF (by simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] using a1) hb
    have a3 := Derives.appDF (by simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] using a2) hProj0
    have a4 := Derives.appDF (by simpa [Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] using a3) hProj1
    simpa [Expr.appN, Expr.inst, Expr.instVar, Expr.liftN] using a4
  exact Derives.structEta (tn := iffName) (ctorNm := iffIntroName)
    (ΔC := [.sort .zero, .sort .zero, .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)])
    (BC := (Expr.const iffName []).appN [.bvar 3, .bvar 2])
    (ls := []) (params := [.bvar 2, .bvar 1]) (e := .bvar 0)
    eqIffProjEta_permissions.2.1 hlook.1 hlook.2 rfl rfl rfl hs hRhs

/-! ### Control B: `Eq + Full Prelude Iff (dataRecord: active Eq.iota + active Iff.iota)` -/

public theorem eqIffFull_fragment : PropStructFragment eqIffFull where
  extendsEq := eqIffFull_from_eq
  closed := eqIffFull_history.valid.hidden
  noDelta := fun _ _ hit => addFamily_opaque rfl (fun _ _ h => base_opaque h) iffRequest_records_opaque hit
  ranked := by
    have hlook := addFamily_iff_lookups (t := base) rfl iffRequest_mem_ind iffRequest_mem_intro
      (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffFull_base).1.distinct
    exact iff_only_ranked rfl eqIffFull_history.valid.hidden
      (addFamily_allow_iff rfl iffRequest_index base_flags rfl rfl).1 hlook.1 hlook.2

public theorem iffFullEq_fragment : PropStructFragment iffFullEq where
  extendsEq := eqIffFull_from_eq.trans agreement_full.forward
  closed := iffFullEq_history.valid.hidden
  noDelta := fun _ _ hit => eqIffFull_fragment.noDelta (agreement_full.backward.visible.lookup hit)
  ranked := by
    have hlook := addFamily_iff_lookups (t := base) rfl iffRequest_mem_ind iffRequest_mem_intro
      (EqualityModel.Order.checked EqualityModel.Order.base_history.valid check_iffFull_base).1.distinct
    exact iff_only_ranked rfl iffFullEq_history.valid.hidden
      (fun n => by rw [← agreement_full.allow]; exact (addFamily_allow_iff rfl iffRequest_index base_flags rfl rfl).1 n)
      (agreement_full.forward.visible.lookup hlook.1)
      (agreement_full.forward.visible.lookup hlook.2)

private theorem iffTheory_lookup_rec : iffTheory.visible.lookup (recName iffName) = some iffRecInfo := by
  have hdist := (EqualityModel.Order.checked Theory.init check_iffFull_empty).1.distinct
  exact addFamily_iffRec_lookup (t := Theory.empty) rfl hdist

public theorem withIffRec_empty_independent :
    Independent (WithIffRec EqualityModel.empty) iffTheory :=
  WithIffRec.independent empty_independent (history_grows_empty iffTheory_history) iffTheory_lookup_rec
    (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun _ h => .inl (iffTheory_laws.mp h))
    (fun _ h => by rcases h with ⟨_, imp, _⟩; cases imp)

private theorem withIffRec_single_ctor_bot {C : Constant} {t : Theory}
    (hrec : t.visible.lookup (recName iffName) = some iffRecInfo)
    (hC : ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, C m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, C m ctorNm ls → m ≤ TShape.bot)) :
    ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, WithIffRec C m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, WithIffRec C m ctorNm ls → m ≤ TShape.bot) := by
  intro tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC grant hl hlc
  obtain ⟨htn, hct⟩ := hC grant hl hlc
  refine ⟨?_, ?_⟩
  · intro m ls hm
    cases hm with
    | old _ hc => exact htn hc
    | recursor => rw [hl] at hrec; cases hrec
  · intro m ls hm
    cases hm with
    | old _ hc => exact hct hc
    | recursor => rw [hlc] at hrec; cases hrec

/-- `WithRec (WithIffRec empty)` `PropStructModel` on full Prelude `eqIffFull`
(active `Eq.iota` + active `Iff.iota` + genuine `Iff` projections + genuine `Iff` eta). -/
public theorem eqIffFull_withRec :
    PropStructModel (WithRec (WithIffRec EqualityModel.empty)) eqIffFull :=
  eqIffFull_fragment.adjoin withIffRec_empty_independent eqIffFull_from_iff
    (fun _ law => (eqIffFull_laws.mp law).imp_right iffTheory_laws.mpr)
    (withIffRec_single_ctor_bot (eqIffFull_from_iff.visible.lookup iffTheory_lookup_rec)
      empty_single_ctor_bot)

/-- Typed diagonal `Indexed (WithIffRec empty)` `PropStructModel` on full Prelude `eqIffFull`. -/
public theorem eqIffFull_indexed :
    PropStructModel (Indexed (WithIffRec EqualityModel.empty)) eqIffFull :=
  eqIffFull_fragment.install withIffRec_empty_independent eqIffFull_from_iff
    (fun _ law => (eqIffFull_laws.mp law).imp_right iffTheory_laws.mpr)
    (withIffRec_single_ctor_bot (eqIffFull_from_iff.visible.lookup iffTheory_lookup_rec)
      empty_single_ctor_bot)

public theorem iffFullEq_withRec :
    PropStructModel (WithRec (WithIffRec EqualityModel.empty)) iffFullEq :=
  iffFullEq_fragment.adjoin withIffRec_empty_independent iffFullEq_from_iff
    (fun _ law => (iffFullEq_laws.mp law).imp_right iffTheory_laws.mpr)
    (withIffRec_single_ctor_bot (iffFullEq_from_iff.visible.lookup iffTheory_lookup_rec)
      empty_single_ctor_bot)

public theorem iffFullEq_indexed :
    PropStructModel (Indexed (WithIffRec EqualityModel.empty)) iffFullEq :=
  iffFullEq_fragment.install withIffRec_empty_independent iffFullEq_from_iff
    (fun _ law => (iffFullEq_laws.mp law).imp_right iffTheory_laws.mpr)
    (withIffRec_single_ctor_bot (iffFullEq_from_iff.visible.lookup iffTheory_lookup_rec)
      empty_single_ctor_bot)

/-! ### Control C: Combined `Eq + Nat + Quot + Iff` (both `iffProjEta` and full `iffRequest`) -/

private theorem quotConst_not_iff {natOn : Bool} {c : Name}
    (hnq : c ≠ quotName ∧ c ≠ quotMkName ∧ c ≠ quotLiftName)
    (hnn : c ≠ natName ∧ c ≠ natZeroName ∧ c ≠ natSuccName ∧ c ≠ natRecName)
    (m : TShape) (ls : List VLevel) : ¬ QuotConst natOn m c ls := by
  have hnat : ¬ naturals m c ls := by
    intro h
    cases h with
    | natConst => exact hnn.1 rfl
    | natZero => exact hnn.2.1 rfl
    | natSucc => exact hnn.2.2.1 rfl
    | natRec => exact hnn.2.2.2 rfl
  cases natOn with
  | false => exact QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2
  | true =>
    rintro (hn | hq)
    · exact hnat hn
    · exact QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hq

private theorem quotConst_single_ctor_bot_iff {natOn : Bool} {t : Theory}
    (honly : ∀ n, t.allow Features.eta n = nameEqB iffName n)
    (hl_ind : t.visible.lookup iffName = some iffIndInfo) :
    ∀ ⦃tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC⦄,
      t.allow Features.eta tn = true →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm =
        some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      (∀ ⦃m ls⦄, QuotConst natOn m tn ls → m ≤ TShape.bot) ∧
      (∀ ⦃m ls⦄, QuotConst natOn m ctorNm ls → m ≤ TShape.bot) := by
  intro tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC grant hl _
  rw [honly tn] at grant
  have htn : tn = iffName := (nameEqB_iff.mp grant).symm
  subst htn
  cases Option.some.inj (hl.symm.trans hl_ind)
  refine ⟨fun _ _ h => (quotConst_not_iff
      ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
      ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
      _ _ h).elim,
    fun _ _ h => (quotConst_not_iff
      ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
      ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
      _ _ h).elim⟩

public theorem allFourProjEta_fragment : PropStructFragment allFourProjEta where
  extendsEq := QuotEqualityModel.forwardQuot_fragment.extendsEq.trans allFourProjEta_from_forwardQuot
  closed := allFourProjEta_history.valid.hidden
  noDelta := fun _ _ hit => addFamily_opaque rfl QuotEqualityModel.forwardQuot_fragment.noDelta
    iffProjEta_records_opaque hit
  ranked := by
    have hfq : ∀ n, QuotEqualityModel.forwardQuot.allow Features.projections n = false ∧
        QuotEqualityModel.forwardQuot.allow Features.eta n = false :=
      fun n => ⟨QuotEqualityModel.forwardQuot_fragment.noProject n,
        QuotEqualityModel.forwardQuot_fragment.noExpand n⟩
    have hlook := addFamily_iff_lookups (t := QuotEqualityModel.forwardQuot) rfl
      iffProjEta_mem_ind iffProjEta_mem_intro
      (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
        check_iffProjEta_forwardQuot).1.distinct
    exact iff_only_ranked rfl allFourProjEta_history.valid.hidden
      (addFamily_allow_iff rfl iffProjEta_index hfq rfl rfl).1 hlook.1 hlook.2

public theorem allFourFull_fragment : PropStructFragment allFourFull where
  extendsEq := QuotEqualityModel.forwardQuot_fragment.extendsEq.trans allFourFull_from_forwardQuot
  closed := allFourFull_history.valid.hidden
  noDelta := fun _ _ hit => addFamily_opaque rfl QuotEqualityModel.forwardQuot_fragment.noDelta
    iffRequest_records_opaque hit
  ranked := by
    have hfq : ∀ n, QuotEqualityModel.forwardQuot.allow Features.projections n = false ∧
        QuotEqualityModel.forwardQuot.allow Features.eta n = false :=
      fun n => ⟨QuotEqualityModel.forwardQuot_fragment.noProject n,
        QuotEqualityModel.forwardQuot_fragment.noExpand n⟩
    have hlook := addFamily_iff_lookups (t := QuotEqualityModel.forwardQuot) rfl
      iffRequest_mem_ind iffRequest_mem_intro
      (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
        check_iffFull_forwardQuot).1.distinct
    exact iff_only_ranked rfl allFourFull_history.valid.hidden
      (addFamily_allow_iff rfl iffRequest_index hfq rfl rfl).1 hlook.1 hlook.2

public theorem allFourProjEta_withRec :
    PropStructModel (WithRec (QuotConst true)) allFourProjEta := by
  have hfq : ∀ n, QuotEqualityModel.forwardQuot.allow Features.projections n = false ∧
      QuotEqualityModel.forwardQuot.allow Features.eta n = false :=
    fun n => ⟨QuotEqualityModel.forwardQuot_fragment.noProject n,
      QuotEqualityModel.forwardQuot_fragment.noExpand n⟩
  have hlook := addFamily_iff_lookups (t := QuotEqualityModel.forwardQuot) rfl
    iffProjEta_mem_ind iffProjEta_mem_intro
    (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
      check_iffProjEta_forwardQuot).1.distinct
  exact allFourProjEta_fragment.adjoin
    (QuotEqualityModel.quotStruct_independent largeNatSmallEqQuotTheory_largeNatQuotPropStruct)
    (QuotEqualityModel.largeNatSmallEqQuot_grows_forwardQuot.trans allFourProjEta_from_forwardQuot)
    (fun law hlaw => by
      rcases allFourProjEta_laws.mp hlaw with rfl | hrest
      · exact .inl rfl
      · exact .inr ((largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff law).2
          (by rcases hrest with rfl | rfl | rfl
              · exact .inr ⟨rfl, .inl rfl⟩
              · exact .inr ⟨rfl, .inr rfl⟩
              · exact .inl rfl)))
    (quotConst_single_ctor_bot_iff (addFamily_allow_iff rfl iffProjEta_index hfq rfl rfl).2 hlook.1)

public theorem allFourProjEta_indexed :
    PropStructModel (Indexed (QuotConst true)) allFourProjEta := by
  have hfq : ∀ n, QuotEqualityModel.forwardQuot.allow Features.projections n = false ∧
      QuotEqualityModel.forwardQuot.allow Features.eta n = false :=
    fun n => ⟨QuotEqualityModel.forwardQuot_fragment.noProject n,
      QuotEqualityModel.forwardQuot_fragment.noExpand n⟩
  have hlook := addFamily_iff_lookups (t := QuotEqualityModel.forwardQuot) rfl
    iffProjEta_mem_ind iffProjEta_mem_intro
    (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
      check_iffProjEta_forwardQuot).1.distinct
  exact allFourProjEta_fragment.install
    (QuotEqualityModel.quotStruct_independent largeNatSmallEqQuotTheory_largeNatQuotPropStruct)
    (QuotEqualityModel.largeNatSmallEqQuot_grows_forwardQuot.trans allFourProjEta_from_forwardQuot)
    (fun law hlaw => by
      rcases allFourProjEta_laws.mp hlaw with rfl | hrest
      · exact .inl rfl
      · exact .inr ((largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff law).2
          (by rcases hrest with rfl | rfl | rfl
              · exact .inr ⟨rfl, .inl rfl⟩
              · exact .inr ⟨rfl, .inr rfl⟩
              · exact .inl rfl)))
    (quotConst_single_ctor_bot_iff (addFamily_allow_iff rfl iffProjEta_index hfq rfl rfl).2 hlook.1)

/-- Intermediate theory `largeNatSmallEqQuotTheory + iffRequest` carrying all 4 non-`Eq.iota`
active laws (`iffIotaEqn`, `quotEqn`, `natRecZeroEq`, `natRecSuccEq`), used to lift
`WithIffRec (QuotConst true)` into `allFourFull`. -/
public abbrev allFourNoEqIota : Theory :=
  addFamily largeNatSmallEqQuotTheory iffRequest

private theorem lookup_foldl_extend_ne {c : Name} (rs : List ConstInfo) (E : Env)
    (hne : ∀ i ∈ rs, i.name ≠ c) : (rs.foldl Env.extend E).lookup c = E.lookup c := by
  induction rs generalizing E with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, ih (E.extend r) (fun i hi => hne i (.tail _ hi)),
      Env.lookup_extend_ne E r (hne r (.head _)).symm]

private theorem allFourNoEqIota_grows_base : Grows largeNatSmallEqQuotTheory allFourNoEqIota := by
  have hfam := (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
    check_iffFull_forwardQuot).1
  refine ⟨rfl, rfl, ⟨?_, by
    change largeNatSmallEqQuotTheory.env.quotInit = true →
      (iffRequest.records.foldl Env.extend largeNatSmallEqQuotTheory.env).quotInit = true
    rw [Env.quotInit_foldl_extend]; exact id⟩, ?_, fun _ _ h => .inl h⟩
  · intro c ci hit
    have hnot : ∀ i ∈ iffRequest.records, i.name ≠ c := by
      intro i mem heq
      subst heq
      have hnone := hfam.fresh i mem
      have hbad := QuotEqualityModel.largeNatSmallEqQuot_grows_forwardQuot.names.lookup hit
      rw [hnone] at hbad; cases hbad
    change (iffRequest.records.foldl Env.extend largeNatSmallEqQuotTheory.env).lookup c = some ci
    rw [lookup_foldl_extend_ne _ _ hnot]
    exact hit
  · intro n f h
    change iffRequest.extend largeNatSmallEqQuotTheory.index n = some f
    unfold Request.extend
    rw [iffRequest_index]
    cases hne : nameEqB iffName n with
    | false => simpa [hne] using h
    | true =>
      have heq : n = iffName := (nameEqB_iff.mp hne).symm
      subst heq
      have hnone : largeNatSmallEqQuotTheory.index iffName = none := by decide
      rw [hnone] at h
      cases h

private theorem allFourNoEqIota_grows_allFourFull : Grows allFourNoEqIota allFourFull := by
  have hg := QuotEqualityModel.largeNatSmallEqQuot_grows_forwardQuot
  have hfam := (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
    check_iffFull_forwardQuot).1
  refine ⟨hg.revision, hg.projection, ?_, ?_, ?_⟩
  · refine ⟨?_, by
      change (iffRequest.records.foldl Env.extend largeNatSmallEqQuotTheory.env).quotInit = true →
        (iffRequest.records.foldl Env.extend QuotEqualityModel.forwardQuot.env).quotInit = true
      rw [Env.quotInit_foldl_extend, Env.quotInit_foldl_extend]; exact hg.names.quotInit⟩
    intro c ci hit
    change (iffRequest.records.foldl Env.extend largeNatSmallEqQuotTheory.env).lookup c = some ci at hit
    rcases Env.lookup_foldl_extend hit with ⟨mem, rfl⟩ | prior
    · exact Env.lookup_foldl_extend_of_mem hfam.distinct mem
    · have hnot : ∀ i ∈ iffRequest.records, i.name ≠ c := by
        intro i mem heq
        subst heq
        have hnone := hfam.fresh i mem
        have hbad := hg.names.lookup prior
        rw [hnone] at hbad; cases hbad
      change (iffRequest.records.foldl Env.extend QuotEqualityModel.forwardQuot.env).lookup c = some ci
      rw [lookup_foldl_extend_ne _ _ hnot]
      exact hg.names.lookup prior
  · intro n f h
    change iffRequest.extend largeNatSmallEqQuotTheory.index n = some f at h
    change iffRequest.extend QuotEqualityModel.forwardQuot.index n = some f
    unfold Request.extend at h ⊢
    cases hlu : iffRequest.lookup n with
    | some g => simpa [hlu] using h
    | none => simp [hlu] at h ⊢; exact hg.features h
  · intro orig df h
    rcases h with prior | ⟨_, rfl, used⟩
    · exact .inl (hg.equations prior)
    · refine .inr ⟨_, rfl, ?_⟩
      rw [iffRequest_active_eq] at used ⊢
      exact used

private theorem allFourNoEqIota_laws {law : Equation} :
    allFourNoEqIota.equations law →
      law = iffIotaEqn ∨ largeNatSmallEqQuotTheory.equations law := by
  rintro ⟨orig, prior | ⟨_, rfl, used⟩, _⟩
  · rcases prior with prior | ⟨_, hmem⟩
    · rcases prior with hbad | ⟨_, _, hmem⟩
      · cases hbad
      · have hact : Revision.HistoryControls.largeNat.active
            (Revision.HistoryControls.largeNat.extend Theory.empty.index) =
            [(natName, natRecZeroEq), (natName, natRecSuccEq)] := rfl
        rw [hact] at hmem
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with h1 | h2
        · have heq := (Prod.mk.inj h1).2; subst heq
          exact .inr ((largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff _).2 (.inr ⟨rfl, .inl rfl⟩))
        · have heq := (Prod.mk.inj h2).2; subst heq
          exact .inr ((largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff _).2 (.inr ⟨rfl, .inr rfl⟩))
    · have heq := List.mem_singleton.mp hmem; subst heq
      exact .inr ((largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff _).2 (.inl rfl))
  · rw [iffRequest_active_eq] at used
    exact .inl (Prod.mk.inj (List.mem_singleton.mp used)).2

public theorem withIffRec_quotConst_independent :
    Independent (WithIffRec (QuotConst true)) allFourNoEqIota := by
  have hfam := (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
    check_iffFull_forwardQuot).1
  refine WithIffRec.independent
    (QuotEqualityModel.quotStruct_independent largeNatSmallEqQuotTheory_largeNatQuotPropStruct)
    allFourNoEqIota_grows_base (addFamily_iffRec_lookup rfl hfam.distinct) ?_ ?_
    (fun _ h => allFourNoEqIota_laws h) ?_
  · exact quotConst_not_iff
      ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
      ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
  · exact quotConst_not_iff
      ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
      ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
  · intro law used ls
    rcases (largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff law).1 used with
      rfl | ⟨_, rfl | rfl⟩ <;>
      rw [zetaErase_instL, zetaErase_instL, zetaErase_instL,
        Expr.mentions_instL, Expr.mentions_instL, Expr.mentions_instL] <;> decide

private theorem allFourFull_laws_split {law : Equation} (active : allFourFull.equations law) :
    law = eqIotaEqn ∨ allFourNoEqIota.equations law := by
  rcases allFourFull_laws.mp active with rfl | rfl | hrest
  · exact .inl rfl
  · refine .inr ?_
    refine ⟨.recursor iffName,
      .inr ⟨_, rfl, by rw [iffRequest_active_eq]; exact List.mem_cons_self⟩,
      rfl, ?_⟩
    unfold Theory.allow
    change (false || Option.any Features.large (iffRequest.extend largeNatSmallEqQuotTheory.index iffName)) = true
    unfold Request.extend; rw [iffRequest_index]; rfl
  · refine .inr (allFourNoEqIota_grows_base.laws ?_)
    exact (largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff law).2
      (by rcases hrest with rfl | rfl | rfl
          · exact .inr ⟨rfl, .inl rfl⟩
          · exact .inr ⟨rfl, .inr rfl⟩
          · exact .inl rfl)

/-- `WithRec (WithIffRec (QuotConst true))` `PropStructModel` on `allFourFull`
(`Eq + Nat + Quot + full Prelude Iff`: all 5 active laws, genuine `Iff` projections + eta). -/
public theorem allFourFull_withRec :
    PropStructModel (WithRec (WithIffRec (QuotConst true))) allFourFull := by
  have hfq : ∀ n, QuotEqualityModel.forwardQuot.allow Features.projections n = false ∧
      QuotEqualityModel.forwardQuot.allow Features.eta n = false :=
    fun n => ⟨QuotEqualityModel.forwardQuot_fragment.noProject n,
      QuotEqualityModel.forwardQuot_fragment.noExpand n⟩
  have hdist := (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
    check_iffFull_forwardQuot).1.distinct
  have hlook := addFamily_iff_lookups (t := QuotEqualityModel.forwardQuot) rfl
    iffRequest_mem_ind iffRequest_mem_intro hdist
  exact allFourFull_fragment.adjoin withIffRec_quotConst_independent
    allFourNoEqIota_grows_allFourFull (fun _ h => allFourFull_laws_split h)
    (withIffRec_single_ctor_bot (addFamily_iffRec_lookup rfl hdist)
      (quotConst_single_ctor_bot_iff (addFamily_allow_iff rfl iffRequest_index hfq rfl rfl).2 hlook.1))

/-- Typed diagonal `Indexed (WithIffRec (QuotConst true))` `PropStructModel` on `allFourFull`. -/
public theorem allFourFull_indexed :
    PropStructModel (Indexed (WithIffRec (QuotConst true))) allFourFull := by
  have hfq : ∀ n, QuotEqualityModel.forwardQuot.allow Features.projections n = false ∧
      QuotEqualityModel.forwardQuot.allow Features.eta n = false :=
    fun n => ⟨QuotEqualityModel.forwardQuot_fragment.noProject n,
      QuotEqualityModel.forwardQuot_fragment.noExpand n⟩
  have hdist := (EqualityModel.Order.checked QuotEqualityModel.forwardQuot_history.valid
    check_iffFull_forwardQuot).1.distinct
  have hlook := addFamily_iff_lookups (t := QuotEqualityModel.forwardQuot) rfl
    iffRequest_mem_ind iffRequest_mem_intro hdist
  exact allFourFull_fragment.install withIffRec_quotConst_independent
    allFourNoEqIota_grows_allFourFull (fun _ h => allFourFull_laws_split h)
    (withIffRec_single_ctor_bot (addFamily_iffRec_lookup rfl hdist)
      (quotConst_single_ctor_bot_iff (addFamily_allow_iff rfl iffRequest_index hfq rfl rfl).2 hlook.1))

/-! ### Concrete head-disjointness corollaries under genuine `Iff` projections + eta -/

private theorem propStruct_prop_type_ne {C : Constant} {t : Theory} (M : PropStructModel C t)
    {U : Nat} {Γ : List LocalDecl} {A : Expr}
    (ctx : SafeCtx t U Γ)
    (h : Derives t U .safe Γ (.sort .zero) (.sort (.succ .zero)) A) : False := by
  have hobs : LE_InterpWith C Valuation.nil (TShape.sort false) (stripExpr Γ (.sort .zero)) := by
    rw [stripExpr_sort]; exact .sort (by rw [vlevelNonZero_zero]; exact TShape.le_refl _)
  have hright := (M.sound_ctx ctx h (M.fits ctx)).1.mp hobs
  rw [stripExpr_sort] at hright
  have hle := LE_InterpWith.sort_le hright
  rw [vlevelNonZero_succ] at hle
  have hhead := head_present (m := TShape.sort false) (h := .universe false) rfl hle
  cases hhead

public theorem eqIffProjEta_prop_type_ne {U : Nat} {Γ : List LocalDecl} {A : Expr}
    (ctx : SafeCtx eqIffProjEta U Γ) :
    ¬ Derives eqIffProjEta U .safe Γ (.sort .zero) (.sort (.succ .zero)) A :=
  propStruct_prop_type_ne eqIffProjEta_indexed ctx

public theorem eqIffFull_prop_type_ne {U : Nat} {Γ : List LocalDecl} {A : Expr}
    (ctx : SafeCtx eqIffFull U Γ) :
    ¬ Derives eqIffFull U .safe Γ (.sort .zero) (.sort (.succ .zero)) A :=
  propStruct_prop_type_ne eqIffFull_indexed ctx

public theorem allFourFull_prop_type_ne {U : Nat} {Γ : List LocalDecl} {A : Expr}
    (ctx : SafeCtx allFourFull U Γ) :
    ¬ Derives allFourFull U .safe Γ (.sort .zero) (.sort (.succ .zero)) A :=
  propStruct_prop_type_ne allFourFull_indexed ctx

public theorem allFourFull_sort_nat_ne {U : Nat} {Γ : List LocalDecl} {u : VLevel} {A : Expr}
    (ctx : SafeCtx allFourFull U Γ) :
    ¬ Derives allFourFull U .safe Γ (.sort u) (.const natName []) A := by
  intro h
  have hobs : LE_InterpWith (Indexed (WithIffRec (QuotConst true))) Valuation.nil TShape.nat
      (stripExpr Γ (.const natName [])) := by
    rw [stripExpr_const]
    exact .const (.old (name_ne_of_eqB_false (by decide))
      (.old (name_ne_of_eqB_false (by decide)) (.inl (.natConst (TShape.le_refl _)))))
  have hleft := (allFourFull_indexed.sound_ctx ctx h (allFourFull_indexed.fits ctx)).1.mpr hobs
  rw [stripExpr_sort] at hleft
  have hhead := head_present (m := TShape.nat) (h := .nat) rfl (LE_InterpWith.sort_le hleft)
  cases hhead

public theorem allFourFull_sort_quot_ne {U : Nat} {Γ : List LocalDecl} {u v : VLevel}
    {α r A : Expr} (ctx : SafeCtx allFourFull U Γ) :
    ¬ Derives allFourFull U .safe Γ (.sort u) ((Expr.const quotName [v]).appN [α, r]) A := by
  intro h
  have hobs_q : LE_InterpWith (Indexed (WithIffRec (QuotConst true))) Valuation.nil
      (encQuotT TShape.bot) (stripExpr Γ ((Expr.const quotName [v]).appN [α, r])) := by
    rw [stripExpr_appN_eq, stripExpr_const]
    obtain ⟨fq, hfq, hge⟩ := quot_realize (u := v) (aα := TShape.sort (vlevelNonZero v))
      (mα := TShape.bot) (.sort (TShape.le_refl _))
      (TShape.HasType.bot_iff.2 TShape.HasType.sort_type) TShape.bot
    have hfq' : LE_InterpWith (QuotConst true) Valuation.nil fq (.const quotName [v]) :=
      (LE_InterpWith.closed_iff (e := .const quotName [v]) trivial).1 hfq.to_quotLE
    have hfq_iff : LE_InterpWith (WithIffRec (QuotConst true)) Valuation.nil fq (.const quotName [v]) :=
      hfq'.mono_Const (Const' := WithIffRec (QuotConst true)) (fun hc =>
        WithIffRec.old (fun heq => by
          subst heq
          exact quotConst_not_iff
            ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
            ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide)⟩
            _ _ hc) hc)
    have hfq_idx : LE_InterpWith (Indexed (WithIffRec (QuotConst true))) Valuation.nil fq (.const quotName [v]) :=
      hfq_iff.mono_Const (Const' := Indexed (WithIffRec (QuotConst true))) (fun hc =>
        Indexed.old (fun heq => by
          subst heq
          generalize hnm : recName eqName = cn at hc
          cases hc with
          | old _ hq => subst hnm; exact QuotEqualityModel.quotConst_fresh _ _ hq
          | recursor => exact absurd hnm (name_ne_of_eqB_false (by decide))) hc)
    exact .app (.app hfq_idx (.bot (TShape.le_refl _)) (TShape.le_refl _))
      (.bot (TShape.le_refl _)) hge
  have hleft := (allFourFull_indexed.sound_ctx ctx h (allFourFull_indexed.fits ctx)).1.mpr hobs_q
  rw [stripExpr_sort] at hleft
  have hhead := head_present (m := encQuotT TShape.bot) (h := .product) rfl (LE_InterpWith.sort_le hleft)
  cases hhead

public theorem allFourFull_quot_nat_ne {U : Nat} {Γ : List LocalDecl} {v : VLevel}
    {α r A : Expr} (ctx : SafeCtx allFourFull U Γ) :
    ¬ Derives allFourFull U .safe Γ ((Expr.const quotName [v]).appN [α, r]) (.const natName []) A := by
  intro h
  have hobs : LE_InterpWith (Indexed (WithIffRec (QuotConst true))) Valuation.nil TShape.nat
      (stripExpr Γ (.const natName [])) := by
    rw [stripExpr_const]
    exact .const (.old (name_ne_of_eqB_false (by decide))
      (.old (name_ne_of_eqB_false (by decide)) (.inl (.natConst (TShape.le_refl _)))))
  have hleft := (allFourFull_indexed.sound_ctx ctx h (allFourFull_indexed.fits ctx)).1.mpr hobs
  rw [stripExpr_appN_eq, stripExpr_const] at hleft
  obtain ⟨g, xs, hg, _, hle_feed⟩ := spine_inv hleft
  match xs with
  | [x₁, x₂] =>
    cases hg with
    | bot hb =>
      have hfeed_bot : feed g [x₁, x₂] ≤ TShape.bot := by
        have := feed_mono hb [x₁, x₂]
        rwa [feed_bot] at this
      have hbot : TShape.nat ≤ TShape.bot := TShape.le_trans hle_feed hfeed_bot
      have hh := head_present (m := TShape.nat) (h := .nat) rfl hbot
      cases hh
    | const hc =>
      cases hc with
      | old _ hc =>
        cases hc with
        | old _ hc =>
          rcases hc with hn | hq
          · generalize hnm : quotName = c at hn
            cases hn
            exact absurd hnm (name_ne_of_eqB_false (by decide))
          · cases hq with
            | @quot m' a _ hm' _ _ hf' =>
              have hle_enc : TShape.nat ≤ encQuotT x₁ :=
                TShape.le_trans hle_feed (TShape.le_trans (feed_mono hm' [x₁, x₂]) (hf' x₁ x₂))
              have hh := head_present (m := TShape.nat) (h := .nat) rfl hle_enc
              have henc : head (encQuotT x₁) = some .product := rfl
              rw [henc] at hh; cases hh

/-! ## 4. Negative controls -/

/-- Incompatible `Iff` permissions (`iffProjEta` with `large = false` vs `iffRequest` with
`large = true`) admit no common `Grows` upper bound. -/
public theorem no_join_iffProjEta_iffFull :
    ¬ ∃ joined, Grows iffProjEtaTheory joined ∧ Grows iffTheory joined := by
  apply Revision.FamilyAgreement.conflict (n := iffName) (x := iffSmallFeat) (y := dataRecord)
  · change iffProjEta.extend Theory.empty.index iffName = some iffSmallFeat
    unfold Request.extend; rw [iffProjEta_index]; rfl
  · change iffRequest.extend Theory.empty.index iffName = some dataRecord
    unfold Request.extend; rw [iffRequest_index]; rfl
  · decide

public theorem no_join_eqIffProjEta_eqIffFull :
    ¬ ∃ joined, Grows eqIffProjEta joined ∧ Grows eqIffFull joined := by
  apply Revision.FamilyAgreement.conflict (n := iffName) (x := iffSmallFeat) (y := dataRecord)
  · change iffProjEta.extend base.index iffName = some iffSmallFeat
    unfold Request.extend; rw [iffProjEta_index]; rfl
  · change iffRequest.extend base.index iffName = some dataRecord
    unfold Request.extend; rw [iffRequest_index]; rfl
  · decide

/-- Semantic tightness of the `Prop`-field hypothesis: NO `PropStructModel C wrapProjTheory`
can exist for ANY constant interpretation `C`, because `wrapProjTheory`'s `Type`-valued
projection equates `.proj Wrap 0 (Wrap.mk (Sort 1) (Sort 0))` (observed `≤ ⊥`) with
`.sort .zero` (observed at `TShape.sort false ≰ ⊥`). -/
public theorem wrapProj_no_propStructModel (C : Constant) :
    ¬ PropStructModel C wrapProjTheory := by
  intro M
  have hsort : LE_InterpWith C Valuation.nil (TShape.sort false) (stripExpr [] (.sort .zero)) := by
    rw [stripExpr_sort]; exact .sort (by rw [vlevelNonZero_zero]; exact TShape.le_refl _)
  have hproj := (M.sound wrapProj_projBeta (by intro _ hm; cases hm) .nil).1.mpr hsort
  exact TShape.sort_not_le_bot false (M.proj_zero hproj)

end Mettapedia.Languages.Lean.Spec.EqualityPropStructModel
