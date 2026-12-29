module

public import Mettapedia.Languages.Lean.Spec.EqualityIndexed
public import Mettapedia.Languages.Lean.Spec.QuotShapeAlgebra
public import Mettapedia.Languages.Lean.Spec.Versions.ReplayControls

/-!
# Adjoining active equality to active `.v438` quotients

A pure-`Spec` leaf adjoining active `Eq.iota` to `QuotConst (natOn : Bool)` under both:
- `EqualityModel.Independent.adjoin` (`WithRec (QuotConst natOn)`), and
- `EqualitySupport.install` (`Indexed (QuotConst natOn)`, typed diagonal support).

Covers:
1. Generic `Independent (QuotConst natOn) old` for any `QuotStructTheory natOn old`
   (including `natOn = false` and `natOn = true`, leveraging `quotEqn` mentioning `Eq`
   only as a type and never `Eq.rec`).
2. `HistoryControls.quot` (`addQuotient (admitted eqNew)`) and `quotSound`
   (`HistoryControls.quot` + `Quot.sound`), with explicit registration provenance,
   exact active law-set characterization, and exact `Grows` from `smallEqQuotTheory`
   (same headers and permission bits, with only `Eq.iota` registration suppressed).
3. `Nat + Eq + Quot` in both installation orders (`forwardQuot := addQuotient Order.forward`
   and `reverseQuot := addQuotient Order.reverse`), including checked `History` witnesses,
   order-independence `Agreement forwardQuot reverseQuot`, exact four-rule provenance and
   law-set characterization, and exact `Grows` from `largeNatSmallEqQuotTheory`.
4. Negative controls:
   - Incompatible `Eq` permissions (`ReplayControls.eqSmall` vs `eqNew` / `HistoryControls.quot`):
     no `Eq.iota` rule in `eqSmall` or `eqSmallQuot`, and no common `Grows` upper bound with
     `base` or `HistoryControls.quot`.
   - Semantic head-disjointness corollaries from `Model (Indexed (QuotConst natOn))`
     (`Sort ≠ Quot`, `Prop ≠ Type`, and in `Nat + Eq + Quot`, `Quot ≠ Nat` and `Sort ≠ Nat`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.QuotEqualityModel

open NatWeakHead NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes EqualityModel
open EqualitySupport QuotShapeAlgebra
open LE_InterpWith (InterpTypedWith FitsWith)
open Revision (Theory Derives Grows History Step quotientSignature addQuotient
  quotientGrows quotientValid)
open Revision.Theory (RuleTyped LawChecked)
open Revision.HistoryControls (admitted equality quot quotHistory quotient_axiom)
open Revision.Controls (eqNew)
open ShapeLogRelCore (SafeCtx)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. `Independent (QuotConst natOn) old` for every `QuotStructTheory natOn old` -/

private theorem name_ne_of_eqB_false {a b : Name} (h : nameEqB a b = false) : a ≠ b :=
  fun heq => by rw [nameEqB_iff.mpr heq] at h; cases h

theorem quotConst_respects {natOn : Bool} : Respects (QuotConst natOn) := by
  intro m c us vs same h
  have hq : ∀ {m c us vs}, List.Forall₂ (· ≈ ·) us vs → QuotExtra m c us → QuotExtra m c vs := by
    intro m c us vs same hq
    cases hq with
    | quot hm' ht ha hf =>
      cases same with
      | cons hu tail =>
        cases tail
        exact (QuotExtra.quot_congr hu).1 (.quot hm' ht ha hf)
    | quotMk hm' ht ha hf =>
      cases same with
      | cons hu tail =>
        cases tail
        exact (QuotExtra.quotMk_congr hu).1 (.quotMk hm' ht ha hf)
    | quotLift hm' ht ha hf =>
      cases same with
      | cons hu tail =>
        cases tail with
        | cons hv tail' =>
          cases tail'
          exact (QuotExtra.quotLift_congr hu hv).1 (.quotLift hm' ht ha hf)
  cases natOn with
  | false => exact hq same h
  | true => exact h.imp (nat_respects same) (hq same)

theorem quotConst_fresh {natOn : Bool} (m : TShape) (ls : List VLevel) :
    ¬ QuotConst natOn m (recName eqName) ls := by
  have hnq : recName eqName ≠ quotName ∧ recName eqName ≠ quotMkName ∧ recName eqName ≠ quotLiftName :=
    ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide),
     name_ne_of_eqB_false (by decide)⟩
  cases natOn with
  | false => exact QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2
  | true =>
    rintro (hn | hq)
    · exact nat_independent.fresh m ls hn
    · exact QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hq

theorem quotConst_inert {natOn : Bool} (m : TShape) (ls : List VLevel) :
    ¬ QuotConst natOn m eqReflName ls := by
  have hnq : eqReflName ≠ quotName ∧ eqReflName ≠ quotMkName ∧ eqReflName ≠ quotLiftName :=
    ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide),
     name_ne_of_eqB_false (by decide)⟩
  cases natOn with
  | false => exact QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2
  | true =>
    rintro (hn | hq)
    · exact nat_has_no_refl m ls hn
    · exact QuotExtra.rejects_nonQuot hnq.1 hnq.2.1 hnq.2.2 hq

/-- Any expression free of quotient constants has the exact same observations in
`QuotConst true` as in `naturals`. -/
private theorem quotConst_true_iff_naturals {ρ : Valuation} {m : TShape} {e : Expr}
    (h1 : e.mentions [quotName] = false)
    (h2 : e.mentions [quotMkName] = false)
    (h3 : e.mentions [quotLiftName] = false) :
    LE_InterpWith (QuotConst true) ρ m e ↔ LE_InterpWith naturals ρ m e := by
  constructor
  · intro seen
    induction seen with
    | bot h => exact .bot h
    | bvar h => exact .bvar h
    | sort h => exact .sort h
    | const hc =>
      simp only [Expr.mentions, List.any_cons, List.any_nil, Bool.or_false] at h1 h2 h3
      rcases hc with hn | hq
      · exact .const hn
      · exact (QuotExtra.rejects_nonQuot
          (name_ne_of_eqB_false h1).symm (name_ne_of_eqB_false h2).symm
          (name_ne_of_eqB_false h3).symm hq).elim
    | app _ _ le ihf iha =>
      simp only [Expr.mentions, Bool.or_eq_false_iff] at h1 h2 h3
      exact .app (ihf h1.1 h2.1 h3.1) (iha h1.2 h2.2 h3.2) le
    | lam _ hd _ le iha ihb =>
      simp only [Expr.mentions, Bool.or_eq_false_iff] at h1 h2 h3
      exact .lam (iha h1.1 h2.1 h3.1) hd (fun x hx => ihb x hx h1.2 h2.2 h3.2) le
    | forallE _ _ hd _ le iha iha' ihb =>
      simp only [Expr.mentions, Bool.or_eq_false_iff] at h1 h2 h3
      exact .forallE (iha h1.1 h2.1 h3.1) (iha' h1.1 h2.1 h3.1) hd
        (fun x hx => ihb x hx h1.2 h2.2 h3.2) le
  · exact LE_InterpWith.mono_Const fun hc => Or.inl hc

private theorem quotExtra_declared {natOn : Bool} {old : Theory} (ht : QuotStructTheory natOn old)
    {c : Name} {ci : ConstInfo} {ls : List VLevel}
    (hit : old.visible.lookup c = some ci) (ρ : Valuation) {m : TShape} (hq : QuotExtra m c ls) :
    InterpTypedWith (QuotConst natOn) ρ m (.const c ls) (zetaErase (ci.type.instL ls)) := by
  cases hq with
  | @quot m' a u hm' ht' ha' hf' =>
    cases Option.some.inj (hit.symm.trans ht.lookup_quot)
    have hcl : ((Revision.quotientType .v438).instL [u]).ClosedN 0 :=
      Expr.ClosedN.instL (by decide : (Revision.quotientType .v438).ClosedN 0) [u]
    have hze : zetaErase ((Revision.quotientType .v438).instL [u]) =
        (Revision.quotientType .v438).instL [u] := by
      unfold Revision.quotientType; rfl
    dsimp only [ConstInfo.type]
    rw [hze]
    exact ⟨m', a, hm',
      .const ((QuotConst.quot_iff (Or.inl rfl)).2 (.quot (TShape.le_refl _) ht' ha' hf')),
      (LE_InterpWith.closed_iff hcl).1 ha'.to_quotBaseLE.to_quotLE, ht'⟩
  | @quotMk m' a u hm' ht' ha' hf' =>
    cases Option.some.inj (hit.symm.trans ht.lookup_quotMk)
    have hcl : (canonicalQuotMkType.instL [u]).ClosedN 0 :=
      Expr.ClosedN.instL (by decide : canonicalQuotMkType.ClosedN 0) [u]
    have hze : zetaErase (canonicalQuotMkType.instL [u]) = canonicalQuotMkType.instL [u] := by
      unfold canonicalQuotMkType; rfl
    dsimp only [ConstInfo.type]
    rw [hze]
    exact ⟨m', a, hm',
      .const ((QuotConst.quot_iff (Or.inr (Or.inl rfl))).2 (.quotMk (TShape.le_refl _) ht' ha' hf')),
      (LE_InterpWith.closed_iff hcl).1 ha'.to_quotLE, ht'⟩
  | @quotLift m' a u v hm' ht' ha' hf' =>
    cases Option.some.inj (hit.symm.trans ht.lookup_quotLift)
    have hcl : (canonicalQuotLiftType.instL [u, v]).ClosedN 0 :=
      Expr.ClosedN.instL (by decide : canonicalQuotLiftType.ClosedN 0) [u, v]
    have hze : zetaErase (canonicalQuotLiftType.instL [u, v]) =
        canonicalQuotLiftType.instL [u, v] := by
      unfold canonicalQuotLiftType; rfl
    dsimp only [ConstInfo.type]
    rw [hze]
    exact ⟨m', a, hm',
      .const ((QuotConst.quot_iff (Or.inr (Or.inr rfl))).2 (.quotLift (TShape.le_refl _) ht' ha' hf')),
      (LE_InterpWith.closed_iff hcl).1 ha'.to_quotLE, ht'⟩

/-- Every `QuotStructTheory natOn old` satisfies all 9 `EqualityModel.Independent` obligations
for `QuotConst natOn`. In particular, `quotEqn` mentions `Eq` only as a type inside
`quotLiftInvTy` and never mentions `Eq.rec`. -/
public theorem quotStruct_independent {natOn : Bool} {old : Theory}
    (ht : QuotStructTheory natOn old) :
    Independent (QuotConst natOn) old where
  lower := QuotConst.mono
  joined := QuotConst.compat_join
  levels := quotConst_respects
  fresh := quotConst_fresh
  inert := quotConst_inert
  resident := by
    intro m c ls h
    have hq_res : ∀ {m c ls}, QuotExtra m c ls → ∃ ci, old.visible.lookup c = some ci := by
      intro m c ls hq
      cases hq with
      | quot => exact ⟨_, ht.lookup_quot⟩
      | quotMk => exact ⟨_, ht.lookup_quotMk⟩
      | quotLift => exact ⟨_, ht.lookup_quotLift⟩
    cases natOn with
    | false => exact hq_res h
    | true =>
      rcases h with hn | hq
      · obtain ⟨ci, hit⟩ := nat_independent.resident hn
        exact ⟨ci, (ht.grows_nat rfl).visible.lookup hit⟩
      · exact hq_res hq
  constants := by
    intro c ci ls hit len ρ m h
    cases natOn with
    | false => exact quotExtra_declared ht hit ρ h
    | true =>
      rcases h with hn | hq
      · obtain ⟨ci', hit_nat⟩ := nat_independent.resident hn
        cases Option.some.inj (hit.symm.trans ((ht.grows_nat rfl).visible.lookup hit_nat))
        exact retain (C := naturals) (D := QuotConst true) (fun hc => Or.inl hc)
          (nat_declared hit_nat len hn)
      · exact quotExtra_declared ht hit ρ hq
  equations := by
    intro law ls used len ρ m
    rcases (ht.equations_iff law).1 used with rfl | ⟨hnat, rfl | rfl⟩
    · change ls.length = 2 at len
      match ls with
      | [u, v] =>
        have hzL : zetaErase (quotEqn.lhs.instL [u, v]) = quotEqn.lhs.instL [u, v] := by
          unfold quotEqn quotTel quotLiftRedex Expr.lamTel; rfl
        have hzR : zetaErase (quotEqn.rhs.instL [u, v]) = quotEqn.rhs.instL [u, v] := by
          unfold quotEqn quotTel Expr.lamTel; rfl
        have hzT : zetaErase (quotEqn.type.instL [u, v]) = quotEqn.type.instL [u, v] := by
          unfold quotEqn quotTel Expr.forallTel; rfl
        rw [hzL, hzR, hzT]
        exact quotEqn_sound
      | [] | [_] | _ :: _ :: _ :: _ => simp at len
    · subst hnat
      obtain ⟨eq, ok⟩ := nat_active (natTheory_equations_iff.mpr (.inl rfl)) len ρ m
      have hL1 : (zetaErase (natRecZeroEq.lhs.instL ls)).mentions [quotName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hL2 : (zetaErase (natRecZeroEq.lhs.instL ls)).mentions [quotMkName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hL3 : (zetaErase (natRecZeroEq.lhs.instL ls)).mentions [quotLiftName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hR1 : (zetaErase (natRecZeroEq.rhs.instL ls)).mentions [quotName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hR2 : (zetaErase (natRecZeroEq.rhs.instL ls)).mentions [quotMkName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hR3 : (zetaErase (natRecZeroEq.rhs.instL ls)).mentions [quotLiftName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      exact ⟨(quotConst_true_iff_naturals hL1 hL2 hL3).trans
          (eq.trans (quotConst_true_iff_naturals hR1 hR2 hR3).symm),
        fun obs => retain (C := naturals) (D := QuotConst true) (fun hc => Or.inl hc)
          (ok ((quotConst_true_iff_naturals hL1 hL2 hL3).1 obs))⟩
    · subst hnat
      obtain ⟨eq, ok⟩ := nat_active (natTheory_equations_iff.mpr (.inr rfl)) len ρ m
      have hL1 : (zetaErase (natRecSuccEq.lhs.instL ls)).mentions [quotName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hL2 : (zetaErase (natRecSuccEq.lhs.instL ls)).mentions [quotMkName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hL3 : (zetaErase (natRecSuccEq.lhs.instL ls)).mentions [quotLiftName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hR1 : (zetaErase (natRecSuccEq.rhs.instL ls)).mentions [quotName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hR2 : (zetaErase (natRecSuccEq.rhs.instL ls)).mentions [quotMkName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      have hR3 : (zetaErase (natRecSuccEq.rhs.instL ls)).mentions [quotLiftName] = false := by
        rw [zetaErase_instL, Expr.mentions_instL]; decide
      exact ⟨(quotConst_true_iff_naturals hL1 hL2 hL3).trans
          (eq.trans (quotConst_true_iff_naturals hR1 hR2 hR3).symm),
        fun obs => retain (C := naturals) (D := QuotConst true) (fun hc => Or.inl hc)
          (ok ((quotConst_true_iff_naturals hL1 hL2 hL3).1 obs))⟩
  free := by
    intro law used ls
    rcases (ht.equations_iff law).1 used with rfl | ⟨_, rfl | rfl⟩
    · rw [zetaErase_instL, zetaErase_instL, zetaErase_instL,
        Expr.mentions_instL, Expr.mentions_instL, Expr.mentions_instL]
      decide
    · exact nat_independent.free (natTheory_equations_iff.mpr (.inl rfl)) ls
    · exact nat_independent.free (natTheory_equations_iff.mpr (.inr rfl)) ls

/-- Generic projection-independence model (`WithRec`) adjoining active `Eq.iota` to any
`QuotStructTheory natOn old`. -/
public theorem withRec_quot {natOn : Bool} {old t : Theory}
    (ht : QuotStructTheory natOn old) (more : Grows old t) (h : Fragment t)
    (laws : ∀ ⦃law⦄, t.equations law → law = eqIotaEqn ∨ old.equations law) :
    Model (WithRec (QuotConst natOn)) t :=
  (quotStruct_independent ht).adjoin more h laws

/-- Generic typed diagonal-support model (`Indexed`) adjoining active `Eq.iota` to any
`QuotStructTheory natOn old`. -/
public theorem indexed_quot {natOn : Bool} {old t : Theory}
    (ht : QuotStructTheory natOn old) (more : Grows old t) (h : Fragment t)
    (laws : ∀ ⦃law⦄, t.equations law → law = eqIotaEqn ∨ old.equations law) :
    Model (Indexed (QuotConst natOn)) t :=
  EqualitySupport.install (quotStruct_independent ht) more h laws

/-! ## 2. Generic `addQuotient` monotonicity, provenance, and `HistoryControls.quot` -/

/-- Monotonicity of `quotientSignature` along `Grows` into a ready theory. -/
public theorem quotientSignature_grows {a b : Theory} (more : Grows a b)
    (rb : b.revision.Ready b.env) :
    Grows (quotientSignature a) (quotientSignature b) where
  revision := more.revision
  projection := more.projection
  names := {
    lookup := by
      intro c ci hit
      change (a.revision.quotientConstants.foldl Env.extend a.env).lookup c = some ci at hit
      change (b.revision.quotientConstants.foldl Env.extend b.env).lookup c = some ci
      rcases Env.lookup_foldl_extend hit with ⟨member, rfl⟩ | prior
      · rw [← more.revision]
        exact Env.lookup_foldl_extend_of_mem (Revision.distinct a.revision) member
      · exact rb.grows.lookup (more.names.lookup prior)
    quotInit := fun _ => rfl
  }
  features := more.features
  equations := more.equations

/-- Monotonicity of `addQuotient` along `Grows` into a ready theory. -/
public theorem addQuotient_grows {a b : Theory} (more : Grows a b)
    (rb : b.revision.Ready b.env) :
    Grows (addQuotient a) (addQuotient b) where
  revision := more.revision
  projection := more.projection
  names := (quotientSignature_grows more rb).names
  features := more.features
  equations := by
    rintro o df (prior | fresh)
    · exact .inl (more.equations prior)
    · exact .inr fresh

/-- Exact active equations of `addQuotient t` for any valid ready `.v438` theory `t`. -/
public theorem addQuotient_equations_iff {t : Theory} (ok : t.Valid)
    (ready : t.revision.Ready t.env) {law : Equation} :
    (addQuotient t).equations law ↔ t.equations law ∨ law = quotEqn := by
  have hgrow : Grows t (addQuotient t) := (quotientGrows ready).trans (Theory.grows_register ..)
  constructor
  · rintro ⟨o, prior | ⟨rfl, mem⟩, _⟩
    · exact .inl ⟨o, prior, ok.active prior⟩
    · exact .inr (List.mem_singleton.mp mem)
  · rintro (earlier | rfl)
    · exact hgrow.laws earlier
    · exact ⟨.quotient, .inr ⟨rfl, List.mem_cons_self⟩, ⟨ok.revision, ready.installed, rfl⟩⟩

/-- `smallEqQuotTheory` is `HistoryControls.quot` with only `Eq.iota` registration suppressed:
exact same environment (`rfl`) and permission table (`rfl`), no retroactive privilege changes. -/
public theorem smallEqQuotTheory_grows_quot : Grows smallEqQuotTheory quot where
  revision := rfl
  projection := rfl
  names := Env.LE.refl _
  features _ _ h := h
  equations := by
    rintro o df (impossible | fresh)
    · cases impossible
    · exact .inr fresh

/-- Explicit provenance of both active computation rules in `HistoryControls.quot`. -/
public theorem quot_provenance :
    (quot.registered (.recursor eqName) eqIotaEqn ∧ quot.enabled eqIotaEqn (.recursor eqName)) ∧
    (quot.registered .quotient quotEqn ∧ quot.enabled quotEqn .quotient) := by
  have hgrow : Grows base quot :=
    (quotientGrows (Revision.Controls.ready .v438)).trans (Theory.grows_register ..)
  have heq_reg : base.registered (.recursor eqName) eqIotaEqn := by
    have hact : eqNew.active (eqNew.extend Theory.empty.index) = [(eqName, eqIotaEqn)] := rfl
    exact .inr ⟨eqName, rfl, by rw [hact]; exact List.mem_cons_self⟩
  refine ⟨⟨hgrow.equations heq_reg, quotHistory.valid.active (hgrow.equations heq_reg)⟩,
    ⟨.inr ⟨rfl, List.mem_cons_self⟩, ⟨rfl, (Revision.Controls.ready .v438).installed, rfl⟩⟩⟩

/-- Exact law set of `HistoryControls.quot`: `eqIotaEqn` and `quotEqn`, and nothing else. -/
public theorem quot_laws {law : Equation} :
    quot.equations law ↔ law = eqIotaEqn ∨ law = quotEqn := by
  unfold quot
  rw [addQuotient_equations_iff (Revision.HistoryControls.first equality).valid
    (Revision.Controls.ready .v438), base_law]

public theorem quot_fragment : Fragment quot where
  extendsEq := (quotientGrows (Revision.Controls.ready .v438)).trans (Theory.grows_register ..)
  closed := quotHistory.valid.hidden
  noDelta := fun {_ _} hit => smallEqQuotTheory_quotPropStruct.no_delta hit
  noProject n := (base_flags n).1
  noExpand n := (base_flags n).2

/-- Projection-independence model (`WithRec`) for `HistoryControls.quot`. -/
public theorem quot_withRec : Model (WithRec (QuotConst false)) quot :=
  withRec_quot smallEqQuotTheory_quotPropStruct smallEqQuotTheory_grows_quot quot_fragment
    (fun _ h => (quot_laws.mp h).imp_right
      (fun eq => (smallEqQuotTheory_quotPropStruct.equations_iff _).2 (.inl eq)))

/-- Typed diagonal-support model (`Indexed`) for `HistoryControls.quot`. -/
public theorem quot_indexed : Model (Indexed (QuotConst false)) quot :=
  indexed_quot smallEqQuotTheory_quotPropStruct smallEqQuotTheory_grows_quot quot_fragment
    (fun _ h => (quot_laws.mp h).imp_right
      (fun eq => (smallEqQuotTheory_quotPropStruct.equations_iff _).2 (.inl eq)))

/-- `HistoryControls.quot` extended with the standard `Quot.sound` axiom. -/
public abbrev quotSound : Theory :=
  quot.append [.axiomInfo quotSoundName 1 (Revision.soundType .v438) false]

private theorem quotSound_fresh :
    quot.env.lookup quotSoundName = none := by
  change (Revision.Controls.withQuot .v438).lookup quotSoundName = none
  rw [Revision.Controls.withQuot, Revision.install, Revision.Controls.eq_unchanged, eqEnvI,
    ← Check.extendN_eq]
  rfl

public theorem quot_grows_quotSound : Grows quot quotSound :=
  Theory.grows_append (by simpa [ConstInfo.name] using quotSound_fresh) (by simp)

public theorem quotSound_laws {law : Equation} :
    quotSound.equations law ↔ law = eqIotaEqn ∨ law = quotEqn := by
  constructor
  · rintro ⟨o, reg, _⟩
    exact quot_laws.mp ⟨o, reg, quotHistory.valid.active reg⟩
  · intro h
    exact quot_grows_quotSound.laws (quot_laws.mpr h)

public theorem quotSound_fragment : Fragment quotSound where
  extendsEq := quot_fragment.extendsEq.trans quot_grows_quotSound
  closed := quotient_axiom.valid.hidden
  noDelta := by
    intro c ci hit
    change (quotSound.env.lookup c).map ConstInfo.hideProof = some ci at hit
    obtain ⟨entry, h, rfl⟩ := Option.map_eq_some_iff.mp hit
    change (([ConstInfo.axiomInfo quotSoundName 1 (Revision.soundType .v438) false]).foldl
      Env.extend quot.env).lookup c = some entry at h
    rcases Env.lookup_foldl_extend h with ⟨mem, rfl⟩ | prior
    · obtain rfl := List.mem_singleton.mp mem
      rfl
    · exact quot_fragment.noDelta (by change (quot.env.lookup c).map _ = _; rw [prior]; rfl)
  noProject n := (base_flags n).1
  noExpand n := (base_flags n).2

/-- Projection-independence model (`WithRec`) for `HistoryControls.quot` + `Quot.sound`. -/
public theorem quotSound_withRec : Model (WithRec (QuotConst false)) quotSound :=
  withRec_quot smallEqQuotTheory_quotPropStruct
    (smallEqQuotTheory_grows_quot.trans quot_grows_quotSound) quotSound_fragment
    (fun _ h => (quotSound_laws.mp h).imp_right
      (fun eq => (smallEqQuotTheory_quotPropStruct.equations_iff _).2 (.inl eq)))

/-- Typed diagonal-support model (`Indexed`) for `HistoryControls.quot` + `Quot.sound`. -/
public theorem quotSound_indexed : Model (Indexed (QuotConst false)) quotSound :=
  indexed_quot smallEqQuotTheory_quotPropStruct
    (smallEqQuotTheory_grows_quot.trans quot_grows_quotSound) quotSound_fragment
    (fun _ h => (quotSound_laws.mp h).imp_right
      (fun eq => (smallEqQuotTheory_quotPropStruct.equations_iff _).2 (.inl eq)))

/-! ## 3. `Nat + Eq + Quot` in both orders (`forwardQuot`, `reverseQuot`, `History`, `Agreement`) -/

/-- `Eq → Nat → Quot` (`addQuotient Order.forward`). -/
public abbrev forwardQuot : Theory := addQuotient Order.forward

/-- `Nat → Eq → Quot` (`addQuotient Order.reverse`). -/
public abbrev reverseQuot : Theory := addQuotient Order.reverse

public theorem reverse_ready : Order.reverse.revision.Ready Order.reverse.env :=
  largeNatSmallEqSignature_ready

public theorem forward_ready : Order.forward.revision.Ready Order.forward.env := by
  have hrev := reverse_ready
  refine ⟨?_, hrev.2.1.mono Order.agreement.backward.names, ?_⟩
  · change (Revision.HistoryControls.largeNat.records.foldl Env.extend base.env).quotInit = false
    rw [Env.quotInit_foldl_extend]
    exact (Revision.Controls.ready .v438).1
  · intro ci mem
    cases h : Order.forward.env.lookup ci.name with
    | none => rfl
    | some found =>
      have hbad := Order.agreement.forward.names.lookup h
      rw [hrev.2.2 ci mem] at hbad
      cases hbad

private theorem base_quot_ruleTyped : RuleTyped (quotientSignature base) quotEqn := by
  apply Revision.Core.targets_sound (eqL := []) (fun _ m => nomatch m) (fuel := 60)
  change Revision.Core.targets { admitted eqNew with env := Revision.Controls.withQuot .v438 }
    [] 60 quotEqn = true
  rw [Revision.Controls.withQuot, Revision.install, Revision.Controls.eq_unchanged, eqEnvI,
    ← Check.extendN_eq]
  decide +kernel

private theorem quotient_step_of_base {t : Theory} (ok : t.Valid)
    (more : Grows base t) (ready : t.revision.Ready t.env) :
    Step .standard t (addQuotient t) := by
  have hq : Grows (quotientSignature base) (quotientSignature t) :=
    quotientSignature_grows more ready
  refine .quotient ready ⟨⟨base_quot_ruleTyped.levels,
    base_quot_ruleTyped.left.weakenTheory hq,
    base_quot_ruleTyped.right.weakenTheory hq⟩,
    ⟨ok.revision, ready.installed, rfl⟩⟩

public theorem forwardQuot_history : History .standard forwardQuot :=
  Order.forward_history.step
    (quotient_step_of_base Order.forward_history.valid Order.from_eq forward_ready)

public theorem reverseQuot_history : History .standard reverseQuot :=
  Order.reverse_history.step
    (quotient_step_of_base Order.reverse_history.valid
      (Order.from_eq.trans Order.agreement.forward) reverse_ready)

/-- Full order-independence for `(Eq, Nat) + Quot`: `forwardQuot` and `reverseQuot` grow into
each other and validate the exact same `Derives` judgments. -/
public theorem agreementQuot : Revision.FamilyAgreement.Agreement forwardQuot reverseQuot :=
  ⟨addQuotient_grows Order.agreement.forward reverse_ready,
   addQuotient_grows Order.agreement.backward forward_ready⟩

public theorem holds_in_both_quot {U : Nat} {s : DefinitionSafety}
    {Γ : List LocalDecl} {x y T : Expr} :
    Derives forwardQuot U s Γ x y T ↔ Derives reverseQuot U s Γ x y T :=
  agreementQuot.same

/-- `largeNatSmallEqQuotTheory` is `reverseQuot` with only `Eq.iota` registration suppressed:
exact same environment (`rfl`) and permission table (`rfl`), no retroactive privilege changes. -/
public theorem largeNatSmallEqQuot_grows_reverseQuot :
    Grows largeNatSmallEqQuotTheory reverseQuot where
  revision := rfl
  projection := rfl
  names := Env.LE.refl _
  features _ _ h := h
  equations := by
    rintro o df (prior | fresh)
    · exact .inl (.inl prior)
    · exact .inr fresh

public theorem largeNatSmallEqQuot_grows_forwardQuot :
    Grows largeNatSmallEqQuotTheory forwardQuot :=
  largeNatSmallEqQuot_grows_reverseQuot.trans agreementQuot.backward

/-- Exact law set of `forwardQuot`: `eqIotaEqn`, `natRecZeroEq`, `natRecSuccEq`, and `quotEqn`. -/
public theorem forwardQuot_laws {law : Equation} :
    forwardQuot.equations law ↔
      law = eqIotaEqn ∨ law = natRecZeroEq ∨ law = natRecSuccEq ∨ law = quotEqn := by
  rw [addQuotient_equations_iff Order.forward_history.valid forward_ready, Order.law_set]
  tauto

/-- Exact law set of `reverseQuot`: identical four active rules. -/
public theorem reverseQuot_laws {law : Equation} :
    reverseQuot.equations law ↔
      law = eqIotaEqn ∨ law = natRecZeroEq ∨ law = natRecSuccEq ∨ law = quotEqn := by
  rw [← agreementQuot.equations]
  exact forwardQuot_laws

/-- Explicit registration provenance for all four active rules in `reverseQuot` (and `forwardQuot`). -/
public theorem reverseQuot_provenance :
    (reverseQuot.registered (.recursor eqName) eqIotaEqn ∧
      reverseQuot.enabled eqIotaEqn (.recursor eqName)) ∧
    (reverseQuot.registered (.recursor natName) natRecZeroEq ∧
      reverseQuot.enabled natRecZeroEq (.recursor natName)) ∧
    (reverseQuot.registered (.recursor natName) natRecSuccEq ∧
      reverseQuot.enabled natRecSuccEq (.recursor natName)) ∧
    (reverseQuot.registered .quotient quotEqn ∧
      reverseQuot.enabled quotEqn .quotient) := by
  have hbase_r : Grows base reverseQuot :=
    (Order.from_eq.trans Order.agreement.forward).trans
      ((quotientGrows reverse_ready).trans (Theory.grows_register ..))
  have hnat_r : Grows natTheory reverseQuot :=
    Order.from_nat.trans ((quotientGrows reverse_ready).trans (Theory.grows_register ..))
  have heq_reg : base.registered (.recursor eqName) eqIotaEqn := by
    have hact : eqNew.active (eqNew.extend Theory.empty.index) = [(eqName, eqIotaEqn)] := rfl
    exact .inr ⟨eqName, rfl, by rw [hact]; exact List.mem_cons_self⟩
  have hn_act : Revision.HistoryControls.largeNat.active
      (Revision.HistoryControls.largeNat.extend Theory.empty.index) =
      [(natName, natRecZeroEq), (natName, natRecSuccEq)] := rfl
  have hn0_reg : natTheory.registered (.recursor natName) natRecZeroEq :=
    .inr ⟨natName, rfl, by rw [hn_act]; exact List.mem_cons_self⟩
  have hnS_reg : natTheory.registered (.recursor natName) natRecSuccEq :=
    .inr ⟨natName, rfl, by rw [hn_act]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
  exact ⟨⟨hbase_r.equations heq_reg, reverseQuot_history.valid.active (hbase_r.equations heq_reg)⟩,
    ⟨hnat_r.equations hn0_reg, reverseQuot_history.valid.active (hnat_r.equations hn0_reg)⟩,
    ⟨hnat_r.equations hnS_reg, reverseQuot_history.valid.active (hnat_r.equations hnS_reg)⟩,
    ⟨.inr ⟨rfl, List.mem_cons_self⟩, ⟨rfl, reverse_ready.installed, rfl⟩⟩⟩

public theorem reverseQuot_fragment : Fragment reverseQuot where
  extendsEq := (Order.from_eq.trans Order.agreement.forward).trans
    ((quotientGrows reverse_ready).trans (Theory.grows_register ..))
  closed := reverseQuot_history.valid.hidden
  noDelta := fun {_ _} hit => largeNatSmallEqQuotTheory_largeNatQuotPropStruct.no_delta hit
  noProject n := Order.reverse_fragment.noProject n
  noExpand n := Order.reverse_fragment.noExpand n

public theorem forwardQuot_fragment : Fragment forwardQuot where
  extendsEq := Order.from_eq.trans
    ((quotientGrows forward_ready).trans (Theory.grows_register ..))
  closed := forwardQuot_history.valid.hidden
  noDelta := fun {_ _} hit =>
    reverseQuot_fragment.noDelta (agreementQuot.forward.visible.lookup hit)
  noProject n := (Order.disabled n).1
  noExpand n := (Order.disabled n).2

private theorem largeNatQuot_law_split {law : Equation}
    (h : law = eqIotaEqn ∨ law = natRecZeroEq ∨ law = natRecSuccEq ∨ law = quotEqn) :
    law = eqIotaEqn ∨ largeNatSmallEqQuotTheory.equations law := by
  rcases h with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ((largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff _).2 (.inr ⟨rfl, .inl rfl⟩))
  · exact .inr ((largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff _).2 (.inr ⟨rfl, .inr rfl⟩))
  · exact .inr ((largeNatSmallEqQuotTheory_largeNatQuotPropStruct.equations_iff _).2 (.inl rfl))

/-- Projection-independence models (`WithRec`) for `Nat + Eq + Quot` in both orders. -/
public theorem jointQuot_withRec :
    Model (WithRec (QuotConst true)) forwardQuot ∧
    Model (WithRec (QuotConst true)) reverseQuot :=
  ⟨withRec_quot largeNatSmallEqQuotTheory_largeNatQuotPropStruct
      largeNatSmallEqQuot_grows_forwardQuot forwardQuot_fragment
      (fun _ h => largeNatQuot_law_split (forwardQuot_laws.mp h)),
   withRec_quot largeNatSmallEqQuotTheory_largeNatQuotPropStruct
      largeNatSmallEqQuot_grows_reverseQuot reverseQuot_fragment
      (fun _ h => largeNatQuot_law_split (reverseQuot_laws.mp h))⟩

/-- Typed diagonal-support models (`Indexed`) for `Nat + Eq + Quot` in both orders. -/
public theorem jointQuot_indexed :
    Model (Indexed (QuotConst true)) forwardQuot ∧
    Model (Indexed (QuotConst true)) reverseQuot :=
  ⟨indexed_quot largeNatSmallEqQuotTheory_largeNatQuotPropStruct
      largeNatSmallEqQuot_grows_forwardQuot forwardQuot_fragment
      (fun _ h => largeNatQuot_law_split (forwardQuot_laws.mp h)),
   indexed_quot largeNatSmallEqQuotTheory_largeNatQuotPropStruct
      largeNatSmallEqQuot_grows_reverseQuot reverseQuot_fragment
      (fun _ h => largeNatQuot_law_split (reverseQuot_laws.mp h))⟩

/-! ## 4. Negative controls: incompatible `Eq` permissions and semantic head separations -/

/-- Small-elimination `Eq` (`ReplayControls.eqSmall`, `large = false, k = true`) extended with
`.v438` quotients. -/
public abbrev eqSmallQuot : Theory := addQuotient (admitted Revision.ReplayControls.eqSmall)

/-- `admitted eqSmall` has no active computation rules at all (in particular, `Eq.iota` is absent). -/
public theorem eqSmall_no_computation :
    ¬ ∃ df, (admitted Revision.ReplayControls.eqSmall).equations df :=
  Revision.HistoryControls.no_computation (Revision.Layout.Request.no_small (by rfl) (by rfl))

/-- Even after adding `.v438` quotients to `admitted eqSmall`, `Eq.iota` remains inactive. -/
public theorem eqSmallQuot_no_iota : ¬ eqSmallQuot.equations eqIotaEqn := by
  rintro ⟨o, prior | ⟨_, mem⟩, _⟩
  · exact eqSmall_no_computation ⟨eqIotaEqn, o, prior, by
      rcases prior with impossible | ⟨n, rfl, active⟩
      · cases impossible
      · have m := Revision.Layout.Request.member active
        rw [Revision.Layout.Request.no_small (r := Revision.ReplayControls.eqSmall) (by rfl) (by rfl)] at m
        cases m⟩
  · have hEq : eqIotaEqn = quotEqn := List.mem_singleton.mp mem
    have hneq : eqIotaEqn ≠ quotEqn := fun h => by
      have hl := congrArg Equation.lhs h
      cases hl
    exact hneq hEq

private theorem eqSmall_index_eq :
    (admitted Revision.ReplayControls.eqSmall).index eqName = some ⟨false, false, true, false, false⟩ := by
  decide +kernel

private theorem eqNew_index_eq :
    base.index eqName = some ⟨false, true, true, false, false⟩ := by
  decide +kernel

/-- Negative control: `admitted eqSmall` and `base` (`admitted eqNew`) have incompatible
permission records at `Eq` (`large = false` vs `large = true`) and cannot be joined. -/
public theorem no_join_eqSmall_base :
    ¬ ∃ joined, Grows (admitted Revision.ReplayControls.eqSmall) joined ∧ Grows base joined :=
  Revision.FamilyAgreement.conflict eqSmall_index_eq eqNew_index_eq (by decide)

/-- Negative control: `eqSmallQuot` and `HistoryControls.quot` have incompatible `Eq`
permissions (`large = false` vs `large = true`) and cannot be joined; in particular,
`eqSmallQuot` does not grow into `HistoryControls.quot`. -/
public theorem no_join_eqSmallQuot_quot :
    ¬ ∃ joined, Grows eqSmallQuot joined ∧ Grows quot joined :=
  Revision.FamilyAgreement.conflict (n := eqName)
    (x := ⟨false, false, true, false, false⟩) (y := ⟨false, true, true, false, false⟩)
    eqSmall_index_eq eqNew_index_eq (by decide)

public theorem no_grows_eqSmallQuot_quot : ¬ Grows eqSmallQuot quot :=
  fun h => no_join_eqSmallQuot_quot ⟨quot, h, Grows.refl _⟩

/-! ### Semantic head-separation corollaries from `Model (Indexed (QuotConst natOn))` -/

private theorem encQuotT_bot_observed {natOn : Bool} {ρ : Valuation} {u : VLevel} {α r : Expr} :
    LE_InterpWith (Indexed (QuotConst natOn)) ρ (encQuotT TShape.bot)
      (.app (.app (.const quotName [u]) α) r) := by
  obtain ⟨fq, hfq, hge⟩ := quot_realize (u := u) (aα := TShape.sort (vlevelNonZero u))
    (mα := TShape.bot) (.sort (TShape.le_refl _))
    (TShape.HasType.bot_iff.2 TShape.HasType.sort_type) TShape.bot
  have hfq' : LE_InterpWith (QuotConst natOn) ρ fq (.const quotName [u]) :=
    (LE_InterpWith.closed_iff (e := .const quotName [u]) trivial).1 hfq.to_quotLE
  have hfq_idx : LE_InterpWith (Indexed (QuotConst natOn)) ρ fq (.const quotName [u]) :=
    hfq'.mono_Const (fun {x c us} hc =>
      Indexed.old (fun heq => quotConst_fresh x us (heq ▸ hc)) hc)
  exact .app (.app hfq_idx (.bot (TShape.le_refl _)) (TShape.le_refl _))
    (.bot (TShape.le_refl _)) hge

private theorem encQuotT_not_le_sort (b : Bool) : ¬ (encQuotT TShape.bot ≤ TShape.sort b) := by
  intro h
  have h0 := (TShape.LE.def (Nat.le_refl 2) (Nat.zero_le 2)).1 h
  dsimp only [encQuotT, TShape.bot, TShape.sort, WShape.T] at h0
  rw [WShape.lift_self, WShape.lift_sort] at h0
  cases h0

private theorem encQuotT_not_le_nat : ¬ (encQuotT TShape.bot ≤ TShape.nat) := by
  intro h
  have h0 := (TShape.LE.def (Nat.le_refl 2) (Nat.zero_le 2)).1 h
  dsimp only [encQuotT, TShape.bot, TShape.nat, WShape.T] at h0
  rw [WShape.lift_self, WShape.lift_nat] at h0
  cases h0

private theorem nat_not_le_sort (b : Bool) : ¬ (TShape.nat ≤ TShape.sort b) := by
  intro h
  have h0 := (TShape.LE.def (Nat.le_refl 0) (Nat.le_refl 0)).1 h
  dsimp only [TShape.nat, TShape.sort, WShape.T] at h0
  cases h0

private theorem sort_true_not_le_false : ¬ (TShape.sort true ≤ TShape.sort false) := by
  intro h
  have h0 := (TShape.LE.def (Nat.le_refl 0) (Nat.le_refl 0)).1 h
  dsimp only [TShape.sort, WShape.T] at h0
  cases h0

/-- In any theory modeled by `Indexed (QuotConst natOn)` (including `HistoryControls.quot`,
`quotSound`, `forwardQuot`, and `reverseQuot`), `Sort l` is never convertible to `Quot.{u} α r`
in any safe context `Γ` (even if `α` or `r` mentions `Eq.rec`). -/
public theorem indexed_sort_quot_ne {natOn : Bool} {t : Theory}
    (M : Model (Indexed (QuotConst natOn)) t) {U : Nat} {Γ : List LocalDecl}
    {l u : VLevel} {α r T : Expr} (ctx : SafeCtx t U Γ) :
    ¬ Derives t U .safe Γ (.sort l) (.app (.app (.const quotName [u]) α) r) T := by
  intro h
  have eq := (M.sound_ctx ctx h (M.fits ctx)).1 (m := encQuotT TShape.bot)
  rw [stripExpr_sort, stripExpr_app, stripExpr_app, stripExpr_const] at eq
  have seen : LE_InterpWith (Indexed (QuotConst natOn)) Valuation.nil (encQuotT TShape.bot) (.sort l) :=
    eq.mpr encQuotT_bot_observed
  exact encQuotT_not_le_sort (vlevelNonZero l) (LE_InterpWith.sort_le seen)

/-- `Prop` (`Sort 0`) and `Sort (l + 1)` are never convertible under `Model (Indexed (QuotConst natOn))`. -/
public theorem indexed_prop_type_ne {natOn : Bool} {t : Theory}
    (M : Model (Indexed (QuotConst natOn)) t) {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} {T : Expr} (ctx : SafeCtx t U Γ) :
    ¬ Derives t U .safe Γ (.sort .zero) (.sort (.succ l)) T := by
  intro h
  have eq := (M.sound_ctx ctx h (M.fits ctx)).1 (m := TShape.sort true)
  rw [stripExpr_sort, stripExpr_sort] at eq
  have h1 : LE_InterpWith (Indexed (QuotConst natOn)) Valuation.nil (TShape.sort true) (.sort (.succ l)) :=
    .sort (by rw [vlevelNonZero_succ]; exact TShape.le_refl _)
  have h0 := LE_InterpWith.sort_le (eq.mpr h1)
  rw [vlevelNonZero_zero] at h0
  exact sort_true_not_le_false h0

/-- In any theory modeled by `Indexed (QuotConst true)` (including `forwardQuot` and `reverseQuot`),
`Quot.{u} α r` is never convertible to `Nat`. -/
public theorem indexed_quot_nat_ne {t : Theory}
    (M : Model (Indexed (QuotConst true)) t) {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} {α r T : Expr} (ctx : SafeCtx t U Γ) :
    ¬ Derives t U .safe Γ (.app (.app (.const quotName [u]) α) r) (.const natName []) T := by
  intro h
  have eq := (M.sound_ctx ctx h (M.fits ctx)).1 (m := encQuotT TShape.bot)
  rw [stripExpr_app, stripExpr_app, stripExpr_const, stripExpr_const] at eq
  have seen : LE_InterpWith (Indexed (QuotConst true)) Valuation.nil
      (encQuotT TShape.bot) (.const natName []) :=
    eq.mp encQuotT_bot_observed
  cases seen with
  | bot hb => exact encQuotT_not_le_nat (TShape.le_trans hb (TShape.bot_le _))
  | const hc =>
    cases hc with
    | old _ hq =>
      have hn := (QuotConst.nat_iff (Or.inl rfl)).1 hq
      generalize hcn : natName = cn at hn
      cases hn with
      | natConst hle => exact encQuotT_not_le_nat hle
      | natZero _ => exact name_ne_of_eqB_false (by decide) hcn
      | natSucc _ _ _ => exact name_ne_of_eqB_false (by decide) hcn

/-- In any theory modeled by `Indexed (QuotConst true)` (including `forwardQuot` and `reverseQuot`),
`Sort l` is never convertible to `Nat`. -/
public theorem indexed_sort_nat_ne {t : Theory}
    (M : Model (Indexed (QuotConst true)) t) {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} {T : Expr} (ctx : SafeCtx t U Γ) :
    ¬ Derives t U .safe Γ (.sort l) (.const natName []) T := by
  intro h
  have eq := (M.sound_ctx ctx h (M.fits ctx)).1 (m := TShape.nat)
  rw [stripExpr_sort, stripExpr_const] at eq
  have hnat : LE_InterpWith (Indexed (QuotConst true)) Valuation.nil TShape.nat (.const natName []) :=
    .const (Indexed.old (name_ne_of_eqB_false (by decide))
      ((QuotConst.nat_iff (Or.inl rfl)).2 (.natConst (TShape.le_refl _))))
  exact nat_not_le_sort (vlevelNonZero l) (LE_InterpWith.sort_le (eq.mpr hnat))

/-! ### Concrete separation corollaries for `HistoryControls.quot`, `forwardQuot`, and `reverseQuot` -/

public theorem quot_sort_quot_ne {U : Nat} {Γ : List LocalDecl}
    {l u : VLevel} {α r T : Expr} (ctx : SafeCtx quot U Γ) :
    ¬ Derives quot U .safe Γ (.sort l) (.app (.app (.const quotName [u]) α) r) T :=
  indexed_sort_quot_ne quot_indexed ctx

public theorem quot_prop_type_ne {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} {T : Expr} (ctx : SafeCtx quot U Γ) :
    ¬ Derives quot U .safe Γ (.sort .zero) (.sort (.succ l)) T :=
  indexed_prop_type_ne quot_indexed ctx

public theorem forwardQuot_sort_quot_ne {U : Nat} {Γ : List LocalDecl}
    {l u : VLevel} {α r T : Expr} (ctx : SafeCtx forwardQuot U Γ) :
    ¬ Derives forwardQuot U .safe Γ (.sort l) (.app (.app (.const quotName [u]) α) r) T :=
  indexed_sort_quot_ne jointQuot_indexed.1 ctx

public theorem forwardQuot_quot_nat_ne {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} {α r T : Expr} (ctx : SafeCtx forwardQuot U Γ) :
    ¬ Derives forwardQuot U .safe Γ (.app (.app (.const quotName [u]) α) r) (.const natName []) T :=
  indexed_quot_nat_ne jointQuot_indexed.1 ctx

public theorem forwardQuot_sort_nat_ne {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} {T : Expr} (ctx : SafeCtx forwardQuot U Γ) :
    ¬ Derives forwardQuot U .safe Γ (.sort l) (.const natName []) T :=
  indexed_sort_nat_ne jointQuot_indexed.1 ctx

public theorem reverseQuot_quot_nat_ne {U : Nat} {Γ : List LocalDecl}
    {u : VLevel} {α r T : Expr} (ctx : SafeCtx reverseQuot U Γ) :
    ¬ Derives reverseQuot U .safe Γ (.app (.app (.const quotName [u]) α) r) (.const natName []) T :=
  indexed_quot_nat_ne jointQuot_indexed.2 ctx

end Mettapedia.Languages.Lean.Spec.QuotEqualityModel
