module

public import Mettapedia.Languages.Lean.Spec.PropStructInversion
public import Mettapedia.Languages.Lean.Spec.ShapeLogRelCore

/-!
# Conversion inversion and finite-shape soundness for `largeNat` + `Prop`-field structures

This module extends the finite-shape semantics (`NatShapeLattice.LE_Interp`) and the
Coquand–Huber finite-shape logical relation (`NatShapeLogRel`) from `natTheory` alone to
every `.v438` theory `t` satisfying `LargeNatPropStructTheory t`:

- `t` extends `natTheory` (`Grows natTheory t`), has no `delta` definitions, and has active
  equations exclusively `{natRecZeroEq, natRecSuccEq}` (no `Iff.rec` iota or `Quot.lift`);
- every visible constant has a formed type in `t`, and every projecting single-constructor
  structure has all constructor fields typed at `Sort 0` (`Prop`) in `belowTheory t rank (rank ctorNm)`.

Key pure-`Spec` results (zero `LeanComputationSource` imports):
1. **Composition (`largeNatPropStruct_of_join`)**: joining `natTheory` with any disjoint
   `PropStructTheory a` (with closed projection rows and equations confined to `a ∨ natTheory`)
   yields a `LargeNatPropStructTheory t` — independent of publication order and `quotInit`.
2. **Concrete instance (`natIffTheory := Revision.signature natTheory iffRequest`)**:
   large `Nat` with its 2 iota equations plus `Iff` headers (`projections = true`, `eta = true`,
   no `Iff` iota equation) is a `LargeNatPropStructTheory`.
3. **Finite-shape soundness (`largeNatPropStruct_LE_Interp_sound`, `natIff_LE_Interp_sound`)**:
   `LE_Interp.sound` over the exact existing `NatShapeLattice.LE_Interp`, `Valuation.Fits`,
   and `InterpTyped` (plugging directly into `UniverseObservation.Model LE_Interp`), plus
   `InertCtx` fitting (`largeNatPropStruct_ctx_fits`) and shape disjointness corollaries.
4. **Full conversion inversion (`largeNatPropStruct_sort_inv`, `largeNatPropStruct_forallE_inv`,
   `natIff_sort_inv`, `natIff_forallE_inv`)**: sort level equivalence and full product
   domain & codomain inversion in arbitrary `InertCtx t U Γ`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.NatIffInversion

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open Mettapedia.Languages.Lean.Spec.NatShapeLogRel
open Mettapedia.Languages.Lean.Spec.InertShapeInversion
open Mettapedia.Languages.Lean.Spec.PropStructInversion
open Revision (Theory Derives Grows)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. `LargeNatPropStructTheory`, pure-`Spec` join builder, and `natIffTheory` -/

/-- Structural criterion for a `.v438` theory `t` combining `natTheory` (all 4 `Nat`
constants and its 2 recursor equations `natRecZeroEq`, `natRecSuccEq`) with arbitrary
non-delta declarations whose projecting structures only have `Prop`-typed constructor fields. -/
structure LargeNatPropStructTheory (t : Theory) : Prop where
  revision : t.revision = .v438
  grows_nat : Grows natTheory t
  closed : EnvClosed t.visible t.equations
  no_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  equations_iff : ∀ df, t.equations df ↔ df = natRecZeroEq ∨ df = natRecSuccEq
  ranked : ∃ rank : Name → Nat, ∃ bound : Nat,
    (∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) ∧
    (∀ ⦃c ci U ls⦄,
      t.visible.lookup c = some ci →
      constAllowed .safe ci →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      c ≠ natName → c ≠ natZeroName → c ≠ natSuccName → c ≠ natRecName →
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

namespace LargeNatPropStructTheory

theorem products {t : Theory} (ht : LargeNatPropStructTheory t) :
    RevisionProducts.Signature t .safe where
  definition _ _ _ hit _ hval _ _ _ _ := by
    have hnone := ht.no_delta hit
    rw [hval] at hnone
    cases hnone
  equation _ law _ _ _ _ _ := by
    rcases (ht.equations_iff _).1 law with rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

theorem constant_formed {t : Theory} (ht : LargeNatPropStructTheory t)
    {c : Name} {ci : ConstInfo} {U : Nat} {ls : List VLevel}
    (hit : t.visible.lookup c = some ci) (hsafe : constAllowed .safe ci)
    (hwf : ∀ l ∈ ls, l.WF U) (hlen : ls.length = ci.uvars) :
    ∃ u, Derives t U .safe [] (ci.type.instL ls) (ci.type.instL ls) (.sort u) := by
  by_cases hc1 : c = natName
  · subst hc1
    have hci : ci = natInductInfo := Option.some.inj (hit.symm.trans (ht.grows_nat.visible.lookup natTheory_lookup_nat))
    subst hci
    exact ⟨_, (Derives.sortDF (t := natTheory) (U := U) (safety := .safe) (Γ := [])
      (l := .succ .zero) (l' := .succ .zero) trivial trivial rfl).weakenTheory ht.grows_nat⟩
  · by_cases hc2 : c = natZeroName
    · subst hc2
      have hci : ci = natZeroInfo := Option.some.inj (hit.symm.trans (ht.grows_nat.visible.lookup natTheory_lookup_zero))
      subst hci
      exact ⟨_, NatWeakHead.nat_const_typed.weakenTheory ht.grows_nat⟩
    · by_cases hc3 : c = natSuccName
      · subst hc3
        have hci : ci = natSuccInfo := Option.some.inj (hit.symm.trans (ht.grows_nat.visible.lookup natTheory_lookup_succ))
        subst hci
        exact ⟨_, (Derives.forallEDF NatWeakHead.nat_const_typed
          NatWeakHead.nat_const_typed).weakenTheory ht.grows_nat⟩
      · by_cases hc4 : c = natRecName
        · subst hc4
          have hci : ci = natRecInfo := Option.some.inj (hit.symm.trans (ht.grows_nat.visible.lookup natTheory_lookup_rec))
          subst hci
          cases ls with
          | nil => cases hlen
          | cons l rest =>
            cases rest with
            | cons _ _ => cases hlen
            | nil =>
              rw [natRecInfo_type_eq]
              obtain ⟨u, hu⟩ := natRecType_formed (U := U) (Γ := []) (hwf l List.mem_cons_self)
              exact ⟨u, hu.weakenTheory ht.grows_nat⟩
        · obtain ⟨rank, _, _, hform, _⟩ := ht.ranked
          obtain ⟨u, hu⟩ := hform hit hsafe hwf hlen hc1 hc2 hc3 hc4
          exact ⟨u, hu.weakenTheory (belowTheory_grows t rank (rank c))⟩

theorem grows_below_bound {t : Theory} (ht : LargeNatPropStructTheory t)
    {rank : Name → Nat} {bound : Nat}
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

theorem below_closed {t : Theory} (ht : LargeNatPropStructTheory t) (rank : Name → Nat) (r : Nat) :
    EnvClosed (belowTheory t rank r).visible (belowTheory t rank r).equations where
  type_closed hit :=
    ht.closed.type_closed ((belowTheory_visible_lookup_iff ht.revision rank r).1 hit).2
  value_closed hit hval :=
    ht.closed.value_closed ((belowTheory_visible_lookup_iff ht.revision rank r).1 hit).2 hval
  eqn_closed law :=
    ht.closed.eqn_closed ((belowTheory_grows t rank r).laws law)

theorem lookup_nat {t : Theory} (ht : LargeNatPropStructTheory t) :
    t.visible.lookup natName = some natInductInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_nat

theorem lookup_zero {t : Theory} (ht : LargeNatPropStructTheory t) :
    t.visible.lookup natZeroName = some natZeroInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_zero

theorem lookup_succ {t : Theory} (ht : LargeNatPropStructTheory t) :
    t.visible.lookup natSuccName = some natSuccInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_succ

theorem lookup_rec {t : Theory} (ht : LargeNatPropStructTheory t) :
    t.visible.lookup natRecName = some natRecInfo :=
  ht.grows_nat.visible.lookup natTheory_lookup_rec

theorem nat_const_typed {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natName []) (.const natName []) (.sort (.succ .zero)) :=
  NatWeakHead.nat_const_typed.weakenTheory ht.grows_nat

theorem natZero_typed {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natZeroName []) (.const natZeroName []) (.const natName []) :=
  NatWeakHead.natZero_typed.weakenTheory ht.grows_nat

theorem natSucc_typed {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} :
    Derives t U .safe Γ (.const natSuccName []) (.const natSuccName [])
      (.forallE (.const natName []) (.const natName [])) :=
  NatWeakHead.natSucc_typed.weakenTheory ht.grows_nat

theorem natRec_typed {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    Derives t U .safe Γ (.const natRecName [l]) (.const natRecName [l])
      (natRecType.instL [l]) :=
  (NatWeakHead.natRec_typed hl).weakenTheory ht.grows_nat

/-- Any single-constructor inductive `tn` in `t` is disjoint from the 4 `Nat` constants,
and its constructor `ctorNm` is also disjoint from the 4 `Nat` constants. -/
theorem single_ctor_nonNat {t : Theory} (ht : LargeNatPropStructTheory t)
    {tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor ΔC BC}
    (hl : t.visible.lookup tn =
      some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hlc : t.visible.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor)) :
    (tn ≠ natName ∧ tn ≠ natZeroName ∧ tn ≠ natSuccName ∧ tn ≠ natRecName) ∧
    (ctorNm ≠ natName ∧ ctorNm ≠ natZeroName ∧ ctorNm ≠ natSuccName ∧ ctorNm ≠ natRecName) := by
  have htn_nat : tn ≠ natName := by
    rintro rfl
    have heq := Option.some.inj (hl.symm.trans ht.lookup_nat)
    cases heq
  have htn_zero : tn ≠ natZeroName := by
    rintro rfl
    have heq := Option.some.inj (hl.symm.trans ht.lookup_zero)
    cases heq
  have htn_succ : tn ≠ natSuccName := by
    rintro rfl
    have heq := Option.some.inj (hl.symm.trans ht.lookup_succ)
    cases heq
  have htn_rec : tn ≠ natRecName := by
    rintro rfl
    have heq := Option.some.inj (hl.symm.trans ht.lookup_rec)
    cases heq
  have hct_nat : ctorNm ≠ natName := by
    rintro rfl
    have heq := Option.some.inj (hlc.symm.trans ht.lookup_nat)
    cases heq
  have hct_zero : ctorNm ≠ natZeroName := by
    rintro rfl
    have heq := Option.some.inj (hlc.symm.trans ht.lookup_zero)
    injection heq with _ _ _ hind
    exact htn_nat hind
  have hct_succ : ctorNm ≠ natSuccName := by
    rintro rfl
    have heq := Option.some.inj (hlc.symm.trans ht.lookup_succ)
    injection heq with _ _ _ hind
    exact htn_nat hind
  have hct_rec : ctorNm ≠ natRecName := by
    rintro rfl
    have heq := Option.some.inj (hlc.symm.trans ht.lookup_rec)
    cases heq
  exact ⟨⟨htn_nat, htn_zero, htn_succ, htn_rec⟩, ⟨hct_nat, hct_zero, hct_succ, hct_rec⟩⟩

end LargeNatPropStructTheory

/-- Pure-`Spec` composition lemma: joining any `PropStructTheory a` with `natTheory`
(in either publication order, regardless of `quotInit`) produces a `LargeNatPropStructTheory t`.
Its hypotheses match the exact fields of `IndependentSignatures.Join a natTheory t`. -/
public theorem largeNatPropStruct_of_join {a t : Theory}
    (ha : PropStructTheory a)
    (hleft : Grows a t)
    (hright : Grows natTheory t)
    (hcover : ∀ ⦃n ci⦄, t.visible.lookup n = some ci →
      a.visible.lookup n = some ci ∨ natTheory.visible.lookup n = some ci)
    (hapart : ∀ ⦃n ci⦄, natTheory.visible.lookup n = some ci → a.visible.lookup n = none)
    (hclosedRows : ∀ ⦃n iu T np ni nn all ctor recFlag reflFlag risk⦄,
      a.visible.lookup n = some (.inductInfo n iu T np ni nn all [ctor] recFlag reflFlag risk) →
      t.allow Features.projections n = true →
      a.allow Features.projections n = true ∧
        ∀ ⦃ci⦄, t.visible.lookup ctor = some ci → a.visible.lookup ctor = some ci)
    (heqns : ∀ ⦃df⦄, t.equations df → a.equations df ∨ natTheory.equations df) :
    LargeNatPropStructTheory t := by
  have hrev : t.revision = .v438 := hright.revision.symm.trans natTheory_revision
  have hclosed : EnvClosed t.visible t.equations := {
    type_closed := fun hit => (hcover hit).elim ha.closed.type_closed natTheory_closed.type_closed
    value_closed := fun hit hval =>
      (hcover hit).elim (fun h => ha.closed.value_closed h hval)
        (fun h => natTheory_closed.value_closed h hval)
    eqn_closed := fun law =>
      natTheory_closed.eqn_closed ((heqns law).resolve_left (ha.no_equations _))
  }
  have hno_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none :=
    fun _ _ hit => (hcover hit).elim (fun h => ha.no_delta h) (fun h => natTheory_no_delta h)
  have heqns_iff : ∀ df, t.equations df ↔ df = natRecZeroEq ∨ df = natRecSuccEq := fun df =>
    ⟨fun law => natTheory_equations_iff.mp ((heqns law).resolve_left (ha.no_equations df)),
     fun h => hright.laws (natTheory_equations_iff.mpr h)⟩
  obtain ⟨ra, boundA, hba, htypesA, hfieldsA⟩ := ha.ranked
  let rank : Name → Nat := fun n => if (natTheory.visible.lookup n).isSome then 0 else ra n
  have hrank_a : ∀ ⦃n ci⦄, a.visible.lookup n = some ci → rank n = ra n := by
    intro n ci hit
    have hnone : natTheory.visible.lookup n = none := by
      cases hn : natTheory.visible.lookup n with
      | none => rfl
      | some ci' =>
        have hbad := hapart hn
        rw [hbad] at hit; cases hit
    simp [rank, hnone]
  have hgrow_below : ∀ k, Grows (belowTheory a ra k) (belowTheory t rank k) := fun k => {
    revision := hleft.revision
    projection := hleft.projection
    features := hleft.features
    equations := hleft.equations
    names := {
      lookup := by
        intro c info hit
        change (if decide (ra c < k) then a.env.lookup c else none) = some info at hit
        split at hit
        next hlt =>
          have hvis : a.visible.lookup c = some info.hideProof := by
            rw [Theory.visible, ha.revision]
            exact Env.lookup_hideProofs hit
          have hrc : rank c = ra c := hrank_a hvis
          change (if decide (rank c < k) then t.env.lookup c else none) = some info
          rw [hrc]
          simpa only [hlt, ite_true] using hleft.names.lookup hit
        next => cases hit
      quotInit := hleft.names.quotInit
    }
  }
  refine ⟨hrev, hright, hclosed, hno_delta, heqns_iff, rank, max 1 boundA, ?_, ?_, ?_⟩
  · intro c ci hit
    rcases hcover hit with ha_hit | hn_hit
    · rw [hrank_a ha_hit]
      exact Nat.lt_of_lt_of_le (hba ha_hit) (Nat.le_max_right 1 boundA)
    · simp only [rank, hn_hit, Option.isSome_some, ↓reduceIte]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_max_left 1 boundA)
  · intro c ci U ls hit hsafe hwf hlen hc1 hc2 hc3 hc4
    rcases hcover hit with ha_hit | hn_hit
    · obtain ⟨u, hty⟩ := htypesA ha_hit hsafe hwf hlen
      rw [hrank_a ha_hit]
      exact ⟨u, hty.weakenTheory (hgrow_below (ra c))⟩
    · rcases natTheory_visible_lookup hn_hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl hc1
      · exact absurd rfl hc2
      · exact absurd rfl hc3
      · exact absurd rfl hc4
  · intro tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i ΔC BC
      grant hl hlc hΔC hi hwf hlen
    rcases hcover hl with ha_hl | hn_hl
    · obtain ⟨hgrant_a, hctor_a⟩ := hclosedRows ha_hl grant
      have ha_hlc := hctor_a hlc
      obtain ⟨hlwf, hfield⟩ := hfieldsA hgrant_a ha_hl ha_hlc hΔC hi hwf hlen
      rw [hrank_a ha_hlc]
      exact ⟨hlwf, hfield.weakenTheory (hgrow_below (ra ctorNm))⟩
    · rcases natTheory_visible_lookup hn_hl with ⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩ <;>
        cases hbad

/-- Concrete target theory: large `Nat` with its 2 iota equations plus `Iff` headers
(`projections = true`, `eta = true`, no `Iff` iota equation). -/
public abbrev natIffTheory : Theory := Revision.signature natTheory iffRequest

private theorem iffRequest_records_eq :
    iffRequest.records = [iffIndInfo, iffIntroInfo, iffRecInfo] := rfl

private theorem name_ne_of_eqB_false {a b : Name} (h : nameEqB a b = false) : a ≠ b :=
  fun heq => by rw [nameEqB_iff.mpr heq] at h; cases h

private theorem iff_after_lookup (E : Env) (c : Name) :
    (iffRequest.after E).lookup c =
      if c = recName iffName then some iffRecInfo
      else if c = iffIntroName then some iffIntroInfo
      else if c = iffName then some iffIndInfo
      else E.lookup c := by
  change (iffRequest.records.foldl Env.extend E).lookup c = _
  rw [iffRequest_records_eq]
  simp only [List.foldl_cons, List.foldl_nil, Env.extend]
  rfl

private theorem iff_extend_index (idx : Name → Option Features) (n : Name) :
    iffRequest.extend idx n =
      if nameEqB iffName n then some Revision.Controls.dataRecord else idx n := by
  change (Option.map Prod.snd
    (List.find? (fun p => nameEqB p.1.name n)
      [(StdAxioms.iffDecl.types[0], Revision.Controls.dataRecord)])).orElse (fun _ => idx n) = _
  simp only [List.find?]
  change (Option.map Prod.snd
    (match nameEqB iffName n with
     | true => some (StdAxioms.iffDecl.types[0], Revision.Controls.dataRecord)
     | false => none)).orElse (fun _ => idx n) = _
  cases nameEqB iffName n <;> rfl

public theorem natIffTheory_grows_iffSignature : Grows iffSignature natIffTheory where
  revision := rfl
  projection := rfl
  names := {
    lookup := by
      intro c ci hit
      change (iffRequest.after Env.empty).lookup c = some ci at hit
      change (iffRequest.after natTheory.env).lookup c = some ci
      rw [iff_after_lookup] at hit ⊢
      by_cases h1 : c = recName iffName
      · simpa [h1] using hit
      · by_cases h2 : c = iffIntroName
        · simpa [h1, h2] using hit
        · by_cases h3 : c = iffName
          · simpa [h1, h2, h3] using hit
          · simp [h1, h2, h3] at hit; cases hit
    quotInit := id
  }
  features := by
    intro n a h
    change iffRequest.extend Theory.empty.index n = some a at h
    change iffRequest.extend natTheory.index n = some a
    rw [iff_extend_index] at h ⊢
    cases hc : nameEqB iffName n with
    | true => simpa [hc] using h
    | false => simp [hc] at h; cases h
  equations := by intro _ _ h; cases h

public theorem natIffTheory_grows_natTheory : Grows natTheory natIffTheory where
  revision := rfl
  projection := rfl
  names := {
    lookup := by
      intro c ci hit
      have hvis : natTheory.visible.lookup c = some ci.hideProof := by
        rw [Theory.visible, natTheory_revision]
        exact Env.lookup_hideProofs hit
      have hne : c ≠ iffName ∧ c ≠ iffIntroName ∧ c ≠ recName iffName := by
        rcases natTheory_visible_lookup hvis with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide),
            name_ne_of_eqB_false (by decide)⟩
      change (iffRequest.after natTheory.env).lookup c = some ci
      rw [iff_after_lookup]
      simp [hne.1, hne.2.1, hne.2.2, hit]
    quotInit := id
  }
  features := by
    intro n a h
    change iffRequest.extend natTheory.index n = some a
    rw [iff_extend_index]
    have hne : nameEqB iffName n = false := by
      rw [natTheory_index_eq] at h
      cases hc : nameEqB natName n with
      | false => simp [hc] at h
      | true =>
        have hEq : natName = n := nameEqB_iff.mp hc
        subst hEq; decide
    simpa [hne] using h
  equations _ _ h := h

/-- Concrete instance: `natIffTheory := Revision.signature natTheory iffRequest` is a
`LargeNatPropStructTheory`. -/
public theorem natIffTheory_largeNatPropStruct : LargeNatPropStructTheory natIffTheory := by
  refine largeNatPropStruct_of_join iffSignature_propStruct
    natIffTheory_grows_iffSignature natIffTheory_grows_natTheory ?_ ?_ ?_ ?_
  · intro n ci hit
    change ((iffRequest.after natTheory.env).lookup n).map ConstInfo.hideProof = some ci at hit
    rw [iff_after_lookup] at hit
    by_cases h1 : n = recName iffName
    · left
      change ((iffRequest.after Env.empty).lookup n).map ConstInfo.hideProof = some ci
      rw [iff_after_lookup]; simpa [h1] using hit
    · by_cases h2 : n = iffIntroName
      · left
        change ((iffRequest.after Env.empty).lookup n).map ConstInfo.hideProof = some ci
        rw [iff_after_lookup]; simpa [h1, h2] using hit
      · by_cases h3 : n = iffName
        · left
          change ((iffRequest.after Env.empty).lookup n).map ConstInfo.hideProof = some ci
          rw [iff_after_lookup]; simpa [h1, h2, h3] using hit
        · right
          simp only [h1, h2, h3, ↓reduceIte] at hit
          exact hit
  · intro n ci hit
    have hne : n ≠ iffName ∧ n ≠ iffIntroName ∧ n ≠ recName iffName := by
      rcases natTheory_visible_lookup hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact ⟨name_ne_of_eqB_false (by decide), name_ne_of_eqB_false (by decide),
          name_ne_of_eqB_false (by decide)⟩
    change ((iffRequest.after Env.empty).lookup n).map ConstInfo.hideProof = none
    rw [iff_after_lookup]
    simp [hne.1, hne.2.1, hne.2.2]; rfl
  · intro n iu T np ni nn all ctor recFlag reflFlag risk hl _
    change ((iffRequest.after Env.empty).lookup n).map ConstInfo.hideProof = _ at hl
    rw [iff_after_lookup] at hl
    by_cases h1 : n = recName iffName
    · simp only [h1, ↓reduceIte, Option.map_some] at hl
      cases (Option.some.inj hl)
    · by_cases h2 : n = iffIntroName
      · subst h2
        have hne : iffIntroName ≠ recName iffName := name_ne_of_eqB_false (by decide)
        simp only [hne, ↓reduceIte, Option.map_some] at hl
        cases (Option.some.inj hl)
      · by_cases h3 : n = iffName
        · subst h3
          have hne1 : iffName ≠ recName iffName := name_ne_of_eqB_false (by decide)
          have hne2 : iffName ≠ iffIntroName := name_ne_of_eqB_false (by decide)
          simp only [hne1, hne2, ↓reduceIte, Option.map_some] at hl
          have hinj := Option.some.inj hl
          injection hinj with _ _ _ _ _ _ _ hctors
          have hct : ctor = iffIntroName := List.cons.inj hctors |>.1.symm
          subst hct
          refine ⟨by decide +kernel, fun {ci} hci => ?_⟩
          have hne3 : iffIntroName ≠ recName iffName := name_ne_of_eqB_false (by decide)
          change ((iffRequest.after natTheory.env).lookup iffIntroName).map ConstInfo.hideProof = some ci at hci
          change ((iffRequest.after Env.empty).lookup iffIntroName).map ConstInfo.hideProof = some ci
          rw [iff_after_lookup] at hci ⊢
          simpa only [hne3, ↓reduceIte] using hci
        · simp only [h1, h2, h3, ↓reduceIte] at hl
          cases hl
  · intro df law
    obtain ⟨o, hreg, _⟩ := law
    exact Or.inr ⟨o, hreg, natTheory_valid.active hreg⟩

/-! ## 2. Context validity, simultaneous substitution, and `Nat.rec` reduction in `t` -/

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

theorem LargeNatPropStructTheory.lookup_formed {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) {i : Nat} {A : Expr}
    (h : LocalTyLookup Γ i A) : ∃ u, Derives t U .safe Γ A A (.sort u) := by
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

theorem LargeNatPropStructTheory.values {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    RevisionProducts.Values t .safe U Γ := by
  induction hctx with
  | nil => intro _ _ _ h; cases h
  | cdecl _ _ ih => exact ih.extend ht.closed _ (by nofun)
  | ldecl _ _ hv ih =>
    exact ih.extend ht.closed _ (by
      intro _ _ eq; cases eq
      exact (RevisionProducts.endpoints ht.closed ht.products hv ih).1)

theorem LargeNatPropStructTheory.levelScope {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    ∀ d ∈ Γ, LocalDecl.LevelWF U d := by
  induction hctx with
  | nil => intro _ hm; cases hm
  | cdecl _ hA ih =>
    have hwf := ((hA.forget (fun _ => ht.closed)).levelScope ih).1
    exact List.forall_mem_cons.mpr ⟨hwf, ih⟩
  | ldecl _ _ hv ih =>
    have hwf := (hv.forget (fun _ => ht.closed)).levelScope ih
    exact List.forall_mem_cons.mpr ⟨⟨hwf.2.2, hwf.1⟩, ih⟩

/-- Type-formation validity for every `LargeNatPropStructTheory t` in any `InertCtx t U Γ`. -/
theorem LargeNatPropStructTheory.validity {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {x y A : Expr}
    (h : Derives t U .safe Γ x y A) (hctx : InertCtx t U Γ) :
    ∃ u, Derives t U .safe Γ A A (.sort u) := by
  induction h with
  | bvar hv => exact ht.lookup_formed hctx hv
  | bvarZeta hv => exact ht.lookup_formed hctx (LocalValLookup.toTyLookup hv)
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
      (RevisionProducts.endpoints ht.closed ht.products hPi (ht.values hctx)).1 _ _ rfl
    exact ⟨_, hcod.inst_cdecl ht.closed (der_left arg)⟩
  | lamDF dom _ _ ihb =>
    have hA := der_left dom
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, .forallEDF hA hB⟩
  | forallEDF dom body =>
    have hwf :=
      ((Derives.forallEDF dom body).forget (fun _ => ht.closed)).levelScope (ht.levelScope hctx)
    exact ⟨_, .sortDF hwf.2.2 hwf.2.2 rfl⟩
  | defeqDF hAB _ => exact ⟨_, der_right hAB⟩
  | beta _ ha ihb iha =>
    obtain ⟨_, hA⟩ := iha hctx
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, hB.inst_cdecl ht.closed ha⟩
  | proofIrrel hp _ _ => exact ⟨_, hp⟩
  | delta hit _ hval =>
    have hnone := ht.no_delta hit; rw [hval] at hnone; cases hnone
  | @extra Γ df ls law safe wfl wfr wft wfls len =>
    have hnat_law : natTheory.equations df :=
      natTheory_equations_iff.mpr ((ht.equations_iff df).1 law)
    have hnat_der : Derives natTheory U .safe [] (df.lhs.instL ls) (df.rhs.instL ls)
        (df.type.instL ls) :=
      .extra hnat_law safe wfl wfr wft wfls len
    obtain ⟨u, hu⟩ := natValidity hnat_der .nil
    have hcl := (ht.closed.eqn_closed law).2.2.instL ls
    exact ⟨u, derives_outside ht.closed (hu.weakenTheory ht.grows_nat) hcl hcl trivial _⟩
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
    | succ j =>
      simp [liftK, Subst.lift, ih (Nat.lt_of_succ_lt_succ h), Expr.lift, Expr.liftN,
        Lean4Lean.liftVar, Nat.add_comm]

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

/-- Reflexive simultaneous substitution for every `LargeNatPropStructTheory t`. -/
theorem LargeNatPropStructTheory.subst_self {t : Theory} (ht : LargeNatPropStructTheory t)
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
  | extra law safe wfl wfr wft wfls len =>
    obtain ⟨cl, cr, ct⟩ := ht.closed.eqn_closed law
    rw [closedN_esubst_zero (cl.instL _), closedN_esubst_zero (cr.instL _),
        closedN_esubst_zero (ct.instL _)]
    exact .extra law safe wfl wfr wft wfls len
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

theorem LargeNatPropStructTheory.change_ldecl {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {A A' v v' x y T : Expr} {u : VLevel}
    (hAA' : Derives t U .safe Γ A A' (.sort u))
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A' v' :: Γ) x y T := by
  have S : InertSubstSelf t U (.ldecl A' v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb; rw [esubst_id]
      cases hb with
      | zeroL => exact .defeqDF (hAA'.symm.weak ht.closed _) (.bvar .zeroL)
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak ht.closed (.ldecl A' v')
    bvarZeta := by
      intro i w B hv; rw [esubst_id, esubst_id]
      cases hv with
      | zero =>
        exact (Derives.defeqDF (hAA'.symm.weak ht.closed _) (.bvarZeta .zero)).trans
          (hvv'.symm.weak ht.closed _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak ht.closed (.ldecl A' v')
  }
  simpa [esubst_id] using ht.subst_self h S

theorem LargeNatPropStructTheory.change_ldecl_val {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {A v v' x y T : Expr}
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A v' :: Γ) x y T := by
  have S : InertSubstSelf t U (.ldecl A v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb; rw [esubst_id]
      cases hb with
      | zeroL => exact .bvar .zeroL
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak ht.closed (.ldecl A v')
    bvarZeta := by
      intro i w B hv; rw [esubst_id, esubst_id]
      cases hv with
      | zero => exact (Derives.bvarZeta .zero).trans (hvv'.symm.weak ht.closed _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak ht.closed (.ldecl A v')
  }
  simpa [esubst_id] using ht.subst_self h S


/-- `Nat.rec.{l} m z s Nat.zero ≡ z` in any `LargeNatPropStructTheory t`. -/
theorem LargeNatPropStructTheory.natRecZero_derives {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s : Expr}
    (hl : l.WF U)
    (hm : Derives t U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives t U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives t U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1)))))) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.const natZeroName []))
      z (.app m (.const natZeroName [])) :=
  ShapeLogRelCore.natRecZero_derives_of_grows ht.grows_nat ht.closed hl hm hz hs

/-- `Nat.rec.{l} m z s (Nat.succ k) ≡ s k (Nat.rec.{l} m z s k)` in any `LargeNatPropStructTheory t`. -/
theorem LargeNatPropStructTheory.natRecSucc_derives {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {m z s k : Expr}
    (hl : l.WF U)
    (hm : Derives t U .safe Γ m m (.forallE (.const natName []) (.sort l)))
    (hz : Derives t U .safe Γ z z (.app m (.const natZeroName [])))
    (hs : Derives t U .safe Γ s s
      (.forallE (.const natName [])
        (.forallE (.app m.lift (.bvar 0))
          (.app m.lift.lift (.app (.const natSuccName []) (.bvar 1))))))
    (hk : Derives t U .safe Γ k k (.const natName [])) :
    Derives t U .safe Γ
      (.app (.app (.app (.app (.const natRecName [l]) m) z) s) (.app (.const natSuccName []) k))
      (.app (.app s k) (.app (.app (.app (.app (.const natRecName [l]) m) z) s) k))
      (.app m (.app (.const natSuccName []) k)) :=
  ShapeLogRelCore.natRecSucc_derives_of_grows ht.grows_nat ht.closed hl hm hz hs hk

/-! ## 3. `LE_Interp.sound` for every `LargeNatPropStructTheory t` -/

theorem le_interp_proj_le {ρ : Valuation} {m : TShape} {n : Name} {i : Nat} {e : Expr}
    (h : LE_Interp ρ m (.proj n i e)) : m ≤ TShape.bot :=
  ShapeLogRelCore.le_interp_proj_le h

theorem le_interp_nonNat_const_le {ρ : Valuation} {m : TShape} {c : Name} {ls : List VLevel}
    (h1 : c ≠ natName) (h2 : c ≠ natZeroName) (h3 : c ≠ natSuccName) (h4 : c ≠ natRecName)
    (h : LE_Interp ρ m (.const c ls)) : m ≤ TShape.bot :=
  ShapeLogRelCore.le_interp_nonNat_const_le h1 h2 h3 h4 h

theorem le_interp_appN_nonNat_const_le {ρ : Valuation} {m : TShape} {c : Name} {ls : List VLevel}
    {xs : List Expr}
    (h1 : c ≠ natName) (h2 : c ≠ natZeroName) (h3 : c ≠ natSuccName) (h4 : c ≠ natRecName)
    (h : LE_Interp ρ m ((Expr.const c ls).appN xs)) : m ≤ TShape.bot :=
  ShapeLogRelCore.le_interp_appN_nonNat_const_le h1 h2 h3 h4 h

private theorem le_interp_closedN_iff {e : Expr} {k : Nat} (hc : e.ClosedN k)
    {ρ₁ ρ₂ : Valuation} (hag : ∀ i, i < k → ρ₁ i = ρ₂ i) {m : TShape} :
    LE_Interp ρ₁ m e ↔ LE_Interp ρ₂ m e := by
  have dir : ∀ {ρ₁ ρ₂ : Valuation} {m : TShape} {e : Expr} {k : Nat},
      e.ClosedN k → (∀ i, i < k → ρ₁ i = ρ₂ i) → LE_Interp ρ₁ m e → LE_Interp ρ₂ m e := by
    intro ρ₁ ρ₂ m e k hc hag h
    induction h generalizing k ρ₂ with
    | bot hb => exact .bot hb
    | bvar hb => exact .bvar (hag _ hc ▸ hb)
    | sort hb => exact .sort hb
    | natConst hb => exact .natConst hb
    | natZero hb => exact .natZero hb
    | natSucc hd hf hb => exact .natSucc hd hf hb
    | natRec hm ht hr hf => exact .natRec hm ht hr hf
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


private theorem stripExpr_proj_local (Γ : List LocalDecl) (tn : Name) (i : Nat) (e : Expr) :
    stripExpr Γ (.proj tn i e) = .proj tn i (stripExpr Γ e) :=
  ShapeLogRelCore.stripExpr_proj Γ tn i e

private theorem stripExpr_appN_local (Γ : List LocalDecl) (f : Expr) (xs : List Expr) :
    stripExpr Γ (f.appN xs) = (stripExpr Γ f).appN (xs.map (stripExpr Γ)) :=
  ShapeLogRelCore.stripExpr_appN Γ f xs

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

/-- Rank-stratified soundness of `NatShapeLattice.LE_Interp` for every `LargeNatPropStructTheory t`. -/
theorem largeNatPropStruct_LE_Interp_sound_below {t : Theory} (ht : LargeNatPropStructTheory t)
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
      ∀ {ρ : Valuation}, Valuation.Fits Γ ρ →
        (∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ M) ↔ LE_Interp ρ m (stripExpr Γ N)) ∧
        (∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ M) →
          InterpTyped ρ m (stripExpr Γ M) (stripExpr Γ A)) := by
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
      refine ⟨fun {_} => ⟨fun h => .sort (hnz ▸ LE_InterpGen.sort_le h),
        fun h => .sort (hnz.symm ▸ LE_InterpGen.sort_le h)⟩, fun {m} hm => ?_⟩
      refine ⟨TShape.sort (vlevelNonZero l₁), TShape.type, LE_InterpGen.sort_le hm,
        .sort (TShape.le_refl _), ?_, TShape.HasType.sort_type⟩
      have hsucc : vlevelNonZero (.succ l₁) = true := vlevelNonZero_succ l₁
      exact .sort (by rw [hsucc]; exact TShape.le_refl _)
    | @constDF Γ c ci ls ls' hit _ _ _ _ len heqs =>
      intro _ ρ _
      have hit_t : t.visible.lookup c = some ci :=
        ((belowTheory_visible_lookup_iff ht.revision rank r).1 hit).2
      by_cases hc1 : c = natName
      · subst hc1
        have hci : ci = natInductInfo := Option.some.inj (hit_t.symm.trans ht.lookup_nat)
        subst hci
        cases ls with
        | cons _ _ => cases len
        | nil =>
          cases heqs
          have hty_eq : stripExpr Γ (natInductInfo.type.instL []) = .sort (.succ .zero) := rfl
          rw [stripExpr_const, hty_eq]
          refine ⟨fun {_} => Iff.rfl, fun hm => ?_⟩
          refine ⟨TShape.nat, TShape.type, LE_InterpGen.natConst_le hm,
            .natConst (TShape.le_refl _), ?_, TShape.HasType.nat_type⟩
          have hsucc : vlevelNonZero (.succ .zero) = true := vlevelNonZero_succ .zero
          exact .sort (by rw [hsucc]; exact TShape.le_refl _)
      · by_cases hc2 : c = natZeroName
        · subst hc2
          have hci : ci = natZeroInfo := Option.some.inj (hit_t.symm.trans ht.lookup_zero)
          subst hci
          cases ls with
          | cons _ _ => cases len
          | nil =>
            cases heqs
            have hty_eq : stripExpr Γ (natZeroInfo.type.instL []) = .const natName [] := rfl
            rw [stripExpr_const, hty_eq]
            exact ⟨fun {_} => Iff.rfl, fun hm =>
              ⟨TShape.zero, TShape.nat, LE_InterpGen.natZero_le hm,
               .natZero (TShape.le_refl _), .natConst (TShape.le_refl _), TShape.HasType.zero_nat⟩⟩
        · by_cases hc3 : c = natSuccName
          · subst hc3
            have hci : ci = natSuccInfo := Option.some.inj (hit_t.symm.trans ht.lookup_succ)
            subst hci
            cases ls with
            | cons _ _ => cases len
            | nil =>
              cases heqs
              have hty_eq : stripExpr Γ (natSuccInfo.type.instL []) =
                  .forallE (.const natName []) (.const natName []) := rfl
              rw [stripExpr_const, hty_eq]
              exact ⟨fun {_} => Iff.rfl, fun hm => natSucc_interp_typed hm⟩
          · by_cases hc4 : c = natRecName
            · subst hc4
              have hci : ci = natRecInfo := Option.some.inj (hit_t.symm.trans ht.lookup_rec)
              subst hci
              cases ls with
              | nil => cases len
              | cons l₁ rest =>
                cases rest with
                | cons _ _ => cases len
                | nil =>
                  cases ls' with
                  | nil => cases heqs
                  | cons l₂ rest' =>
                    cases rest' with
                    | cons _ _ => cases heqs with | cons _ hnil => cases hnil
                    | nil =>
                      cases heqs with
                      | cons hl _ =>
                        rw [natRecInfo_type_eq]
                        have hclosed : (natRecType.instL [l₁]).ClosedN 0 := by
                          unfold natRecType
                          simp only [Expr.instL, VLevel.inst, Expr.ClosedN]
                          refine ⟨⟨trivial, trivial⟩, ⟨⟨by omega, trivial⟩,
                            ⟨⟨trivial, ⟨⟨by omega, by omega⟩, ⟨by omega, ⟨trivial, by omega⟩⟩⟩⟩,
                              ⟨trivial, ⟨by omega, by omega⟩⟩⟩⟩⟩
                        have hstrip_ty : stripExpr Γ (natRecType.instL [l₁]) = natRecType.instL [l₁] := by
                          rw [stripExpr_closed hclosed]
                          unfold natRecType; rfl
                        rw [stripExpr_const, stripExpr_const, hstrip_ty]
                        refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun {m} hm => ?_⟩
                        · generalize he : Expr.const natRecName [l₁] = e at hm
                          cases hm with
                          | bot hb => exact .bot hb
                          | natConst _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | natZero _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | natSucc _ _ _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
                          | natRec hm' ht' hr hf =>
                            have hle := List.cons.inj (Expr.const.inj he).2 |>.1
                            subst hle
                            exact .natRec hm' ht' ((LE_Interp0.natRecType_congr hl).1 hr) hf
                        · generalize he : Expr.const natRecName [l₂] = e at hm
                          cases hm with
                          | bot hb => exact .bot hb
                          | natConst _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | natZero _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | natSucc _ _ _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
                          | natRec hm' ht' hr hf =>
                            have hle := List.cons.inj (Expr.const.inj he).2 |>.1
                            subst hle
                            exact .natRec hm' ht' ((LE_Interp0.natRecType_congr hl).2 hr) hf
                        · generalize he : Expr.const natRecName [l₁] = e at hm
                          cases hm with
                          | bot hb => exact InterpTyped.bot hb
                          | natConst _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | natZero _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | natSucc _ _ _ => exact (LE_InterpGen.const_eq_contra he).elim
                          | bvar _ | sort _ | app _ _ _ | lam _ _ _ _ | forallE _ _ _ _ _ => cases he
                          | natRec hm' ht' hr hf =>
                            have hle := List.cons.inj (Expr.const.inj he).2 |>.1
                            subst hle
                            exact ⟨_, _, hm', .natRec (TShape.le_refl _) ht' hr hf,
                              (LE_InterpGen.closed_iff hclosed).1 (LE_Interp0.toFull hr), ht'⟩
            · simp only [stripExpr_const]
              exact ⟨fun {_} =>
                ⟨fun h => .bot (le_interp_nonNat_const_le hc1 hc2 hc3 hc4 h),
                 fun h => .bot (le_interp_nonNat_const_le hc1 hc2 hc3 hc4 h)⟩,
                fun hm => InterpTyped.bot (le_interp_nonNat_const_le hc1 hc2 hc3 hc4 hm)⟩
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
      · exact LE_Interp.sound_app (fun {m'} hm' => by simpa [stripExpr_forallE] using hf_ty hm') hm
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
      · exact LE_Interp.sound_lam (fun ha hx => (ihb hΓA (W.cdecl ha hx)).2) hm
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
      · exact LE_Interp.sound_forallE
          (fun {a} ha => InterpTyped.hsort' (fun {x} hx => by simpa [stripExpr_sort] using hA_ty hx) ha)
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
      refine ⟨fun {m} => ⟨LE_Interp.app_lam_le, fun hm => ?_⟩, fun hm => ?_⟩
      · obtain ⟨x, hb_m, hx_a⟩ := LE_Interp.inst_iff.1 hm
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
      · exact LE_Interp.sound_app (LE_Interp.sound_lam (fun ha hx => (ihb hΓA (W.cdecl ha hx)).2)) hm
    | @eta Γ A B f _ ihf =>
      intro hΓ ρ W
      obtain ⟨_, hf_ty⟩ := ihf hΓ W
      rw [stripExpr_lam, stripExpr_app, stripExpr_lift_cdecl, stripExpr_bvar_zero_cdecl]
      have heq : ∀ {m : TShape},
          LE_Interp ρ m (.lam (stripExpr Γ A) (.app (stripExpr Γ f).lift (.bvar 0))) ↔
          LE_Interp ρ m (stripExpr Γ f) := by
        intro m
        constructor
        · intro hm
          cases hm with
          | bot hb => exact .bot hb
          | @lam _ n a g _ _ _ ha hd hbody hle =>
            have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ g.1),
                ∃ fp : TShape, LE_Interp ρ fp (stripExpr Γ f) ∧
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
                have hfp' := LE_InterpGen.weak_iff.1 hfp
                have ha0_le := TShape.le_trans (LE_InterpGen.bvar_iff.1 ha0) (WShape.le_to_T hx'le)
                exact ⟨_, hfp', TShape.le_trans hp2_gx'
                  (TShape.le_trans hle0 (TShape.app_mono (TShape.le_refl _) ha0_le))⟩
            have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ g.1),
                ∃ fJ : TShape, LE_Interp ρ fJ (stripExpr Γ f) ∧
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
                have hc := LE_Interp.compat hfp hfr
                refine ⟨TShape.join fp fr hc, LE_Interp.join hfp hfr, fun q hq => ?_⟩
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
                  have hs_orig : LE_Interp ρ (WShape.forallE b_s f_s).T
                      (.forallE (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) B)) :=
                    .forallE hb_pi hb_pi' hd_pi hbody_pi hsle
                  have hb_A : LE_Interp ρ (b_s.lift K hns).T (stripExpr Γ A) :=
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
          (∀ {m}, LE_Interp ρ m M → InterpTyped ρ m M (stripExpr Γ P)) →
          ∀ {m}, LE_Interp ρ m M → m ≤ TShape.bot := by
        intro M hM m hm
        obtain ⟨m', a, hmm', _, haP, htm'⟩ := hM hm
        obtain ⟨a', s, haa', _, hs0, hta'⟩ := hP_ty haP
        rw [stripExpr_sort] at hs0
        have ha'_prop : a'.HasType (TShape.sort false) := by
          have hle := LE_InterpGen.sort_le hs0; rw [vlevelNonZero_zero] at hle
          exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta'
        have hm'_a' : m'.HasType a' := TShape.HasType.mono_r haa' ha'_prop.toType htm'
        exact TShape.le_trans hmm' (ha'_prop.proofIrrel hm'_a')
      exact ⟨fun {_} => ⟨fun h => .bot (toBot hp_ty h), fun h => .bot (toBot hq_ty h)⟩,
        fun h => InterpTyped.bot (toBot hp_ty h)⟩
    | delta hit _ hval =>
      have hnone := ht.no_delta ((belowTheory_visible_lookup_iff ht.revision rank r).1 hit).2
      rw [hval] at hnone; cases hnone
    | @extra Γ df ls law _ _ _ _ _ len =>
      intro _ ρ _
      have law_t := (belowTheory_grows t rank r).laws law
      rcases (ht.equations_iff df).1 law_t with rfl | rfl
      · cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            obtain ⟨cl, cr, ct⟩ := ht.closed.eqn_closed law_t
            have h1 : stripExpr Γ (natRecZeroEq.lhs.instL [l]) = natRecZeroEq.lhs.instL [l] := by
              rw [stripExpr_closed (cl.instL _)]; unfold natRecZeroEq; rfl
            have h2 : stripExpr Γ (natRecZeroEq.rhs.instL [l]) = natRecZeroEq.rhs.instL [l] := by
              rw [stripExpr_closed (cr.instL _)]; unfold natRecZeroEq; rfl
            have h3 : stripExpr Γ (natRecZeroEq.type.instL [l]) = natRecZeroEq.type.instL [l] := by
              rw [stripExpr_closed (ct.instL _)]; unfold natRecZeroEq; rfl
            rw [h1, h2, h3]
            exact ⟨fun {_} => natRecZeroEq_sound.1, fun hm => natRecZeroEq_sound.2 hm⟩
      · cases ls with
        | nil => cases len
        | cons l rest =>
          cases rest with
          | cons _ _ => cases len
          | nil =>
            obtain ⟨cl, cr, ct⟩ := ht.closed.eqn_closed law_t
            have h1 : stripExpr Γ (natRecSuccEq.lhs.instL [l]) = natRecSuccEq.lhs.instL [l] := by
              rw [stripExpr_closed (cl.instL _)]; unfold natRecSuccEq; rfl
            have h2 : stripExpr Γ (natRecSuccEq.rhs.instL [l]) = natRecSuccEq.rhs.instL [l] := by
              rw [stripExpr_closed (cr.instL _)]; unfold natRecSuccEq; rfl
            have h3 : stripExpr Γ (natRecSuccEq.type.instL [l]) = natRecSuccEq.type.instL [l] := by
              rw [stripExpr_closed (ct.instL _)]; unfold natRecSuccEq; rfl
            rw [h1, h2, h3]
            exact ⟨fun {_} => natRecSuccEq_sound.1, fun hm => natRecSuccEq_sound.2 hm⟩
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
      simp only [LE_Interp.inst_iff]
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
      exact ⟨fun {_} => Iff.rfl, fun hm => natToPeano_interp_typed hm⟩
    | strLitDF rev =>
      change t.revision = .v436 at rev
      rw [ht.revision] at rev; cases rev
    | projDF =>
      intro _ ρ _
      rw [stripExpr_proj_local, stripExpr_proj_local]
      exact ⟨fun {_} => ⟨fun h => .bot (le_interp_proj_le h), fun h => .bot (le_interp_proj_le h)⟩,
        fun hm => InterpTyped.bot (le_interp_proj_le hm)⟩
    | @projBeta Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
        i ls args fieldTy val ΔC BC aTys aDoms aBodies
        grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext _ hproj _
        ihArgs _ _ =>
      intro hΓ ρ W
      rw [stripExpr_proj_local]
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
          (∀ j : Fin k, LE_Interp ρ (xs j) (stripExpr Γ (args.getD j.val (.sort .zero)))) →
          ∃ xs' : Fin k → TShape,
            (∀ j : Fin k, xs j ≤ xs' j) ∧
            Valuation.Fits (telPrefix (ΔC.map (·.instL ls)) k) (pushVec Valuation.nil xs') := by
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
          obtain ⟨ρy, hdk_y, hσy⟩ := LE_Interp.subst_iff.1 hdk
          have hys_ok : ∀ j : Fin k,
              LE_Interp ρ (TShape.join (xs j.castSucc) (ρy (k - 1 - j.val))
                (LE_Interp.compat (hxs j.castSucc) (by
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
            exact LE_Interp.join (hxs j.castSucc) (by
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
              (LE_Interp.compat (hxs j.castSucc) (by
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
          have hdk_prev : LE_Interp (pushVec Valuation.nil xs'_prev) dk
              (stripExpr (telPrefix (ΔC.map (·.instL ls)) k) ((ΔC[k]'(hΔC ▸ hk_lt)).instL ls)) := by
            rw [stripExpr_telPrefix]
            have h1 : LE_Interp (pushVec Valuation.nil (fun j : Fin k => ρy (k - 1 - j.val))) dk
                (zetaErase ((ΔC[k]'(hΔC ▸ hk_lt)).instL ls)) := by
              refine (le_interp_closedN_iff (closedN_zetaErase (hclosed_dom k hk_lt)) ?_).1 hdk_y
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
          have hW_ext : Valuation.Fits (telPrefix (ΔC.map (·.instL ls)) (k + 1)) (pushVec Valuation.nil xs') := by
            have hk_map : k < (ΔC.map (·.instL ls)).length := by simp [hΔC, hk_lt]
            rw [telPrefix_succ hk_map]
            have heq_prev : (fun j : Fin k => xs' j.castSucc) = xs'_prev := by
              funext j; simp [xs', j.isLt]
            have heq_last : xs' ⟨k, Nat.lt_succ_self k⟩ = xk' := by simp [xs']
            simpa [pushVec, heq_prev, heq_last, List.getElem_map] using hW_prev.cdecl hdk_prev htxk'
          exact ⟨xs', hxs_le', hW_ext⟩
      have toBot_val : ∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ val) → m ≤ TShape.bot := by
        intro m hm
        have hval_getD : args.getD (nP + i) (.sort .zero) = val := by
          simp [List.getD, hval]
        have hm' : LE_Interp ρ m (stripExpr Γ (args.getD (nP + i) (.sort .zero))) := by
          rwa [hval_getD]
        obtain ⟨m', a, hmm', _, ha, htm'⟩ := (ihArgs ⟨nP + i, by omega⟩ hΓ W).2 hm'
        rw [haDoms_eq (nP + i) (by omega), stripExpr_esubst_argSub Γ args (hclosed_dom (nP + i) (by omega))] at ha
        obtain ⟨ρy, ha_y, hσy⟩ := LE_Interp.subst_iff.1 ha
        let xs : Fin (nP + i) → TShape := fun j => ρy (nP + i - 1 - j.val)
        have hxs : ∀ j : Fin (nP + i), LE_Interp ρ (xs j) (stripExpr Γ (args.getD j.val (.sort .zero))) := by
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
        have ha_tel : LE_Interp (pushVec Valuation.nil xs') a
            (stripExpr (telPrefix (ΔC.map (·.instL ls)) (nP + i)) ((ΔC[nP + i]'(by omega)).instL ls)) := by
          rw [stripExpr_telPrefix]
          have h1 : LE_Interp (pushVec Valuation.nil xs) a
              (zetaErase ((ΔC[nP + i]'(by omega)).instL ls)) := by
            refine (le_interp_closedN_iff (closedN_zetaErase (hclosed_dom (nP + i) (by omega))) ?_).1 ha_y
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
          obtain ⟨A', hA', rfl⟩ := hd
          have hA'_in : A' ∈ ΔC.map (·.instL ls) := List.mem_of_mem_take hA'
          obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hA'_in
          exact levelWF_instL ((levelWF_forallTel_all hctor_lwf).1 D hD) hls_wf hls
        obtain ⟨a', s, haa', _, hs0, hta'⟩ :=
          (ih_rank (rank ctorNm) hrank_lt hfield_prop htel_lwf hW_tel).2 ha_tel
        rw [stripExpr_sort] at hs0
        have ha'_prop : a'.HasType (TShape.sort false) := by
          have hle := LE_InterpGen.sort_le hs0; rw [vlevelNonZero_zero] at hle
          exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta'
        have hm'_a' : m'.HasType a' := TShape.HasType.mono_r haa' ha'_prop.toType htm'
        exact TShape.le_trans hmm' (ha'_prop.proofIrrel hm'_a')
      exact ⟨fun {_} => ⟨fun h => .bot (le_interp_proj_le h), fun h => .bot (toBot_val h)⟩,
        fun hm => InterpTyped.bot (le_interp_proj_le hm)⟩
    | @structEta Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e
        ΔC BC _ hl hlc _ _ _ _ _ ihObj _ =>
      intro hΓ ρ W
      have hl_t := ((belowTheory_visible_lookup_iff ht.revision rank r).1 hl).2
      have hlc_t := ((belowTheory_visible_lookup_iff ht.revision rank r).1 hlc).2
      obtain ⟨⟨htn1, htn2, htn3, htn4⟩, ⟨hct1, hct2, hct3, hct4⟩⟩ := ht.single_ctor_nonNat hl_t hlc_t
      obtain ⟨_, he_ty⟩ := ihObj hΓ W
      have toBot_e : ∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ e) → m ≤ TShape.bot := by
        intro m hm
        obtain ⟨m', a, hmm', _, ha, htm'⟩ := he_ty hm
        rw [stripExpr_appN_local, stripExpr_const] at ha
        exact TShape.le_trans hmm' (htm'.bot_r (le_interp_appN_nonNat_const_le htn1 htn2 htn3 htn4 ha))
      have toBot_rhs : ∀ {m : TShape},
          LE_Interp ρ m (stripExpr Γ ((Expr.const ctorNm ls).appN
            (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))) → m ≤ TShape.bot := by
        intro m hm
        rw [stripExpr_appN_local, stripExpr_const] at hm
        exact le_interp_appN_nonNat_const_le hct1 hct2 hct3 hct4 hm
      exact ⟨fun {_} => ⟨fun h => .bot (toBot_e h), fun h => .bot (toBot_rhs h)⟩,
        fun hm => InterpTyped.bot (toBot_e hm)⟩
    | @unique Γ A x y _ hx _ _ ihx ihy ihg =>
      intro hΓ ρ W
      have hA_wf : A.LevelWF U := ((hx.forget (fun _ => hcl_r)).levelScope hΓ).2.2
      have hΓ2 : ∀ d ∈ GenericPair.context Γ A, LocalDecl.LevelWF U d :=
        List.forall_mem_cons.mpr ⟨levelWF_liftN hA_wf, List.forall_mem_cons.mpr ⟨hA_wf, hΓ⟩⟩
      obtain ⟨_, hx_ty⟩ := ihx hΓ W
      obtain ⟨_, hy_ty⟩ := ihy hΓ W
      have toBot : ∀ {M : Expr},
          (∀ {m}, LE_Interp ρ m M → InterpTyped ρ m M (stripExpr Γ A)) →
          ∀ {m}, LE_Interp ρ m M → m ≤ TShape.bot := by
        intro M hM m hm
        obtain ⟨m', a, hmm', _, haA, htm'⟩ := hM hm
        have W1 : Valuation.Fits (.cdecl A :: Γ) (ρ.push m') := W.cdecl haA htm'
        have haA1 : LE_Interp (ρ.push m') a (stripExpr (.cdecl A :: Γ) A.lift) := by
          rw [stripExpr_lift_cdecl]; exact haA.weak
        have W2 : Valuation.Fits (GenericPair.context Γ A) ((ρ.push m').push TShape.bot) :=
          W1.cdecl haA1 (TShape.HasType.bot_iff.2 htm'.isType)
        have hb1 : LE_Interp ((ρ.push m').push TShape.bot) m'
            (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
          dsimp only [GenericPair.context]
          rw [stripExpr_bvar_succ_cdecl, stripExpr_bvar_zero_cdecl]
          exact .bvar (TShape.le_refl m')
        have hb0 := (ihg hΓ2 W2).1.1 hb1
        dsimp only [GenericPair.context] at hb0
        rw [stripExpr_bvar_zero_cdecl] at hb0
        exact TShape.le_trans hmm' (LE_InterpGen.bvar_iff.1 hb0)
      exact ⟨fun {_} => ⟨fun h => .bot (toBot hx_ty h), fun h => .bot (toBot hy_ty h)⟩,
        fun h => InterpTyped.bot (toBot hx_ty h)⟩

/-- Main finite-shape soundness theorem for every `LargeNatPropStructTheory t`:
reuses the exact `NatShapeLattice.LE_Interp`, `Valuation.Fits`, and `InterpTyped`
(plugging directly into `UniverseObservation.Model LE_Interp`). -/
public theorem largeNatPropStruct_LE_Interp_sound {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {M N A : Expr}
    (h : Derives t U .safe Γ M N A)
    (hΓ : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    {ρ : Valuation} (W : Valuation.Fits Γ ρ) :
    (∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ M) ↔ LE_Interp ρ m (stripExpr Γ N)) ∧
    (∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ M) →
      InterpTyped ρ m (stripExpr Γ M) (stripExpr Γ A)) := by
  obtain ⟨rank, bound, hb, _, hprop⟩ := ht.ranked
  exact largeNatPropStruct_LE_Interp_sound_below ht hprop bound
    (h.weakenTheory (ht.grows_below_bound hb)) hΓ W

/-- Every well-formed `InertCtx t U Γ` over a `LargeNatPropStructTheory t` is fitted
by `Valuation.nil`. -/
public theorem largeNatPropStruct_ctx_fits {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    Valuation.Fits Γ Valuation.nil := by
  induction hctx with
  | nil => exact .nil
  | cdecl hctx' hA ih =>
    obtain ⟨a', _, ha'A, ha'_ty⟩ := InterpTyped.hsort
      (fun {a} ha => by
        simpa [stripExpr_sort] using
          (largeNatPropStruct_LE_Interp_sound ht hA (ht.levelScope hctx') ih).2 ha)
      (.bot (TShape.le_refl _))
    have hpush : Valuation.nil.push TShape.bot = Valuation.nil := by
      funext i; cases i <;> rfl
    rw [← hpush]
    exact ih.cdecl ha'A (TShape.HasType.bot_iff.2 ha'_ty)
  | ldecl hctx' _ hv ih =>
    exact ih.ldecl (largeNatPropStruct_LE_Interp_sound ht hv (ht.levelScope hctx') ih).2

/-- Concrete `LE_Interp.sound` specialization for `natIffTheory`. -/
public theorem natIff_LE_Interp_sound {U : Nat} {Γ : List LocalDecl} {M N A : Expr}
    (h : Derives natIffTheory U .safe Γ M N A)
    (hΓ : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    {ρ : Valuation} (W : Valuation.Fits Γ ρ) :
    (∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ M) ↔ LE_Interp ρ m (stripExpr Γ N)) ∧
    (∀ {m : TShape}, LE_Interp ρ m (stripExpr Γ M) →
      InterpTyped ρ m (stripExpr Γ M) (stripExpr Γ A)) :=
  largeNatPropStruct_LE_Interp_sound natIffTheory_largeNatPropStruct h hΓ W

private theorem typePath_le_interp_iff {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {ρ : Valuation} {A B : Expr}
    (hctx : InertCtx t U Γ) (W : Valuation.Fits Γ ρ) (p : TypePath t U .safe Γ A B) :
    ∀ {a : TShape}, LE_Interp ρ a (stripExpr Γ A) ↔ LE_Interp ρ a (stripExpr Γ B) := by
  induction p with
  | same => exact fun {_} => Iff.rfl
  | next _ step ih =>
    exact fun {_} => ih.trans (largeNatPropStruct_LE_Interp_sound ht step (ht.levelScope hctx) W).1

/-- Disjointness of sorts and products for every `LargeNatPropStructTheory t`. -/
public theorem largeNatPropStruct_sort_forallE_false {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {A B : Expr} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) (.forallE A B) := by
  intro p
  have hs : LE_Interp Valuation.nil (WShape.sort (n := 0) (vlevelNonZero l)).T
      (stripExpr Γ (.sort l)) := by
    rw [stripExpr_sort]; exact .sort (TShape.le_refl _)
  have hf := (typePath_le_interp_iff ht hctx (largeNatPropStruct_ctx_fits ht hctx) p).1 hs
  rw [stripExpr_forallE] at hf
  have hbot : WShape.sort (n := 0) (vlevelNonZero l) = WShape.bot :=
    LE_InterpGen.forallE_shape_cases0 hf
  exact absurd (congrArg Subtype.val hbot) (by intro h; cases h)

/-- Disjointness of sorts and `Nat` for every `LargeNatPropStructTheory t`. -/
public theorem largeNatPropStruct_sort_nat_false {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) (.const natName []) := by
  intro p
  have hs : LE_Interp Valuation.nil (TShape.sort (vlevelNonZero l)) (stripExpr Γ (.sort l)) := by
    rw [stripExpr_sort]; exact .sort (TShape.le_refl _)
  have hn := (typePath_le_interp_iff ht hctx (largeNatPropStruct_ctx_fits ht hctx) p).1 hs
  rw [stripExpr_const] at hn
  have hle := LE_InterpGen.natConst_le hn
  have h := (TShape.LE.def (Nat.le_refl 0) (Nat.le_refl 0)).1 hle
  cases h

/-- Disjointness of products and `Nat` for every `LargeNatPropStructTheory t`. -/
public theorem largeNatPropStruct_forallE_nat_false {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {A B : Expr} (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.forallE A B) (.const natName []) := by
  intro p
  let a0 : WShape 1 := WShape.forallE (WShape.bot (n := 0)) (WShapeFun.bot (n := 0))
  have hdom : WShape.HasDom (WShapeFun.bot (n := 0)) (WShape.bot (n := 0)) := fun x y hmem => by
    cases hmem with
    | head => exact ⟨Shape.bot, Shape.bot, .head _, Shape.le_refl _, Shape.le_refl _,
        WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0))⟩
    | tail _ h => cases h
  have ha0_le : LE_Interp Valuation.nil a0.T (stripExpr Γ (.forallE A B)) := by
    rw [stripExpr_forallE]
    refine .forallE (.bot (TShape.le_refl _)) (.bot (TShape.le_refl _)) hdom (fun _ _ => ?_) (TShape.le_refl _)
    exact .bot (TShape.le_bot.2 rfl)
  have hn := (typePath_le_interp_iff ht hctx (largeNatPropStruct_ctx_fits ht hctx) p).1 ha0_le
  rw [stripExpr_const] at hn
  have hle := LE_InterpGen.natConst_le hn
  have h := (TShape.LE.def (Nat.le_refl 1) (Nat.zero_le 1)).1 hle
  cases h

/-- Disjointness of sorts and non-`Nat` constant applications for every `LargeNatPropStructTheory t`. -/
public theorem largeNatPropStruct_sort_appN_nonNat_const_false {t : Theory}
    (ht : LargeNatPropStructTheory t) {U : Nat} {Γ : List LocalDecl} {l : VLevel}
    {tn : Name} {ls : List VLevel} {xs : List Expr}
    (h1 : tn ≠ natName) (h2 : tn ≠ natZeroName) (h3 : tn ≠ natSuccName) (h4 : tn ≠ natRecName)
    (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) ((Expr.const tn ls).appN xs) := by
  intro p
  have hs : LE_Interp Valuation.nil (TShape.sort (vlevelNonZero l)) (stripExpr Γ (.sort l)) := by
    rw [stripExpr_sort]; exact .sort (TShape.le_refl _)
  have hc := (typePath_le_interp_iff ht hctx (largeNatPropStruct_ctx_fits ht hctx) p).1 hs
  rw [stripExpr_appN_local, stripExpr_const] at hc
  have hbot : WShape.sort (n := 0) (vlevelNonZero l) = WShape.bot :=
    TShape.le_bot.1 (le_interp_appN_nonNat_const_le h1 h2 h3 h4 hc)
  exact absurd (congrArg Subtype.val hbot) (by intro h; cases h)

/-- Disjointness of products and non-`Nat` constant applications for every `LargeNatPropStructTheory t`. -/
public theorem largeNatPropStruct_forallE_appN_nonNat_const_false {t : Theory}
    (ht : LargeNatPropStructTheory t) {U : Nat} {Γ : List LocalDecl} {A B : Expr}
    {tn : Name} {ls : List VLevel} {xs : List Expr}
    (h1 : tn ≠ natName) (h2 : tn ≠ natZeroName) (h3 : tn ≠ natSuccName) (h4 : tn ≠ natRecName)
    (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.forallE A B) ((Expr.const tn ls).appN xs) := by
  intro p
  let a0 : WShape 1 := WShape.forallE (WShape.bot (n := 0)) (WShapeFun.bot (n := 0))
  have hdom : WShape.HasDom (WShapeFun.bot (n := 0)) (WShape.bot (n := 0)) := fun x y hmem => by
    cases hmem with
    | head => exact ⟨Shape.bot, Shape.bot, .head _, Shape.le_refl _, Shape.le_refl _,
        WShape.HasType.bot_iff.2 (WShape.HasType.bot_sort (n := 0))⟩
    | tail _ h => cases h
  have ha0_le : LE_Interp Valuation.nil a0.T (stripExpr Γ (.forallE A B)) := by
    rw [stripExpr_forallE]
    refine .forallE (.bot (TShape.le_refl _)) (.bot (TShape.le_refl _)) hdom (fun _ _ => ?_) (TShape.le_refl _)
    exact .bot (TShape.le_bot.2 rfl)
  have hc := (typePath_le_interp_iff ht hctx (largeNatPropStruct_ctx_fits ht hctx) p).1 ha0_le
  rw [stripExpr_appN_local, stripExpr_const] at hc
  have hbot : a0 = WShape.bot := TShape.le_bot.1 (le_interp_appN_nonNat_const_le h1 h2 h3 h4 hc)
  exact absurd (congrArg Subtype.val hbot) (by intro h; cases h)




/-! ## 4. Instantiating `ShapeLogRelCore` for `LargeNatPropStructTheory` -/

private theorem inertCtx_to_safeCtx {t : Theory} {U : Nat} {Γ : List LocalDecl}
    (h : InertCtx t U Γ) : ShapeLogRelCore.SafeCtx t U Γ := by
  induction h with
  | nil => exact .nil
  | cdecl _ hA ih => exact .cdecl ih hA
  | ldecl _ hA hv ih => exact .ldecl ih hA hv

private theorem safeCtx_to_inertCtx {t : Theory} {U : Nat} {Γ : List LocalDecl}
    (h : ShapeLogRelCore.SafeCtx t U Γ) : InertCtx t U Γ := by
  induction h with
  | nil => exact .nil
  | cdecl _ hA ih => exact .cdecl ih hA
  | ldecl _ hA hv ih => exact .ldecl ih hA hv

/-- Every `LargeNatPropStructTheory t` instantiates `ShapeLogRelCore.NatShapeModel t`. -/
theorem LargeNatPropStructTheory.shapeModel {t : Theory} (ht : LargeNatPropStructTheory t) :
    ShapeLogRelCore.NatShapeModel t where
  revision := ht.revision
  grows_nat := ht.grows_nat
  closed := ht.closed
  no_delta := ht.no_delta
  validity h hctx := ht.validity h (safeCtx_to_inertCtx hctx)
  subst_self h S := ht.subst_self h ⟨S.bvar, S.bvarZeta⟩
  le_sound h hctx hfits :=
    largeNatPropStruct_LE_Interp_sound ht h (ht.levelScope (safeCtx_to_inertCtx hctx)) hfits

/-- Rank-stratified adequacy for any `LargeNatPropStructTheory t`, instantiated from
`ShapeLogRelCore.LR.adequacy_sub`. -/
theorem LargeNatPropStructTheory.adequacy {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {M N A : Expr}
    (H : Derives t U .safe Γ M N A) :
    let _ : ShapeLogRelCore.NatShapeModel t := ht.shapeModel
    ShapeLogRelCore.LR.DerAdequate t U Γ₀ Γ M N A := by
  let _ : ShapeLogRelCore.NatShapeModel t := ht.shapeModel
  obtain ⟨rank, bound, hbound, hrank, _⟩ := ht.ranked
  have go : ∀ (r : Nat) {Γ M N A},
      Derives (belowTheory t rank r) U .safe Γ M N A →
      ShapeLogRelCore.LR.DerAdequate t U Γ₀ Γ M N A := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih_rank =>
      intro Γ M N A Hsub
      exact ShapeLogRelCore.LR.adequacy_sub (t := t) (belowTheory_grows t rank r)
        (fun {c ci ls₁} hit hsafe wfls₁ len hc1 hc2 hc3 hc4 => by
          obtain ⟨hlt, hit_t⟩ := (belowTheory_visible_lookup_iff ht.revision rank r).1 hit
          obtain ⟨u, hTy⟩ := hrank hit_t hsafe wfls₁ len hc1 hc2 hc3 hc4
          exact ShapeLogRelCore.LR.adequateTy_of_sort
            (hTy.weakenTheory (belowTheory_grows t rank (rank c)))
            (ih_rank (rank c) hlt hTy).1)
        (fun {Γ' df ls} law _ _ _ _ _ _ h1 h2 => by
          rcases (ht.equations_iff df).1 ((belowTheory_grows t rank r).laws law) with rfl | rfl
          · exact absurd rfl h1
          · exact absurd rfl h2)
        Hsub
  exact go bound (H.weakenTheory (ht.grows_below_bound hbound))

/-! ## 5. Public pure-`Spec` conversion inversion theorems -/

/-- Sort inversion for every `LargeNatPropStructTheory t`: convertible sorts in any
`InertCtx t U Γ` have equivalent levels. -/
public theorem largeNatPropStruct_sort_inv {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.sort l) (.sort m)) :
    l ≈ m := by
  let _ : ShapeLogRelCore.NatShapeModel t := ht.shapeModel
  exact ShapeLogRelCore.LR.sort_inv (t := t) ht.adequacy (inertCtx_to_safeCtx hctx) p

/-- Full product inversion (domain and codomain) for every `LargeNatPropStructTheory t`
in any `InertCtx t U Γ`. -/
public theorem largeNatPropStruct_forallE_inv {t : Theory} (ht : LargeNatPropStructTheory t)
    {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath t U .safe Γ A C ∧ TypePath t U .safe (.cdecl A :: Γ) B D := by
  let _ : ShapeLogRelCore.NatShapeModel t := ht.shapeModel
  exact ShapeLogRelCore.LR.forallE_inv (t := t) ht.adequacy (inertCtx_to_safeCtx hctx) p

/-! ### Concrete `natIffTheory` exports -/

/-- `InertCtx` fitting for `natIffTheory`. -/
public theorem natIff_ctx_fits {U : Nat} {Γ : List LocalDecl}
    (hctx : InertCtx natIffTheory U Γ) : Valuation.Fits Γ Valuation.nil :=
  largeNatPropStruct_ctx_fits natIffTheory_largeNatPropStruct hctx

/-- Sort inversion for `natIffTheory := Revision.signature natTheory iffRequest`. -/
public theorem natIff_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx natIffTheory U Γ)
    (p : TypePath natIffTheory U .safe Γ (.sort l) (.sort m)) : l ≈ m :=
  largeNatPropStruct_sort_inv natIffTheory_largeNatPropStruct hctx p

/-- Full product inversion (domain and codomain) for `natIffTheory`. -/
public theorem natIff_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx natIffTheory U Γ)
    (p : TypePath natIffTheory U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath natIffTheory U .safe Γ A C ∧ TypePath natIffTheory U .safe (.cdecl A :: Γ) B D :=
  largeNatPropStruct_forallE_inv natIffTheory_largeNatPropStruct hctx p

/-- `Sort ≠ forallE` disjointness for `natIffTheory`. -/
public theorem natIff_sort_forallE_false {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} {A B : Expr} (hctx : InertCtx natIffTheory U Γ) :
    ¬ TypePath natIffTheory U .safe Γ (.sort l) (.forallE A B) :=
  largeNatPropStruct_sort_forallE_false natIffTheory_largeNatPropStruct hctx

/-- `Sort ≠ Nat` disjointness for `natIffTheory`. -/
public theorem natIff_sort_nat_false {U : Nat} {Γ : List LocalDecl} {l : VLevel}
    (hctx : InertCtx natIffTheory U Γ) :
    ¬ TypePath natIffTheory U .safe Γ (.sort l) (.const natName []) :=
  largeNatPropStruct_sort_nat_false natIffTheory_largeNatPropStruct hctx

/-- `forallE ≠ Nat` disjointness for `natIffTheory`. -/
public theorem natIff_forallE_nat_false {U : Nat} {Γ : List LocalDecl} {A B : Expr}
    (hctx : InertCtx natIffTheory U Γ) :
    ¬ TypePath natIffTheory U .safe Γ (.forallE A B) (.const natName []) :=
  largeNatPropStruct_forallE_nat_false natIffTheory_largeNatPropStruct hctx

/-- `Sort ≠ Iff p q` disjointness for `natIffTheory`. -/
public theorem natIff_sort_iff_false {U : Nat} {Γ : List LocalDecl}
    {l : VLevel} {p q : Expr} (hctx : InertCtx natIffTheory U Γ) :
    ¬ TypePath natIffTheory U .safe Γ (.sort l) ((Expr.const iffName []).appN [p, q]) :=
  largeNatPropStruct_sort_appN_nonNat_const_false natIffTheory_largeNatPropStruct
    (name_ne_of_eqB_false (by decide)) (name_ne_of_eqB_false (by decide))
    (name_ne_of_eqB_false (by decide)) (name_ne_of_eqB_false (by decide)) hctx

/-- `forallE ≠ Iff p q` disjointness for `natIffTheory`. -/
public theorem natIff_forallE_iff_false {U : Nat} {Γ : List LocalDecl}
    {A B p q : Expr} (hctx : InertCtx natIffTheory U Γ) :
    ¬ TypePath natIffTheory U .safe Γ (.forallE A B) ((Expr.const iffName []).appN [p, q]) :=
  largeNatPropStruct_forallE_appN_nonNat_const_false natIffTheory_largeNatPropStruct
    (name_ne_of_eqB_false (by decide)) (name_ne_of_eqB_false (by decide))
    (name_ne_of_eqB_false (by decide)) (name_ne_of_eqB_false (by decide)) hctx

end Mettapedia.Languages.Lean.Spec.NatIffInversion
