module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchInstance
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeOrigins
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTermTotal
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness

/-! # INST_TYPE preserves the fixed receiving registry

The original constant occurrence supplies its actual successful native
schema match. The admitted simultaneous type instantiation composes with
that match. Native match completeness realizes the composite on the output
graph. This covers all emitted constants, including intermediates, and every
previously checked occurrence in the enlarged graph.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeLicensing
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeSignature HOLNativeInference HOLNativeInference.TypeInstantiation
open HOLNativeInstTypeOrigins HOLNativeMatchInstance HOLNativeCompleteness HOLNativeTypeTotal
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeSignature (gather)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness (opTag opTag_inj)

abbrev AllTerms (reg : Registry) (g : Graph) := ∀ (i : Id) (row : TermNode), g.terms[i]? = some row → termLicensed reg g row = true

protected theorem matchBounds {g : Graph} (run : matchType g s t = some p) : s < g.types.size ∧ t < g.types.size := by
  obtain ⟨q,collected,_⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,guards,_⟩ := Option.bind_eq_some_iff.mp collected
  exact SummaryChecker.guard_true guards
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeLicensing (matchBounds)

private theorem rootLive {i c a : Id} {row : TermNode} (good : Healthy g) (read : g.terms[i]? = some row) (key : row.key = .const c a) :
    a < g.types.size := by
  have typed := good.rows i row read
  cases typed <;> simp_all

private theorem sourceMatch {src : Graph} (before : AllTerms reg src) (old : keyAt? src i = some (.const c a)) :
    ∃ s p, reg.schemes[c]? = some s ∧ matchType src s a = some p := by
  obtain ⟨row,r,key⟩ := Option.map_eq_some_iff.mp old
  have yes := before _ _ r
  simpa [termLicensed,key,Option.any_eq_true,Option.isSome_iff_exists] using yes

private theorem rematch {src out : Graph} {reg : Registry} (ext : Extends src out) (healthy : Healthy out)
    (older : TypeOrder out) (ops : Id → TypeOp) (inj : Function.Injective ops) (model : TypeModel out ops τ)
    (earlier : AllTerms reg src) (source : keyAt? src old = some (.const c d)) (live : a < out.types.size)
    (δ : TypeSubst) (action : δ.apply (τ d) = τ a)
    (newKey : row.key = .const c a) : termLicensed reg out row = true := by
  obtain ⟨s,p,schema,first⟩ := sourceMatch earlier source
  have base := matched_instance τ ops (model_earlier model ext) first
  let σ := (subst τ p).compose δ
  have composite : σ.apply (τ s) = τ a := by rw [TypeSubst.apply_compose,base,action]
  have bound := lt_of_lt_of_le (matchBounds first).1 ext.types_size_le
  obtain ⟨proof,accepted⟩ := matchType_complete model older healthy.canonical inj σ bound live composite
  simp [termLicensed,newKey,schema,accepted]

/-- Every physical constant in the output remains licensed, including an old
row whose matching table is now larger than when it was first admitted. -/
theorem allTerms_of_origins {src out : Graph} (origins : Origins reg src es out)
    (healthy : Healthy out) (older : TypeOrder out) (earlier : AllTerms reg src) : AllTerms reg out := by
  let τ := interpretType out older opTag
  have model : TypeModel out opTag τ := interpretType_model _ _ _
  intro j row read
  cases key : row.key with
  | free | bound | app | lam => simp [termLicensed,key]
  | const c a =>
    have live := rootLive healthy read key
    by_cases inSource : j < src.terms.size
    · let n := src.terms[j]'inSource
      have atSrc : src.terms[j]? = some n := Array.getElem?_eq_getElem inSource
      have same := Option.some.inj ((origins.growth.terms atSrc).symm.trans read)
      have found : keyAt? src j = some (.const c a) := by simp [keyAt?,atSrc,same,key]
      exact rematch origins.growth healthy older opTag opTag_inj model earlier found live TypeSubst.empty
        (TypeSubst.apply_empty (τ a)) key
    · obtain ⟨i,d,old,acting⟩ := origins.constants j c a (Nat.le_of_not_gt inSource) (by simp [keyAt?,read,key])
      let δ := SourceSubstitution.typeSubstitution (sourceEntries τ es)
      have changed : δ.apply (τ d) = τ a :=
        (SourceSubstitution.apply_type _ _).trans (acting opTag τ model).symm
      exact rematch origins.growth healthy older opTag opTag_inj model earlier old live δ changed key

theorem substituteTypes_licenses {src out : Graph} (healthy : Healthy src) (keys : checkTypeKeys src = true)
    (types : AllArities reg src) (terms : AllTerms reg src) (fn : reg.arities[src.ops.fnOp]? = some 2)
    (ran : substituteTypes src es roots = some (out,result)) :
    AllArities reg out ∧ AllTerms reg out := by
  obtain ⟨_,g1,r1⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,g2,_⟩ := Option.bind_eq_some_iff.mp r1
  obtain ⟨h,rs,succeeded,_,valid,outKeys,_⟩ := substituteTypes_total_of_healthy healthy keys
    (SummaryChecker.guard_true g1) (SummaryChecker.guard_true g2)
  cases Option.some.inj (succeeded.symm.trans ran)
  have origins := substituteTypes_origins types fn succeeded
  exact ⟨origins.arities,allTerms_of_origins origins valid (checkTypeKeys_order outKeys) terms⟩

/-- An admitted native INST_TYPE discharges the public session's exact
new-row condition using only the registry requirements at the old frontier. -/
theorem fire_newRows {reg : Registry} {src out : Graph} {es : Maplets}
    (healthy : Healthy src) (keys : checkTypeKeys src = true)
    (types : AllArities reg src) (terms : AllTerms reg src) (fn : reg.arities[src.ops.fnOp]? = some 2)
    (ran : fireWith graphBinding gs src (.instType es) ps = some (out,q)) : HOLNativeSessionCompleteness.NewRows reg src out := by
  cases ps <;> try contradiction
  rename_i p ps
  cases ps <;> try contradiction
  obtain ⟨⟨h,rs⟩,ranSub,ret⟩ := Option.bind_eq_some_iff.mp ran
  cases rs with
  | nil => contradiction
  | cons c hs =>
    cases Option.some.inj ret
    have result := substituteTypes_licenses healthy keys types terms fn ranSub
    exact ⟨fun i t _ => result.1 i t,fun i r _ => result.2 i r⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInstTypeLicensing
