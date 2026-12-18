module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewReplay

/-!
# When every member of the material answer set is reachable

Keep a single environment, the submitted articles, policy and the two
authorities fixed. Only the actual term returned by each completed
continuation is sent through the checker. A set of possible values is
not the same observation as a bag of results.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewDefinability

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open ZFSetOpenMotiveReplay (valid atType)
open ZFSetTypeExpressionInterpretation (Environment)
open PolarizedNeedInferenceService (Reply)
open ReviewImplementation (World authority)
open ScopedMotiveReview
open MaterialMotiveReview MaterialReviewReplay
open Mettapedia.Logic.HOL.Embedding
open ZFSetDependentProducts (mem_sigmaSet)
open ZFSetTraceProofDecoding (mem_truthCode)

universe u

variable (h : Host.{u}) (e : Environment.{u} 6)
    (c d : Reply) (p : Policy) (old now : World)

def possible (z : ZFSet.{u}) :=
  ∃ xs, MaterialReviewReplay.inspect h e c d p old now = some xs ∧ some z ∈ xs

theorem possible_iff (ok : valid h.heads h.constants e) (z : ZFSet.{u}) :
    possible h e c d p old now z ↔
      ∃ pair ∈ expected c d p old now, h.report e pair.1 pair.2 = z := by
  simp only [possible,values h e c d p old now ok,Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,mem⟩
    obtain ⟨pair,hm,eq⟩ := List.mem_map.mp mem
    exact ⟨pair,hm,Option.some.inj eq⟩
  rintro ⟨pair,hm,rfl⟩
  exact ⟨_,rfl,List.mem_map_of_mem hm⟩

theorem sound (ok : valid h.heads h.constants e) {z : ZFSet.{u}} :
    possible h e c d p old now z → z ∈ h.interpretedType e := by
  intro a
  obtain ⟨pair,_,rfl⟩ := (possible_iff h e c d p old now ok z).mp a
  exact h.report_mem e ok _ _

def SurjectiveAt :=
  ∀ z ∈ h.interpretedType e, possible h e c d p old now z

def SingleMethod := ∀ t ∈ atType h.heads h.constants e, t = e 2

def CoversDecisions :=
  ∀ x ∈ h.constants NativeWireData.dataName, ∀ y ∈ h.constants NativeWireData.dataName,
    ∃ pair ∈ expected c d p old now,
      h.constants (symbol pair.1) = x ∧ h.constants (symbol pair.2) = y

noncomputable def piece (t x : ZFSet.{u}) := ZFSet.pair t (ZFSet.pair x ∅)

theorem piece_mem {t x : ZFSet.{u}} (ht : t ∈ atType h.heads h.constants e)
    (hx : x ∈ h.constants NativeWireData.dataName) : piece t x ∈ h.componentType e :=
  mem_sigmaSet.mpr ⟨_,ht,_,mem_sigmaSet.mpr ⟨_,hx,_,(mem_truthCode ..).mpr ⟨rfl,rfl⟩,rfl⟩,rfl⟩

theorem piece_inv {z : ZFSet.{u}} (mem : z ∈ h.componentType e) :
    ∃ t ∈ atType h.heads h.constants e, ∃ x ∈ h.constants NativeWireData.dataName,
      z = piece t x := by
  obtain ⟨t,ht,_,data,rfl⟩ := mem_sigmaSet.mp mem
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_sigmaSet.mp data
  obtain ⟨rfl,_⟩ := (mem_truthCode ..).mp hw
  exact ⟨t,ht,x,hx,rfl⟩

theorem characterization (ok : valid h.heads h.constants e) :
    SurjectiveAt h e c d p old now ↔ SingleMethod h e ∧ CoversDecisions h c d p old now := by
  have pair {x y : ZFSet.{u}} (l : x ∈ h.componentType e) (r : y ∈ h.componentType e) :
      ZFSet.pair x y ∈ h.interpretedType e := by
    rw [Host.computed_type]
    exact mem_sigmaSet.mpr ⟨x,l,y,r,rfl⟩
  have method := (ZFSetOpenMotiveReplay.interpreted _ _ h.typed h.computes e ok).2.2.1
  constructor
  · intro onto
    constructor
    · intro t ht
      have l := piece_mem h e ht (h.data false)
      obtain ⟨_,_,eq⟩ := (possible_iff h e c d p old now ok _).mp (onto _ (pair l l))
      exact (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp eq).1).1.symm
    · intro x hx y hy
      obtain ⟨ij,mem,eq⟩ := (possible_iff h e c d p old now ok _).mp
        (onto _ (pair (piece_mem h e method hx) (piece_mem h e method hy)))
      simp only [Host.report,Host.entry,piece,ZFSet.pair_inj,true_and,and_true] at eq
      exact ⟨ij,mem,eq⟩
  · rintro ⟨one,covers⟩ z mem
    rw [Host.computed_type] at mem
    obtain ⟨_,l,_,r,rfl⟩ := mem_sigmaSet.mp mem
    obtain ⟨t,ht,x,hx,rfl⟩ := piece_inv h e l
    obtain ⟨s,hs,y,hy,rfl⟩ := piece_inv h e r
    obtain ⟨ij,inside,rfl,rfl⟩ := covers _ hx _ hy
    rw [one t ht,one s hs]
    exact (possible_iff h e c d p old now ok _).mpr ⟨ij,inside,rfl⟩

def ExactData :=
  ∀ x ∈ h.constants NativeWireData.dataName, ∃ b, h.constants (symbol b) = x

theorem truth_table (i j k l : Bool) :
    (∀ x y : Bool, (x,y) ∈ table i j k l p) ↔
      p = .renew ∧ i ≠ j ∧ k ≠ l := by
  cases p <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem coverage (faithful : h.Separates) :
    CoversDecisions h c d p old now ↔
      ExactData h ∧ p = .renew ∧ ScopedMotiveReview.valid old c ≠ ScopedMotiveReview.valid old d ∧
        ScopedMotiveReview.valid now c ≠ ScopedMotiveReview.valid now d := by
  rw [← truth_table]
  constructor
  · intro covers
    constructor
    · intro x hx
      obtain ⟨ij,_,hit,_⟩ := covers _ hx _ hx
      exact ⟨ij.1,hit⟩
    · intro x y
      obtain ⟨⟨i,j⟩,mem,e,f⟩ := covers _ (h.data x) _ (h.data y)
      have ex : i = x := faithful e
      have ey : j = y := faithful f
      rwa [← ex,← ey]
  · rintro ⟨data,full⟩ x hx y hy
    obtain ⟨i,rfl⟩ := data _ hx
    obtain ⟨j,rfl⟩ := data _ hy
    exact ⟨(i,j),full i j,rfl,rfl⟩

theorem exact_iff (ok : valid h.heads h.constants e) (faithful : h.Separates) :
    SurjectiveAt h e c d p old now ↔
      SingleMethod h e ∧ ExactData h ∧ p = .renew ∧
        ScopedMotiveReview.valid old c ≠ ScopedMotiveReview.valid old d ∧
        ScopedMotiveReview.valid now c ≠ ScopedMotiveReview.valid now d := by
  rw [characterization h e c d p old now ok,coverage h c d p old now faithful]

namespace Controls

open ZFSetDependentProducts.Controls
open Mettapedia.TypeTheory.Models.MaterialPathInduction.Controls (different)
open MaterialMotiveReview.Examples

theorem data_exact : ExactData (host.{u} true) := by
  intro x hx
  change x ∈ constants true NativeWireData.dataName at hx
  rw [data_value] at hx
  have sub := ZFSet.mem_powerset.mp hx
  have only (z : ZFSet.{u}) (hz : z ∈ ZFSet.powerset ∅) : z = ∅ :=
    ZFSet.ext fun _ => ⟨fun h => ZFSet.mem_powerset.mp hz h,fun h => ZFSet.empty_subset _ h⟩
  by_cases zero : ∅ ∈ x
  · refine ⟨true,?_⟩
    change constants true (symbol true) = x
    rw [verdict_value]
    exact ZFSet.ext fun z => ⟨fun hz => (only z hz).symm ▸ zero,fun hz => sub hz⟩
  · refine ⟨false,?_⟩
    change constants true (symbol false) = x
    rw [verdict_value]
    refine ZFSet.ext fun z => ⟨fun hz => ZFSet.empty_subset _ hz,?_⟩
    intro hz
    exact (zero ((only z (sub hz)) ▸ hz)).elim

noncomputable def small := environment ({∅} : ZFSet.{u}) ∅
noncomputable def large := environment two.{u} ∅

theorem valid_small (b : Bool) : valid (host b).heads (host b).constants small.{u} :=
  inhabited b (by simp [palette]) (by simp)

theorem valid_large (b : Bool) : valid (host b).heads (host b).constants large.{u} :=
  inhabited b (by simp [palette]) empty_mem_two

theorem unique_method (b : Bool) : SingleMethod (host b) small.{u} := by
  intro t ht
  rw [small,at_environment] at ht
  exact ZFSet.mem_singleton.mp ht

theorem more_methods (b : Bool) : ¬ SingleMethod (host b) large.{u} := by
  intro all
  have eq := all (ZFSet.powerset ∅) (by rw [large,at_environment]; exact power_empty_mem_two)
  exact different eq.symm

theorem complete :
    SurjectiveAt (host true) small.{u} good bad .renew authority authority := by
  apply (exact_iff _ _ _ _ _ _ _ (valid_small true) faithful).mpr
  have sep : ScopedMotiveReview.valid authority good ≠ ScopedMotiveReview.valid authority bad := by
    simp [accepts,refuses]
  exact ⟨unique_method true,data_exact,rfl,sep,sep⟩

theorem misses_correlations :
    ¬ SurjectiveAt (host true) small.{u} good bad .revisit authority authority := by
  intro h
  have eq := ((exact_iff _ _ _ _ _ _ _ (valid_small true) faithful).mp h).2.2.1
  cases eq

theorem misses_after_edit (p : Policy) :
    ¬ SurjectiveAt (host true) small.{u} good bad p authority revised := by
  intro h
  have neq := ((exact_iff _ _ _ _ _ _ _ (valid_small true) faithful).mp h).2.2.2.2
  exact neq ((revoked good).trans (revoked bad).symm)

theorem misses_methods :
    ¬ SurjectiveAt (host true) large.{u} good bad .renew authority authority := by
  intro h
  exact more_methods true ((characterization _ _ _ _ _ _ _ (valid_large true)).mp h).1

theorem collapsed (c d : Reply) (p : Policy) (old now : World) (z : ZFSet.{u}) :
    possible (host false) small c d p old now z ↔
      z = (host false).report small false false := by
  rw [possible_iff _ _ _ _ _ _ _ (valid_small false)]
  have same (x y : Bool) : (host.{u} false).report small x y =
      (host false).report small false false := by
    have H (v : Bool) : (host.{u} false).constants (symbol v) = ∅ :=
      verdict_value false v
    simp only [Host.report,Host.entry,H]
  constructor
  · rintro ⟨⟨x,y⟩,_,rfl⟩
    exact same x y
  · rintro rfl
    have nonempty : expected c d p old now ≠ [] := by cases p <;> simp [expected,table]
    obtain ⟨⟨x,y⟩,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨_,mem,same x y⟩

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewDefinability
