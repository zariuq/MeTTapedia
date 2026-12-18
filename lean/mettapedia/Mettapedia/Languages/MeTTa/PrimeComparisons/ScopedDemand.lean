module

public import Mettapedia.GSLT.Dynamics.BoundedDemandIdentification
public import Mettapedia.Languages.MeTTa.PrimeComparisons.IndexedDemand
public import Mettapedia.Languages.MeTTa.PrimeComparisons.SurfaceDemand

/-!
# Recovering an operand across two execution models

Compare the ordered higher-order machine and the constraint-multiset
surface through the bag of returned pairs. Separate a fixed policy
from an unknown one. A submitted producer certificate is about the
operand, not the result of the two-demand client.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedDemand

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open PolarizedNeed Strategies PolarizedNeedMachine PolarizedNeedMachine.Settlement
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)
open Mettapedia.GSLT.Dynamics DemandAgreement DemandIdentification
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision SourceLanguage.ExampleComposition
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open SurfaceMachineDemand

def pairs (s : Strategy) (xs : List MClosed) :=
  match s with
  | .eager | .lazy => diagBag xs
  | .resample => prodBag xs xs

abbrev Operand := Comp mkeys [] () MTy
abbrev Theory := SourceLanguage.Program mkeys [] () MTy

def observed (Q : Theory) (s : Strategy) :=
  SharedWorld.Outcomes D Q supply (start (ProviderSurface.mode s))

/-- The selected body can call other definitions. Only the scoped
hand-off for copies of that body is required, not the two-use result. -/
def Supported (Q : Theory) (xs : List MClosed) : Prop :=
  ∃ (body : Operand) (S : Set (List ℕ)) (k : ℕ),
    SelectorProgram Q body ∧
    (∀ i ∈ S, i ∉ shareSites ∧ i ∉ valueSites ∧ i ∉ freshSites) ∧
    (∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) xs k (c+1))

variable {Q : Theory} {xs ys : List MClosed}

theorem Supported.outcomes (h : Supported Q xs) (s : Strategy) :
    observed Q s = {pairs s xs} := by
  obtain ⟨_,_,_,selector,free,fresh⟩ := h
  obtain ⟨need,val,name⟩ := strategies_scoped_in
    (fun i h => (free i h).1) (fun i h => (free i h).2.1) (fun i h => (free i h).2.2)
    selector fresh
  cases s with
  | eager => exact val
  | lazy => exact need
  | resample => exact name

theorem one_local (vs : List MClosed) : Supported (Pat (letOperand vs)) vs :=
  ⟨_,{[13]},_,patSelector _,by simp [shareSites,valueSites,freshSites],letOperand_scopedYields vs⟩

theorem two_locals (vs ws : List MClosed) :
    Supported (Pat (twoOperand vs ws)) (twoValues vs ws) :=
  ⟨_,{[13],[14]},_,patSelector _,by simp [shareSites,valueSites,freshSites],
    twoOperand_scopedYields vs ws⟩

theorem auxiliary (vs : List MClosed) : Supported (shadePat shadeCall vs) vs :=
  ⟨_,∅,_,shadeSelector _ _,by simp,shadeCall_scopedYields vs⟩

theorem parameter (vs : List MClosed) :
    Supported (twicePat (twiceOperand vs)) (twiceValues vs) :=
  ⟨_,{[13],[16]},_,twiceSelector _,by simp [shareSites,valueSites,freshSites],
    twiceOperand_scopedYields vs⟩

def uses (s : Strategy) (b : Multiset MClosed) :=
  match s with
  | .eager | .lazy => sharedPair b
  | .resample => resampledPair b

theorem encoded (s : Strategy) (xs : List MClosed) :
    pairs s xs = (uses s xs).map SurfaceDemand.encode := by
  cases s with
  | eager | lazy => exact SurfaceDemand.shared _
  | resample => exact SurfaceDemand.fresh _

theorem determined (s : Strategy) : pairs s xs = pairs s ys ↔ xs.Perm ys := by
  have inj : Function.Injective (uses s) := by
    cases s with
    | eager | lazy => exact shared_injective
    | resample => exact resampled_injective
  rw [encoded,encoded,(Multiset.map_injective SurfaceDemand.encode_injective).eq_iff,
    inj.eq_iff,Multiset.coe_eq_coe]

theorem occurs (x : Multiset MClosed) (a : Multiset (MClosed × MClosed)) :
    (∃ s, a = uses s x) ↔ a = sharedPair x ∨ a = resampledPair x := by
  constructor
  · rintro ⟨s,rfl⟩
    cases s with
    | eager | lazy => exact .inl rfl
    | resample => exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨.lazy,rfl⟩
    · exact ⟨.resample,rfl⟩

theorem observed_iff {other : Theory} (p : Supported Q xs) (q : Supported other ys)
    (s t : Strategy) :
    observed Q s = observed other t ↔ uses s xs = uses t ys := by
  rw [p.outcomes s,q.outcomes t,Set.singleton_eq_singleton_iff,encoded,encoded,
    (Multiset.map_injective SurfaceDemand.encode_injective).eq_iff]

/-- The extra observation is made before the unknown mode is chosen. -/
def Recovers {T : Type*} (P : Multiset MClosed → Prop) (extra : Multiset MClosed → T) :=
  ∀ c d xs ys, Supported c xs → Supported d ys → P xs → P ys → extra xs = extra ys →
    ∀ s t, observed c s = observed d t → xs.Perm ys

theorem recovers_iff {T : Type*} (P : Multiset MClosed → Prop) (extra : Multiset MClosed → T) :
    Recovers P extra ↔ IdentifiesOn P extra := by
  constructor
  · intro test b d bp dp same a left right
    obtain ⟨s,rfl⟩ := (occurs _ _).mpr left
    obtain ⟨t,eq⟩ := (occurs _ _).mpr right
    have pair : uses s b.toList = uses t d.toList := by simpa using eq
    have perm := test _ _ _ _ (one_local b.toList) (one_local d.toList)
      (by simpa) (by simpa) (by simpa) s t
      ((observed_iff (one_local _) (one_local _) _ _).mpr pair)
    simpa using Multiset.coe_eq_coe.mpr perm
  · intro test c d xs ys p q bp dp same s t eq
    exact Multiset.coe_eq_coe.mp (test xs ys bp dp same _
      ((occurs _ _).mp ⟨s,rfl⟩) ((occurs _ _).mp ⟨t,(observed_iff p q s t).mp eq⟩))

open Mettapedia.Computability.FiniteIteration Mettapedia.Computability.SquareExperiments

theorem side_bit :
    Recovers (· ∈ Set.univ) (fun b => bit b.card) :=
  (recovers_iff ..).mpr one_bit

theorem scanner_exact (N d : ℕ) :
    (∃ (p : Probe) (read : p.State → Bool), size p ≤ d ∧
      Recovers (fun b => b.card ≤ N) (read ∘ run p ∘ Multiset.card)) ↔ memory N.sqrt ≤ d := by
  simp only [recovers_iff]
  exact optimal (cnum 0) N d

theorem unbounded {T : Type*} (p : Probe) (read : p.State → T) :
    ¬ Recovers (· ∈ Set.univ) (read ∘ run p ∘ Multiset.card) := by
  rw [recovers_iff]
  exact finite_fails (cnum 0) p read

section Execution

variable {H O E F U : Type} {m : ℕ} {api : API H O F U m}
    {t : Closure H O E m} {vs : List (Tm H m)} {i : ℕ}

theorem played (p : Produces api t vs i) (tag : Tm H m → MClosed) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, let out := rows api (play t (policy s)) n
      out.all NeedReference.isHalted = true ∧
        (report tag out).1 = pairs s (vs.map tag) := by
  cases s with
  | eager =>
    obtain ⟨cut,h⟩ := mapped p.by_value tag
    exact ⟨cut,fun n le => ⟨(h n le).1,
      (congrArg Prod.fst (h n le).2).trans (diagonal_view ..)⟩⟩
  | lazy =>
    obtain ⟨cut,h⟩ := mapped p.by_need tag
    exact ⟨cut,fun n le => ⟨(h n le).1,
      (congrArg Prod.fst (h n le).2).trans (diagonal_view ..)⟩⟩
  | resample =>
    obtain ⟨cut,h⟩ := mapped p.by_name tag
    exact ⟨cut,fun n le => ⟨(h n le).1,
      (congrArg Prod.fst (h n le).2).trans (product_view ..)⟩⟩

theorem comparison (source : Supported Q xs) (p : Produces api t vs i)
    (tag : Tm H m → MClosed) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, let out := rows api (play t (policy s)) n
      out.all NeedReference.isHalted = true ∧
        (observed Q s = {(report tag out).1} ↔ xs.Perm (vs.map tag)) := by
  obtain ⟨cut,h⟩ := played p tag s
  refine ⟨cut,fun n le => ⟨(h n le).1,?_⟩⟩
  rw [source.outcomes,Set.singleton_eq_singleton_iff,(h n le).2,determined]

end Execution

theorem hidden_policy (x : MClosed) :
    observed (Pat (letOperand [x,x,x,x])) .lazy = observed (Pat (letOperand [x,x])) .resample ∧
    ¬ [x,x,x,x].Perm [x,x] := by
  constructor
  · rw [observed_iff (one_local _) (one_local _)]
    have eq := monochrome x 2
    simpa [uses,Multiset.replicate_succ,← Multiset.cons_coe] using eq
  · intro p
    have := p.length_eq
    simp at this

section Tables

open IndexedDemand

variable {n m v k : ℕ}

/-- An occurrence index, not a quotation of a source term. No write
is used. The zero-length case returns an unassigned marker. -/
def table (s : Strategy) : List MClosed → ProviderStrategies.Program n v k
  | [] => .returnValue (.native marker)
  | _ :: rest => usePolicy (policy s) (tree 0 (addresses rest)) demandPair

theorem table_typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) (s : Strategy) (vs : List MClosed) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (table s vs)
      (.returns (.native pairType)) := by
  cases vs with
  | nil => exact marker_typed Γ Δ Ξ
  | cons _ rest => exact use_typed Γ Δ Ξ s (tree_typed Γ Δ Ξ 0 (addresses rest))

theorem executed (api : Checker m) (s : Strategy) (vs : List MClosed)
    (σ : Sub Tower.Head n m) (env : Fin v → RuntimeValue Tower.Head Operation Event m)
    (cells : Fin k → NeedReference.CellId) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := rows api ⟨n,v,k,table s vs,σ,env,cells⟩ fuel
      out.all NeedReference.isHalted = true ∧ collect vs out = (pairs s vs,0) := by
  cases vs with
  | nil =>
    have empty : Produces api ⟨n,v,k,table s [],σ,env,cells⟩ [marker] 0 := by
      have fixed : subst σ marker = marker := by simp [marker,subst]
      intro A
      rw [← fixed]
      exact Produces.literal marker σ env cells
    obtain ⟨cut,h⟩ := filtered empty []
    refine ⟨cut,fun n le => ⟨(h n le).1,?_⟩⟩
    rw [(h n le).2]
    cases s <;> simp [pairs,diagBag,prodBag,marker,extract,lookup]
  | cons x rest =>
    have prod := @tree_produces n m v k api 0 (addresses rest) σ env cells
    have same := diagonal_table (m := m) x rest
    have copies := square_table (m := m) x rest
    dsimp only at same copies
    cases s with
    | lazy =>
      obtain ⟨cut,h⟩ := filtered prod.by_need (x :: rest)
      exact ⟨cut,fun n le => ⟨(h n le).1,
        (h n le).2.trans (Prod.ext same rfl)⟩⟩
    | eager =>
      obtain ⟨cut,h⟩ := filtered prod.by_value (x :: rest)
      exact ⟨cut,fun n le => ⟨(h n le).1,
        (h n le).2.trans (Prod.ext same rfl)⟩⟩
    | resample =>
      obtain ⟨cut,h⟩ := filtered prod.by_name (x :: rest)
      exact ⟨cut,fun n le => ⟨(h n le).1,
        (h n le).2.trans (Prod.ext copies (by simp))⟩⟩

theorem table_iff (source : Supported Q xs) (api : Checker m) (s : Strategy)
    (ys : List MClosed) (σ : Sub Tower.Head n m)
    (env : Fin v → RuntimeValue Tower.Head Operation Event m)
    (cells : Fin k → NeedReference.CellId) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := rows api ⟨n,v,k,table s ys,σ,env,cells⟩ fuel
      out.all NeedReference.isHalted = true ∧ total out = 0 ∧
        (observed Q s = {(collect ys out).1} ↔ xs.Perm ys) := by
  obtain ⟨cut,h⟩ := executed api s ys σ env cells
  refine ⟨cut,fun n le => ⟨(h n le).1,congrArg Prod.snd (h n le).2,?_⟩⟩
  rw [source.outcomes,Set.singleton_eq_singleton_iff,(h n le).2]
  exact determined s

end Tables

open IndexedDemand

def completed (api : Checker 0) (s : Strategy) (xs : List MClosed) (fuel : ℕ) :=
  rows api ⟨0,0,0,table s xs,Fin.elim0,Fin.elim0,Fin.elim0⟩ fuel

/-- One observed bag comes from the source rules, the other from
actual completed target frontiers. Their policies can differ. -/
def CrossRecovers {T : Type*} (api : Checker 0)
    (P : Multiset MClosed → Prop) (extra : Multiset MClosed → T) :=
  ∀ c (xs ys : List MClosed), Supported c xs → P xs → P ys → extra xs = extra ys →
    ∀ s t, (∃ cut, ∀ n ≥ cut, let out := completed api t ys n
      out.all NeedReference.isHalted = true ∧ observed c s = {(collect ys out).1}) →
      xs.Perm ys

theorem cross_iff {T : Type*} (api : Checker 0) (P : Multiset MClosed → Prop)
    (extra : Multiset MClosed → T) :
    CrossRecovers api P extra ↔ Recovers P extra := by
  constructor
  · intro test c d xs ys p q hx hy same s t agree
    apply test c xs ys p hx hy same s t
    obtain ⟨cut,h⟩ := executed (n := 0) (v := 0) (k := 0) api t ys Fin.elim0 Fin.elim0 Fin.elim0
    refine ⟨cut,fun n le => ⟨(h n le).1,?_⟩⟩
    rw [agree,q.outcomes,completed,(h n le).2]
  · rintro test c xs ys p hx hy same s t ⟨cut,h⟩
    obtain ⟨k,settle⟩ := executed (n := 0) (v := 0) (k := 0) api t ys Fin.elim0 Fin.elim0 Fin.elim0
    apply test c _ xs ys p (one_local ys) hx hy same s t
    rw [(h (max cut k) (le_max_left ..)).2,completed,(settle _ (le_max_right ..)).2,
      (one_local ys).outcomes]

theorem cross_cost (api : Checker 0) (N d : ℕ) :
    (∃ (p : Probe) (read : p.State → Bool), size p ≤ d ∧
      CrossRecovers api (fun b => b.card ≤ N) (read ∘ run p ∘ Multiset.card)) ↔
      memory N.sqrt ≤ d := by
  simp only [cross_iff]
  exact scanner_exact N d

theorem cross_bit (api : Checker 0) :
    CrossRecovers api (· ∈ Set.univ) (fun b => bit b.card) :=
  (cross_iff ..).mpr side_bit

end Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedDemand
