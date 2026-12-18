module

public import Mettapedia.GSLT.Dynamics.DemandMemorySymmetry
public import Mettapedia.GSLT.Dynamics.ExchangeableDemandMemories
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedDemand

/-!
# Exact memory laws for the two-demand program

The operand can contain recursion. Compile a known countdown argument
by the number of successor constructors without listing its source
answers. Then vary the information that can be stored and updated
before the two uses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.DemandMemory

open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)
open Mettapedia.GSLT.Dynamics.DemandIdentification
open Mettapedia.GSLT.Scope
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision SourceLanguage.ExampleComposition
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open PolarizedNeed Strategies PolarizedNeedMachine Settlement
open Mettapedia.Machines.BranchLocalNeed
open ScopedDemand IndexedDemand SurfaceMachineDemand

def countdown (k : ℕ) := downPat (downOperand k)

theorem supported (k : ℕ) : Supported (countdown k) (downVals k) :=
  ⟨_,{[20]},_,downSelector _,by simp [shareSites,valueSites,freshSites],
    downOperand_scopedYields k⟩

def decode (t : Tower.Tm 0) : MClosed :=
  match NativeWireData.decode t with
  | some (.natural i) => nat i
  | _ => csym "unrecognized"

def predecessors : ℕ → List ℕ
  | 0 => []
  | k+1 => k :: predecessors k

theorem decoded (n : ℕ) :
    ((predecessors n).map token).map decode = downVals n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [predecessors,List.map_cons,ih,downVals,decode,token,NativeWireData.decode_encode]

theorem length (n : ℕ) : (downVals n).length = n := by
  induction n <;> simp [downVals, *]

def code (s : Strategy) : ℕ → Source
  | 0 => .returnValue (.native marker)
  | k+1 => usePolicy (policy s) (tree k (predecessors k)) demandPair

theorem typed (s : Strategy) (k : ℕ) :
    StrategyReadTimes.Has (code s k) (.returns (.native pairType)) := by
  cases k with
  | zero => exact marker_typed _ _ _
  | succ k => exact use_typed _ _ _ s (tree_typed _ _ _ k (predecessors k))

def run (api : Checker 0) (s : Strategy) (k n : ℕ) :=
  rows api ⟨0,0,0,code s k,Fin.elim0,Fin.elim0,Fin.elim0⟩ n

def read : Option (Outcome Tower.Head Operation Event Empty Empty 0) → Option (Set MClosed)
  | some (.value (.returned (.native (.pair x y)))) =>
    match NativeWireData.decode x,NativeWireData.decode y with
    | some (.natural i),some (.natural j) => some (pairOf (nat i) (nat j))
    | _,_ => none
  | _ => none

def heard (ss : List ProviderStrategies.State) : Multiset (Set MClosed) :=
  ((ss.map NeedReference.haltedOutcome).filterMap read)

def replies (s : Strategy) (xs : List (Tower.Tm 0)) :=
  match s with
  | .eager | .lazy => diagonal xs
  | .resample => square xs

theorem issued (api : Checker 0) (k : ℕ) (s : Strategy) :
    Produces api ⟨0,0,0,code s (k+1),Fin.elim0,Fin.elim0,Fin.elim0⟩
      (replies s ((predecessors (k+1)).map token)) 0 := by
  have p := @tree_produces 0 0 0 0 api k (predecessors k) Fin.elim0 Fin.elim0 Fin.elim0
  cases s with
  | lazy => intro A; exact p.by_need (A := A)
  | eager => intro A; exact p.by_value (A := A)
  | resample =>
    intro A
    simpa only [Nat.mul_zero, Nat.zero_add,code,SurfaceMachineDemand.policy,replies,predecessors,play]
      using p.by_name (A := A)

theorem complete_pairs (xs : List ℕ) (s : Strategy) :
    ∀ x ∈ replies s (xs.map token), ∃ i j : ℕ, x = .pair (token i) (token j) := by
  intro x mem
  cases s with
  | eager | lazy =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨i,i,rfl⟩
  | resample =>
    obtain ⟨a,ha,row⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp row
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨i,j,rfl⟩

theorem decoded_pairs (k : ℕ) (s : Strategy) :
    let vs := replies s ((predecessors k).map token)
    (((vs.map fun t => some (Settlement.result t)).filterMap read) : Multiset (Set MClosed)) =
      pairs s (downVals k) := by
  dsimp only
  rw [List.filterMap_map]
  have good := complete_pairs (predecessors k) s
  rw [(List.filterMap_eq_map_iff_forall_eq_some (g := viewOne decode)).mpr (by
    intro x h
    obtain ⟨i,j,rfl⟩ := good x h
    simp [Settlement.result,read,viewOne,decode,token])]
  change viewed decode _ = _
  cases s <;> simp only [replies,square,product_view,diagonal_view,decoded,pairs]

theorem settled (api : Checker 0) (k : ℕ) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, let out := run api s k n
      out.all NeedReference.isHalted = true ∧ total out = 0 ∧ heard out = pairs s (downVals k) := by
  cases k with
  | succ k =>
    obtain ⟨cut,h⟩ := actual (issued api k s)
    refine ⟨cut,fun n le => ⟨(h n le).1,(h n le).2.2,?_⟩⟩
    rw [heard,run,(h n le).2.1]
    exact decoded_pairs (k+1) s
  | zero =>
    have nil : Produces api ⟨0,0,0,code s 0,Fin.elim0,Fin.elim0,Fin.elim0⟩ [marker] 0 := by
      intro A
      have fixed : subst (Fin.elim0 : Sub Tower.Head 0 0) marker = marker := by simp [marker,subst]
      rw [← fixed]
      exact Produces.literal marker Fin.elim0 Fin.elim0 Fin.elim0
    obtain ⟨cut,h⟩ := actual nil
    refine ⟨cut,fun n le => ⟨(h n le).1,(h n le).2.2,?_⟩⟩
    rw [heard,run,(h n le).2.1]
    cases s <;> simp [read,result,marker,downVals,pairs,diagBag,prodBag]

theorem compares_iff (api : Checker 0) (k l : ℕ) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, let out := run api s l n
      out.all NeedReference.isHalted = true ∧
        (observed (countdown k) s = {heard out} ↔ k = l) := by
  obtain ⟨cut,h⟩ := settled api l s
  refine ⟨cut,fun n le => ⟨(h n le).1,?_⟩⟩
  rw [(supported k).outcomes,Set.singleton_eq_singleton_iff,(h n le).2.2,determined]
  exact ⟨fun p => by simpa only [length] using p.length_eq,by rintro rfl; rfl⟩

/-- A nonempty countdown of length at least two contains two
distinct values, independently of the size of its first term. -/
theorem present (k : ℕ) :
    nat 0 ∈ downVals (k+2) ∧ nat 1 ∈ downVals (k+2) := by
  induction k with
  | zero => simp [downVals]
  | succ k ih =>
    rw [downVals]
    exact ⟨List.mem_cons_of_mem _ ih.1,List.mem_cons_of_mem _ ih.2⟩

theorem mono {k n : ℕ} {a : MClosed}
    (h : (downVals k : Multiset MClosed) = Multiset.replicate n a) : k ≤ 1 := by
  match k with
  | 0 | 1 => omega
  | k+2 =>
    have only := (Multiset.eq_replicate.mp h).2
    have neq : nat 0 ≠ nat 1 := by
      change csym "Z" ≠ ctuple [csym "S",nat 0]
      intro e; cases e
    exact (neq ((only _ (present k).1).trans (only _ (present k).2).symm)).elim

open Mettapedia.GSLT.Dynamics.DemandAgreement (sharedPair resampledPair)

theorem cross (k l : ℕ) :
    sharedPair (downVals k : Multiset MClosed) = resampledPair (downVals l : Multiset MClosed) ↔
      k = l ∧ k ≤ 1 := by
  constructor
  · intro eq
    have same := congrArg Multiset.card eq
    rw [Mettapedia.GSLT.Dynamics.DemandAgreement.card_sharedPair,
      Mettapedia.GSLT.Dynamics.DemandAgreement.card_resampledPair,
      Multiset.coe_card,Multiset.coe_card,length,length] at same
    have small : l ≤ 1 := by
      rcases (overlap _ _).mp eq with ⟨_,empty⟩|⟨_,_,_,_,full⟩
      · have := congrArg Multiset.card empty
        rw [Multiset.coe_card,length,Multiset.card_zero] at this
        omega
      exact mono full
    rcases (by omega : l = 0 ∨ l = 1) with rfl|rfl <;> simp_all
  · rintro ⟨rfl,bound⟩
    exact (Mettapedia.GSLT.Dynamics.DemandAgreement.sharedPair_eq_resampledPair_iff _).mpr
      (by rwa [Multiset.coe_card,length])

theorem down_injective (k l : ℕ) :
    (downVals k : Multiset MClosed) = downVals l ↔ k = l := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have same := congrArg Multiset.card h
  rwa [Multiset.coe_card,Multiset.coe_card,length,length] at same

theorem identifies_both (k l : ℕ) (s t : Strategy) :
    pairs s (downVals k) = pairs t (downVals l) ↔
      k = l ∧ (k ≤ 1 ∨ (s = .resample ↔ t = .resample)) := by
  rw [encoded,encoded,(Multiset.map_injective SurfaceDemand.encode_injective).eq_iff]
  have rev : resampledPair (downVals k : Multiset MClosed) = sharedPair (downVals l) ↔
      k = l ∧ k ≤ 1 := by rw [eq_comm,cross]; omega
  have perm : (downVals k).Perm (downVals l) ↔ k = l :=
    Multiset.coe_eq_coe.symm.trans (down_injective k l)
  cases s <;> cases t <;>
    simp [uses,cross,rev,shared_injective.eq_iff,resampled_injective.eq_iff,perm]

theorem identification (api : Checker 0) (k l : ℕ) (s t : Strategy) :
    ∃ cut, ∀ n ≥ cut, let out := run api t l n
      out.all NeedReference.isHalted = true ∧
        (observed (countdown k) s = {heard out} ↔
          k = l ∧ (k ≤ 1 ∨ (s = .resample ↔ t = .resample))) := by
  obtain ⟨cut,h⟩ := settled api l t
  refine ⟨cut,fun n le => ⟨(h n le).1,?_⟩⟩
  rw [(supported k).outcomes,Set.singleton_eq_singleton_iff,(h n le).2.2,identifies_both]

theorem control :
    pairs .lazy (downVals 1) = pairs .resample (downVals 1) ∧
    pairs .lazy (downVals 2) ≠ pairs .resample (downVals 2) := by
  simp [identifies_both]

section General

open Exchangeable

variable {M : Type*}

theorem infinitude : Infinite MClosed := Infinite.of_injective (fun n : ℕ => cnum n) (by
  intro i j h
  change cnum i = cnum j at h
  unfold cnum at h
  cases h
  rfl)

theorem named [DecidableEq MClosed] (api : Checker 0) (view : Multiset MClosed → M) :
    (CrossRecovers api (· ∈ Set.univ) view ∧ Updates view ∧
      ∀ x, Supports view (Multiset.filter (Eq x))) ↔ Function.Injective view := by
  rw [cross_iff,recovers_iff]
  exact named_iff view

/-- Renaming acts on the result alphabet for this test. It is not
a renaming of all binding syntax or live declarations. -/
theorem symmetric [DecidableEq MClosed] (api : Checker 0) (view : Multiset MClosed → M)
    (test : CrossRecovers api (· ∈ Set.univ) view) (up : Updates view)
    (transport : Covariant view) :
    Mettapedia.GSLT.Core.NonFactorization.ConstantOnFibers view uniformPart ∨
      Mettapedia.GSLT.Core.NonFactorization.ConstantOnFibers view Multiset.card := by
  let _ := infinitude
  rw [cross_iff,recovers_iff] at test
  exact infinite_alternatives test up transport

theorem minimal [DecidableEq MClosed] (view : Multiset MClosed → M) :
    MinimalCovariant view ↔ SameKernel view uniformPart ∨ SameKernel view Multiset.card := by
  let _ := infinitude
  exact infinite_iff

end General

end Mettapedia.Languages.MeTTa.PrimeComparisons.DemandMemory
