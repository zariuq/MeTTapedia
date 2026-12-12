module

public import Mettapedia.GSLT.Causality.SemiringFactBudgets
public import Mettapedia.Machines.BoundedPositiveClosure

/-! # The public positive set round as an observation of weighted rounds
Project with unit rule weights and with every asserted occurrence present.
Only fact membership and the complete/fuel-exhausted bit are compared.
An assertion and a nullary rule occupy different cuts: seeds are already
visible with zero fuel; the rule first fires in a purchased round. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedSaturationRounds
open Mettapedia.GSLT.Causality.ResourceInteraction (System)
open Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Resident
open Mettapedia.GSLT.Causality.ResourceInteraction.Deltas
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Presence supportOfCount)
open Mettapedia.Machines
variable {R : Type} [DecidableEq R]
variable (S : System R) (p : Proofs.Presentation S)

def rules (es : List S.Entry) : Mettapedia.Logic.LP.PropProgram R :=
  (es.flatMap (fun e => (p.makes e).map (fun r => (⟨(p.args e).toFinset,r⟩ : Mettapedia.Logic.LP.PropRule R)))).toFinset

/-- This correspondence is for the explicit positive read/make region.
A consuming occurrence is not a closure rule. -/
def admitted (es : List S.Entry) := es.all (fun e => decide (S.consume e.2=0))
theorem admitted_iff (es : List S.Entry) :
    admitted S es=true ↔ ∀ e ∈ es, S.consume e.2=0 := by simp [admitted]

def facts (xs : Finset R) (r : R) : Presence := ⟨decide (r∈xs)⟩
theorem facts_injective : Function.Injective (facts (R:=R)) := by
  intro a b eq; ext r
  have h := congrArg Presence.present (congrFun eq r)
  simpa [facts] using Bool.eq_iff_iff.mp h

private theorem fired (es : List S.Entry) (xs : Finset R) (r : R) :
    r∈Mettapedia.Logic.LP.fired (rules S p es) xs ↔
      ∃ e ∈ es, r∈S.produce e.2 ∧ ∀ a ∈ S.read e.2,a∈xs := by
  simp only [Mettapedia.Logic.LP.mem_fired_iff,rules,List.mem_toFinset,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨e,member,a,port,rfl⟩,inside,rfl⟩
    exact ⟨e,member,by rwa [← p.ports e],fun x mem => inside (List.mem_toFinset.mpr (by simpa [← p.exact e] using mem))⟩
  · rintro ⟨e,member,port,inside⟩
    exact ⟨_,⟨e,member,r,by simpa [← p.ports e] using port,rfl⟩,
      (fun x mem => inside x (by simpa [← p.exact e] using List.mem_toFinset.mp mem)),rfl⟩

private def counts (xs : Finset R) (r : R) : Nat := if r∈xs then 1 else 0
private theorem count_facts (xs : Finset R) : supportOfCount ∘ counts xs=facts xs := by
  funext r; ext; by_cases h : r∈xs <;> simp [facts,counts,supportOfCount,h]

private theorem counted_step (es : List S.Entry) (seed current : Finset R) (r : R) :
    S.kStep es (counts seed) (fun _ => 1) (counts current) r ≠ 0 ↔
      r ∈ seed ∪ Mettapedia.Logic.LP.fired (rules S p es) current := by
  simp only [System.kStep,System.firingValue,one_mul,Nat.cast_id,
    System.nat_add_ne_zero_iff,System.nat_list_sum_ne_zero_iff,List.mem_map,Finset.mem_union,fired]
  constructor
  · rintro (base|⟨_,⟨e,mem,rfl⟩,positive⟩)
    · exact .inl (by by_contra absent; simp [counts,absent] at base)
    · refine .inr ⟨e,mem,Multiset.count_ne_zero.mp (left_ne_zero_of_mul positive),?_⟩
      intro x read
      have prod := right_ne_zero_of_mul positive
      rw [Ne,Multiset.prod_eq_zero_iff] at prod
      by_contra absent
      exact prod (Multiset.mem_map.mpr ⟨x,read,by simp [counts,absent]⟩)
  · rintro (base|⟨e,mem,port,ready⟩)
    · exact .inl (by simp [counts,base])
    · refine .inr ⟨_,⟨e,mem,rfl⟩,mul_ne_zero (Multiset.count_ne_zero.mpr port) ?_⟩
      rw [Ne,Multiset.prod_eq_zero_iff]; intro zero
      obtain ⟨x,read,bad⟩ := Multiset.mem_map.mp zero
      simp [counts,ready x read] at bad

theorem set_step (es : List S.Entry) (seed current : Finset R) :
    S.kStep es (facts seed) (fun _ => 1) (facts current)=facts (seed ∪ Mettapedia.Logic.LP.fired (rules S p es) current) := by
  have transport := S.map_kStep supportOfCount es (counts seed) (fun _ => (1:Nat)) (counts current)
  rw [count_facts,count_facts] at transport
  funext r; apply Presence.ext'
  change (S.kStep es (facts seed) (fun _ => 1) (facts current) r).present=decide _
  have one : (supportOfCount ∘ fun _ : S.Entry => (1:Nat))=fun _ => 1 := funext (fun _ => map_one _)
  rw [one] at transport
  rw [← transport]
  apply Bool.eq_iff_iff.mpr
  change decide (S.kStep es (counts seed) (fun _ => 1) (counts current) r ≠ 0)=true ↔ decide _=true
  exact ⟨fun h => decide_eq_true ((counted_step S p es seed current r).mp (of_decide_eq_true h)),
    fun h => decide_eq_true ((counted_step S p es seed current r).mpr (of_decide_eq_true h))⟩

private theorem monotone_fired (prog : Mettapedia.Logic.LP.PropProgram R) {xs ys : Finset R}
    (inc : xs⊆ys) : Mettapedia.Logic.LP.fired prog xs ⊆ Mettapedia.Logic.LP.fired prog ys := by
  intro r h; obtain ⟨cl,mem,all_,eq⟩ := (Mettapedia.Logic.LP.mem_fired_iff ..).mp h
  exact (Mettapedia.Logic.LP.mem_fired_iff ..).mpr ⟨cl,mem,all_.trans inc,eq⟩

theorem bounded_set (es : List S.Entry) (seed current : Finset R) (fuel : Nat)
    (base : seed⊆current) (founded : current⊆seed ∪ Mettapedia.Logic.LP.fired (rules S p es) current) :
    reference (S.kStep es (facts seed) (fun _ => 1)) (facts current) fuel =
      let result := BoundedPositiveClosure.bounded (rules S p es) current fuel
      (facts result.1,result.2) := by
  let prog := rules S p es
  induction fuel generalizing current with
  | zero => rfl
  | succ n ih =>
    let next := Mettapedia.Logic.LP.step prog current
    have grows : current⊆next := Finset.subset_union_left ..
    have compute : seed ∪ Mettapedia.Logic.LP.fired prog current=next :=
      Finset.Subset.antisymm (Finset.union_subset (base.trans grows) (Finset.subset_union_right ..)) (Finset.union_subset founded (Finset.subset_union_right ..))
    have step : S.kStep es (facts seed) (fun _ => 1) (facts current)=facts next :=
      (set_step S p es seed current).trans (congrArg facts compute)
    have later : next⊆seed ∪ Mettapedia.Logic.LP.fired prog next := by
      have both : seed ∪ Mettapedia.Logic.LP.fired prog current ⊆ seed ∪ Mettapedia.Logic.LP.fired prog next :=
        Finset.union_subset_union_right (monotone_fired prog grows)
      exact compute.symm.subset.trans both
    rw [reference,BoundedPositiveClosure.bounded]; dsimp only
    by_cases fixed : next=current
    · simp [step,fixed,show Mettapedia.Logic.LP.step (rules S p es) current=current from fixed]
    · have diff : facts next ≠ facts current := fun eq => fixed (facts_injective eq)
      simpa only [step,diff,ite_false,show Mettapedia.Logic.LP.step (rules S p es) current ≠ current from fixed]
        using ih next (base.trans grows) later

variable [Hashable R]
def loadSeeds (xs : List R) : Map R Presence := addAll ∅ (xs.map (·,1))
theorem base_visible (xs : List R) : get (loadSeeds xs)=facts xs.toFinset := by
  funext r
  rw [loadSeeds,addition,show get (∅ : Map R Presence) r=0 from Std.HashMap.getD_empty,zero_add]
  apply Presence.ext'
  induction xs with
  | nil => simp [sumAt,facts]
  | cons a rest ih =>
    by_cases same : a=r <;> simp [same,sumAt,facts,Function.comp_def] at ih ⊢; simp_all [eq_comm]

/-- Admission is separate from zero fuel and from completion. No rule is
obtained by evaluating the contents of the data space. -/
def guest {width : Nat} (hash : R → Fin width) (es : List S.Entry) (seeds : List R) (fuel : Nat) :
    Option ((R → Presence) × Bool) :=
  if !admitted S es then none else
    let out := play S p (prepare S p hash es) (fun _ => (1:Presence)) (.entry (loadSeeds seeds)) fuel
    some (value out.1,out.2)

theorem public_exact {width : Nat} (hash : R → Fin width) (es : List S.Entry) (seeds : List R) (fuel : Nat) :
    guest S p hash es seeds fuel =
      if admitted S es then
        let result := BoundedPositiveClosure.bounded (rules S p es) seeds.toFinset fuel
        some (facts result.1,result.2)
      else none := by
  cases h : admitted S es with
  | false => simp [guest,h]
  | true =>
    have base := base_visible seeds
    have entry : Valid S es (fun _ => (1:Presence)) (facts seeds.toFinset) (.entry (loadSeeds seeds)) := base
    have same := run_exact S p es (fun _ => (1:Presence)) (facts seeds.toFinset) hash _ entry fuel
    dsimp only [value] at same
    rw [base,bounded_set S p es seeds.toFinset seeds.toFinset fuel (Finset.Subset.refl _) (Finset.subset_union_left ..)] at same
    simpa [guest,h,value] using congrArg some same

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedSaturationRounds

