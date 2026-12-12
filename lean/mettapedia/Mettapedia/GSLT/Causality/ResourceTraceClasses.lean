module

public import Mettapedia.GSLT.Causality.ResourceGrouping
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchangeOrbit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers

/-! # Exact classes of the resource sleep-set search
The sleep set already preserves coverage of terminal runs but need not
give unique representatives. The finite, prefix-dependent orbit of its
own concurrency test gives an exact reference key; no total order or
hash on site instances is required. This pass is for checking classes:
enumerating a large orbit can cost more than the original search. -/

@[expose] public section
namespace Mettapedia.GSLT.Causality.ResourceInteraction.System
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph (PrefixExchange.Oracle)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers (listFirst list_keys list_unique list_included)
universe u v
variable {R : Type u} [DecidableEq R] (S : System.{u,v} R)

def bagAfter (M : Multiset R) (pre : List S.Entry) := pre.foldl (fun m e => S.fire m e.2) M
def swapAt (M : Multiset R) : Oracle S.Entry := fun pre => S.concurrentB (S.bagAfter M pre)

theorem swapAt_symmetric (M : Multiset R) (pre : List S.Entry) (a b : S.Entry) :
    S.swapAt M pre a b = S.swapAt M pre b a := by
  apply Bool.eq_iff_iff.mpr; unfold swapAt; rw [concurrentB_iff,concurrentB_iff]
  exact ⟨S.concurrent_symm,S.concurrent_symm⟩

theorem swapAt_exact (M : Multiset R) (pre l r : List S.Entry) :
    Edge (S.swapAt M) pre l r ↔ S.RunSwap (S.bagAfter M pre) l r := by
  constructor
  · intro step; induction step with
    | here _ _ _ _ yes => exact .here ((S.concurrentB_iff ..).mp yes)
    | next _ _ _ ih => exact .later (by simpa [bagAfter] using ih)
  · generalize same : S.bagAfter M pre = bag
    intro step; induction step generalizing pre with
    | here yes => exact .here _ _ _ _ ((S.concurrentB_iff ..).mpr (same ▸ yes))
    | later step ih =>
      apply Edge.next
      apply ih
      simp [bagAfter] at same ⊢
      rw [same]

theorem path_class_exact (M : Multiset R) (p q : List S.Entry) :
    Reach (S.swapAt M) p q ↔ S.RunEquiv M p q := by
  constructor
  · intro path; induction path with
    | refl => exact .refl _
    | tail _ edge ih => exact .trans _ _ _ ih (.rel _ _ ((S.swapAt_exact M [] _ _).mp edge))
  · intro eq; induction eq with
    | refl => exact .refl
    | rel _ _ h => exact .single ((S.swapAt_exact M [] _ _).mpr h)
    | symm _ _ _ ih => exact reaches_symm (S.swapAt_symmetric M) ih
    | trans _ _ _ _ _ l r => exact l.trans r

variable [DecidableEq S.Entry]
def traceClass (M : Multiset R) (p : List S.Entry) := orbit (S.swapAt M) p
theorem traceClass_iff (M : Multiset R) (p q : List S.Entry) :
    S.traceClass M p = S.traceClass M q ↔ S.RunEquiv M p q :=
  (orbit_eq_iff (S.swapAt_symmetric M) p q).trans (S.path_class_exact M p q)

def classRuns (cat : List S.Entry) (fuel : Nat) (M : Multiset R) :=
  listFirst (fun r => S.traceClass M r.1) [] (S.reduced cat fuel M [])

theorem classRuns_sound (cat : List S.Entry) (fuel : Nat) (M : Multiset R) {p : List S.Entry × Multiset R}
    (mem : p ∈ S.classRuns cat fuel M) : S.Fires p.1 M p.2 ∧ S.enabledAt cat p.2 = [] :=
  S.runs_sound cat fuel M p (S.reduced_sub_runs cat fuel M [] p ((list_included _ _ _).subset mem))

theorem classRuns_unique (cat : List S.Entry) (fuel : Nat) (M : Multiset R) :
    ((S.classRuns cat fuel M).map (fun r => S.traceClass M r.1)).Nodup := list_unique _ _ _

theorem one_per_terminal_class (cat : List S.Entry) (fuel : Nat) (M N : Multiset R) (word : List S.Entry)
    (len : word.length ≤ fuel) (within : ∀ i ∈ word, i ∈ cat) (can : S.Fires word M N) (terminal : S.enabledAt cat N = []) :
    ∃! p, p ∈ S.classRuns cat fuel M ∧ S.RunEquiv M p.1 word ∧ p.2 = N := by
  obtain ⟨w,hit,eq,_⟩ := S.reduced_complete cat fuel M [] word N len within can terminal (by simp) (by simp)
  have old := (S.traceClass_iff M _ _).mpr eq
  have kept := (list_keys (fun r : List S.Entry × Multiset R => S.traceClass M r.1) []
    (S.reduced cat fuel M []) (S.traceClass M word)).mpr ⟨List.mem_map.mpr ⟨w,hit,old⟩,by simp⟩
  obtain ⟨p,h,code⟩ := List.mem_map.mp kept
  have similar := (S.traceClass_iff M _ _).mp code
  have reaches := (S.classRuns_sound cat fuel M h).1
  refine ⟨p,⟨h,similar,S.final_eq_of_runEquiv similar reaches can⟩,?_⟩
  rintro other ⟨otherMem,equiv,_⟩
  exact List.inj_on_of_nodup_map (S.classRuns_unique cat fuel M) otherMem h
    (((S.traceClass_iff M _ _).mpr equiv).trans code.symm)

end Mettapedia.GSLT.Causality.ResourceInteraction.System

namespace Mettapedia.GSLT.Causality.ResourceInteraction.ExplorationControls
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers (listFirst map_listFirst)

/-- In the supply example the two different histories that take one
occurrence each form a class. A history that uses the same taker twice
cannot join that class: swaps preserve labels including their counts. -/
theorem supply_three_classes :
    (supply.classRuns supplyCatalogue 4 oneCopy).map Prod.fst =
      [[supplyEntry 0,supplyEntry 2,supplyEntry 0],[supplyEntry 0,supplyEntry 2,supplyEntry 1],
       [supplyEntry 1,supplyEntry 2,supplyEntry 1]] := by
  let a := [supplyEntry 0,supplyEntry 2,supplyEntry 0]
  let b := [supplyEntry 0,supplyEntry 2,supplyEntry 1]
  let c := [supplyEntry 1,supplyEntry 2,supplyEntry 0]
  let d := [supplyEntry 1,supplyEntry 2,supplyEntry 1]
  let key := supply.traceClass oneCopy
  have different (p q : List supply.Entry) (ne : ¬p.Perm q) : key p ≠ key q :=
    fun h => ne (supply.perm_of_runEquiv ((supply.traceClass_iff oneCopy p q).mp h))
  have ab := different b a (by decide)
  have db := different d b (by decide)
  have da := different d a (by decide)
  have cb : key c = key b := (supply.traceClass_iff ..).mpr (Relation.EqvGen.symm _ _ supply_detour)
  unfold System.classRuns
  rw [map_listFirst Prod.fst (supply.traceClass oneCopy),supply_reduced_runs]
  change listFirst key [] [a,b,c,d] = [a,b,d]
  simp [listFirst,ab,cb,db,da]

end Mettapedia.GSLT.Causality.ResourceInteraction.ExplorationControls
