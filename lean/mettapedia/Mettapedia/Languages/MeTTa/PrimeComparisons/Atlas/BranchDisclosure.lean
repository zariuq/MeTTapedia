module

public import Mettapedia.GSLT.Dynamics.WithdrawalAggregates
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CombinedObligations
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.PublicObservations

/-!
# Branch withdrawal and linkage for the retained dependent computation

A client may examine a batch after withdrawing results from certain
named branches. The branch names here are local to one root of one
computation. A report contains only the permitted public observations.
The withdrawal experiment is stronger than reading each bag once.

The private runner still has the qualified ordered interface. These
operations on batches of returned worlds do not retract effects, undo
updates to an environment, or supply a language of mutable theories.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchDisclosure

open Mettapedia.GSLT.Dynamics
open ContextualEffectHandlers
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation SharedJudgmentFragment ScopedComputation
open PublicObservations
open RequiredProperties (CountsOccurrences IgnoresOrder)
open RetainedOccurrences (World common_views removePath withPaths)
open WithdrawalAggregates (total part)

variable (d : Disclosure) (allow : Set BranchTrace)

def tag (w : World) := w.branch

def withdraw := WithdrawalAggregates.run tag allow

def channel (ws : List World) :=
  (release d .producer ws, fun i : allow => release d .producer
    (ws.filter fun w => decide (w.branch = i.val)))

def compatible (x y : List World) :=
  ∀ edits : DeletionReadouts.Delete allow,
    (clients d .producer).PolicyEquivalent (withdraw allow edits x) (withdraw allow edits y)

theorem one_edit (i : allow) (ws : List World) :
    withdraw allow [i] ws = removePath i.val ws := by
  simp only [withdraw,WithdrawalAggregates.run,WithdrawalAggregates.erase,removePath,tag]
  apply List.filter_congr
  intro x _
  exact Bool.eq_iff_iff.mpr (by simp)

def contribution (w : World) := release d .producer [w]

theorem add_aggregate (ws : List World) :
    total (contribution .separate) ws = release .separate .producer ws ∧
    total (contribution .linked) ws = release .linked .producer ws := by
  induction ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    unfold total at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

/-- The extra observations needed for arbitrarily many permitted
    withdrawals are precisely the two sorts of reports (whole batch
    and each individually addressable sub-batch) exposed by the channel. -/
theorem compatible_iff (x y : List World) :
    compatible d allow x y ↔ channel d allow x = channel d allow y := by
  unfold compatible channel
  simp only [Prod.mk.injEq,funext_iff]
  refine (forall_congr' fun es =>
    equivalent_iff d .producer (withdraw allow es x) (withdraw allow es y)).trans ?_
  cases d
  · have c := (WithdrawalAggregates.equivalent_iff tag (contribution .separate)
      allow (x := x) (y := y)).trans (WithdrawalAggregates.snapshot_iff ..)
    simp only [GSLT.Core.PolicyFamily.PolicyEquivalent, WithdrawalAggregates.clients,
      WithdrawalAggregates.account,part,tag,Prod.mk.injEq,funext_iff,(add_aggregate _).1] at c
    exact c
  have c := (WithdrawalAggregates.equivalent_iff tag (contribution .linked)
    allow (x := x) (y := y)).trans (WithdrawalAggregates.snapshot_iff ..)
  simp only [GSLT.Core.PolicyFamily.PolicyEquivalent, WithdrawalAggregates.clients,
    WithdrawalAggregates.account,part,tag,Prod.mk.injEq,funext_iff,(add_aggregate _).2] at c
  exact c

/-- No withdrawal permission is needed to see the current release. -/
theorem forget {x y : List World} (same : compatible d allow x y) :
    release d .producer x = release d .producer y :=
  congrArg Prod.fst ((compatible_iff ..).mp same)

theorem restrict {more : Set BranchTrace} (inc : allow ⊆ more) {x y : List World}
    (same : compatible d more x y) : compatible d allow x y := by
  apply (compatible_iff ..).mpr
  have eq := (compatible_iff ..).mp same
  simp only [channel, Prod.mk.injEq, funext_iff] at eq ⊢
  exact ⟨eq.1,fun i => eq.2 ⟨i.val,inc i.property⟩⟩

theorem unordered : IgnoresOrder (channel d allow) := by
  intro xs ys perm
  exact Prod.ext (order_free d _ _ perm)
    (funext fun _ => order_free d _ _ (perm.filter _))

theorem counted : CountsOccurrences (channel d allow) := by
  intro w eq
  exact counts d w (congrArg Prod.fst eq)

theorem after_edit (i : allow) {x y : List World} (same : channel d allow x = channel d allow y) :
    channel d allow (removePath i.val x) = channel d allow (removePath i.val y) := by
  rw [← one_edit allow i,← one_edit allow i,← compatible_iff]
  intro rest
  have later := (compatible_iff d allow x y).mpr same (i :: rest)
  simpa only [withdraw,WithdrawalAggregates.run] using later

/-- Keeping the ordered private channel itself as the public interface
    cannot work when the public contract promises permutation invariance. -/
theorem cannot_identify :
    ¬ ∃ decode : _ → common.View .producer,
      ∀ w, decode (channel d allow w) = common.observe .producer w := by
  rintro ⟨decode,act⟩
  apply RetainedOccurrences.common_not_unordered
  intro x y perm
  rw [← act, ← act, unordered d allow x y perm]

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchDisclosure
