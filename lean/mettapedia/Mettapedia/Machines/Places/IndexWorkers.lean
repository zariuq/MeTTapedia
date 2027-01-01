module

public import Mettapedia.Machines.Places.IndexDecision

/-!
# Live index decisions and the positive-only rule

The same comparison can be used by a syntactic service and by a
service that recognizes more equations. A syntactic refusal is
conclusive only for the former. The positive decisions are the same
at every finite workspace, even when the comparison is interrupted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Index

open Mettapedia.TypeTheory.IndexedPolynomial
open Mettapedia.Machines.Cursor Mettapedia.Machines.Cursor.LiveAdmission
open Delayed.BindingTrees ImageAgreement

variable {N State : Type} [DecidableEq N]
  (cache : History (Canonical.Request N) State)
  (safe : cache.hits ⊆ Canonical.machine.earlyRegion)
  {q : Question N} {limit units k : Nat} {b : Bool}

namespace Question

theorem grow {later : Nat} (time : limit ≤ later)
    (h : trial cache limit units q = some (b,k)) :
    trial cache later units q = some (b,k) := by
  cases units with
  | zero => contradiction
  | succ n =>
    simp only [trial] at h ⊢
    split at h
    · rename_i ok
      rw [ite_eq_left ok]
      obtain ⟨c,hit,e⟩ := Option.map_eq_some_iff.mp h
      refine Option.map_eq_some_iff.mpr ⟨c,?_,e⟩
      unfold probe at hit ⊢
      cases h : q.context[q.index]? with
      | none => simpa only [h] using hit
      | some raw =>
        simp only [h] at hit
        exact Canonical.machine.stable cache time time hit
    · contradiction

/-- Definite differences need no condition on positive cache hits.
Even an overly permissive hit can only hide a mismatch. -/
theorem refused (hit : trial cache limit units q = some (false,k)) :
    ∀ call, q.usual call Images.same units = some (false,k) := by
  apply (common Images.same).mpr
  cases units with
  | zero => contradiction
  | succ n =>
    simp only [trial] at hit
    split at hit
    · rename_i clean
      obtain ⟨_,result,eq⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      refine ⟨rfl,clean,?_⟩
      cases bound : q.context[q.index]? with
      | none => simp [compare,bound]
      | some raw =>
        simp only [probe,bound] at result
        have different := Canonical.machine.negative cache result
        simp only [compare,bound,Bool.eq_false_iff]
        exact fun yes => different ((Images.same_iff ..).mp yes)
    · contradiction

include safe in
theorem same_success :
    trial cache limit units q = some (true,k) ↔ attempt cache limit units q = some k := by
  constructor
  · intro yes
    have clean := ((common Images.same).mp ((trial_iff cache safe).mp ⟨limit,yes⟩)).2.1
    have pureTarget := (Bool.and_eq_true _ _ |>.mp clean).1
    cases units with
    | zero => contradiction
    | succ n =>
      simp only [trial,clean,↓reduceIte,Option.map_eq_some_iff,Prod.mk.injEq] at yes
      obtain ⟨_,hit,rfl,rfl⟩ := yes
      cases bound : q.context[q.index]? with
      | none => simp [probe,bound] at hit
      | some raw =>
        simp only [probe,bound] at hit
        have equal := (Canonical.machine.positive_iff cache).mp hit
        simp [attempt,bound,pureTarget,equal]
  · intro yes
    have all := succeeds cache safe limit yes
    have clean := ((common Images.same).mp
      (fun call => all call _ fun t => (Images.same_iff t t).mpr rfl)).2.1
    unfold attempt at yes
    split at yes
    · rename_i n raw bound
      split at yes
      · rename_i both
        obtain ⟨_,ok⟩ := Bool.and_eq_true _ _ |>.mp both
        cases yes
        have hit := (Canonical.machine.positive_iff cache).mpr ok
        simp [trial,clean,probe,bound,hit]
      · contradiction
    · contradiction

end Question

variable (call : Apply N Nat)

def both (limit : Nat) : PartialWorker (reference call Images.same) where
  attempt units q := (Question.trial cache limit units q).map fun r => ⟨some r.1,r.2⟩
  correct := by
    intro base index units q result hit
    change Nat at units
    change Question N at q
    obtain ⟨⟨answer,n⟩,yes,rfl⟩ := Option.map_eq_some_iff.mp hit
    have usual := (Question.trial_iff cache safe).mp ⟨limit,yes⟩ call
    simp only [reference]
    rw [usual]

def decisions (worker : PartialWorker (reference call Images.same)) :
    Set (Question N × Nat × Bool × Nat) :=
  {item | worker.attempt (base := ()) (index := ()) item.2.1 item.1 =
    some ⟨some item.2.2.1,item.2.2.2⟩}

include safe

theorem decisions_iff :
    (q,units,b,k) ∈ decisions call (both cache safe call limit) ↔
      Question.trial cache limit units q = some (b,k) := by
  simp only [decisions,Set.mem_ofPred_eq,both]
  constructor
  · intro yes
    obtain ⟨⟨answer,left⟩,hit,eq⟩ := Option.map_eq_some_iff.mp yes
    have out := congrArg (fun r : Response (reference call Images.same)
      (base := ()) (index := ()) q => (show Option Bool from r.1,show Nat from r.2)) eq
    change (some answer,left) = (some b,k) at out
    obtain ⟨eqv,paid⟩ := Prod.mk.inj out
    rw [← Option.some.inj eqv,← paid]
    exact hit
  · intro hit
    rw [hit]
    rfl

theorem larger {first second : Nat} (le : first ≤ second) :
    decisions call (both cache safe call first) ⊆ decisions call (both cache safe call second) := by
  rintro ⟨q,n,b,k⟩ h
  exact (decisions_iff cache safe call).mpr
    (Question.grow cache le ((decisions_iff cache safe call).mp h))

theorem all_decisions :
    (⋃ bound, decisions call (both cache safe call bound)) =
      {item | ∀ service, item.1.usual service Images.same item.2.1 = some item.2.2} := by
  ext ⟨q,n,b,k⟩
  rw [Set.mem_iUnion,Set.mem_ofPred_eq,← Question.trial_iff cache safe]
  exact exists_congr fun _ => decisions_iff cache safe call

theorem positive_part (test : Tree N → Tree N → Bool) (reflexive : ∀ t, test t t = true) :
    (q,units,true,k) ∈ decisions call (both cache safe call limit) ↔
      (q,units,k) ∈ accepts call test (worker call test reflexive cache safe limit) := by
  rw [decisions_iff,admitted_by]
  exact Question.same_success cache safe

end Mettapedia.Machines.SortSpelling.Index
