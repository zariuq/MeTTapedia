module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.ContextualTeams
public import Mettapedia.Machines.ConstraintPropagation.SharedReads

/-!
# Transport of a particular simultaneous choice between cuts

The positive footprint retains the identities and labels actually
selected. Absence is asymmetric: it has to be tested on new and
relabelled occurrences, even those outside the positive footprint.
Allocation and permissions have their own tests. The theorem concerns
the same physical witness and the same substitution, not reselection
of other occurrences producing equal terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Ports.Plan

open Mettapedia.OSLF.Binding (Signature)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Machines.ConstraintPropagation.SharedReads

variable {S : Signature} {O : Type} {u : Ports S}
  (p : Plan u O) (f : u.Family (Closed S)) (s t : Store S O)

def presentAt (take make : O → Bool) : Prop :=
  p.Room s take make ∧ u.Compatible f ∧
    ∀ i, (p.picks i).Matches s (f i) ∧ (p.picks i).guarded s (f i)

/-- The observations for selective replay. A negative query examines
only the changed part of the target, not all the retained witnesses. -/
def survives (take make : O → Bool) : Prop :=
  (∀ o ∈ p.selection.taken, o ∈ t.live ∧ t.label o = s.label o ∧ take o) ∧
  (∀ o ∈ p.selection.read, o ∈ t.live ∧ t.label o = s.label o) ∧
  (∀ o ∈ p.selection.made, o ∉ t.live ∧ make o) ∧
  ∀ i, ∀ x ∈ (p.picks i).absent, ∀ o ∈ t.live, (o ∉ s.live ∨ t.label o ≠ s.label o) →
    instantiateObservation (f i) x ≠ t.label o

theorem taken_iff (o : O) :
    o ∈ p.selection.taken ↔ ∃ i x, (o,x) ∈ (p.picks i).take := by
  simp [selection,p.all,List.mem_flatMap]

theorem read_iff (o : O) :
    o ∈ p.selection.read ↔ ∃ i x, (o,x) ∈ (p.picks i).read := by
  simp [selection,p.all,List.mem_flatMap]

theorem replay_iff {oldTake oldMake : O → Bool}
    (prior : p.presentAt f s oldTake oldMake) (take make : O → Bool) :
    p.presentAt f t take make ↔ p.survives f s t take make := by
  obtain ⟨room,compatible,initial⟩ := prior
  constructor
  · rintro ⟨allowed,_,current⟩
    refine ⟨?_,?_,allowed.2.2.2.2, fun i x hx o live _ => (current i).2 x hx o live⟩
    · intro o taken
      obtain ⟨i,x,selected⟩ := (taken_iff p o).mp taken
      obtain ⟨live,right⟩ := allowed.2.2.1 o taken
      exact ⟨live, ((current i).1.1 _ selected).symm.trans ((initial i).1.1 _ selected), right⟩
    · intro o kept
      obtain ⟨i,x,selected⟩ := (read_iff p o).mp kept
      exact ⟨(allowed.2.2.2.1 o kept).1,
        ((current i).1.2 _ selected).symm.trans ((initial i).1.2 _ selected)⟩
  · rintro ⟨taken,kept,made,absent⟩
    refine ⟨⟨room.1,room.2.1,fun o h => ⟨(taken o h).1,(taken o h).2.2⟩,
      fun o h => ⟨(kept o h).1,(room.2.2.2.1 o h).2⟩,made⟩,compatible,?_⟩
    intro i
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨o,x⟩ chosen
      exact ((initial i).1.1 _ chosen).trans
        (taken o ((taken_iff p o).mpr ⟨i,x,chosen⟩)).2.1.symm
    · rintro ⟨o,x⟩ chosen
      exact ((initial i).1.2 _ chosen).trans
        (kept o ((read_iff p o).mpr ⟨i,x,chosen⟩)).2.symm
    · intro x hx o here
      by_cases was : o ∈ s.live
      · by_cases eq : t.label o = s.label o
        · rw [eq]
          exact (initial i).2 x hx o was
        · exact absent i x hx o here (.inr eq)
      · exact absent i x hx o here (.inl was)

/-- Replay recomputes the survivor set at the new cut. Installing the
old complete successor would discard other participants' unrelated work. -/
theorem retarget [DecidableEq O] {oldTake oldMake take make : O → Bool}
    (prior : p.presentAt f s oldTake oldMake) (fits : p.survives f s t take make) :
    p.Source t take make ⟨(t.live \ p.selection.taken.toFinset) ∪ p.selection.made.toFinset,
      p.output f⟩ := by
  obtain ⟨room,compatible,parts⟩ := (p.replay_iff f s t prior take make).mpr fits
  exact ⟨room,rfl,f,compatible,parts,rfl⟩

variable {p s} {take make : O → Bool}

/-- Restrict the physical selection to any subfamily covered by a
common conservative filter. Distinct indices count even at equal labels. -/
def selectionWithin [DecidableEq O] (fits : p.Room s take make)
    (jobs : Finset (Fin p.selection.taken.length))
    (reads : Finset (Fin p.selection.read.length)) (pool : Finset O)
    (hasTake : ∀ i ∈ jobs, p.selection.taken.get i ∈ pool)
    (hasRead : ∀ i ∈ reads, p.selection.read.get i ∈ pool) :
    Allocation (fun _ : ↥jobs => pool) (fun _ : ↥reads => pool) where
  take i := p.selection.taken.get i.val
  keep i := p.selection.read.get i.val
  distinct := fun _ _ eq => Subtype.ext (fits.1.injective_get eq)
  takes i := hasTake _ i.property
  reads i := hasRead _ i.property
  apart i j eq := (fits.2.2.2.1 _ (List.get_mem p.selection.read j.val)).2
    (eq ▸ List.get_mem p.selection.taken i.val)

theorem pressure [DecidableEq O] (fits : p.Room s take make)
    (jobs : Finset (Fin p.selection.taken.length))
    (reads : Finset (Fin p.selection.read.length)) (pool : Finset O)
    (hasTake : ∀ i ∈ jobs, p.selection.taken.get i ∈ pool)
    (hasRead : ∀ i ∈ reads, p.selection.read.get i ∈ pool) :
    jobs.card + (if reads.Nonempty then 1 else 0) ≤ pool.card := by
  let chosen := selectionWithin fits jobs reads pool hasTake hasRead
  split
  · rename_i h
    obtain ⟨j,hj⟩ := h
    simpa using survivor_bound chosen Finset.univ pool (fun _ _ => le_rfl) ⟨j,hj⟩ le_rfl
  · simpa using take_bound chosen Finset.univ pool (fun _ _ => le_rfl)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Ports.Plan
