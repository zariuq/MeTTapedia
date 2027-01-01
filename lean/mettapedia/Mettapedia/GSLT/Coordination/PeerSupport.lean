module

public import Mettapedia.GSLT.Dynamics.StoreReachability
public import Mathlib.Data.Fintype.Card

/-!
# What can survive on endorsements alone?

Consider one claim at a time. Vertices are eligible reports, a root
is supported directly, and an edge points from a cited report to
the report citing it. A reporter may cite one of several sources.
Grounded support is the least closure of the direct evidence.

A local review only asks each retained report for a direct source
or a citation of another retained report. On a finite network the
largest set that can pass this review consists precisely of the
grounded reports and the reports downstream of citation cycles.
This is evidence accounting, independent of the right to publish.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.PeerSupport

open Mettapedia.GSLT.Dynamics.StoreReachability (Store Reach)
open Relation (TransGen ReflTransGen)

variable {H : Type} {g : Store H} {x y : H} {kept : H → Prop}

def Local (g : Store H) (kept : H → Prop) : Prop :=
  ∀ i, kept i → g.root i ∨ ∃ j, kept j ∧ g.pointsTo j i

def CycleAt (g : Store H) (i : H) := TransGen g.pointsTo i i

def Possible (g : Store H) (i : H) :=
  Reach g i ∨ ∃ j, CycleAt g j ∧ ReflTransGen g.pointsTo j i

theorem Possible.step (p : Possible g x) (edge : g.pointsTo x y) : Possible g y := by
  rcases p with real | ⟨i,cycle,path⟩
  · exact .inl (.step real edge)
  · exact .inr ⟨i,cycle,path.tail edge⟩

private theorem predecessor (p : TransGen g.pointsTo x y) :
    ∃ z, ReflTransGen g.pointsTo x z ∧ g.pointsTo z y := by
  cases p with
  | single edge => exact ⟨_,.refl,edge⟩
  | tail path edge => exact ⟨_,path.to_reflTransGen,edge⟩

theorem grounded (g : Store H) : Local g (Reach g) := by
  intro i h
  cases h with
  | root fact => exact .inl fact
  | step path edge => exact .inr ⟨_,path,edge⟩

theorem allowed (g : Store H) : Local g (Possible g) := by
  intro i p
  rcases p with real | ⟨j,cycle,path⟩
  · rcases grounded g _ real with direct | ⟨k,supported,edge⟩
    · exact .inl direct
    · exact .inr ⟨k,.inl supported,edge⟩
  · right
    rcases path.cases_tail with rfl | ⟨k,earlier,edge⟩
    · obtain ⟨k,earlier,edge⟩ := predecessor cycle
      exact ⟨k,.inr ⟨_,cycle,earlier⟩,edge⟩
    · exact ⟨k,.inr ⟨j,cycle,earlier⟩,edge⟩

/-- At a report outside the proposed maximum, following citations
backwards is well founded. Every cycle would already be included. -/
theorem largest [Finite H] (accepted : Local g kept) (h : kept x) : Possible g x := by
  let r : H → H → Prop := fun i j => TransGen g.pointsTo i j ∧ ¬ Possible g j
  let : IsTrans H r := ⟨fun _ _ _ a b => ⟨a.1.trans b.1,b.2⟩⟩
  let : Std.Irrefl r := ⟨fun i a => a.2 (.inr ⟨i,a.1,.refl⟩)⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl r
  induction x using wf.induction with
  | h i ih =>
    by_contra outside
    rcases accepted i h with direct | ⟨j,prior,edge⟩
    · exact outside (.inl (.root direct))
    · exact outside ((ih j ⟨.single edge,outside⟩ prior).step edge)

theorem local_iff [Finite H] :
    (∃ kept, Local g kept ∧ kept x) ↔ Possible g x :=
  ⟨fun ⟨_,accepted,h⟩ => largest accepted h,fun h => ⟨_,allowed _,h⟩⟩

/-- Cycles are benign when they already have a source. The cycle
condition is necessary and sufficient for all locally reviewed
reports to be grounded. -/
theorem sound_iff [Finite H] :
    (∀ kept, Local g kept → ∀ i, kept i → Reach g i) ↔
      ∀ i, CycleAt g i → Reach g i := by
  constructor
  · intro safe i cycle
    exact safe _ (allowed g) i (.inr ⟨i,cycle,.refl⟩)
  · intro anchored group ok i mem
    rcases largest ok mem with grounded | ⟨j,cycle,path⟩
    · exact grounded
    · have follow {j k : H} (start : Reach g j) (p : ReflTransGen g.pointsTo j k) : Reach g k := by
        induction p with
        | refl => exact start
        | tail _ edge ih => exact .step ih edge
      exact follow (anchored j cycle) path

/-- A set of signers can be checked together. The same largest
locally justified set supplies them all at once. -/
theorem group_iff [Finite H] (electorate : Finset H) :
    (∃ kept, Local g kept ∧ ∀ i ∈ electorate, kept i) ↔
      ∀ i ∈ electorate, Possible g i := by
  constructor
  · rintro ⟨_,ok,all⟩ i mem
    exact largest ok (all i mem)
  · exact fun h => ⟨_,allowed g,h⟩

end Mettapedia.GSLT.Coordination.PeerSupport
