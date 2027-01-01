module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OccurrenceGroups
public import Mettapedia.Machines.Cursor.JointCursor

/-!
# Complete groups, arbitrary pauses, one maximal firing

Run one cursor for each group. One unit of logical work opens a branch.
The general scheduler also needs one poll to observe the empty stack
and one inspection of its terminal state. These two units of fuel are
separate from the branch visits.

The only accepted completion consumes the same prefix at every split
of the fuel. The combined answer is possible precisely when the input
rules admit it maximally and every group had sufficient fuel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe u v w z k

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {O : Type z} {E : Extensions.{u,w,k} Hom} {P : Program Tm}
    {X : Frames Tm Hom} {s : State Tm O} {x : E.Ext s.frame}
    {m : Member O E P x} {l : List (Member O E P x)} {b c : Obj}

open Mettapedia.TypeTheory
open Mettapedia.Machines.Cursor
open JointChoices (Plan)

section Choice
variable {I : Type} [DecidableEq I] (graph : Plan I) (pick : Plan.Pivot I)

def Returned (slots : Finset I) (a b : Nat) (chosen : Finset I) : Prop :=
  ∃ n answer,
    resume (Polling.provider (graph.pollBranch pick)) (Polling.client (Finset I) .all) (fun _ _ => 1)
      b (Polling.start (graph.pollBranch pick) .all a (Plan.initial slots)) =
        Polling.result (graph.pollBranch pick) .all n answer .exhausted [] ∧
    chosen ∈ answer

theorem returned_iff (slots : Finset I) (a b : Nat) (chosen : Finset I) :
    Returned graph pick slots a b chosen ↔
      chosen ∈ graph.search slots ∅ ∧ (graph.schedule pick slots ∅).visits + 1 < a + b := by
  have found := ((graph.schedule_correct pick slots ∅).2 chosen).trans
    (graph.search_exact slots ∅ chosen).symm
  constructor
  · rintro ⟨n,answer,seen,mem⟩
    obtain ⟨enough,rfl,rfl⟩ := (graph.resumed pick slots a b n answer).mp seen
    exact ⟨found.mp mem,enough⟩
  · rintro ⟨chosen,enough⟩
    exact ⟨_,_,(graph.resumed pick slots a b _ _).mpr ⟨enough,rfl,rfl⟩,found.mpr chosen⟩

end Choice

variable {idn : MatchIdentity.{u,v,w,k,z,0} O E P} {p : Phase}
    [DecidableEq O] [DecidableEq idn.Key] {candidates : List idn.Key}
    {atKey : idn.Key → Member O E P x}
    {G : Type*} [DecidableEq G] {key : idn.Key → G}

def Combined (candidates : List idn.Key) (atKey : idn.Key → Member O E P x)
    (key : idn.Key → G) (pick : Plan.Pivot idn.Key)
    (first second : G → Nat) (t : Finset idn.Key) : Prop :=
  t.Nonempty ∧ ∀ g, Returned (Cut.plan atKey) pick (Plan.part key candidates.toFinset g)
    (first g) (second g) (Plan.part key t g)

theorem Table.grouped (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn)
    (apart : (Cut.plan atKey).Separates candidates.toFinset key)
    (pick : Plan.Pivot idn.Key) (first second : G → Nat) (t : Finset idn.Key) :
    Combined (idn := idn) candidates atKey key pick first second t ↔
      Fires p X s idn t ∧
      ∀ g, ((Cut.plan atKey).schedule pick (Plan.part key candidates.toFinset g) ∅).visits + 1 <
        first g + second g := by
  rw [tab.parts common room safe apart,Combined]
  simp only [returned_iff,forall_and,and_assoc]

theorem Table.sufficient (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn)
    (apart : (Cut.plan atKey).Separates candidates.toFinset key)
    (pick : Plan.Pivot idn.Key) (first second : G → Nat)
    (enough : ∀ g, 2 * ((Cut.plan atKey).family (Plan.part key candidates.toFinset g)).card <
      first g + second g) (t : Finset idn.Key) :
    Combined (idn := idn) candidates atKey key pick first second t ↔ Fires p X s idn t := by
  rw [tab.grouped common room safe apart]
  exact and_iff_left fun g =>
    lt_of_le_of_lt ((Cut.plan atKey).visits pick (Plan.part key candidates.toFinset g) ∅).2 (enough g)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
