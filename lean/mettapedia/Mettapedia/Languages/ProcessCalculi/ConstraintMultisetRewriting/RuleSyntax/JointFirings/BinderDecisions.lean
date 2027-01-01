module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.BinderCandidates

/-!
# Counting a rigid row and counting the function under consideration

The two tests see different data. Counting tickets is unchanged by
instantiating the unknown function. Counting identities is justified at
a joint solution that supplies its body. A constant function disproves
the same count at the local information of Blue.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.Binder

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Contextual (Terms)
open Interface.Frames (Frame)

open Site

variable {F : World} {d : Bool}

theorem seen (u : maps initial F) (d : Bool) :
    (row d blue).firing.Holds machine start u ↔
      (matchesAt machine u start.label start.present (guard d initial)).card = 1 := by
  have matcher : (row d blue).firing.row machine start = start.label := by
    funext o
    exact machine.act_id (start.label o)
  have checks : ((row d blue).firing.opened machine).checks =
      [.count (guard d initial) 1] := by cases d <;> rfl
  have noCollect : (row d blue).firing.collectOpened machine = [] := rfl
  simp only [Firing.Holds,checks,matcher,noCollect,List.zip_nil_left,List.mem_singleton,
    forall_eq,List.not_mem_nil,false_implies,implies_true,and_true,checkHolds]
  rfl

theorem fixed_ticket (u : maps initial F) :
    matchesAt machine u start.label start.present (ticket initial) = {true} := by
  ext o
  rw [mem_matchesAt,Finset.mem_singleton]
  cases o with
  | false =>
    exact iff_of_false (fun h => separate u (Eq.symm h.2)) (by decide)
  | true => exact iff_of_true ⟨Finset.mem_univ _,rfl⟩ rfl

theorem sees_body (u : maps initial F) :
    (row true blue).firing.Holds machine start u ↔ machine.act u request = ident F := by
  classical
  rw [seen]
  have atIdentity : matchesAt machine u start.label start.present (guard true initial) =
      if machine.act u request = ident F then {false} else ∅ := by
    ext o
    rw [mem_matchesAt]
    split
    · next yes =>
      cases o with
      | false => exact iff_of_true ⟨Finset.mem_univ _,yes.symm⟩ (Finset.mem_singleton_self _)
      | true => exact iff_of_false (fun h => apart h.2) (by decide)
    · next no =>
      simp only [Finset.notMem_empty,iff_false]
      cases o with
      | false => exact fun h => no (Eq.symm h.2)
      | true => exact fun h => apart h.2
  rw [atIdentity]
  split
  · next yes => exact iff_of_true (Finset.card_singleton _) yes
  · next no => exact iff_of_false (by decide) no

theorem solo (i : Site) : (row false i).firing.Admits machine start := by
  obtain ⟨shapes,ready,consistent⟩ := present false i
  refine ⟨shapes,ready,consistent,fun b u _ => ?_⟩
  cases i with
  | learn | red =>
    exact ⟨fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
  | blue =>
    apply (seen (F := b) u false).mpr
    exact (congrArg Finset.card (fixed_ticket (F := b) u)).trans (Finset.card_singleton _)

theorem solo_phase (p : Phase) (i : Site) :
    p.solo machine start (row false i).firing := by
  cases p with
  | informed => exact solo i
  | matching =>
    exact (Firing.beforeTells_iff_of_no_tells machine start _ (by cases i <;> rfl)).mpr (solo i)

theorem no_vote : ¬ (row true blue).firing.Admits machine start := by
  intro allowed
  have model : machine.Models constant ((row true blue).firing.information machine start) := by
    intro e mem
    have eq : e = (ticket initial,ticket initial) := List.mem_singleton.mp mem
    rw [eq]
    rfl
  exact different ((sees_body constant).mp (allowed.2.2.2 initial constant model))

theorem lookup (p : Phase) :
    Table p machine start (site false) table (row false) := by
  have key (f : Firing Bool extensions (program false) initial)
      (accepted : p.solo machine start f) : f = (row false f.site).firing := by
    have h : f.Admits machine start := by
      cases p with
      | informed => exact accepted
      | matching => exact f.admits_of_beforeTells machine start accepted
    exact unpack f h.1 h.2.2.1
  refine ⟨by change ([learn,red,blue] : List Site).Nodup; decide,fresh false,by decide,fun i _ => solo_phase p i,
    fun i _ => by cases i <;> rfl,?_,?_,?_⟩
  · intro f _
    change (f.site : Site) ∈ table
    cases f.site <;> decide
  · intro f ok
    exact congrArg (fun g => g.selection.taken) (key f ok).symm
  · intro f ok
    exact congrArg (fun g => g.selection.read) (key f ok).symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.Binder
