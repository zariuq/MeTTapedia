module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.BinderDecisions

/-!
# Two decisions and a failed optimization

Every maximal choice includes the match that determines the missing
function body and exactly one of the ticket consumers. This follows for
all contextual openings of the three sites.

Changing a single count from tickets to identities leaves the Blue
decision possible, but stops it being justified in isolation. Filtering
out Blue before examining the joint information now loses a decision.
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
open Mettapedia.Machines.Cursor.JointChoices (Plan)

local instance (d : Bool) : DecidableEq (site d).Key := inferInstanceAs (DecidableEq Site)

theorem links (i j : Site) :
    (Cut.plan (row false)).fits i j ↔ i ≠ j ∧ (i = learn ∨ j = learn) := by
  cases i <;> cases j <;> simp [Cut.plan,Cut.takes,Cut.reads,row,List.Disjoint]

theorem choices (p : Phase) (t : Finset Site) :
    Fires p machine start (site false) t ↔ t = {learn,red} ∨ t = {learn,blue} := by
  have full := (lookup p).fires (Declaration.common language) rooms isolation t
  change Fires p machine start (site false) t ↔ t.Nonempty ∧
    t ∈ (Cut.plan (row false)).search table.toFinset ∅ at full
  rw [full]
  constructor
  · rintro ⟨_,chosen⟩
    have learned : learn ∈ t :=
      (Cut.plan (row false)).isolated_chosen (by decide : learn ∈ table.toFinset)
        (fun j _ ne => (links ..).mpr ⟨ne,.inl rfl⟩) chosen
    obtain ⟨_,pair,blocked⟩ := ((Cut.plan (row false)).search_exact _ _ _).mp chosen
    have cannot (r : red ∈ t) (b : blue ∈ t) : False := by
      have := pair red r blue b (by decide)
      simp [links] at this
    by_cases r : red ∈ t
    · have b : blue ∉ t := cannot r
      left
      ext i
      cases i <;> simp [learned,r,b]
    · have b : blue ∈ t := by
        by_contra absent
        apply blocked red (by decide)
        intro i mem
        cases i with
        | learn => exact (links ..).mpr ⟨by decide,.inr rfl⟩
        | red => exact (r mem).elim
        | blue => exact (absent mem).elim
      right
      ext i
      cases i <;> simp [learned,r,b]
  · rintro (rfl|rfl) <;>
      simp [Plan.search_exact,Plan.Completes,Plan.Feasible,table,links]

abbrev both : Bag Bool extensions (program true) start.frame :=
  ⟨unit,[row true learn,row true blue]⟩

theorem together : both.Admits machine start := by
  have sub : [row true learn,row true blue].Sublist (table.map (row true)) :=
    .cons_cons _ (.cons _ (.refl _))
  have ok : both.Fresh machine start := sublist_fresh rooms (fresh true) sub
  have info : both.information machine start =
      [(ident initial,request),(ticket initial,ticket initial)] := rfl
  refine ⟨⟨ok,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,fun q h => by simp [Selection.commit] at h⟩,
    ⟨initial,solution,?_⟩,?_⟩
  · intro m inside
    have h : m ∈ [row true learn,row true blue] := inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · intro eq mem
    rw [info] at mem
    rcases List.mem_cons.mp mem with first | second
    · rw [first]
      exact solves.symm
    · rw [List.mem_singleton.mp second]
      rfl
  · intro b u sol m inside
    have h : m ∈ [row true learn,row true blue] := inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
    · exact (sees_body (F := b) u).mpr
        (Eq.symm (sol (ident initial,request) (by rw [info];exact List.mem_cons_self)))

theorem cannot_filter : ¬ Policy machine start (site true) := by
  intro allowed
  exact no_vote (allowed.all_solo (p := .informed) (Declaration.common language) rooms
    (x := unit) (l := [row true learn,row true blue]) together
    (by change ([learn,blue] : List Site).Nodup; decide)
    (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation.Binder
