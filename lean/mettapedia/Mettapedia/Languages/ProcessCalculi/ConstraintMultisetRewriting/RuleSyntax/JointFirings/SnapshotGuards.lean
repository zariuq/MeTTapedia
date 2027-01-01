module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Independent
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.Hiding

/-!
# Local guards at one cut of a closed space

At a fixed entry state any choices of solutions for the individual
members extend to a joint solution agreeing on their observations.
The opening must be jointly fresh. The terms of a rule may contain
binders. The argument uses the substitution action on all such terms.

This extends the projection of joint information to absence, counts
and collection, in addition to equations. It does not serialize the
members. An earlier firing in a sequential schedule could change the
answer of a predicate query.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings

open OneFrame (Terms frames ext)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe u v w

variable {T : Type u} {S : Type v} {O : Type w} [DecidableEq O]
    (A : SubstitutionAction T S) {P : Program (Terms T)}
    {s : State (Terms T) O} {l : List (OneMember A O P)}

/-- Make the local substitutions simultaneously. Preserve the solution
of each member on precisely the rows and opened terms it can inspect. -/
theorem extend_solutions
    (fixed : ∀ t, s.Mentions t → ∀ σ : S, A.E (A.apply σ t) t)
    (fresh : (bagOf A l).Fresh (frames A) s)
    (enabled : Enabled (fun _ : O => ()) s.present ((bagOf A l).selection.commit (T := Unit)))
    (nonempty : l ≠ []) (pick : OneMember A O P → S)
    (solves : ∀ m ∈ l, A.Models (pick m) (m.firing.information (frames A) s)) :
    ∃ joint : S, A.Models joint ((bagOf A l).information (frames A) s) ∧
      ∀ m ∈ l, Scope.AgreeOn A joint (pick m) (Scope.RowsOrOpened A s m.firing) := by
  obtain ⟨joint,_,rules⟩ := Realized.pick (frames A)
    (fun m => A.compose (pick m) m.opening) l (fresh PUnit.unit A.identity)
  have agrees : ∀ m ∈ l, Scope.AgreeOn A joint (pick m) (Scope.Footprint A s m.firing) := by
    intro m inside t used
    rcases used with mentioned|opened
    · exact A.equivalence.trans (fixed t mentioned joint)
        (A.equivalence.symm (fixed t mentioned (pick m)))
    · obtain ⟨term,inRule,rfl⟩ := List.mem_map.mp opened
      have agree : A.E (A.apply joint (A.apply m.opening term))
          (A.apply (A.compose (pick m) m.opening) term) := rules m inside term inRule
      rw [A.apply_compose] at agree
      exact agree
  have each (m : OneMember A O P) (inside : m ∈ l) :
      A.Models joint ((frames A).applyStore ((ext A).weaken m.firing.ext) s.knowledge ++
        Member.own (frames A) s m) := by
    exact Eq.mp (congrArg (A.Models joint) (Member.information_eq (frames A) s m))
      (Scope.models_information_of_agree A (Bag.enabled_member enabled inside)
        (agrees m inside) (solves m inside))
  refine ⟨joint,?_,?_⟩
  · obtain ⟨one,member⟩ := List.exists_mem_of_ne_nil l nonempty
    refine (A.models_append joint _ _).mpr ⟨((A.models_append joint _ _).mp
      (each one member)).1,?_⟩
    intro eq mem
    obtain ⟨m,inside,localEq⟩ := List.mem_flatMap.mp mem
    exact ((A.models_append joint _ _).mp (each m inside)).2 eq localEq
  · intro m inside t seen
    exact agrees m inside t (seen.imp_left fun row => .inr (.inr row))

/-- The state, including all its mentioned knowledge, is fixed. A
guard reads only that state and its own member's private solution. -/
theorem local_guards
    (fixed : ∀ t, s.Mentions t → ∀ σ : S, A.E (A.apply σ t) t)
    (admit : (bagOf A l).Admits (frames A) s) :
    (bagOf A l).AdmitsOwn (frames A) s := by
  classical
  obtain ⟨fits,enabled,solvable,all⟩ := admit
  refine ⟨fits,enabled,solvable,fun m inside _ σ own => ?_⟩
  obtain ⟨_,τ,solution⟩ := solvable
  let pick : OneMember A O P → S := fun r => if r = m then σ else τ
  have choices : ∀ r ∈ l, A.Models (pick r) (r.firing.information (frames A) s) := by
    intro r hr
    by_cases same : r = m
    · subst r
      rw [show pick m = σ from ite_eq_left rfl]
      exact own
    · rw [show pick r = τ from ite_eq_right same]
      exact Bag.models_member (frames A) hr solution
  obtain ⟨joint,solves,agree⟩ :=
    extend_solutions A fixed fits.1 enabled (List.ne_nil_of_mem inside) pick choices
  have localMatch := agree m inside
  rw [show pick m = σ from ite_eq_left rfl] at localMatch
  exact (Scope.holds_iff_of_agree localMatch).mp (all PUnit.unit joint solves m inside)

theorem snapshot_iff_members
    (fixed : ∀ t, s.Mentions t → ∀ σ : S, A.E (A.apply σ t) t)
    (nonempty : l ≠ []) :
    (bagOf A l).Admits (frames A) s ↔
      (bagOf A l).Fresh (frames A) s ∧ (bagOf A l).selection.taken.Nodup ∧
        (bagOf A l).selection.made.Nodup ∧
        Enabled (fun _ : O => ()) s.present ((bagOf A l).selection.commit (T := Unit)) ∧
        ∀ m ∈ l, m.firing.Admits (frames A) s := by
  rw [← admitsOwn_iff_members A fixed nonempty]
  exact ⟨local_guards A fixed,Bag.admits_of_admitsOwn (frames A)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings
