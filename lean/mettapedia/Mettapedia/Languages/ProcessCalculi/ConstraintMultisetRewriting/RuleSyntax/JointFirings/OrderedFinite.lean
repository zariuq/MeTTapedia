module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricFinite
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.FiniteMatchIdentity

/-!
# Ordered-key representatives from the shared finite CMR selection enumerator

Profile: finite ambient program (its sites listed), one finite occurrence-bag
store, the existing one-match judgment after tells. Ordered identity is by site
and ordered selection; it is deliberately not quotiented by local renaming or
identical-pattern permutations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricMatches

open Mettapedia.Logic.LP
open OneFrame (Terms frames ext)

variable {signature : LPSignature} {O : Type*} [DecidableEq O]
  {P : Program (Terms (Term signature))}

/-- The candidate keys over a list of sites: each site, with every selection of rows for its rule's take
and read patterns. -/
def orderedCandidates (sites : List P.Site) (rows : List O) : List (P.Site × List O × List O) :=
  sites.flatMap fun i =>
    (selections rows (P.rule i).body.take.length).flatMap fun taken =>
      (selections rows (P.rule i).body.read.length).map fun read => (i, taken, read)

theorem admitted_ordered_key_is_candidate (s : State (Terms (Term signature)) O)
    (sites : List P.Site) (covers : ∀ i, i ∈ sites)
    (f : Firing O (ext (FirstOrder.action signature)) P s.frame)
    (admitted : f.Admits (frames (FirstOrder.action signature)) s) :
    firingKey f ∈ orderedCandidates sites s.present.toList := by
  apply List.mem_flatMap.mpr
  refine ⟨f.site, covers f.site, List.mem_flatMap.mpr ?_⟩
  rw [f.rule_site]
  refine ⟨f.selection.taken, ?_, List.mem_map.mpr ⟨f.selection.read, ?_, rfl⟩⟩
  · apply (mem_selections _ _ _).mpr
    exact ⟨admitted.1.2.2.2.1.symm, fun o member =>
      Finset.mem_toList.mpr (admitted.2.1.taken_subset (List.mem_toFinset.mpr member))⟩
  · apply (mem_selections _ _ _).mpr
    exact ⟨admitted.1.2.2.2.2.1.symm, fun o member =>
      Finset.mem_toList.mpr (admitted.2.1.kept_subset (List.mem_toFinset.mpr member))⟩

theorem finite_ordered_representatives (s : State (Terms (Term signature)) O)
    (sites : List P.Site) (covers : ∀ i, i ∈ sites) :
    ∃ representatives : List (Firing O (ext (FirstOrder.action signature)) P s.frame),
      (representatives.map firingKey).Nodup ∧
      (∀ f ∈ representatives, f.Admits (frames (FirstOrder.action signature)) s) ∧
      ∀ f : Firing O (ext (FirstOrder.action signature)) P s.frame,
        f.Admits (frames (FirstOrder.action signature)) s →
          firingKey f ∈ representatives.map firingKey :=
  MatchIdentity.finite_representatives (frames (FirstOrder.action signature)) s MatchIdentity.ordered
    (orderedCandidates sites s.present.toList) (admitted_ordered_key_is_candidate s sites covers)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SymmetricMatches
