module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.GenericMeasures
public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCS

/-!
# The compiler hosts rewriting modulo the bag laws

The hosting theorem of the compiler and the reading of its source, in one statement, for presentations with a
syntactic similarity.

* **Hypotheses**, each on the presentation alone: the similarity is syntactic; every sort has a closed term; every
  taken member is headed by a former other than the bag and the unit; every unknown of a made member is rigid in a
  taken member. The last two are decidable on a presentation with finitely many reactions.
* **Conclusion** (`Presentation.hosts_rewriting_modulo`): a weak correspondence from the soup semantics to the step
  of the compiled program; every closed term is hosted at its initial state; and a step of the source is a rewrite at
  the root modulo the bag laws: the first term is congruent to the bag of the taken instances beside a rest, and the
  second to the bag of the made instances beside the same rest.
* Positive example: the presentation derived from prefix CCS (`Ccs.hosts_rewriting_modulo`). Negative example: with
  a taken unit the conclusion fails; no weak correspondence relates every closed term to its initial state
  (`Ccs.derivedIdle_no_hosting`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)

variable {S : Signature}

/-- **The compiler hosts rewriting modulo the bag laws.** For a presentation with a syntactic similarity in which
every sort has a closed term, every taken member is headed by a former other than the bag and the unit, and every
unknown of a made member is rigid in a taken member: the compiled program hosts the soup semantics, every closed
term at its initial state, and a step of the soup semantics is a rewrite at the root modulo the bag laws. -/
theorem Presentation.hosts_rewriting_modulo (P : Presentation S) (syntactic : P.similarity.Syntactic)
    (inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s))
    (headed : ∀ x ∈ P.reactions, ∀ t ∈ x.take, P.former.Headed t)
    (bound : ∀ x ∈ P.reactions, ∀ u ∈ x.make, ∀ i ∈ mentioned u, ∃ t ∈ x.take, i ∈ rigidUnknowns t) :
    ∃ C : WeakCorrespondence (soupSource P) (soupTarget P),
      (∀ v : ClosedTerm S P.former.proc, C.related (P.stateOf v) (initialState P.former v)) ∧
        ∀ u w : ClosedTerm S P.former.proc, (soupSource P).Step (P.stateOf u) (P.stateOf w) ↔
          ∃ r ∈ P.reactions, ∃ (h : Grounding S r.frame) (rest : List (ClosedTerm S P.former.proc)),
            P.former.Congruent u (P.former.bagOf (r.take.map (instantiate h) ++ rest)) ∧
              P.former.Congruent w (P.former.bagOf (r.make.map (instantiate h) ++ rest)) :=
  ⟨soupHosting P (P.admissible_of_syntactic syntactic inhabited headed bound),
    soupHosting_initial P (P.admissible_of_syntactic syntactic inhabited headed bound),
    fun _ _ => P.step_iff_congruent (fun _ _ similar => P.similar_eq syntactic similar)
      (fun x member h t inside => (headed x member t inside).isMember h)⟩

namespace Ccs

/-- **Prefix CCS**: the program derived from its language definition hosts rewriting modulo the bag laws. -/
theorem hosts_rewriting_modulo :
    ∃ C : WeakCorrespondence (soupSource derived) (soupTarget derived),
      (∀ v : ClosedTerm sig former.proc, C.related (derived.stateOf v) (initialState former v)) ∧
        ∀ u w : ClosedTerm sig former.proc, (soupSource derived).Step (derived.stateOf u) (derived.stateOf w) ↔
          ∃ r ∈ derived.reactions, ∃ (h : Grounding sig r.frame) (rest : List (ClosedTerm sig former.proc)),
            former.Congruent u (former.bagOf (r.take.map (instantiate h) ++ rest)) ∧
              former.Congruent w (former.bagOf (r.make.map (instantiate h) ++ rest)) :=
  derived.hosts_rewriting_modulo syntactic_syntactic inhabited headed bound

/-- **Control**: with a taken unit, no weak correspondence relates the unit to its initial state, so none relates
every closed term to its initial state. -/
theorem derivedIdle_no_hosting :
    ¬ ∃ C : WeakCorrespondence (soupSource derivedIdle) (soupTarget derivedIdle),
      ∀ v : ClosedTerm sig former.proc, C.related (derivedIdle.stateOf v) (initialState former v) := by
  rintro ⟨C, related⟩
  exact derivedIdle_not_hosted C (related former.unitT)

end Ccs

#print axioms Presentation.hosts_rewriting_modulo
#print axioms Ccs.hosts_rewriting_modulo
#print axioms Ccs.derivedIdle_no_hosting

end Mettapedia.GSLT.Compilation.Hosting.Soup
