module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Worlds.OriginSupport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.StepWeb.SupportSimulation

/-!
# Row-support interpretation through worlds and indexed persistent rules

For the actual propagation fragment, a singleton world's reachable settled
row supports are exactly the reachable set-store states of any program with
the world's visible rules. The same supports are reached by actual runs
holding the shared rules at persistent indices.
Both comparisons use the existing concrete intermediate bag states.

The observation includes `Settled`, so an inconsistent world whose support
function returns the empty set is not mistaken for a valid empty result.
The comparison forgets origin multiplicity and repeated propagation events;
it neither reflects divergence nor identifies whole histories.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Worlds.RowSupport

open Mettapedia.Logic.LP
open RuleSyntax RuleSyntax.Worlds RuleSyntax.RuleOccurrences
open OneFrame (Terms)
open RuleSyntax.SetStoreSyntax
open FragmentsOfTheStep.TransitionMaps
open LogicOverTheStep.StepSpan (Succ)

universe uOcc uR uZ

variable {signature : LPSignature} [DecidableEq signature.vars]
  [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
  {O : Type uOcc} [DecidableEq O]

/-- A support observation is made only at a state with a justified settled
reading. Inconsistent and unresolved row readings are not accepted. -/
def ReadsSupport (rows : Finset (Term signature)) (state : State (Terms (Term signature)) O) : Prop :=
  StepWeb.Support.Settled state ∧ StepWeb.Support.support state = rows

variable [Infinite O] {P S : Program (Terms (Term signature))}

/-- **A singleton world reaches the supports of the set store of its visible rules**: of any program
`S` whose support is the world's program and the shared space. -/
theorem singleton_support_reachable_iff {shared : Set (Rule (Terms (Term signature)))}
    (visible : S.support = P.support ∪ shared) (timing : SetStore.AskTiming)
    (pure : ∀ rule ∈ S, Propagates rule) (slots : signature.vars ≃ ℕ)
    {state : State (Terms (Term signature)) O} (settled : StepWeb.Support.Settled state)
    (rows : Finset (Term signature)) :
    Reaches (events X O E) (ReadsSupport rows) (singleton P shared state) ↔
      Relation.ReflTransGen (SetStore.Step timing S) (StepWeb.Support.support state) rows := by
  have same : Succ (step X O E (P + Program.ofSet shared)).toStep = Succ (step X O E S).toStep :=
    funext fun s => funext fun t => propext (transition_iff_of_support (X := X) (O := O) (E := E)
      (by rw [visible, Program.support_add, Program.support_ofSet]) s t)
  have comparison : FunctionalBisimulation (Succ (step X O E S).toStep) (Fires (events X O E))
      (singleton P shared) :=
    same ▸ one_world_bisimulation (X := X) (E := E) (O := O) P shared
  rw [← StepWeb.Support.reachable_iff timing pure slots settled rows]
  constructor
  · rintro ⟨last, run, observed⟩
    obtain ⟨after, source, represented⟩ := Zag.path comparison.zag run state rfl
    rw [← represented] at observed
    exact ⟨after, source,
      ((singleton_shows P shared after (ReadsSupport rows)).mp observed).2⟩
  · rintro ⟨after, run, supported⟩
    have final_settled := (StepWeb.Support.forward_run_closure pure settled run).1
    exact ⟨singleton P shared after,
      Zig.path (stepX := Succ (step X O E S).toStep)
        (stepY := Fires (events X O E)) (map := singleton P shared)
        (fun moved => comparison.zig moved) run,
      (singleton_shows P shared after (ReadsSupport rows)).mpr ⟨final_settled, supported⟩⟩

section Held

variable {R : Type uR} [DecidableEq R] {Z : Type uZ} {Q : Program (Terms (Term signature))}
  {ids : Finset R} {code : R → Rule (Terms (Term signature))}
  (zone : R → Z) (offers : Offers Q ids code)

include offers

/-- **Holding rules at persistent indices reaches the same supports**: those of the set store of any
program `S` whose support is the ambient and the held rules. -/
theorem held_support_reachable_iff (visible : S.support = (P + Q).support)
    (timing : SetStore.AskTiming) (pure : ∀ rule ∈ S, Propagates rule) (slots : signature.vars ≃ ℕ)
    {state : State (Terms (Term signature)) O} (settled : StepWeb.Support.Settled state)
    (rows : Finset (Term signature)) :
    (∃ after, Relation.ReflTransGen (Succ (rstep X O R E (ofRules Z) P.support).toStep)
        (holding state ids code zone) after ∧ ReadsSupport rows after.toState) ↔
      Relation.ReflTransGen (SetStore.Step timing S) (StepWeb.Support.support state) rows := by
  have same : Succ (step X O E (P + Q)).toStep = Succ (step X O E S).toStep :=
    funext fun s => funext fun t => propext (transition_iff_of_support (X := X) (O := O) (E := E)
      (by rw [visible]) s t)
  have comparison : FunctionalBisimulation (Succ (step X O E S).toStep)
      (Succ (rstep X O R E (ofRules Z) P.support).toStep) (fun source => holding source ids code zone) :=
    same ▸ LiveRules.persistentBisimulation (O := O) (P := P) X E offers zone
  rw [← StepWeb.Support.reachable_iff timing pure slots settled rows]
  constructor
  · rintro ⟨last, run, observed⟩
    obtain ⟨after, source, represented⟩ := Zag.path comparison.zag run state rfl
    rw [← represented] at observed
    exact ⟨after, source, observed.2⟩
  · rintro ⟨after, run, supported⟩
    have final_settled := (StepWeb.Support.forward_run_closure pure settled run).1
    exact ⟨holding after ids code zone,
      Zig.path (stepX := Succ (step X O E S).toStep)
        (stepY := Succ (rstep X O R E (ofRules Z) P.support).toStep)
        (map := fun source => holding source ids code zone)
        (fun moved => comparison.zig moved) run, final_settled, supported⟩

/-- The world support and the indexed-rule execution meet through the same
actual set-store reachability, with no origin-count claim: the world shares
the rules that the indices hold. -/
theorem world_held_support_iff (timing : SetStore.AskTiming)
    (pure : ∀ rule ∈ P + Q, Propagates rule) (slots : signature.vars ≃ ℕ)
    {state : State (Terms (Term signature)) O} (settled : StepWeb.Support.Settled state)
    (rows : Finset (Term signature)) :
    Reaches (events X O E) (ReadsSupport rows) (singleton P Q.support state) ↔
      ∃ after, Relation.ReflTransGen (Succ (rstep X O R E (ofRules Z) P.support).toStep)
        (holding state ids code zone) after ∧ ReadsSupport rows after.toState :=
  (singleton_support_reachable_iff Program.support_add timing pure slots settled rows).trans
    (held_support_reachable_iff zone offers rfl timing pure slots settled rows).symm

end Held

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Worlds.RowSupport
