module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Worlds.Firings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.LiveRules.Readouts

/-!
# Persistent rule origins and set-supported world executions

Actual runs holding indexed persistent rules project through the existing
origin-fibre correspondence to base firing runs, then to actual singleton
world paths whose space is the support of the held program. The exact
supplied run length and final row state are preserved. Every supplied world
path lifts back to a held-rule run, with a choice of available origins.

The set support does not retain origin multiplicity. The original run and its
origin word remain available; the fibre over a fixed base run is the existing
`Origins.Decorations`. These laws concern fixed persistent rules, not changes
to a live rule table or arbitrary fork/publication/merge paths.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Worlds.OriginSupport

open RuleSyntax RuleSyntax.Worlds RuleSyntax.RuleOccurrences
open LiveRules.Origins
open Mettapedia.GSLT Mettapedia.GSLT.IndexedOperational Mettapedia.GSLT.Ultrainfinite
open FragmentsOfTheStep.TransitionMaps
open LogicOverTheStep.StepSpan (Succ)

universe uO uT uH uE uOcc uR uZ

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {O : Type uOcc} [DecidableEq O] {R : Type uR} [DecidableEq R] {Z : Type uZ}
  (X : Frames Tm Hom) (E : Extensions.{uO,uH,uE} Hom) {P Q : Program.{uO, uT, max uO uT} Tm}
  {ids : Finset R} {code : R → Rule Tm} (zone : R → Z) (offers : Offers Q ids code)

/-! The world beside the held rules has the ambient program as its own and the support of the held
program as its space. Its moves are the steps of `P + Q`, and of the rules offered. -/

theorem world_steps_eq :
    Succ (step X O E (P + Program.ofSet Q.support)).toStep = Succ (step X O E (P + Q)).toStep :=
  funext fun s => funext fun t => propext (transition_iff_of_support (X := X) (O := O) (E := E)
    (by rw [Program.support_add, Program.support_add, Program.support_ofSet]) s t)

theorem offered_steps_eq :
    Succ (step X O E (offeredRules P Q)).toStep = Succ (step X O E (P + Q)).toStep :=
  funext fun s => funext fun t => propext (transition_iff_of_support (X := X) (O := O) (E := E)
    (Program.support_ofSet _) s t)

/-- **The world beside the held rules moves as `P + Q`.** -/
theorem heldWorld :
    FunctionalBisimulation (Succ (step X O E (P + Q)).toStep) (Fires (events X O E))
      (singleton P Q.support) :=
  world_steps_eq (O := O) X E ▸ one_world_bisimulation (X := X) (E := E) (O := O) P Q.support

/-- **The world beside the held rules moves as the rules offered.** -/
theorem offeredWorld :
    FunctionalBisimulation (Succ (step X O E (offeredRules P Q)).toStep) (Fires (events X O E))
      (singleton P Q.support) :=
  (offered_steps_eq (O := O) X E).symm ▸ heldWorld (O := O) X E

/-- Runs of two programs with the same steps reach the same states with the same number of
firings. -/
theorem run_of_steps_eq {S T : Program Tm}
    (same : Succ (step X O E S).toStep = Succ (step X O E T).toStep) {state : State Tm O}
    (run : (step X O E S).toStep.Run state) :
    ∃ run' : (step X O E T).toStep.Run state, run'.last = run.last ∧ run'.word.length = run.word.length := by
  have comparison : FunctionalBisimulation (Succ (step X O E S).toStep) (Succ (step X O E T).toStep) id :=
    same ▸ FunctionalBisimulation.id _
  obtain ⟨run', last, count⟩ := Execution.path_has_run _
    ((Transitions.translation comparison).mapRoute (Execution.toPath _ run))
  exact ⟨run', last, count.trans ((OperationalTranslation.mapRoute_length _ _).trans (Execution.toPath_length _ _))⟩

/-- A world path read back along a bisimulation from the steps of a program is a run of the program,
with its endpoint and its number of firings. -/
theorem pathRun {S : Program Tm} {map : State Tm O → RuleSyntax.Worlds.Bag Tm O}
    (comparison : FunctionalBisimulation (Succ (step X O E S).toStep) (Fires (events X O E)) map) :
    ∀ {first last : RuleSyntax.Worlds.Bag Tm O} (path : ExecutionPath (firings X E) first last)
      (state : State Tm O), map state = first →
        ∃ run : (step X O E S).toStep.Run state, map run.last = last ∧ run.word.length = path.length
  | _, _, .refl _, state, same => ⟨.nil state, same, rfl⟩
  | _, _, .cons edge rest, state, same => by
      have taken := edge.down
      rw [← same] at taken
      obtain ⟨next, ⟨firing, admitted, endpoint⟩, there⟩ := comparison.zag taken
      subst endpoint
      obtain ⟨run, final, length⟩ := pathRun comparison rest _ there
      exact ⟨.cons firing admitted run, final, congrArg (· + 1) length⟩

include offers

noncomputable def worldPath {state : State Tm O} {count : Nat}
    (run : HeldRuns X E (P := P) (ids := ids) (code := code) zone state count) :
    ExecutionPath (firings X E) (singleton P Q.support state)
      (singleton P Q.support (projectRun X E zone offers state count run).val.last) :=
  (Transitions.translation (offeredWorld (O := O) X E (P := P) (Q := Q))).mapRoute
    (Execution.toPath _ (projectRun X E zone offers state count run).val)

theorem worldPath_length {state : State Tm O} {count : Nat}
    (run : HeldRuns X E (P := P) (ids := ids) (code := code) zone state count) :
    (worldPath X E zone offers run).length = count := by
  rw [worldPath]
  exact ((OperationalTranslation.mapRoute_length _ _).trans (Execution.toPath_length _ _)).trans
    (projectRun X E zone offers state count run).property

theorem worldPath_rows {state : State Tm O} {count : Nat}
    (run : HeldRuns X E (P := P) (ids := ids) (code := code) zone state count) :
    run.val.last = holding (projectRun X E zone offers state count run).val.last ids code zone :=
  projectRun_last X E zone offers run

/-- Every supplied target path lifts with its actual endpoint and length.
The lift chooses origins; it does not prove that origin erasure is injective. -/
theorem worldPath_lifts {state : State Tm O} {last : RuleSyntax.Worlds.Bag Tm O}
    (path : ExecutionPath (firings X E) (singleton P Q.support state) last) :
    ∃ after : State Tm O, singleton P Q.support after = last ∧
      ∃ run : (rstep X O R E (ofRules Z) P.support).toStep.Run (holding state ids code zone),
        run.last = holding after ids code zone ∧ run.word.length = path.length := by
  obtain ⟨base, endpoint, length⟩ := pathRun X E (heldWorld (P := P) (Q := Q) X E) path state rfl
  obtain ⟨run, rows, count⟩ := LiveRules.persistentRun_lifts (P := P) X E offers zone base
  exact ⟨base.last, endpoint, run, rows, count.trans length⟩

/-- Arbitrary row-state readouts compose through the actual represented
states. The observation may inspect the retained frame and knowledge. -/
theorem world_readout_iff (state : State Tm O) (observe : State Tm O → Prop) :
    (∃ last, (firings X E).MultiStep (singleton P Q.support state) last ∧ Shows observe last) ↔
      ∃ run : (rstep X O R E (ofRules Z) P.support).toStep.Run (holding state ids code zone),
        observe run.last.toState := by
  refine (singleton_reachable_iff_run X E P Q.support state observe).trans (Iff.trans ?_
    (LiveRules.persistent_readout_iff (P := P) X E offers zone state observe))
  constructor
  · rintro ⟨run, observed⟩
    obtain ⟨run', last, -⟩ := run_of_steps_eq X E (world_steps_eq X E) run
    exact ⟨run', by rw [last]; exact observed⟩
  · rintro ⟨run, observed⟩
    obtain ⟨run', last, -⟩ := run_of_steps_eq X E (world_steps_eq X E).symm run
    exact ⟨run', by rw [last]; exact observed⟩

/-- Normalization is transported separately from finite reachability. This
uses the existing strong comparisons in both links of the chain. -/
theorem world_normalization_iff (state : State Tm O) :
    Acc (fun after before =>
      LogicOverTheStep.StepSpan.Succ (rstep X O R E (ofRules Z) P.support).toStep before after)
      (holding state ids code zone) ↔
    Acc (fun after before => Fires (events X O E) before after) (singleton P Q.support state) := by
  refine (LiveRules.persistent_normalization_iff (P := P) X E offers zone state).symm.trans ?_
  rw [← world_steps_eq X E]
  exact singleton_normalization_iff X E P Q.support state

/-- The target path is constructed from the fixed base run. Its origin
decoration remains a separate, recoverable part of the held execution. -/
theorem lifted_world_rows {state : State Tm O} {count : Nat}
    (base : (baseEvents X E (P := P) (Q := Q)).Execution count state)
    (origins : Decorations X E (ids := ids) (code := code) zone base) :
    (liftOrigins X E zone offers base origins).val.last =
      holding ((baseEvents X E).last base) ids code zone ∧
    (liftOrigins X E zone offers base origins).val.word.map (fun entry => entry.2.use) =
      originWord X E zone base origins :=
  ⟨liftOrigins_last X E zone offers base origins, liftOrigins_word X E zone offers base origins⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Worlds.OriginSupport
