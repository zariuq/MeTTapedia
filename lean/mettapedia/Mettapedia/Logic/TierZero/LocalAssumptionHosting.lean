module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus
public import Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT
public import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls
public import Mettapedia.GSLT.Compilation.Uniform.QueryRulesOnTheStep

/-!
# Local assumptions installed on Transform from an authored module

`LocalAssumptionSearch.module` is goal-directed proof search in machine form. A state is an agenda
of goals, each goal `prove g a` carrying its own context `g`. `ImpIntro` assumes an antecedent for
the current goal only, `AndSplit` gives both conjunct goals the context they were split from, `Hyp`
closes a goal whose context begins with its proposition and `Skip` looks further back. No rule has
a premise and no rule rewrites inside a term: the agenda is the whole control.

* **Installation** (`installed`): the presentation passes the uniform compiler's checks, so at every
  sort it declares, the compiled run is its sorted GSLT (`CompiledGSLT.compile_correct_at`).
* **Strict route** (`strict_compiles`): the direct query-rule compiler also accepts it, five rules
  for five; that compiler's one-firing-per-step correspondence is not restated here.
* **Executable steps are sorted steps** (`sortedStep_of_reduct`), and with no premises the
  executable reducts do not depend on contextual fuel (`rewriteAt_succ`). The presentation has no
  equations and no collections (`language_equationFree`), so its object equivalence is equality
  (`objectEquations_eq`).
* **Positive.** From `empty ⊢ p ⇒ (q ⇒ p)` the compiled run reaches the row of `done`; the step
  that closes the goal skips the assumption `q` to use `p` (`weakening_reaches_done`). From
  `empty ⊢ p ⇒ (p ∧ p)` it reaches `done`; the assumption `p` is visible to both conjunct goals
  (`shared_assumption_reaches_done`).
* **Negative.** From `empty ⊢ (p ⇒ p) ∧ p` the compiled run never reaches the row of `done`
  (`escape_never_done`). The assumption `p` is made for the left conjunct; the right conjunct keeps
  the empty context, so `p` cannot close it. Every state reachable from the start is one of five,
  none of them `done` (`escapeReach_closed`).

**Boundary.** The two positive and one negative statement are about the move relation of the
compiler's clause program on rows, as `RunsAsSortedGSLT` states it; that structure also carries the
weak operational correspondence with the Transform step of the compiled rules, which is not
restated here. Adequacy for all contexts and propositions, against an independent sequent
judgment, is proved in `LocalAssumptionAdequacy`.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.Logic.TierZero.LocalAssumptionHosting

section
#module_file "../../../../../metta/gslt/module/LocalAssumptionSearch.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises rewriteAt applyRuleUsing premisesUsing
  mem_rewriteAt_iff_stepAt)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationContextStep)
open Mettapedia.GSLT.Compilation.Uniform
open CompiledGSLT (RunsAsSortedGSLT compile_correct_at)
open TotalityCorpus (declaredSorts)
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypesRedexesCheck (typesRedexesAt_of_check)
open DemandTransformation (Moves)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open TypedEquations (notFree_of_sortedGenerator)

/-! ## The authored presentation and its installation -/

/-- `LocalAssumptionSearch.module`, read from its module source. -/
def language : LanguageDef.Source := module_language_view% LocalAssumptionSearch.language.toOption

theorem language_loaded : LocalAssumptionSearch.language.toOption = some language := by decide +kernel

/-- The presentation asks no relation. -/
theorem language_relations : LocalAssumptionSearch.relations.toOption = some [] := by decide +kernel

/-- Its binders carry no display names, so it is its own canonical presentation. -/
theorem language_canonical : language.eraseBinderMetadata = language := by decide_cbv

/-- No equations, no bags, no sets, no collection algebra. -/
theorem language_equationFree : language.isEquationFree = true := by decide +kernel

/-- **The module is installed**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem installed :
    ∀ type ∈ declaredSorts language, RunsAsSortedGSLT RelationEnv.empty language language type [] :=
  compile_correct_at (signatures := []) language_canonical (by decide_presentation_checks)
    (by decide_by_evaluation) (empty_rows _ _) (EquationRules.Controls.empty_dataRows _)

/-- **The strict compiler accepts it too**, one Transform rule per authored rule: the presentation is
in machine form, with ordered patterns and no premises. Only acceptance is stated here; the strict
correspondence additionally asks for a data carrier closed under steps. -/
theorem strict_compiles :
    ∃ program, QueryRulesOnTheStep.compile (fun _ _ => true) language = .ok program ∧ program.length = 5 := by
  have checked : (match QueryRulesOnTheStep.compile (fun _ _ => true) language with
      | .ok program => program.length == 5
      | .error _ => false) = true := by
    decide +kernel
  split at checked
  · rename_i program compiled
    exact ⟨program, compiled, by simpa using checked⟩
  · cases checked

/-- The sort of machine states. -/
def stateSort : TypeExpr := .base "SaState"

theorem installed_at_state : RunsAsSortedGSLT RelationEnv.empty language language stateSort [] :=
  installed stateSort (by decide +kernel)

/-! ## Terms -/

def pAtom : Pattern := .apply "SaP" []
def qAtom : Pattern := .apply "SaQ" []
def imp (a b : Pattern) : Pattern := .apply "SaImp" [a, b]
def conj (a b : Pattern) : Pattern := .apply "SaAnd" [a, b]
def emptyCtx : Pattern := .apply "SaEmpty" []
def assume (a g : Pattern) : Pattern := .apply "SaAssume" [a, g]
def prove (g a : Pattern) : Pattern := .apply "SaProve" [g, a]
def agendaEnd : Pattern := .apply "SaNil" []
def agenda (goal rest : Pattern) : Pattern := .apply "SaCons" [goal, rest]
def run (goals : Pattern) : Pattern := .apply "SaRun" [goals]
def done : Pattern := .apply "SaDone" []

/-- The machine started on one goal in the empty context. -/
def start (a : Pattern) : Pattern := run (agenda (prove emptyCtx a) agendaEnd)

abbrev State := ObjectTerm language [] stateSort

/-- A closed machine state, admitted by the executable sort checker. -/
def stateOf (s : Pattern)
    (checked : checkOpenPatternWellSorted language FreeTypeContext.empty [] stateSort s = true) : State :=
  ⟨s, checkOpenPatternWellSorted_sound checked⟩

/-! ## Steps -/

theorem language_valid : language.validate = [] := by decide_cbv

theorem language_choice : CollectionChoiceDeterministic language :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem language_typesRedexes :
    TypesRedexesAt [] language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) stateSort :=
  typesRedexesAt_of_check (by decide_cbv)

/-- **An executable reduct of a state is a sorted step.** -/
theorem sortedStep_of_reduct {s : State} {t : Pattern}
    (listed : t ∈ rewriteAt (engineBasePremises RelationEnv.empty) language 1 s.1) :
    SortedStep (engineBasePremises RelationEnv.empty) language FreeTypeContext.empty [] stateSort s.1 t :=
  (language_typesRedexes.step_iff_sortedStep language_valid language_choice
    (engineBasePremises_sorted (empty_rows language _) (empty_builtinRows language _))
    nil_mem_collectionFreeContexts_empty s.2).mp ⟨1, mem_rewriteAt_iff_stepAt.mp listed⟩

/-- An executable reduct is a step of the sorted GSLT on states. -/
theorem objectStep_of_reduct {s t : State}
    (listed : t.1 ∈ rewriteAt (engineBasePremises RelationEnv.empty) language 1 s.1) :
    (objectGSLT (engineBasePremises RelationEnv.empty) language [] stateSort).Step s t :=
  ⟨s, t, Relation.EqvGen.refl _, sortedStep_of_reduct listed, Relation.EqvGen.refl _⟩

/-- No rule of the presentation has a premise. -/
theorem rules_have_no_premises : language.rewrites.all (fun rule => rule.premises.isEmpty) = true := by
  decide +kernel

private theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, same => by
      rw [List.flatMap_cons, List.flatMap_cons, same x List.mem_cons_self,
        flatMap_congr_mem fun y member => same y (List.mem_cons_of_mem x member)]

/-- **Contextual fuel does not matter**: with no premises, a rule never consults the recursive step,
so every positive fuel gives the reducts of fuel one. -/
theorem rewriteAt_succ (fuel : Nat) (term : Pattern) :
    rewriteAt (engineBasePremises RelationEnv.empty) language (fuel + 1) term =
      rewriteAt (engineBasePremises RelationEnv.empty) language 1 term := by
  show (language.rewrites.flatMap fun rule =>
      applyRuleUsing (engineBasePremises RelationEnv.empty) language
        (rewriteAt (engineBasePremises RelationEnv.empty) language fuel) rule term) =
    language.rewrites.flatMap fun rule =>
      applyRuleUsing (engineBasePremises RelationEnv.empty) language
        (rewriteAt (engineBasePremises RelationEnv.empty) language 0) rule term
  apply flatMap_congr_mem
  intro rule member
  have empty : rule.premises = [] :=
    List.isEmpty_iff.mp (List.all_eq_true.mp rules_have_no_premises rule member)
  simp only [applyRuleUsing, empty, premisesUsing]

/-- No sorted equation step exists: every generator needs an equation or a collection law. -/
theorem no_equation_step {s t : Pattern} :
    ¬ SortedEquationContextStep (engineBasePremises RelationEnv.empty) language [] stateSort s t := by
  intro placed
  cases placed with
  | inContext _ _ _ generator =>
      have notFree := notFree_of_sortedGenerator generator
      rw [language_equationFree] at notFree
      exact Bool.noConfusion notFree

/-- **Object equivalence is equality.** -/
theorem objectEquations_eq {u v : State}
    (related : (objectEquations (engineBasePremises RelationEnv.empty) language [] stateSort).r u v) :
    u = v := by
  induction related with
  | rel _ _ step => exact (no_equation_step step).elim
  | refl => rfl
  | symm _ _ _ same => exact same.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- A step of the sorted GSLT from a state lands on an executable reduct of it. -/
theorem reduct_of_objectStep {u v : State}
    (step : (objectGSLT (engineBasePremises RelationEnv.empty) language [] stateSort).Step u v) :
    v.1 ∈ rewriteAt (engineBasePremises RelationEnv.empty) language 1 u.1 := by
  obtain ⟨redex, contractum, before, sorted, after⟩ := step
  obtain rfl := objectEquations_eq before
  obtain rfl := objectEquations_eq after
  obtain ⟨fuel, stepAt⟩ := step_of_sortedStep sorted
  have listed := mem_rewriteAt_iff_stepAt.mpr stepAt
  cases fuel with
  | zero => simp [rewriteAt] at listed
  | succ fuel =>
      rw [rewriteAt_succ] at listed
      exact listed

/-! ## Positive: weakening, `p ⇒ (q ⇒ p)` -/

def weakening : Pattern := imp pAtom (imp qAtom pAtom)

def w0 : State := stateOf (start weakening) (by decide +kernel)
def w1 : State := stateOf (run (agenda (prove (assume pAtom emptyCtx) (imp qAtom pAtom)) agendaEnd))
  (by decide +kernel)
def w2 : State := stateOf (run (agenda (prove (assume qAtom (assume pAtom emptyCtx)) pAtom) agendaEnd))
  (by decide +kernel)
def w3 : State := stateOf (run (agenda (prove (assume pAtom emptyCtx) pAtom) agendaEnd)) (by decide +kernel)
def w4 : State := stateOf (run agendaEnd) (by decide +kernel)
def doneState : State := stateOf done (by decide +kernel)

/-- **Positive: weakening.** From `empty ⊢ p ⇒ (q ⇒ p)` the compiled run reaches `done`, by
`ImpIntro`, `ImpIntro`, `Skip` past `q`, `Hyp` on `p` and `Finish`. -/
theorem weakening_reaches_done : ∃ program, clausesOf language [] = .ok program ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
      (placeRow [] stateSort (start weakening)) (placeRow [] stateSort done) := by
  obtain ⟨program, computed, -, compiled⟩ := installed_at_state
  obtain ⟨-, reach, -⟩ := compiled nil_mem_collectionFreeContexts_empty
  refine ⟨program, computed, (reach w0 doneState).mpr ⟨doneState, ?_, Relation.EqvGen.refl _⟩⟩
  exact ((((Relation.ReflTransGen.single (objectStep_of_reduct (s := w0) (t := w1) (by decide +kernel))).tail
    (objectStep_of_reduct (s := w1) (t := w2) (by decide +kernel))).tail
    (objectStep_of_reduct (s := w2) (t := w3) (by decide +kernel))).tail
    (objectStep_of_reduct (s := w3) (t := w4) (by decide +kernel))).tail
    (objectStep_of_reduct (s := w4) (t := doneState) (by decide +kernel))

/-! ## Positive: one assumption for both conjuncts, `p ⇒ (p ∧ p)` -/

def shared : Pattern := imp pAtom (conj pAtom pAtom)

def s0 : State := stateOf (start shared) (by decide +kernel)
def s1 : State := stateOf (run (agenda (prove (assume pAtom emptyCtx) (conj pAtom pAtom)) agendaEnd))
  (by decide +kernel)
def s2 : State := stateOf (run (agenda (prove (assume pAtom emptyCtx) pAtom)
  (agenda (prove (assume pAtom emptyCtx) pAtom) agendaEnd))) (by decide +kernel)

/-- **Positive: shared scope.** From `empty ⊢ p ⇒ (p ∧ p)` the compiled run reaches `done`:
`AndSplit` gives both conjunct goals the context `p`, and `Hyp` closes each. -/
theorem shared_assumption_reaches_done : ∃ program, clausesOf language [] = .ok program ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
      (placeRow [] stateSort (start shared)) (placeRow [] stateSort done) := by
  obtain ⟨program, computed, -, compiled⟩ := installed_at_state
  obtain ⟨-, reach, -⟩ := compiled nil_mem_collectionFreeContexts_empty
  refine ⟨program, computed, (reach s0 doneState).mpr ⟨doneState, ?_, Relation.EqvGen.refl _⟩⟩
  exact ((((Relation.ReflTransGen.single (objectStep_of_reduct (s := s0) (t := s1) (by decide +kernel))).tail
    (objectStep_of_reduct (s := s1) (t := s2) (by decide +kernel))).tail
    (objectStep_of_reduct (s := s2) (t := w3) (by decide +kernel))).tail
    (objectStep_of_reduct (s := w3) (t := w4) (by decide +kernel))).tail
    (objectStep_of_reduct (s := w4) (t := doneState) (by decide +kernel))

/-! ## Negative: an assumption does not escape into a sibling, `(p ⇒ p) ∧ p` -/

def escape : Pattern := conj (imp pAtom pAtom) pAtom

/-- Every state the machine can reach from `empty ⊢ (p ⇒ p) ∧ p`. -/
def escapeReach : List Pattern :=
  [start escape,
   run (agenda (prove emptyCtx (imp pAtom pAtom)) (agenda (prove emptyCtx pAtom) agendaEnd)),
   run (agenda (prove (assume pAtom emptyCtx) pAtom) (agenda (prove emptyCtx pAtom) agendaEnd)),
   run (agenda (prove emptyCtx pAtom) agendaEnd),
   run (agenda (prove emptyCtx pAtom) (agenda (prove emptyCtx pAtom) agendaEnd))]

/-- The five states are closed under the executable reducts. -/
theorem escapeReach_closed :
    ∀ s ∈ escapeReach, ∀ t ∈ rewriteAt (engineBasePremises RelationEnv.empty) language 1 s, t ∈ escapeReach := by
  decide +kernel

/-- None of them is `done`. -/
theorem done_not_in_escapeReach : done ∉ escapeReach := by decide +kernel

def e0 : State := stateOf (start escape) (by decide +kernel)

/-- **Negative: the left conjunct's assumption is not the right conjunct's.** From
`empty ⊢ (p ⇒ p) ∧ p` the compiled run never reaches the row of `done`. -/
theorem escape_never_done : ∃ program, clausesOf language [] = .ok program ∧
    ¬ Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty language) program moves)
      (placeRow [] stateSort (start escape)) (placeRow [] stateSort done) := by
  obtain ⟨program, computed, -, compiled⟩ := installed_at_state
  obtain ⟨-, reach, -⟩ := compiled nil_mem_collectionFreeContexts_empty
  refine ⟨program, computed, fun reached => ?_⟩
  obtain ⟨u, path, related⟩ := (reach e0 doneState).mp reached
  have stays : ∀ v : State,
      Relation.ReflTransGen (objectGSLT (engineBasePremises RelationEnv.empty) language [] stateSort).Step e0 v →
        v.1 ∈ escapeReach := by
    intro v path
    induction path with
    | refl => exact List.mem_cons_self
    | tail _ step inside => exact escapeReach_closed _ inside _ (reduct_of_objectStep step)
  have landed := stays u path
  rw [objectEquations_eq related] at landed
  exact done_not_in_escapeReach landed

end Mettapedia.Logic.TierZero.LocalAssumptionHosting
