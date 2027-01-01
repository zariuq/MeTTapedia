module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
public import Mettapedia.GSLT.Compilation.Correctness.FilteredExecution
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
meta import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch

/-!
# Two observations of an unknown pair of functions

Evaluating two functions at zero need not determine their values at
one and two. The two actual equation instances can be joined using
symmetry even when direct matching in reverse finds no assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.Preimages

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness
open ScopedEquationExecution (Orientation orientedRule applyEquationAt)
open EquationClosure (Instance)

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/TwoProbes.module"
end

variable {l : LanguageDef.Source} {env : Engine.RelationEnv} {s z x y : Pattern} {w : Witness}

/-- Use a real occurrence of a declared equation, with its binding
declaration interpreted at the selected orientation. -/
def observation (l : LanguageDef.Source) (x y : Pattern) : Bool :=
  l.equations.any fun e => !readsRaw e && [Orientation.forward,.reverse].any fun dir =>
    (applyEquationAt l 0 e dir x).contains y

theorem observed (env : Engine.RelationEnv) (ok : observation l x y) : (equivalentSetoid env l).r x y := by
  obtain ⟨e,member,applied⟩ := List.any_eq_true.mp ok
  obtain ⟨declared,seen⟩ := Bool.and_eq_true_iff.mp applied
  obtain ⟨dir,_,produced⟩ := List.any_eq_true.mp seen
  obtain ⟨empty,scope,target,b,a,given,admitted,hit,out⟩ :=
    (ScopedEquationExecution.mem_applyEquationAt_iff ..).mp (List.contains_iff_mem.mp produced)
  refine ⟨1,.rel _ _ (.apply .hole (.inr ⟨e,member,dir,0,?_⟩))⟩
  have fixed := EquationClosure.needsAssignment_static given admitted
  simp only [Bool.not_eq_true',ReferenceStep.readsRaw] at declared
  simp only [Instance,declared,fixed,↓reduceIte,
    ScopedEquationExecution.orientedRule_premises,empty,List.isEmpty_nil]
  exact ⟨b,given,admitted,scope,target,a,(EquationClosure.captured_inclusion ..).subset hit,a,rfl,out⟩

/-- Two forward observations of one proposed term, then exactly one
directed step. No inverse of the directed step is used. -/
def accepts (env : Engine.RelationEnv) (l : LanguageDef.Source) (start candidate redex : Pattern) (proof : Witness)
    (target : Pattern) : Bool :=
  observation l candidate start && observation l candidate redex &&
    checkStep env l redex proof == some target

theorem accepted (ok : accepts env l s x z w y) (order : Nat → Bool) :
    let program := ScopedContexts.compile env l
    ConditionalExecution.conversion program s z ∧
    ScopedContexts.fires .presentation order program z w y := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  have E := (equivalentSetoid env l).iseqv
  exact ⟨(ConditionalExecution.conversion_iff ..).mpr
          (E.trans (E.symm (observed env ok.1.1)) (observed env ok.1.2)),
    (ScopedContexts.fires_iff ..).mpr ((checkStep_eq_some_iff ..).mp ok.2)⟩

theorem reached (ok : accepts env l s x z w y) (mode : ScopedContexts.Reading) :
    (ScopedContexts.source env l mode).Step s y := by
  obtain ⟨before,fire⟩ := accepted ok (fun _ => true)
  have raw := (ScopedContexts.fires_iff ..).mp fire
  refine ⟨z,y,(ConditionalExecution.conversion_iff ..).mp before,⟨w,?_⟩,
    (equivalentSetoid env l).iseqv.refl _⟩
  cases mode with
  | presentation => exact raw
  | equational => exact stepValid_equational_of_presentation _ w raw

theorem discovered (ok : accepts env l s x z w y) (mode : ScopedContexts.Reading)
    (hints : List Pattern) :
    ∃ k, ∀ n ≥ k, y ∈ ConditionalSearch.steps hints env l mode n s :=
  (ConditionalSearch.steps_exact hints env l mode s).complete y (reached ok mode)

#print axioms accepted
#print axioms discovered
def atom (s : String) := Pattern.apply s []
def input := Pattern.apply "Join" [atom "Zero",atom "Zero"]
def probe (b : Bool) :=
  Pattern.apply "Probe" [atom "One",atom (if b then "Two" else "Zero")]
def before (b : Bool) := Pattern.apply "Both"
  [.lambda (some "a") (.bvar 0), .lambda (some "b") (if b then .bvar 0 else atom "Zero")]
def outcome (b : Bool) := atom (if b then "Done1" else "Done2")
def proof (b : Bool) := Witness.rule (if b then 0 else 1) [] []

/-- Both replies occur in the same finite prefix for every list of hints. -/
theorem together (yes : accepts env l input (before true) (probe true) (proof true) (outcome true))
    (no : accepts env l input (before false) (probe false) (proof false) (outcome false))
    (mode : ScopedContexts.Reading) (hints : List Pattern) :
    ∃ k, ∀ n ≥ k, ∀ b, outcome b ∈ ConditionalSearch.steps hints env l mode n input := by
  obtain ⟨i,a⟩ := discovered yes mode hints
  obtain ⟨j,b⟩ := discovered no mode hints
  refine ⟨max i j,fun n le tag => ?_⟩
  cases tag
  · exact b n ((le_max_right ..).trans le)
  · exact a n ((le_max_left ..).trans le)

/-- A well-formed proposal can have the correct first image and still
fail at its second use. Inspect the actual declarations in the file. -/
def controls (l : LanguageDef.Source) : Bool := Id.run do
  let some e := l.equations[0]? | return false
  let reversed := orientedRule e .reverse
  let some spec := reversed.bindings | return false
  let wrong := Pattern.apply "Both"
    [.lambda (some "a") (atom "Zero"),.lambda (some "b") (.bvar 0)]
  return l.validate.isEmpty &&
    (EquationClosure.captures .schematic reversed spec 0 input).isEmpty &&
    observation l wrong input && !observation l wrong (probe true)

def trials (env : Engine.RelationEnv) (l : LanguageDef.Source) : Bool :=
  controls l && [true,false].all fun b =>
    accepts env l input (before b) (probe b) (proof b) (outcome b) &&
    !accepts env l input (before b) (probe b) (proof (!b)) (outcome (!b))

theorem issued (ok : trials env l) (b : Bool) :
    accepts env l input (before b) (probe b) (proof b) (outcome b) :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b
    (by cases b <;> simp))).1

#guard TwoProbes.language.toOption.any (trials .empty)
#print axioms together
open _root_.CategoryTheory
open Mettapedia.GSLT.IndexedOperational.OperationalColimits

/-- A map can merge the two endpoints, even when both computations
remain available. Separation at the limit is exactly separation on
every common route out of this stage. -/
theorem grow {J : Type} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : FilteredExecution.Diagram J) (i : J)
    (ok : trials (D.stage i).provider (D.stage i).language) :
    (∀ b, (theory D.system).MultiStep (D.atStage i input) (D.atStage i (outcome b))) ∧
    (¬ (theory D.system).Equiv (D.atStage i (outcome true)) (D.atStage i (outcome false)) ↔
      ∀ j (f : i ⟶ j), ¬ (D.stage j).source.Equiv
        ((D.arrow f).mapTerm (outcome true)) ((D.arrow f).mapTerm (outcome false))) := by
  constructor
  · intro b
    apply (D.finite_stage (fun _ _ => true) ..).mpr
    exact ⟨i,input,outcome b,rfl,rfl,((D.stage i).run_iff ..).mpr
      (Mettapedia.GSLT.GSLT.closure_step_of_step (reached (issued ok b) (D.stage i).reading))⟩
  · have eq := (equivalent_iff_has_stage_equation D.system (left := D.atStage i (outcome true))
      (right := D.atStage i (outcome false))).trans (stage_relation_same_route_iff D.system
        (fun j => (D.system.obj j).theory.Equiv)
        (fun {_ _} f {_ _} h => (D.system.map f).mapEquiv h) (i := i) (outcome true) (outcome false))
    exact eq.not.trans (by simp only [not_exists]; rfl)

#print axioms grow

end Mettapedia.Validation.GSLT.Preimages
