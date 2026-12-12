module

public import Mettapedia.GSLT.Compilation.EvaluationWireInstallation
public import Mettapedia.GSLT.Compilation.EvaluationSourcePortTyping
public import Mettapedia.GSLT.Compilation.EvaluationPreparedMust

@[expose] public section

/-! # Public queries on live stored equation occurrences

For a source-admitted ordinary guest, install one occurrence per
directional equation and one data occurrence for its input. The public
compiled program and the stored-rule evaluator can return exactly the
same values. Universal evaluation at the current data occurrence compares
all authorized branches. -/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open Control.AuthoredEvaluation (Machine SourceStep deriveModule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph (World)
open EvaluationMachineLowering (load value)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows always_prepares source_value_iff)
open EvaluationMachineLowering.SortedExecution (Prepared prepare? guestChecks)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open EvaluationStoredEquation (Snapshot)
open InevitableObservation (Inevitable)

variable {O : Type} [DecidableEq O] (m : Machine) (env : RelationEnv) (snap : Snapshot O m.language) (o : O)

def seesWhere (o : O) (P : Pattern → Prop) (w : World O) := ∃ x, w.sees o = some (wire x) ∧ P x

theorem registered_must (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (apart : ∀ i, snap.occurrence i ≠ o) {w : World O} (held : Holds snap w)
    {s : Pattern} (read : w.sees o = some (wire s)) (P : Pattern → Prop) :
    Inevitable (Committed m snap o) (seesWhere o P) w ↔ Inevitable (SourceStep env m.language m.spec) P s := by
  let rel := fun (t : World O) (x : Pattern) => Holds snap t ∧ t.sees o = some (wire x)
  have visible (t : World O) (x : Pattern) (h : rel t x) : seesWhere o P t ↔ P x := by
    refine ⟨?_,fun yes => ⟨x,h.2,yes⟩⟩
    rintro ⟨v,other,yes⟩
    exact wire_injective (Option.some.inj (other.symm.trans h.2)) ▸ yes
  have forth {t u x} (before : rel t x) (edge : Committed m snap o t u) :
      ∃ y, SourceStep env m.language m.spec x y ∧ rel u y :=
    commit_readback m env snap o ordinary fo before.1 apart before.2 edge
  have back {t x y} (before : rel t x) (edge : SourceStep env m.language m.spec x y) :
      ∃ u, Committed m snap o t u ∧ rel u y :=
    commit_realizes m env snap o ordinary fo before.1 apart before.2 edge
  constructor
  · intro yes
    exact Control.AuthoredEvaluation.Must.carry (rel := rel) (fun t x h => (visible t x h).mp)
      (fun _ _ h _ edge => forth h edge) (fun _ _ h _ edge => back h edge) yes s ⟨held,read⟩
  · intro yes
    exact Control.AuthoredEvaluation.Must.carry (rel := fun x t => rel t x) (fun x t h => (visible t x h).mpr)
      (fun _ _ h _ edge => back h edge) (fun _ _ h _ edge => forth h edge) yes w ⟨held,read⟩

/-- Only the original source checks, declaration order and source typing
are parameters. Both the actual public preparer result and the world of
live declarations are supplied by the theorem. -/
theorem installed_queries {lib : ModuleProgram.Library} {src : Module} {text sort : String}
    {policy : ApplicationPolicy} {m : Machine} {guest : ModuleProgram.Entry} (supply : List String)
    (derived : deriveModule lib src text policy = .ok m) (read : ModuleProgram.read lib src policy = .ok guest)
    (admission : guestChecks m guest supply = true) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (decl : sort ∈ m.language.typeNames) :
    ∃ (p : Prepared lib src text sort supply policy), prepare? lib src text sort supply policy = some p ∧ p.machine = m ∧
      ∀ s, OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) s →
        ∃ w, Holds (directory m) w ∧ w.sees m.language.rewrites.length = some (wire s) ∧
          ∀ v, OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) v →
            let ask := p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort s) (value p.out.code.layout sort v)
            let publishes := (∃ after, Relation.ReflTransGen (Committed m (directory m) m.language.rewrites.length) w after ∧
              after.sees m.language.rewrites.length = some (wire v)) ∧ m.spec.declaration.isValue v = true
            ((∃ depth fuel, ask fuel depth = .yes) ↔ publishes) ∧ (∀ fuel depth, ask fuel depth = .no → ¬publishes) := by
  obtain ⟨p⟩ := always_prepares supply derived read admission ordinary fo decl
  have same := Except.ok.inj (p.derived.symm.trans derived)
  subst m
  refine ⟨p,p.prepare?_self,rfl,?_⟩
  intro s typed
  obtain ⟨w,held,data⟩ := load_program p.machine s
  refine ⟨w,held,data,?_⟩
  intro v target
  have apart (i : Fin p.machine.language.rewrites.length) :
      (directory p.machine).occurrence i ≠ p.machine.language.rewrites.length := Nat.ne_of_lt i.isLt
  have eq := registered_runs p.machine RelationEnv.empty (directory p.machine) _ ordinary fo held apart data v
  simpa only [eq] using source_value_iff p ordinary decl typed target

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.EquationRules (placeRow moves)
open Uniform.DemandTransformation (current)
open LanguageDef.WellSorted (checkOpenPatternWellSorted_sound)

/-- Arbitrary predicates of a published value agree on the installed
equation store and on all maximal visible commitments of the emitted
Transform program. Only the original input needs a sort derivation. -/
theorem stored_must_commits {lib src text sort supply pol} (p : Prepared lib src text sort supply pol)
    (ordinary : OrdinarySource p.machine.language) (fo : FirstOrderRows p.machine.language) (decl : sort ∈ p.machine.language.typeNames)
    (snap : Snapshot O p.machine.language) (o : O) (w : World O) (held : Holds snap w) (apart : ∀ i, snap.occurrence i ≠ o)
    (s : Pattern) (typed : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) s)
    (read : w.sees o = some (wire s)) (P : Pattern → Prop) {I : Type} [DecidableEq I] [Infinite I] (seed : SState I)
    (reads : ReadsBag seed {current (placeRow [] (.base p.out.code.sort) (load p.out.code.layout sort s))}) :
    Inevitable (Committed p.machine snap o) (seesWhere o (fun v => p.machine.spec.declaration.isValue v = true ∧ P v)) w ↔
      ∀ word, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations RelationEnv.empty p.out.entry.language.eraseBinderMetadata)
          p.out.target.clauses moves seed (placeRow [] (.base p.out.code.sort) (load p.out.code.layout sort s)) word →
        EvaluationCommitMust.Hits (fun row => ∃ v, row = placeRow [] (.base p.out.code.sort) (value p.out.code.layout sort v) ∧ P v) word := by
  have invocation := EvaluationMachineLowering.SourceInventory.accepts_of_source_objects p ordinary decl typed typed
  have input := checkOpenPatternWellSorted_sound ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp invocation).1).2)
  have provider : p.out.Provider RelationEnv.empty := by
    refine fun _ => ⟨?_,Uniform.EquationRules.Controls.empty_dataRows _⟩
    intro rel req rows tys signature member
    cases member
  have rows : p.guest.SortedRows RelationEnv.empty := by
    intro rel req row types signature member
    cases member
  let sys := EvaluationMachineLowering.SortedExecution.realization p.read p.same p.sorted p.rows RelationEnv.empty RelationEnv.empty rows
  have live : sys.Invariant (EvaluationMachineLowering.StrictExecution.initial p.machine s) := ⟨trivial,typed⟩
  exact (registered_must p.machine RelationEnv.empty snap o ordinary fo apart held read _).trans
    (sys.must_committed p.out P s live provider p.free [] (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty)
      input seed reads).symm

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
