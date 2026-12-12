module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationReflection
public import Mettapedia.GSLT.Compilation.EvaluationSourcePortTyping

/-! # Public value observations via finite addressed equation publications -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax
open EvaluationMachineLowering
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows source_value_iff)
open LanguageDef.WellSorted
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Store)
open EvaluationMetagraphValues (tree)

/-- Finite publications to a single data root compute the public compiler's
value observation, with the fixed declarations available at each commit.
A conclusive negative excludes every such run to a value. -/
theorem public_value_iff {O : Type} [DecidableEq O] {lib src text sort supply pol}
    (p : SortedExecution.Prepared lib src text sort supply pol) (ordinary : OrdinarySource p.machine.language)
    (fo : FirstOrderRows p.machine.language) (decl : sort ∈ p.machine.language.typeNames)
    (snap : Snapshot O p.machine.language) (st : Store O) (subject : O) {start goal : Pattern}
    (first : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) start)
    (last : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) goal)
    (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree start)
    (apart : ∀ i, snap.occurrence i ≠ subject) :
    let observable := (∃ out, Relation.ReflTransGen (Publishes p.machine snap subject) (start,st) (goal,out)) ∧ p.machine.spec.declaration.isValue goal = true
    let ask := p.out.target.reach Engine.RelationEnv.empty [] (load p.out.code.layout sort start) (value p.out.code.layout sort goal)
    ((∃ depth fuel, ask fuel depth = .yes) ↔ observable) ∧ (∀ fuel depth, ask fuel depth = .no → ¬ observable) := by
  have law := source_value_iff p ordinary decl first last
  have agree := finite_runs p.machine snap subject ordinary fo Engine.RelationEnv.empty (t := goal) held live input apart
  simpa only [←agree] using law

#print axioms public_value_iff
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
