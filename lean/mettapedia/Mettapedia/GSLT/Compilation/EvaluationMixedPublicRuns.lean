module

public import Mettapedia.GSLT.Compilation.EvaluationMixedRuns
public import Mettapedia.GSLT.Compilation.EvaluationMixedPublicExecution
public import Mettapedia.GSLT.Compilation.EvaluationStrictQueries

/-! # Guest answers through the directional public evaluator

A single finite test reads the authored source and strategy. Its qualifying
outputs are the actual public programs. Their bounded reach observers can
be interpreted directly against evaluation in the guest language.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine SourceStep deriveModule)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open BindingExecution (Object)
open StrictExecution (initial)

def authoredRunCheck (lib : ModuleProgram.Library) (src : Module) (text : String)
    (policy : ApplicationPolicy := .nominal) :=
  (deriveModule lib src text policy).toOption.any fun m =>
    mixedForwardCheck m.language m.spec && mixedRunCheck m.language m.spec

/-- Agreement of authored values after both backend selection and public
installation. Every well-sorted source input is admitted as a query. -/
theorem TermOutput.source_values {m : Machine} {supply : List String} {out : DerivedEvaluator.Output}
    (result : TermOutput m supply out) (checks : mixedRunCheck m.language m.spec = true)
    {root : String} (decl : root ∈ m.language.typeNames) (src dst : Engine.RelationEnv)
    {s : Pattern} (well : Object m.language root s) (v : Pattern) :
    let a := out.load (termInput result.term root s)
    let b := value out.code.layout root v
    let answer := Relation.ReflTransGen (SourceStep src m.language m.spec) s v ∧ m.spec.declaration.isValue v = true
    ((∃ depth fuel, out.target.reach dst [] a b fuel depth = .yes) ↔ answer) ∧
    (∀ fuel depth, out.target.reach dst [] a b fuel depth = .no → ¬answer) := by
  dsimp only
  rw [load_termInput]
  have source := (mixedSourceCheck_iff ..).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1
  obtain ⟨ports,_⟩ := mixed_port_types source result.emitted out.read decl well well
  have layout := Administration.emitted_rows_for (show emitFor m.language m.spec false = .ok out.code from result.emitted)
  have incoming : Object out.entry.language.eraseBinderMetadata out.code.sort (load out.code.layout root s) := by
    simpa only [layout.1,layout.2.1] using ports
  have query := Uniform.DeclaredRewriteRules.reach_exact result.compiled.1 dst [] (t := value out.code.layout root v) incoming
  let sys := mixed_realization checks result.emitted out.read decl src dst
  have law := sys.value_iff (show sys.Invariant (initial m s) from ⟨trivial,well⟩) v
  rw [←layout.1] at law
  exact ⟨query.1.trans law, fun f d no yes => query.2 f d no (law.mpr yes)⟩

/-- The gate quantifies over complete authored inputs. Its observer sees
guest evaluation, with zero dependence on the evaluator of the host dialect. -/
theorem authored_source_values {lib : ModuleProgram.Library} {src : Module} {text : String} {policy : ApplicationPolicy}
    (check : authoredRunCheck lib src text policy = true) (supply : List String) (interface : AuthoredDispatchMachine.Interface) :
    ∃ (m : Machine) (out : DerivedEvaluator.Output) (result : TermOutput m supply out),
      deriveModule lib src text policy = .ok m ∧ DerivedEvaluator.compile lib src text supply interface policy = .ok out ∧
      ∀ root ∈ m.language.typeNames, ∀ (guest host : Engine.RelationEnv) (s v : Pattern), Object m.language root s →
        let a := out.load (termInput result.term root s)
        let b := value out.code.layout root v
        let hit := Relation.ReflTransGen (SourceStep guest m.language m.spec) s v ∧ m.spec.declaration.isValue v = true
        ((∃ d f, out.target.reach host [] a b f d = .yes) ↔ hit) ∧
          (∀ f d, out.target.reach host [] a b f d = .no → ¬hit) := by
  cases h : deriveModule lib src text policy with
  | error msg => simp [authoredRunCheck,h,Except.toOption] at check
  | ok m =>
    obtain ⟨forward,run⟩ := (by simpa [authoredRunCheck,h,Except.toOption] using check :
      mixedForwardCheck m.language m.spec = true ∧ mixedRunCheck m.language m.spec = true)
    obtain ⟨out,compiled,result⟩ := authored_forward_output h forward supply interface
    exact ⟨m,out,result,rfl,compiled,fun _ decl g t _ v good => result.source_values run decl g t good v⟩

/-- Schematic-step corollary of `mixed_forward_reach` when `mixedRunCheck` also
certifies `linearInstructions`: `deployed_steps` equates `Fixed.Step` with
schematic `ReferenceStep.Step` on the read evaluator. -/
theorem mixed_forward_reach_schematic {m : Machine}
    (forward : mixedForwardCheck m.language m.spec = true)
    (checks : mixedRunCheck m.language m.spec = true) (supply : List String) :
    let ty := TypeExpr.base (layout m.language).state
    ∃ c e installed, emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok e ∧
      DerivedEvaluator.install e ty supply = .ok installed ∧ installed.backend = .forwardDeclarations ∧
      Uniform.DeclaredRewriteRules.compileAt? e ty = some installed.target ∧
      ∀ (env : Engine.RelationEnv) (Γ : List TypeExpr) (free : LanguageDef.WellSorted.FreeTypeContext) (s t : Pattern),
        LanguageDef.WellSorted.OpenPatternWellSorted e.language.eraseBinderMetadata free Γ ty s →
        (((∃ depth fuel, installed.target.reach env Γ s t fuel depth = .yes) ↔
            Relation.ReflTransGen (ReferenceStep.Step env e.language.eraseBinderMetadata) s t) ∧
          ∀ fuel depth, installed.target.reach env Γ s t fuel depth = .no →
            ¬Relation.ReflTransGen (ReferenceStep.Step env e.language.eraseBinderMetadata) s t) := by
  obtain ⟨c,e,installed,em,read,sel,back,compiled,exact⟩ := mixed_forward_reach forward supply
  refine ⟨c,e,installed,em,read,sel,back,compiled,fun env Γ free s t typed => ?_⟩
  rw [← deployed_steps checks em read env]
  exact exact env Γ free s t typed

/-- Schematic-step corollary of `TermOutput.value_query` when `mixedRunCheck`
certifies `linearInstructions` on the emitted evaluator. -/
theorem TermOutput.value_query_schematic {m : Machine} {supply : List String} {out : DerivedEvaluator.Output}
    (result : TermOutput m supply out) (checks : mixedRunCheck m.language m.spec = true)
    (env : Engine.RelationEnv) {free : LanguageDef.WellSorted.FreeTypeContext} {Γ : List TypeExpr} {sort : String}
    (decl : sort ∈ m.language.typeNames) {s t : Pattern}
    (start : LanguageDef.WellSorted.OpenPatternWellSorted m.language free Γ (.base sort) s)
    (goal : LanguageDef.WellSorted.OpenPatternWellSorted m.language free Γ (.base sort) t) :
    let a := out.load (termInput result.term sort s)
    let b := value out.code.layout sort t
    let l := out.entry.language.eraseBinderMetadata
    LanguageDef.WellSorted.OpenPatternWellSorted l free Γ (.base out.code.sort) a ∧
      LanguageDef.WellSorted.OpenPatternWellSorted l free Γ (.base out.code.sort) b ∧
      (((∃ depth fuel, out.target.reach env Γ a b fuel depth = .yes) ↔
          Relation.ReflTransGen (ReferenceStep.Step env l) a b) ∧
        ∀ fuel depth, out.target.reach env Γ a b fuel depth = .no →
          ¬Relation.ReflTransGen (ReferenceStep.Step env l) a b) := by
  dsimp only
  rw [← deployed_steps checks result.emitted out.read env]
  exact result.value_query (run_source checks) env decl start goal

#print axioms authored_source_values
#print axioms mixed_forward_reach_schematic
#print axioms TermOutput.value_query_schematic
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
