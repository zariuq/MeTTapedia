module

public import Mettapedia.GSLT.Compilation.DerivedEvaluator
public import Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteReachability

/-! # Exact reach queries on the selected emitted program

The uniform backend observes sorted reachability modulo equations. The
directional backend observes finite forward reference paths, allowing genuine
binder permutations. Both give a finite positive witness for every reachable
endpoint and require a completed search to exclude an endpoint.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DerivedEvaluator
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open LanguageDef.WellSorted (FreeTypeContext)

def Output.Reaches (out : Output) (env : RelationEnv) (bound : List TypeExpr)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound (.base out.code.sort)) : Prop :=
  match out.installed.backend with
  | .uniform => CompiledObjectRunner.ObjectReaches env _ bound _ s t
  | .forwardDeclarations => Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata) s.val t.val

/-- Only the uniform backend requires well-sorted external rows and data replies
to data queries. The premise-free directional reading works in any relation environment. -/
def Output.Provider (out : Output) (env : RelationEnv) : Prop :=
  out.installed.backend = .uniform →
    out.entry.SortedRows env ∧ Uniform.QueryPremises.DataRows env out.entry.language

theorem reach_exact (out : Output) (env : RelationEnv) (provider : out.Provider env)
    (bound : List TypeExpr) (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound (.base out.code.sort)) :
    ((∃ depth fuel, out.target.reach env bound s.val t.val fuel depth = .yes) ↔ out.Reaches env bound s t) ∧
    (∀ fuel depth, out.target.reach env bound s.val t.val fuel depth = .no → ¬ out.Reaches env bound s t) := by
  have original := compiled_target out
  cases b : out.installed.backend
  case uniform =>
    have standard : ModuleProgram.compileAt [] out.code.module_ (.base out.code.sort) out.names = .ok out.target := by
      simpa only [ModuleProgram.compileAt,out.read,b,Certifies] using original
    have read := ((ModuleProgram.compileAt_iff ..).mp standard).1
    have same := Except.ok.inj (read.symm.trans out.read)
    have prov := provider b
    generalize he : out.target = target at standard same ⊢
    obtain ⟨entry,clauses⟩ := target
    dsimp only at same
    subst entry
    simpa [Output.Reaches,b] using ModuleProgram.reach_exact standard env prov.1 prov.2 bound (legal b) s t
  case forwardDeclarations =>
    have directional : Uniform.DeclaredRewriteRules.compileAt? out.entry (.base out.code.sort) = some out.target := by
      simpa only [b,Certifies] using original
    simpa only [Output.Reaches,b] using Uniform.DeclaredRewriteRules.reach_exact directional env bound s.property

/-- One computable search schedule covers either installed backend. An
observer can increase its two bounds together without knowing a witness
depth or the amount of work required by any individual contraction. -/
theorem reach_diagonal (out : Output) (env : RelationEnv) (provider : out.Provider env)
    (bound : List TypeExpr) (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound (.base out.code.sort)) :
    out.Reaches env bound s t ↔ ∃ k, ∀ n ≥ k, out.target.reach env bound s.val t.val n n = .yes := by
  have exact_ := (reach_exact out env provider bound legal s t).1
  constructor
  · intro path
    obtain ⟨_,_,seen⟩ := exact_.mpr path
    exact CompiledObjectRunner.found_on_diagonal _ _ _ out.moded _ _ seen
  · rintro ⟨k,found⟩
    exact exact_.mp ⟨k,k,found k le_rfl⟩

end Mettapedia.GSLT.Compilation.DerivedEvaluator
