module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralValueRuns
public import Mettapedia.GSLT.Compilation.EquationFreeModuleReach

/-! # Public Transform reachability for an already-valued input -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationMachineLowering (load value)
open Control.StructuralValues (recognizes recognizes_iff)
open LanguageDef.WellSorted (FreeTypeContext checkOpenPatternWellSorted checkOpenPatternWellSorted_sound)
open LanguageDef.SortedRewriting (nil_mem_collectionFreeContexts_empty)

def valueQuery (p : Program) (code : EvaluationMachineLowering.Code) (out : ModuleProgram.Output (.base code.sort))
    (sort : String) (start goal : Pattern) : Bool :=
  let target := out.entry.language.eraseBinderMetadata
  let typed := checkOpenPatternWellSorted target FreeTypeContext.empty [] (.base code.sort)
  check p code.layout target sort && target.isEquationFree &&
    checkOpenPatternWellSorted p.language FreeTypeContext.empty [] (.base sort) start &&
    recognizes (V := Control.TermView.ofPattern) p.code.fields start &&
    typed (load code.layout sort start) && typed (value code.layout sort goal)

/-- The positive answer of the public Transform runner is complete at a
sufficient budget. A completed negative certifies that the proposed answer
differs from the original value. The operational checks read the emitted table. -/
theorem value_query_exact {lib : ModuleProgram.Library} {d : LanguageDef.ModuleSource.Document} {key : String}
    {supply : List String} {theory : Option String} {policy : LanguageDef.ModuleSource.ApplicationPolicy}
    {code : EvaluationMachineLowering.Code} {out : ModuleProgram.Output (.base code.sort)}
    (compiled : lowerLocal lib d key supply theory policy = .ok ⟨code,out⟩) (p : Program)
    (selected : compileLocal lib d key theory policy = .ok p) {sort : String} {start goal : Pattern}
    (ok : valueQuery p code out sort start goal = true) (env : Engine.RelationEnv)
    (rows : out.entry.SortedRows env) (data : Uniform.QueryPremises.DataRows env out.entry.language) :
    ((∃ depth fuel, out.reach env [] (load code.layout sort start) (value code.layout sort goal) fuel depth = .yes) ↔
      goal = start) ∧ (∀ fuel depth, out.reach env [] (load code.layout sort start) (value code.layout sort goal) fuel depth = .no →
        goal ≠ start) ∧ emit p = .ok code := by
  obtain ⟨⟨p',loaded,em⟩,target⟩ := lowerLocal_iff.mp compiled
  obtain rfl := Except.ok.inj (loaded.symm.trans selected)
  simp only [valueQuery,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨passed,free⟩,typed⟩,val⟩,input⟩,output⟩ := ok
  have object := checkOpenPatternWellSorted_sound typed
  have source := published_iff_fixed env passed (recognizes_iff .. |>.mp val) object.1 object.2.1 goal
  have reach := ModuleProgram.equationFree_reach_exact target free env rows data [] nil_mem_collectionFreeContexts_empty
    ⟨_,checkOpenPatternWellSorted_sound input⟩ ⟨_,checkOpenPatternWellSorted_sound output⟩
  exact ⟨reach.1.trans source,fun f n no eq => reach.2 f n no (source.mpr eq),em⟩

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
