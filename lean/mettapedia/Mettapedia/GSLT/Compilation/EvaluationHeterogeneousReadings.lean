module

public import Mettapedia.GSLT.Compilation.EvaluationHeterogeneousFamily
import all Mettapedia.GSLT.Compilation.EvaluationHeterogeneousFamily
public meta import Mettapedia.GSLT.Compilation.EvaluationHeterogeneousFamily
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Equality
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Equality
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
@[expose] public section

/-! # Staged certificates for generated heterogeneous gate modules -/
set_option autoImplicit false
set_option maxRecDepth 16384
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.HeterogeneousChoice
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource (Module withEntry)
open scoped LanguageDef.ModuleSource.ComputedViews

def literal : Fields → Demand → Module
  | .testFirst,.test => module_data_view% ((generated .testFirst .test).module_)
  | .testFirst,.resultThenTest => module_data_view% ((generated .testFirst .resultThenTest).module_)
  | .resultFirst,.test => module_data_view% ((generated .resultFirst .test).module_)
  | .resultFirst,.resultThenTest => module_data_view% ((generated .resultFirst .resultThenTest).module_)

set_option maxHeartbeats 800000 in
private theorem literal_cert (o : Fields) (d : Demand) : (generated o d).module_ = literal o d := by
  cases o <;> cases d <;> decide_cbv

def represented : Fields → Demand → LanguageDef.Source
  | .testFirst,.test => module_language_view% ((withEntry [] (literal .testFirst .test) LanguageDef.ModuleSource.CheckedViews.rows).toOption)
  | .testFirst,.resultThenTest => module_language_view% ((withEntry [] (literal .testFirst .resultThenTest) LanguageDef.ModuleSource.CheckedViews.rows).toOption)
  | .resultFirst,.test => module_language_view% ((withEntry [] (literal .resultFirst .test) LanguageDef.ModuleSource.CheckedViews.rows).toOption)
  | .resultFirst,.resultThenTest => module_language_view% ((withEntry [] (literal .resultFirst .resultThenTest) LanguageDef.ModuleSource.CheckedViews.rows).toOption)

set_option maxHeartbeats 1100000 in
private theorem represented_cert (o : Fields) (d : Demand) :
    (withEntry [] (literal o d) LanguageDef.ModuleSource.CheckedViews.rows).toOption = some (represented o d) := by
  cases o <;> cases d <;> decide_cbv

def target : Fields → Demand → LanguageDef.Source
  | .testFirst,.test => module_language_view% ((LanguageDef.ModuleSource.CheckedViews.readOutput (represented .testFirst .test)).map Prod.fst)
  | .testFirst,.resultThenTest => module_language_view% ((LanguageDef.ModuleSource.CheckedViews.readOutput (represented .testFirst .resultThenTest)).map Prod.fst)
  | .resultFirst,.test => module_language_view% ((LanguageDef.ModuleSource.CheckedViews.readOutput (represented .resultFirst .test)).map Prod.fst)
  | .resultFirst,.resultThenTest => module_language_view% ((LanguageDef.ModuleSource.CheckedViews.readOutput (represented .resultFirst .resultThenTest)).map Prod.fst)

set_option maxHeartbeats 1400000 in
private theorem sorted_cert (o : Fields) (d : Demand) :
    LanguageDef.ModuleSource.CheckedViews.readOutput (represented o d) = some (target o d,[]) := by
  cases o <;> cases d <;> decide_cbv

theorem target_read (o : Fields) (d : Demand) : readings (generated o d).module_ = some (target o d,[]) := by
  rw [literal_cert,readings_staged,represented_cert,Option.bind_some,sorted_cert]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.HeterogeneousChoice

end
