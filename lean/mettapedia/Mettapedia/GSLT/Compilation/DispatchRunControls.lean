module

public import Mettapedia.GSLT.Compilation.DispatchRunRefinement
public meta import Mettapedia.GSLT.Compilation.DispatchRunRefinement
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.Dynamics.GuardedResolution
public meta import Mettapedia.GSLT.Dynamics.GuardedResolution
public import Mettapedia.GSLT.Control.DispatchMachine
public meta import Mettapedia.GSLT.Control.DispatchMachine

/-! # Dispatch certification on writes, suspension and competing guard replies -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchRunRefinement.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open GuardedResolution.DispatchMachine (Mode)
open AuthoredDispatchMachine (Interface modeName)
open DispatchSourceResolution (Result Resolves)
open scoped LanguageDef.ModuleSource.Commands LanguageDef.ModuleSource.ComputedViews
#module_file "../../../../../metta/gslt/examples/evaluation/EffectfulDispatch.module"

def node (s : String) : Pattern := .apply s []
def clean := node "Clean"
def written := node "Written"
def arms := ["Draft","Offer"]

def expected : Mode → Result
  | .immediate => (.commit "Offer" (node "ReadWritten"),written)
  | .preview => (.commit "Offer" (node "ReadClean"),clean)
  | .speculative => (.commit "Offer" (node "ReadClean"),written)

def sourceLanguage : LanguageDef.Source := module_language_view% EffectfulDispatch.language.toOption
def source (mode : Mode) : DispatchSourceResolution.Source := ⟨sourceLanguage,RelationEnv.empty,{},mode⟩

private theorem actual_plan (mode : Mode) :
    ((DispatchSourceResolution.plan (source mode) 1 4 arms 0 clean).map (·.result)) = some (expected mode) := by
  cases mode <;> decide_cbv

/-- This classification follows solely from the guest guard and trial rules,
for every possible publication and every declared effect mode. -/
theorem source_outcome (mode : Mode) (result : Result) :
    Resolves (source mode) arms clean result ↔ result = expected mode := by
  obtain ⟨p,h,r⟩ := Option.map_eq_some_iff.mp (actual_plan mode)
  rw [← r]
  exact (DispatchSourceResolution.plan_exact _ _ _ _ _ _ _ h).2 result

private def certified (entry armText : String) (mode : Mode) (limits : Budget := ⟨1,4,32⟩)
    (interface : Interface := {}) :=
  let mod := { EffectfulDispatch.module with entry := some ([entry],[]) }
  let declaration := "(dispatch (arms " ++ armText ++ ") (effects " ++ modeName mode ++ "))"
  (DerivedEvaluator.compile [] mod declaration [] interface).toOption.bind fun out =>
    check out RelationEnv.empty limits clean

private def pair := "\"Draft\" \"Offer\""
#guard certified "Trials" pair .immediate = some (expected .immediate)
#guard certified "Trials" pair .preview = some (expected .preview)
#guard certified "Trials" pair .speculative = some (expected .speculative)
#guard certified "Trials" "\"Draft\"" .immediate = some (.exhausted,written)
#guard certified "Trials" "\"Draft\"" .speculative = some (.exhausted,clean)
#guard certified "Trials" "" .immediate = some (.exhausted,clean)
#guard certified "Trials" pair .immediate ⟨0,4,32⟩ = none
#guard certified "Trials" pair .preview ⟨1,0,32⟩ = none
#guard certified "Trials" pair .speculative ⟨1,4,1⟩ = none
#guard certified "GuardReplies" pair .immediate ⟨1,4,32⟩ {guardOp := "ReadGuard"} = some (.pending "Draft",clean)
#guard certified "GuardReplies" "\"Offer\"" .immediate ⟨1,4,32⟩ {guardOp := "ReadGuard"} = some (.exhausted,clean)
#guard certified "Branching" pair .immediate = none

end Mettapedia.GSLT.Compilation.DispatchRunRefinement.Controls
