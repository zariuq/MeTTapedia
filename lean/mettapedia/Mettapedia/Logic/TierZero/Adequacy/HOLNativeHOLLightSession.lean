module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredHistory

/-! HOL Light's public spelling for the function type is `fun`; the
OpenTheory signature uses `->`. The same involution as the HOL export codec
applies at native theory opening and every type declaration. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeHOLLightSession
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight DefinitionAdapters
open HOLNativeDeclarations HOLNativeTermGraph
open HOLNativeRegisteredStore (Call Aligned SourceStep)

/-- Convert a source namespace to the name space of a registered theory. The
registry's numeric addresses and the constant namespace retain their identity. -/
def theoryNames (dt : DeclTable) : DeclTable := {dt with typeNames := dt.typeNames.map sourceOperatorName}

@[simp] theorem theoryNames_roundtrip (dt : DeclTable) : theoryNames (theoryNames dt) = dt := by
  cases dt; simp [theoryNames,Array.map_map,Function.comp_def]

def openSession (dt : DeclTable) (g : Graph) (grants : Array Id) :=
  HOLNativeDeclarationSession.start (theoryNames dt) g grants

def request : Call → Call
  | .typeDefinition n a b ts pred wi origin => .typeDefinition (sourceOperatorName n) a b ts pred wi origin
  | other => other

@[simp] theorem request_roundtrip (c : Call) : request (request c) = c := by cases c <;> simp [request]

def run (s : HOLNativeDeclarationSession.Session gs) (actions : List Call) :=
  actions.foldlM (fun t c => HOLNativeRegisteredStore.call t (request c)) s

theorem run_registered {s out : HOLNativeDeclarationSession.Session gs} (policy : AxiomPolicy)
    [DecidablePred policy] (aligned : Aligned policy s src ops cs) (actions : List Call) (ok : run s actions = some out) :
    ∃ src' ops' cs', Relation.ReflTransGen (SourceStep policy) src src' ∧ Aligned policy out src' ops' cs' := by
  apply HOLNativeRegisteredStore.run_registered policy aligned (actions.map request)
  simpa [List.foldlM_map,Function.comp_def,run] using ok

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeHOLLightSession
