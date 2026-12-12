module

public import Mettapedia.GSLT.Control.EvaluationMachineQueries
public meta import Mettapedia.GSLT.Control.EvaluationMachineQueries
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples

/-! # Executable controls at the public derivation and query interface -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Examples
open LanguageDef.ModuleSource (Module)

private def query (m : Module) (s : String) (n : Nat) (t : Pattern) : Option QueryResult :=
  (deriveModule [] m s).toOption.map (fun machine => machine.query RelationEnv.empty n t)

private def next (m : Module) (s : String) (t : Pattern) : Option (List Pattern) :=
  (deriveModule [] m s).toOption.map (fun machine => (machine.listing RelationEnv.empty).step t)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

-- unused argument.
#guard query CallByValue.module cbn 2 ignored = some ⟨[.value ok],.complete⟩
#guard query CallByValue.module cbv 2 ignored = some ⟨[.unmatched ignored],.complete⟩

-- short circuit effect.
#guard next ShortCircuit.module short conjunction = some [node "False"]
#guard next ShortCircuit.module eager conjunction = some [.apply "And" [node "False",node "Boom"]]
#guard query ShortCircuit.module short 3 conjunction = some ⟨[.value (node "False")],.complete⟩
#guard query ShortCircuit.module eager 3 conjunction = some ⟨[.value (node "False")],.complete⟩

-- repeated answers beside loop.
#guard query FairAlternatives.module "(evaluation (values \"Answer\"))" 0 (node "Start") = some ⟨[],.pending⟩
#guard query FairAlternatives.module "(evaluation (values \"Answer\"))" 4 (node "Start") =
  some ⟨[.value (node "Answer"),.value (node "Answer")],.pending⟩

-- invalid slot rejected.
#guard (deriveModule [] CallByValue.module "(evaluation (values \"Ok\") (strict \"Lam\" 0))").toOption.isNone
#guard (deriveModule [] CallByValue.module "(evaluation (values \"Ok\") (strict \"App\" 3))").toOption.isNone
#guard (deriveModule [] CallByValue.module "(evaluation (values \"Ok\") (strict \"App\" 0 0))").toOption.isNone

end Mettapedia.GSLT.Control.AuthoredEvaluation.Controls
