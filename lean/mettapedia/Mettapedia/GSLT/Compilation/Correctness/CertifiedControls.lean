import Mettapedia.GSLT.Compilation.Correctness.CertifiedEvents
import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarationExamples

/-!
# Executable checks of import keys, applications and stage projection

All seven choices reuse one replay certificate. The independent ordinary
consumer parses a checked serialization of the selected object projection.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open ModuleGrammar
open Mettapedia.GSLT.Control (FrameSet)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep

def summary (n : String) : Option (String × List String × List String × List String) := do
  let a ← first n
  return (a.family.entry.name,a.definition.rewrites.map (·.name),
    a.definition.equations.map (·.name),a.signature.rules.map (·.body.label))

def baseRules := ["Forget","Observe","Outer","Give","Ask","Twice","Body"]
def frameRules := baseRules ++ ["Root","OnLeft","OnRight","UsingBoth"]
def claims := ["OkA","OkB","OkUnit","OkPair","Both"]

#guard summary "Commutative" == some ("ArgumentPartitions.Commutative",baseRules,
  ["Associate@1","LeftUnit@1","RightUnit@1","Exchange@0"],[])
#guard summary "BagEntry" == some ("ArgumentPartitions.BagEntry",baseRules,
  ["LeftUnit@2","RightUnit@2"],[])
#guard summary "SetEntry" == some ("ArgumentPartitions.SetEntry",baseRules,
  ["LeftUnit@3","RightUnit@3","Merge@1"],[])
#guard summary "VectorEntry" == some ("ArgumentPartitions.VectorEntry",baseRules,
  ["LeftUnit@1","RightUnit@1"],[])
#guard summary "Claims" == some ("ArgumentPartitions.Claims",baseRules,
  ["Associate@2","LeftUnit@2","RightUnit@2","Exchange@1"],["Proof"])
#guard summary "Flat" == some ("ArgumentPartitions.Flat",frameRules,
  ["LeftUnit@3","RightUnit@3"],claims)
#guard summary "Wrapped" == some ("ArgumentPartitions.Wrapped",frameRules,
  ["Associate@3","LeftUnit@3","RightUnit@3","Exchange@2"],claims)

def imported (key client : String) : Option (List Output) :=
  discover Notation.reader ⟨[(key,Examples.judgmentLibrary)],client⟩ none direct 1024

#guard (imported "base.module" Examples.judgmentClient).map (fun xs =>
  xs.map fun x => x.2.1.typed.context.signature.rules.map (·.body.label)) ==
    some [["Start","Use","Under"]]
#guard (imported "wrong.module" Examples.judgmentClient).map List.length == some 0
#guard (imported "base.module" (Examples.judgmentClient.replace "seen(x)" "missing(x)")).map
  List.length == some 0

def adapter : Option (List (String × Bool × Bool)) := do
  let a ← first "BagEntry"
  let stages ← a.stages .empty a.projection .equational (fun _ => true) FrameSet.declared 4096
  return stages.map fun s =>
    let hit := fun i => checkStep s.provider s.definition sourceTerm (proof i) == some original
    (s.entry.source.name,hit 3,hit 2)

#guard adapter == some [("ArgumentPartitions.BagEntry",true,false)]

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
