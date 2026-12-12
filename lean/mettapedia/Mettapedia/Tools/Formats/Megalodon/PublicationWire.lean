module

public import Mettapedia.Languages.Megalodon.ComparisonProof
public import Mettapedia.Languages.Megalodon.ComparisonPositionedReceipt
public import Mettapedia.Tools.Formats.Megalodon.NativeConversionWire

@[expose] public section

/-!
# Megalodon publication syntax

Each recorded use identifies a primitive rule, direction and field path.
Write the complete next term under the original spelling and placements
and serialize the result as a theorem-publication message.
-/

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Megalodon.PublicationWire

open Mettapedia.Languages.Megalodon ComparisonText
open RuleModuleBindings (Name Tm)
open RuleModuleLazyConv (TermTrie)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open Mettapedia.GSLT.LanguageDef.CettaWire (Term)

abbrev nativeType := NativeConversionWire.nativeType
abbrev nativeTerm (spelling : Spelling) := NativeConversionWire.nativeTerm spelling.name

def encodeSteps (spelling : Spelling) (definitions : TermTrie) (places : Places)
    (source target : Tm) (uses : List Explanation.Use) : Option (List Term) := do
  let vocabulary := TermDecoder.vocabulary definitions source target
  let (finish, steps) ← uses.foldlM (fun (previous, steps) use => do
    let current ← use.apply previous
    let next ← TermDecoder.read spelling places vocabulary current
    return (current, NativeConversionWire.encodeFiring spelling.name
      use.event.rule use.backwards use.position next :: steps)
    ) (places.write spelling source, [])
  guard (finish == places.write spelling target)
  return steps.reverse

def encodeReceipt (revision : Nat) (spelling : Spelling) (definitions : TermTrie) (places : Places)
    (source target : Tm) (receipt : Recording.Receipt definitions) : Option Term :=
  (encodeSteps spelling definitions places source target receipt.uses).map fun steps =>
    .application "Megalodon.conversion" (.natural revision :: steps)

def encodePositioned {tt source target} (receipt : PositionedReceipt.Certified tt source target)
    (name : Name → String) (revision : Nat) : Term :=
  .application "Megalodon.conversion" (.natural revision :: receipt.trace.map fun step =>
    NativeConversionWire.encodeFiring name step.rule step.backwards step.position step.target)

end Mettapedia.Tools.Formats.Megalodon.PublicationWire
