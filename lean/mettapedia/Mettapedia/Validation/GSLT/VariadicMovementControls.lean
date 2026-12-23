module

public import Mettapedia.GSLT.Compilation.Correctness.DependentVariadicTransport
public import Mettapedia.Validation.GSLT.DependentMovement
public import Mettapedia.GSLT.Compilation.Correctness.Presentations.ModuleTelescope

/-!
# Replay of mixed dependent and variable-width premises

The same declaration accepts tables with several arities. Among
equally wide blocks only the specified member licenses Select.
The checked proof must also consume the correct table occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.VariadicMovement

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments Motion
open LbnfDecode (Decode)
open Mettapedia.Validation.GSLT.DependentMovement (chosen goal sourceProof accepted)
abbrev Feature := Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Call

def zero : Pattern := .apply "Zero" []
def grouped (width slot : Nat) : Feature :=
  ⟨"grouped",[.multiLambda width [] (.lambda none (.bvar slot)),zero]⟩
def nested (i j : Nat) : Feature :=
  ⟨"nested",[.multiLambda 2 [] (.apply "Both" [.bvar i,.bvar j]),zero]⟩

def namedPair (ns : List String) : Feature :=
  ⟨"grouped",[.multiLambda 2 ns (.lambda (some "end") (.bvar 2)),zero]⟩

def trials (files : ModuleGrammar.Files Atom) : Decode (List (String × Bool)) := do
  let direct ← ModuleTelescope.issue files (some "Direct")
  let reversed ← ModuleTelescope.issue files (some "Reversed")
  let c ← Motion.Variadic.issue files (some "JudgmentFields")
    [grouped 1 1,grouped 2 2,grouped 3 3,grouped 6 6,nested 1 0]
  let T := c.theory
  let known ← Motion.Variadic.request c (nested 1 0)
  let swapped := Motion.Variadic.request c (nested 0 1)
  let one ← Motion.Variadic.request c (grouped 1 1)
  let two ← Motion.Variadic.request c (grouped 2 2)
  let more ← Motion.Variadic.request c (grouped 3 3)
  let second ← Motion.Variadic.request c (grouped 2 1)
  let six ← Motion.Variadic.request c (grouped 6 6)
  let alpha ← Motion.Variadic.request c (namedPair ["start","middle"])
  let before ← Motion.Variadic.issue files (some "JudgmentFields") [grouped 3 3]
  let middle ← Motion.Variadic.issue files (some "JudgmentFields") [grouped 6 6,grouped 3 3]
  let old ← Motion.Variadic.request before (grouped 3 3)
  let mid ← Motion.Variadic.request middle (grouped 3 3)
  let oldRow := Motion.Variadic.displayed old
  let midRow := Motion.Variadic.displayed mid
  let relocated := Variadic.Support.relocate before.input.slots c.input.slots oldRow
  let via := (Variadic.Support.relocate before.input.slots middle.input.slots oldRow).bind
    (Variadic.Support.relocate middle.input.slots c.input.slots)
  let changed := Motion.Variadic.displayed more
  let stale := Variadic.Support.relocate before.input.slots c.input.slots
    {oldRow with head := "0" ++ oldRow.head}
  let a ← chosen T "Present" .nil [] []
  let note := sourceProof T a
  let offer := fun (hs : List (Call T.judgments 0)) (i : Fin hs.length) => do
    let t ← chosen T "Select" .nil hs []
    let some r := Motion.suggest T (Motion.allowance T.entry) (.assumption .nil hs i)
      | throw "no assumption"
    let proof := sourceProof T t (DependentMovement.call T (goal T r) (sourceProof T r))
    pure (accepted T (goal T t) proof)
  let feed := fun q => offer [q] ⟨0,by simp⟩
  let mixed := [one.application,more.application,second.application,two.application]
  let declines := fun s => (ModuleTelescope.issue files (some s)).toOption.isNone
  return [("direct",direct.theory.source.sites.length == 7),
    ("reversed",reversed.theory.source.sites.length == 7),
    ("depends on group member",declines "DependsOnMember"),
    ("domain",declines "MixedFields"),("arity",declines "ExtraField"),
    ("sites",T.source.sites.length == 2),("distinct headers",T.judgments.length == 5),
    ("moved",oldRow.head != changed.head && oldRow.head != midRow.head),
    ("relocated",relocated == some changed),
    ("ambiguous old number",oldRow.head == (Motion.Variadic.displayed one).head),
    ("wrong client",relocated != some (Motion.Variadic.displayed one)),
    ("route",via == some changed),
    ("noncanonical",stale.isNone),
    ("nested",accepted T (Motion.Variadic.ask known) note),
    ("swapped",swapped.toOption.isNone),
    ("one",!(← feed one.application)),("two",← feed two.application),
    ("three",!(← feed more.application)),("wrong member",!(← feed second.application)),
    ("six",!(← feed six.application)),("renamed",← feed alpha.application),
    ("fourth row",← offer mixed ⟨3,by simp [mixed]⟩),
    ("third row",!(← offer mixed ⟨2,by simp [mixed]⟩)),
    ("malformed labels",(Motion.Variadic.request c (namedPair ["first"])).toOption.isNone),
    ("empty group",(Motion.Variadic.request c (grouped 0 0)).toOption.isNone),
    ("width index",one.application.index != two.application.index && more.application.index != two.application.index),
    ("same width",two.application.index == second.application.index),
    ("escapes",(Motion.Variadic.request c (grouped 2 3)).toOption.isNone),
    ("no group",(Motion.Variadic.issue files (some "NestedInstead") []).toOption.isNone)]

end Mettapedia.Validation.GSLT.VariadicMovement
