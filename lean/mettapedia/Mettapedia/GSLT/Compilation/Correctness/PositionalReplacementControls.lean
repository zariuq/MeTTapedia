module

public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementBlocks
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTypingControls
public meta import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementBlocks
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTypingControls

/-!
# Reading mixed replacement blocks

A positional replacement reverses two differently typed fields and
introduces a fresh local spelling for each. The next row selects
fields by that spelling. Both the ordered operands and occurrences
beneath a binder have to move with the chosen fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LanguageDef.ModuleSource
open LanguageDef.ModuleSource.Judgments.Decode.Controls (nodeOf listOf ident tokenOf base)
open LanguageDef.ModuleSource.ReplacementTypingControls (value a arguments)

def start : Scope := {grammar := value}

def simple (name sort : String) := nodeOf "TPSimple" [ident name,base sort]
def slot (name : String) := nodeOf "SIVariable" [ident name]
def decl (label : String) (ps pattern : List Atom) :=
  nodeOf "TDecl" [ident label,listOf ps,listOf pattern,ident "A"]
def steps (rows : List Atom) := nodeOf "BReplacements" [listOf rows]

def change (old sort : String) (positions : List String) (target : Atom) :=
  nodeOf "RPermute" [listOf (positions.map (tokenOf "Integer")),
    nodeOf "PName" [nodeOf "Identifier" [ident old]], ident sort,target]

def flipped (first second : String) :=
  decl "L" [simple first "B",simple second "A"] [slot first,slot second]

def swapped := change "K" "A" ["1","0"] (flipped "end" "start")
def quoted := nodeOf "RPermute" [listOf [tokenOf "Integer" "1",tokenOf "Integer" "0"],
  nodeOf "PCore" [tokenOf "String" "K"],ident "A",flipped "end" "start"]

def again (first second : String) :=
  nodeOf "RRow" [ident "L",decl "M" [simple first "A",simple second "B"] [slot first,slot second]]

def applied (s : Scope) (rows : List Atom) (p : Pattern) :=
  (compileBlock s (steps rows)).map fun out => transfer out.2 p

def operand := Pattern.apply "K" arguments

#guard applied start [quoted] operand == some (.apply "L" [.apply "B0" [],.apply "A0" []])
#guard applied start [swapped] operand == some (.apply "L" [.apply "B0" [],.apply "A0" []])
#guard applied start [swapped,again "start" "end"] operand == some (.apply "M" arguments)
#guard applied start [swapped,again "x" "y"] operand == none
#guard applied start [swapped,again "end" "start"] operand == none
#guard applied start [change "K" "B" ["1","0"] (flipped "end" "start")] operand == none
#guard applied start [change "K" "A" ["1","1"] (flipped "end" "start")] operand == none
#guard applied start [change "K" "A" ["2","0"] (flipped "end" "start")] operand == none
#guard applied start [change "K" "A" ["1","0"] (flipped "end" "end")] operand == none
#guard applied start [change "K" "A" ["1","x"] (flipped "end" "start")] operand == none

def bindingRule : GrammarRule :=
  {label := "K", category := "A", params := [.simple "x" a,.abstractionNamed (some "z") "y" a],
   syntaxPattern := [.nonTerminal "x",.nonTerminal "z",.nonTerminal "y"]}

def under : Scope :=
  {grammar := {entries := [newItem 0 .sort "A" (.sort "A"),
    newItem 0 .term "K" (.term bindingRule)]}}

def inScope (body : Atom) :=
  change "K" "A" ["1","0"] (decl "Under" [body,simple "state" "A"]
    [slot "x",slot "step",slot "state"])

def binder := nodeOf "TPBinder" [ident "x",ident "step",base "A"]
def arrow := nodeOf "TPSimple" [ident "step",nodeOf "TyArrow" [base "A",base "A"]]

def scopedArgument := Pattern.apply "K" [.bvar 0,.lambda "inner" (.bvar 1)]

#guard applied under [inScope binder] scopedArgument ==
  some (.apply "Under" [.lambda "inner" (.bvar 1),.bvar 0])
#guard applied under [inScope arrow] scopedArgument == none

/-- The receiving binder may have the same spelling as an old
field key. The key must never be treated as a variable occurrence. -/
theorem binder_visible :
    let target : GrammarRule :=
      {label := "Under", category := "A",
       params := [.abstractionNamed (some "x") "step" a,.simple "state" a],
       syntaxPattern := [.nonTerminal "x",.nonTerminal "step",.nonTerminal "state"]}
    let renamed : Written := .positional ⟨"K","A",[1,0],target⟩
    let site : Origin := ⟨0,.term,"K"⟩
    ((align bindingRule ["x","y"] renamed).map fun g =>
      (under.advance site renamed under.grammar).view site g) = some target := by
  decide +kernel

#print axioms binder_visible

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed.Controls
