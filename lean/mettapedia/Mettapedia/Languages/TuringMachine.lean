module

public import Mettapedia.Languages.TuringMachine.LanguageDef
public import Mettapedia.Languages.TuringMachine.Steps
public import Mettapedia.Languages.TuringMachine.NotInteractive
public import Mettapedia.Languages.TuringMachine.OneSort
public import Mettapedia.Languages.TuringMachine.Hosted
public import Mettapedia.Languages.TuringMachine.Configurations
public import Mettapedia.Languages.TuringMachine.ClassicMachines
public import Mettapedia.Languages.TuringMachine.NativeTypes
public import Mettapedia.Languages.TuringMachine.Universal

public import Mettapedia.Languages.TuringMachine.MathlibBridge
public import Mettapedia.Languages.TuringMachine.FinitePostCompiler
public import Mettapedia.Languages.TuringMachine.FiniteControl
public import Mettapedia.Languages.TuringMachine.PartrecBridge
public import Mettapedia.Languages.TuringMachine.InputEncoding
public import Mettapedia.Languages.TuringMachine.UniversalTable
public import Mettapedia.Languages.TuringMachine.Bridges.Computability.ConditionalPrefix
public import Mettapedia.Languages.TuringMachine.Bridges.Computability.Controls
public import Mettapedia.Languages.TuringMachine.Bridges.GSLTIL
public import Mettapedia.Languages.TuringMachine.Bridges.GSLTILControls

/-!
# Turing machines as authored languages

A transition table authored as a `LanguageDef.Source`, one pair of rewrites for each
row; its steps and their sorts; why it admits no interactive presentation and
how it is nevertheless hosted in an interactive theory; its configurations and
their agreement with Mathlib's tape; machines from the classic papers and
their runs; the type system generated from a table; and one language
definition, with the table in its terms, that runs every machine. The
partial-recursive compiler supplies one finite universal tape table and
undecidability of halting in both presentations. Effective conditional prefix
machines retain their binary outputs, prefix-free halting domains, and Kraft
weights through the same compiler.
The fixed universal table also executes through the shared GSLT-IL command
rules, with exact successor coverage and effective structurally coded inputs.
-/

@[expose] public section
