module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTyping
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTypingControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AlgebraExtraction
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AlgebraInterpretation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AlgebraExtractionControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Controls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.FaithfulSpellingControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedVariableControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpellingControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRowsControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BinderReadingControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.PriorityLines
public import Mettapedia.GSLT.LanguageDef.ModuleSource.NotationControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer.Examples
public import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecSourceControls

import all Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTyping
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTypingControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.AlgebraExtraction
import all Mettapedia.GSLT.LanguageDef.ModuleSource.AlgebraInterpretation
import all Mettapedia.GSLT.LanguageDef.ModuleSource.AlgebraExtractionControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Controls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.FaithfulSpellingControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedVariableControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
import all Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpellingControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRowsControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.BinderReadingControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.RelationSortControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.PriorityLines
import all Mettapedia.GSLT.LanguageDef.ModuleSource.NotationControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer.Examples
import all Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecSource
import all Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecSourceControls
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# The `.module` format

The human text format of language definitions: theories with parameters, joins over shared
origins, replacements and renamed exports, imports, and an entry theory. `#module_file` reads a
`.module` file in Lean and `ModuleSource.elaborate` gives it its `LanguageDef.Source`;
`ModuleSource.Printer.print` writes it back. The same format is LBNF data
(`metta/gslt/module/module_v1.cf`) for grammar-driven readers; `ModuleSource.LbnfDecode` reads
their trees as the same module data.

`Inductives` retains dependent declarations as source data. The selected Nat/Vec
route resolves their names and enters indexed admission; the ordinary regular
LanguageDef.Source projection refuses this block rather than dropping it. General
typed module composition and textual operation elaboration remain separate.

Lines `priorities …;` order the operators of a page's notation. They stand beside the
language and are not part of it (`ModuleSource.PriorityLines`).

A word of the format such as `nonempty` is a name wherever the format cannot go on with the
word (`ModuleSource.ContextualLexer.WordsAsNames`).
-/

end
