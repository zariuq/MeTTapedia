module

public import Mettapedia.Languages.MM0.SpecParserSoundness.CheckAndCoercion
public import Mettapedia.Languages.MM0.SpecParserSoundness.Pratt
public import Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer
public import Mettapedia.Languages.MM0.SpecParserSoundness.Binders
public import Mettapedia.Languages.MM0.SpecParserSoundness.Statements
public import Mettapedia.Languages.MM0.SpecParserSoundness.Composition

public meta import Mettapedia.Languages.MM0.SpecParserSoundness.CheckAndCoercion
import all Mettapedia.Languages.MM0.SpecParserSoundness.CheckAndCoercion
public meta import Mettapedia.Languages.MM0.SpecParserSoundness.Pratt
import all Mettapedia.Languages.MM0.SpecParserSoundness.Pratt
public meta import Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer
import all Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer
public meta import Mettapedia.Languages.MM0.SpecParserSoundness.Binders
import all Mettapedia.Languages.MM0.SpecParserSoundness.Binders
public meta import Mettapedia.Languages.MM0.SpecParserSoundness.Statements
import all Mettapedia.Languages.MM0.SpecParserSoundness.Statements
public meta import Mettapedia.Languages.MM0.SpecParserSoundness.Composition
import all Mettapedia.Languages.MM0.SpecParserSoundness.Composition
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
# Soundness of `MM0Spec.module` Byte-Reader & Iterative Pratt Parser (Phase D.3)

Facade module re-exporting the layered soundness proof under
`Mettapedia.Languages.MM0.SpecParserSoundness.*`:
- `CheckAndCoercion`: canonical dummy ordering for `checkExpr`, secondary math lexer equivalence,
  and coercion DAG / union-find refinement.
- `Pratt`: iterative Pratt / notation parser machine (`FramesOk`, `ConfigOk`) and formula soundness.
- `OuterLexer`: Stage 0 byte validity, outer lexer, `SpecStateRefines`, and `delimiter` /
  `prefix` / `infixl` / `infixr` / `coercion` soundness.
- `Binders`: binder groups, arrow types, and `parseBinders_sound`.
- `Statements`: general `notation` (`stmtGenNota_sound`), `nextDecl_sound`, declaration steps
  (`stepSortBytes`, `stepTermBytes`, `stepDefBytes{,Unify}`, `stepThmBytes{,Unify}`), and
  `stepFinishBytes_sound`.
- `Composition`: closed end-to-end Phase D.3 theorems (`specVerifyBytes?_sound`,
  `specVerifyBytesUnify?_sound`) and kernel-checked positive/negative controls.
-/

end
