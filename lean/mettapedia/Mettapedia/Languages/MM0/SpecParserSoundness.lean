import Mettapedia.Languages.MM0.SpecParserSoundness.CheckAndCoercion
import Mettapedia.Languages.MM0.SpecParserSoundness.Pratt
import Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer
import Mettapedia.Languages.MM0.SpecParserSoundness.Binders
import Mettapedia.Languages.MM0.SpecParserSoundness.Statements
import Mettapedia.Languages.MM0.SpecParserSoundness.Composition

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
