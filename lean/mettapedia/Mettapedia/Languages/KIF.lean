module

public import Mettapedia.Languages.KIF.DeclarationDecode
public import Mettapedia.Languages.KIF.NestingAudit
public import Mettapedia.Languages.KIF.LogicalSyntaxAudit
public import Mettapedia.Languages.KIF.BindingAudit
public import Mettapedia.Languages.KIF.SignatureAudit
public import Mettapedia.Languages.KIF.TaxonomyInference

/-!
# SUO-KIF language support

The current checked layer is a lossless lexer, recovering structural parser,
source-located decoder for core symbol-table declarations, explicit
quantifier-binding audit, and source-derived fixed-arity checking. Logical
elaboration, ontology validation, and inference remain separate stages so
parsed syntax is never mistaken for a validated theory.
-/

@[expose] public section
