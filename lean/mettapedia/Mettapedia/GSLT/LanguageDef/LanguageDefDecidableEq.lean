import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Decidable equality of language definitions

A language definition is a record of its name, sort declarations, grammar, equations and rewrites, each with decidable
equality, so equality of language definitions is decided field by field, by the instance derived with the record
(`Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef`).
-/
