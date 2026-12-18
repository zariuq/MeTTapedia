module

public import Mettapedia.OSLF.MeTTaIL.NamedResolution

/-!
# The core of an authored language

A `CoreLanguageDef` is a language in its canonical, minimal form: binding by de Bruijn index
only, each collection constructor using its declared representation, and every rule and
equation carrying an admitted binding declaration. Compilation, execution and their proofs
are stated on it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CoreReduction

open Syntax

/-- The core predicate on a language. -/
def isCore (language : LanguageDef) : Bool :=
  language.validate.isEmpty && language.rewrites.all (coreRule language) &&
    language.equations.all (coreEquation language)

def reduceRewrite (grammar : LanguageDef) (r : RewriteRule) : Except Failure RewriteRule :=
  (presentRewrite grammar r).map RewriteRule.eraseBinderMetadata

def reduceEquation (grammar : LanguageDef) (e : Equation) : Except Failure Equation :=
  (presentEquation grammar e).map compareEquation

def reduce (authored : LanguageDef) : Except Failure LanguageDef :=
  (present authored).map comparison

end Mettapedia.OSLF.MeTTaIL.CoreReduction

namespace Mettapedia.OSLF.MeTTaIL

open Syntax

/-- **A language in its core form.** -/
structure CoreLanguageDef where
  language : Syntax.LanguageDef
  core : CoreReduction.isCore language = true

/-- **The reduction of an authored language to its core**, or why it has none. -/
def Syntax.LanguageDef.toCore (language : Syntax.LanguageDef) : Except CoreReduction.Failure CoreLanguageDef := do
  let reduced ← CoreReduction.reduce language
  if checked : CoreReduction.isCore reduced = true then
    return ⟨reduced, checked⟩
  else
    throw (.notCore language.name)

end Mettapedia.OSLF.MeTTaIL
