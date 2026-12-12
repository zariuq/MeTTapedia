module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Syntax
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Reduction
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Confluence
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Embedding
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Matching
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Controls
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Surface
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Destructuring
public import Mettapedia.TypeTheory.Calculi.ContextualCode.Freshness

/-!
# Contextual code

The sealed-code calculus with templates: code with parameters bound inside it.
`cquote k M` is closed in every outer variable and binds `k` parameters; a
sealed name is the case `k = 0`. Code is made only by `lift`, which evaluates
and seals; the bracket `T[x := A]` is derived from it. Matching inspects code
with patterns whose holes are filled by closed code, so the variables bound
inside code are rigid for matching.

* `Term.subst_subst`, `Pat.fill_bind`, `Pat.fill_rename`, `Pat.fill_injective`,
  `Pat.mentions_fill`: the laws of substitution and of filling holes; holes
  never capture a variable of the code.
* `Step.subst`, `church_rosser`, `template_unique`, `name_unique`: reduction is
  stable under substitution and confluent, so a program has at most one
  template and one name.
* `instAll_iff`: the bracket names exactly the normal form of the code filled
  as written; `instAll_asWritten`: the two agree when that code is normal.
* `step_embed`, `step_of_embed`, `normal_embed`, `normal_of_embed`: the
  sealed-code calculus is the fragment without parameters and matching.
* `issue579_no_match`, `issue579_hole_stuck`, `issue579_subst`: a parameter is
  rigid for matching and for substitution.
* `leakyLet_incoherent`, `leakyLet_disagrees`, `leakyQuote_incoherent`,
  `bothBrackets_incoherent`: a `let` that enters quotations, a quotation that
  substitution enters, and a bracket with two meanings each give one program
  two results.
* `Surface.resolve_perm`, `Surface.alpha_quote`: reading names commutes with
  renaming them, so α-equivalent quotations are one template.
* `openFirst_closeSym`, `closeSym_openFirst`, `run_rawBody`,
  `openFresh_equivariant`, `openFresh_capture`: two readings of taking a
  binder apart.
* `no_self_code`: no program reaches its own name.
-/

@[expose] public section

namespace Mettapedia.TypeTheory.Calculi.ContextualCode


end Mettapedia.TypeTheory.Calculi.ContextualCode

#audit_standard_axioms [
  Mettapedia.TypeTheory.Calculi.ContextualCode.Confluence,
  Mettapedia.TypeTheory.Calculi.ContextualCode.Controls,
  Mettapedia.TypeTheory.Calculi.ContextualCode.Destructuring,
  Mettapedia.TypeTheory.Calculi.ContextualCode.Embedding,
  Mettapedia.TypeTheory.Calculi.ContextualCode.Freshness,
  Mettapedia.TypeTheory.Calculi.ContextualCode.Matching,
  Mettapedia.TypeTheory.Calculi.ContextualCode.Reduction,
  Mettapedia.TypeTheory.Calculi.ContextualCode.Surface,
  Mettapedia.TypeTheory.Calculi.ContextualCode.Syntax]
