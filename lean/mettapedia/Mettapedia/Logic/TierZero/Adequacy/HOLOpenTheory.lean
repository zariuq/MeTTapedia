module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Soundness
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Compilation
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.CoreWalk
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Identity
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.ConstantIdentity
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Definitions
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.SubstitutionControls

/-! # HOL as a logic on the Transform kernel

At a fixed receiver signature and axiom policy, `owner_walk_sound` takes any
successful child-addressed LogicalFramework proof walk from interpreted initial atoms
and recovers a theorem in the least closure of the pinned OpenTheory rules.
`owner_checked_sequent` specializes this to inert data and independently
authorized Boolean axiom grants. It recovers the submitted source sequent
when its type, variable and constant identities are faithful to the receiver.
Hypotheses are compared as sets. OpenTheory retains axiom tags, while the
LogicalFramework theorem atom carries the hypotheses and conclusion.

In the opposite direction, `Compilation.owner_history_walk` compiles a
supported chronological source history, covering all nine primitive requests,
into one successful LogicalFramework walk. Each source result is addressable in order.
The compiler derives formation from the owner's actual type arities, constant
schemas and source syntax. It supplies finite ordinary data citations, carries
the designated source grants, checks substitution pairs, and realizes beta at
a compound argument with a fresh variable and a checked instantiation.

`ArticleNames.key_injective` and `ArticleNames.term_inj` characterize
full source-name identity and the role of declaration origins. The operational
endpoints use `encCT` over the chosen receiving representation. A component-only
comparison can accept the wrong source claim even at Boolean type.
`ArticleNames.qualified_walk_sound` reconstructs a theorem in the relabelled
source vocabulary directly from an atom using the full, escaped names.
`ArticleNames.normSequent_inj` makes its original sequent unique within a
source signature.
`ArticleConstantIdentity.underivable` uses namespaced constants and a global
variable, as permitted by the stock object reader. A second counterexample,
`ArticleIdentity.raw_output_has_no_preimage`, shows why unrestricted raw
theorem hypotheses cannot enter this soundness theorem. The historical six
generic formation instructions can be rendered by `renderOpenTheoryRules`.
The soundness theorem uses the named declarations of `OwnerEnv`.

`OpenTheorySubstitution.Reader.article_primitive` accounts for the stock
last-occurrence convention, final identity maplets, and type substitution
before term lookup. `Reader.article_used_twoPhases` in the same namespace
proves that dropping an unused pair, even one containing a value of the wrong
type, preserves the raw source result at each observed term. `ArticleDefinitions.type_firings` identifies the two
pointwise laws generated from a checked type witness. Ordinary primitive
derivations connect them in both directions to the functional equations
exported by OpenTheory v6. These theorems describe the logical proof walk. Article
tokenization, stack and dictionary execution, changing theory installation,
and runtime speed have separate acceptance conditions. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL
#print axioms owner_walk_sound
#print axioms owner_checked_sequent
#print axioms Compilation.owner_complete
#print axioms Compilation.owner_history_walk
#print axioms ArticleNames.key_injective
#print axioms ArticleNames.qualified_walk_sound
#print axioms ArticleNames.normSequent_inj
#print axioms ArticleNames.term_inj
#print axioms ArticleIdentity.no_source_derivation
#print axioms ArticleIdentity.raw_output_has_no_preimage
#print axioms ArticleConstantIdentity.underivable
#print axioms ArticleConstantIdentity.full_replay_iff_source
#print axioms ArticleConstantIdentity.source_normalization_iff
#print axioms ArticleBinding.Controls.abs_both_refuse
#print axioms OpenTheorySubstitution.Reader.article_primitive
#print axioms OpenTheorySubstitution.Reader.article_used_twoPhases
#print axioms OpenTheorySubstitution.Controls.unused_wrong_type
#print axioms OpenTheorySubstitution.Controls.repeated_term_key
#print axioms OpenTheorySubstitution.Controls.repeated_type_key
#print axioms OpenTheorySubstitution.Controls.final_identity
#print axioms OpenTheorySubstitution.Controls.named_capture_control
#print axioms ArticleDefinitions.constant_firing
#print axioms ArticleDefinitions.type_firings
#print axioms ArticleDefinitions.functional_of_pointwise
#print axioms ArticleDefinitions.pointwise_of_functional
end Mettapedia.Logic.TierZero.Adequacy.HOL
