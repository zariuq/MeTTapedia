module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralComparisonAlignment
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeScopeRenaming

/-! # Substituting into HE's literal atom comparison
Use the actual atom-to-term codec and simultaneous source substitution.
A variable's own comparison can be reflexive before it is replaced,
without its replacement being comparable in the literal observer. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralComparisonSubstitution
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE.AtomComparison (literal)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls (substA)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.UnifyAtoms (encode decode)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open LiteralComparisonAlignment PartialTermComparison
variable {K : Type} [DecidableEq K]

def encodeSub (θ : String → Atom) : Mettapedia.Logic.LP.Subst UnifyAtoms.sig := fun x => encode (θ x)

theorem encode_subst (θ : String → Atom) (a : Atom) :
    encode (substA θ a) = (encodeSub θ).applyTerm (encode a) := by
  apply Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeScopeRenaming.decode_injective
  rw [UnifyAtoms.decode_encode,UnifyAtoms.decode_applyTerm (encodeSub θ) a]
  simp only [encodeSub,UnifyAtoms.decode_encode]

theorem substitution_exact (key : GroundedValue → Option K) (θ : String → Atom) (a b : Atom)
    (was : literal (leafEq key) a b = true) :
    literal (leafEq key) (substA θ a) (substA θ b) = true ↔
      ∀ x ∈ (encode a).freeVars, literal (leafEq key) (θ x) (θ x) = true := by
  rw [literal_exact,encode_subst,encode_subst]
  exact (related_subst_iff ((literal_exact key a b).mp was) (encodeSub θ)).trans
    (forall_congr' fun x => forall_congr' fun _ => ((literal_exact key (θ x) (θ x)).trans (self_iff _)).symm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralComparisonSubstitution
