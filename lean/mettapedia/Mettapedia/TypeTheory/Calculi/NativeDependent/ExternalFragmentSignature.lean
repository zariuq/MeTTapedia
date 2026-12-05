module

public import Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment

/-!
# Declaration ranks on the external fragment

Including an external header preserves and reflects its primitive dependency
bound. The refinement signature uses the original ranks for shared symbols.
Its predicate headers still have to satisfy their own rank conditions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment

universe u

variable {S : Refinement.Symbols.{u}}

section Rank

variable (typeRank : S.TypeSymbol → Nat) (termRank : S.TermSymbol → Nat)
    (predicateRank : S.PredicateSymbol → Nat) (bound : Nat)

mutual

theorem before_includeType : ∀ {n : Nat} (type : External.TypeExpr (symbols S) n),
    (includeType type).before typeRank termRank predicateRank bound ↔ type.before typeRank termRank bound
  | _, .family symbol arguments => by
      simp only [includeType, External.TypeExpr.before, Refinement.TypeExpr.before]
      exact and_congr Iff.rfl (forall_congr' fun i => before_includeTerm (arguments i))
  | _, .pi domain body => by
      simp only [includeType, External.TypeExpr.before, Refinement.TypeExpr.before,
        before_includeType domain, before_includeType body]
  | _, .sigma domain body => by
      simp only [includeType, External.TypeExpr.before, Refinement.TypeExpr.before,
        before_includeType domain, before_includeType body]

theorem before_includeTerm : ∀ {n : Nat} (term : External.TermExpr (symbols S) n),
    (includeTerm term).before typeRank termRank predicateRank bound ↔ term.before typeRank termRank bound
  | _, .var _ => Iff.rfl
  | _, .primitive symbol arguments => by
      simp only [includeTerm, External.TermExpr.before, Refinement.TermExpr.before]
      exact and_congr Iff.rfl (forall_congr' fun i => before_includeTerm (arguments i))
  | _, .lam domain body term => by
      simp only [includeTerm, External.TermExpr.before, Refinement.TermExpr.before,
        before_includeType domain, before_includeType body, before_includeTerm term]
  | _, .app domain body function argument => by
      simp only [includeTerm, External.TermExpr.before, Refinement.TermExpr.before,
        before_includeType domain, before_includeType body, before_includeTerm function, before_includeTerm argument]
  | _, .pair domain body first second => by
      simp only [includeTerm, External.TermExpr.before, Refinement.TermExpr.before,
        before_includeType domain, before_includeType body, before_includeTerm first, before_includeTerm second]
  | _, .fst domain body pair => by
      simp only [includeTerm, External.TermExpr.before, Refinement.TermExpr.before,
        before_includeType domain, before_includeType body, before_includeTerm pair]
  | _, .snd domain body pair => by
      simp only [includeTerm, External.TermExpr.before, Refinement.TermExpr.before,
        before_includeType domain, before_includeType body, before_includeTerm pair]
  | _, .sigmaElim domain body motive branch pair => by
      simp only [includeTerm, External.TermExpr.before, Refinement.TermExpr.before,
        before_includeType domain, before_includeType body, before_includeType motive,
        before_includeTerm branch, before_includeTerm pair]

end

theorem before_includeContext : ∀ {n : Nat} (context : External.ContextExpr (symbols S) n),
    (includeContext context).before typeRank termRank predicateRank bound ↔ context.before typeRank termRank bound
  | _, .nil => Iff.rfl
  | _, .snoc prior type => by
      simp only [includeContext, External.ContextExpr.before, Refinement.ContextExpr.before,
        before_includeContext prior, before_includeType typeRank termRank predicateRank bound type]

end Rank

def includeSignature (signature : External.Signature (symbols S))
    (predicateRank : S.PredicateSymbol → Nat)
    (predicateParameters : (symbol : S.PredicateSymbol) → Refinement.ContextExpr S (S.predicateArity symbol))
    (predicateBefore : ∀ symbol, (predicateParameters symbol).before
      signature.typeRank signature.termRank predicateRank (predicateRank symbol)) : Refinement.Signature S where
  typeRank := signature.typeRank
  termRank := signature.termRank
  predicateRank := predicateRank
  typeParameters := fun symbol => includeContext (signature.typeParameters symbol)
  termParameters := fun symbol => includeContext (signature.termParameters symbol)
  predicateParameters := predicateParameters
  termResult := fun symbol => includeType (signature.termResult symbol)
  typeParameters_before symbol := (before_includeContext signature.typeRank signature.termRank predicateRank
    (signature.typeRank symbol) _).2 (signature.typeParameters_before symbol)
  termParameters_before symbol := (before_includeContext signature.typeRank signature.termRank predicateRank
    (signature.termRank symbol) _).2 (signature.termParameters_before symbol)
  predicateParameters_before := predicateBefore
  termResult_before symbol := (before_includeType signature.typeRank signature.termRank predicateRank
    (signature.termRank symbol) _).2 (signature.termResult_before symbol)

end Mettapedia.TypeTheory.Calculi.NativeDependent.ExternalFragment
