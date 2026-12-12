module

public import Mettapedia.GSLT.Compilation.RepresentativeSearch
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.HennessyMilnerRho

/-! # Search from a certified enumeration of equation classes

The modal semantics already packages executable normalizers and enumerators
of one-step successor classes. These data supply the representative-search
contract. For closed ρ processes this uses the depth-one COMM enumerator
and the canonical form including quote/drop and the parallel laws.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.CollectionQuotientSearch

open LanguageDef RepresentativeSearch
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor.EffectiveStructure

variable {S : GSLT}

def representatives (normal : CanonicalEquationNormalizer S) :
    ComputableSetoidSection S.Term S.equations where
  normalize := normal.normalize
  equivalent x := S.equations.iseqv.symm (normal.sound x)
  complete := (normal.complete _ _).mp

theorem covered (normal : CanonicalEquationNormalizer S) (enumeration : SuccessorClassEnumeration S) :
    CoversClasses (S := S) (representatives normal) enumeration.successors where
  sound := enumeration.sound
  covers x y step := by
    obtain ⟨v, member, eq⟩ := enumeration.complete x y step
    exact ⟨v, member, ((normal.complete _ _).mp eq).symm⟩

namespace Rho

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.HennessyMilnerRho

abbrev canonical := representatives rhoCanonicalEquationNormalizer

theorem covers : CoversClasses (S := rhoLanguageDefGSLT) canonical canonicalSuccessorList :=
  covered rhoCanonicalEquationNormalizer rhoSuccessorClassEnumeration

local instance : DecidableEq rhoLanguageDefGSLT.Term := inferInstanceAs (DecidableEq RhoProcess)

/-- One unit of depth counts one ρ reaction modulo the process equations.
All class-internal reactions remain visible at their original depth. -/
theorem exact_depth (n : Nat) (s t : RhoProcess) :
    t ∈ atDepth (S := rhoLanguageDefGSLT) canonical canonicalSuccessorList .canonical n (canonical.normalize s) ↔
      ∃ u, TierLattice.StepsIn rhoLanguageDefGSLT n s u ∧ canonical.normalize u = t :=
  mem_atDepth_canonical canonical canonicalSuccessorList covers n s t

end Rho
end Mettapedia.GSLT.Compilation.CollectionQuotientSearch
