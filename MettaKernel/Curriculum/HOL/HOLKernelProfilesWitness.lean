import Mettapedia.GSLT.LanguageDef.HOLKernelProfiles

/-!
# HOL Kernel Profile Witnesses

The HOL4 and HOL Light profiles use root rewrites with side conditions
from the admitted logic layer. The checks compare the resulting terms
and test the supplied proof articles, including negative examples.
Article consistency alone does not establish proof-checker adequacy.
-/

namespace Mettapedia.MettaKernel.Curriculum.HOLKernelProfilesWitness

open Mettapedia.GSLT.LanguageDef.HOLKernelProfiles
open Mettapedia.OSLF.MeTTaIL.ScopedReduction

#guard
    hol4LogicRelationEnv.tuples "isBool" [A] == [[A], [B], [AndAA]]

#guard
    hol4NoLogicRelationEnv.tuples "isBool" [A] == []

#guard
    rewriteStepWithPremisesUsing hol4LogicRelationEnv hol4LcfKernel hol4DischWitness ==
      [hol4DischResult]

#guard
    rewriteStepWithPremisesUsing hol4NoLogicRelationEnv hol4NoLogic hol4DischWitness ==
      []

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel hol4DischWitness ==
      []

#guard
    rewriteStepWithPremisesUsing hol4LogicRelationEnv hol4LcfKernel hol4MPWitness ==
      [hol4MPResult]

#guard
    rewriteStepWithPremisesUsing hol4LogicRelationEnv hol4LcfKernel hol4BadMPWitness ==
      []

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel hol4MPWitness ==
      []

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel holLightReflWitness ==
      [holLightReflResult]

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel holLightBadEqMPWitness ==
      []

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel holLightAssumeAWitness ==
      [holLightAssumeAResult]

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel holLightConjAAWitness ==
      [holLightConjAAResult]

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel holLightConjunct1AAWitness ==
      [holLightConjunct1AAResult]

#guard
    (rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel
      holLightDischAACoreWitness).contains holLightDischAACoreResult

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel holLightImpDefAAWitness ==
      [holLightImpDefAAResult]

#guard
    (rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel
      holLightSelfImpWitness).contains holLightSelfImpResult

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel
      holLightPrimitiveDischShortcutWitness == []

#guard
    rewriteStepWithPremisesUsing holLightLogicRelationEnv holLightEqKernel
      holLightBadSelfImpWitness == []

#guard
    checkProofArticleWithEnv hol4LogicRelationEnv hol4LcfKernel 4 hol4SelfMPArticle

#guard
    checkProofArticleWithEnv holLightLogicRelationEnv holLightEqKernel 4 hol4SelfMPArticle == false

#guard
    checkProofArticleWithEnv hol4LogicRelationEnv hol4LcfKernel 2 hol4BadMPArticle == false

#guard
    checkProofArticleWithEnv holLightLogicRelationEnv holLightEqKernel 6 holLightSelfImpArticle

#guard
    checkProofArticleWithEnv hol4LogicRelationEnv hol4LcfKernel 6 holLightSelfImpArticle == false

#guard
    checkProofArticleWithEnv holLightLogicRelationEnv holLightEqKernel 3
      holLightPrimitiveDischShortcutArticle == false

#guard
    checkProofArticleWithEnv holLightLogicRelationEnv holLightEqKernel 6
      holLightBadSelfImpArticle == false

#guard Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source.validate holLightEqKernel == []
#guard Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source.validate hol4LcfKernel == []

end Mettapedia.MettaKernel.Curriculum.HOLKernelProfilesWitness
