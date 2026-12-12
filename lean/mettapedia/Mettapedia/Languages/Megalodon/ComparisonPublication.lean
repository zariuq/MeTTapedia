module

public import Mettapedia.Languages.Megalodon.ComparisonReceipt

@[expose] public section

/-!
# Publication with checked conversion evidence

A conversion article in the receiving theory relates the proposition of a
checked proof to the requested proposition. Admission uses that conversion
alongside the ordinary formation, freshness, and dependency checks.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText.Publication

open RuleModuleBindings (Name Tm)
open RuleModuleHoleSoundness (Deps)
open RuleModuleLazyConv
open KernelExactAdmission
open PlainConversion (defsOfTermTrie)
open ConversionEvidence (megalodonComp convLazy_isPropEnv_iff_tier0_proof)
open Mettapedia.Logic.TierZero (check)
open Mettapedia.Logic.TierZero.ComputedConversion (conversion)

theorem admitTheorem {theory : FullIdxThy} {name : Name} {proof : Pf} {source target : Tm}
    {direct resolved : Deps}
    (wellTyped : WellTypedEnv theory.te) (acyclic : DefAcyclic theory.te.tt)
    (sourceProtected : tmProt source = true) (targetProtected : tmProt target = true)
    (proofProtected : pfProt proof = true)
    (sourceTyped : TmIsPropEnv theory.te .z .nil source)
    (targetTyped : TmIsPropEnv theory.te .z .nil target)
    (inferred : PfLazy theory.te theory.kt.erase (.ctx .z .nil .nil) proof source)
    (article : Query.Article theory.te.tt)
    (replayed : check (P := conversion (megalodonComp (defsOfTermTrie theory.te.tt)))
      [] article.1 article.2 (erase source, erase target) = true)
    (fresh : FullFreshKnown theory name)
    (dependencies : PfDeps theory.kt proof direct) (resolves : DepsResolve theory.kt direct resolved) :
    FullAdmitStep theory
      { theory with nseq := .s theory.nseq
                    kt := ktPutMetaFn theory.kt name (.known target) .thm resolved } := by
  have equivalent := (convLazy_isPropEnv_iff_tier0_proof wellTyped acyclic
    sourceProtected targetProtected sourceTyped targetTyped).2 ⟨article.1, article.2, replayed⟩
  exact .admitThm fresh ⟨targetProtected, proofProtected, targetTyped, source, inferred, equivalent⟩
    dependencies resolves

#print axioms admitTheorem

end Mettapedia.Languages.Megalodon.ComparisonText.Publication
