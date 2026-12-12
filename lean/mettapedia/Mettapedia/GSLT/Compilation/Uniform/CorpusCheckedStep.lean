module

public import Mettapedia.GSLT.Compilation.Uniform.CheckedStep
public import Mettapedia.GSLT.Corpus.MicromathKernel
public import Mettapedia.GSLT.Corpus.CollectionNestedGuardedPetri
public import Mettapedia.GSLT.Corpus.LocalAssumptionSearch
public import Mettapedia.GSLT.Corpus.NetworkBackpressure

/-!
# The authored presentations run on the engine pass the checked entry

Five authored presentations are run on the reference engine directly, outside the checked entry: the kernel of
Micromath, the nested guarded Petri net, search under local assumptions, the events of tcalc and the network service at
the tcalc boundary. Each passes the well-formedness check against the relation signatures that elaboration infers for
it, so on each, at every term and in every relation environment, the checked entry answers with the engine's reducts
(`CheckedStep.step?_eq_some_iff`): every such run is a run of the checked entry.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.CorpusCheckedStep

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv rewriteStepWithPremisesUsing)
open CheckedStep (step? step?_eq_some_iff)
open Mettapedia.GSLT.Corpus (micromath micromathSignatures guardedPetri guardedPetriSignatures localSearch
  tcalcEvents tcalcSignatures networkService)

theorem micromath_checked (relations : RelationEnv) (term : Pattern) :
    step? micromathSignatures relations micromath term =
      some (rewriteStepWithPremisesUsing relations micromath term) :=
  step?_eq_some_iff.mpr ⟨by decide_cbv, rfl⟩

theorem guardedPetri_checked (relations : RelationEnv) (term : Pattern) :
    step? guardedPetriSignatures relations guardedPetri term =
      some (rewriteStepWithPremisesUsing relations guardedPetri term) :=
  step?_eq_some_iff.mpr ⟨by decide_cbv, rfl⟩

theorem localSearch_checked (relations : RelationEnv) (term : Pattern) :
    step? [] relations localSearch term = some (rewriteStepWithPremisesUsing relations localSearch term) :=
  step?_eq_some_iff.mpr ⟨by decide_cbv, rfl⟩

theorem tcalcEvents_checked (relations : RelationEnv) (term : Pattern) :
    step? tcalcSignatures relations tcalcEvents term =
      some (rewriteStepWithPremisesUsing relations tcalcEvents term) :=
  step?_eq_some_iff.mpr ⟨by decide_cbv, rfl⟩

theorem networkService_checked (relations : RelationEnv) (term : Pattern) :
    step? tcalcSignatures relations networkService term =
      some (rewriteStepWithPremisesUsing relations networkService term) :=
  step?_eq_some_iff.mpr ⟨by decide_cbv, rfl⟩

end Mettapedia.GSLT.Compilation.Uniform.CorpusCheckedStep
