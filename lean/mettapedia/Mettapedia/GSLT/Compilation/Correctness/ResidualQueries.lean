module

public import Mettapedia.GSLT.Compilation.Correctness.CoreFreshnessLowering
public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryEquations
public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryFormations

/-!
# Residual tests at the checked boundary

The ordinary `l.toCore` read returns the checked object `c`.
`c.reductsUsing env`, `c.compile env`, `c.library env`, and `c.search env hints`
use its declaration namespace automatically. `AuthoredCompilation.compileAt`
performs the same compilation on each selected reading. The scoped
equation and firing results are `CoreLanguageDef.conversion_iff` and
`CoreLanguageDef.fires_iff`.

The public reader emits relation calls for every remaining name test.
Its output agrees literally with the resolved presentation exactly
when lexical dependency thinning had already discharged every test.
This comparison includes already resolved declarations and both lists
of clauses, down to bodies of quantified premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction
open OrderedQueries

theorem toCore_iff {l : LanguageDef.Source} {core : CoreLanguageDef} (h : l.toCore = .ok core) :
    core.language = core.presentation ↔ FreshnessLowering.ready l := by
  rw [← FreshnessLowering.presentation_iff h]
  exact ⟨fun eq => eq ▸ core.noPrimitive,
    fun clean => core.emitted.trans (already_lowered clean _)⟩

#print axioms toCore_iff

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
