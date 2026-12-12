module

public import Mettapedia.GSLT.LanguageDef.CostStaticPlanCanonicalAlignment
public import Mettapedia.GSLT.LanguageDef.CostStaticPlanProvenancedReification
public import Mettapedia.GSLT.LanguageDef.Cost.Construction
public import Mettapedia.GSLT.LanguageDef.Cost.Layer.Category
public import Mettapedia.GSLT.LanguageDef.Cost.Layer.Path
public import Mettapedia.GSLT.LanguageDef.QuoteBoundaryDivergence
public import Mettapedia.GSLT.LanguageDef.ColourTagSeparation
public import Mettapedia.GSLT.LanguageDef.TwoDepthRestorationApex
public import Mettapedia.GSLT.LanguageDef.GradedLanguageDef
public import Mettapedia.Algebra.WorkSpan
public import Mettapedia.Algebra.WorkSpanInformationLoss
public import Mettapedia.Algebra.ResourceValuations
public import Mettapedia.Algebra.ReceiptSchemaAdequacy
public import Mettapedia.Algebra.OccurrenceIdentity
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryMatchedFramesProvenancedAlignment
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostIterationPolicyCorollary
-- The cost layer endgame: the provider and seal over the four restoration obligations,
-- together with the modules that reduce or refute the routes into them.
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryProviderObligations
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryProviderBuilt
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryBichromaticClosure
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryCrossColorRestoration
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryExposureBridge
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryForeignBoundaryWitness
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryLeafDichotomyProbe
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryCrossColorQuadrantCanary
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryCrossColorLeafHinge
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryCrossColorCallbackCanary
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryCrossColorProCanary
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryDescent
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryVariableLeafRoutes
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryCrossColorLeafExposure
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryCrossColorExposureProvider
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryCollapsingPlanStopRestoration
public import Mettapedia.GSLT.LanguageDef.CostAuthoredAtom
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryNonBoundaryPlanStop
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryQuoteParallelCells
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryBoundarySideCell
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryQuoteBoundaryAlignment
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryResidualSwitchboard
public import Mettapedia.OSLF.MeTTaIL.ReflectiveCanonicalStopFvarAbsorption
public import Mettapedia.GSLT.LanguageDef.CostRestorationFvarPairLeaf
public import Mettapedia.GSLT.LanguageDef.CostSourceVariableKeyAgreement
public import Mettapedia.GSLT.LanguageDef.CostBoundaryNameAgreement
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostHereditaryForeignResidualSpine
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostInhabitationLedger

/-!
# The Cost theory, one import

One import for consumers of the Cost theory.  This is the *intended* API:
importing anything else from the lane means reaching past this module, and
is a signal either that it is missing something or that the
consumer is depending on an internal.

```
  PLAN            CostStaticPlanCanonicalAlignment   (aggregator over
                                                      carriers / lockstep /
                                                      parallel-children /
                                                      producers)
  REIFICATION     CostStaticPlanProvenancedReification
  LAYER CONSTRUCTION Cost.Construction                  (Cost.CompactOpenNormalizer.Laws)
  GRADING         GradedLanguageDef                  (spend / weigh / choose)
  VALUATION       Algebra.WorkSpan                   (+ InformationLoss negatives)
  RESOURCES       Algebra.ResourceValuations         (energy/comm; allocation does NOT fit)
  REPLAY ABI      Algebra.ReceiptSchemaAdequacy      (what a receipt must record)
  OCCURRENCES     Algebra.OccurrenceIdentity         (values never determine correspondence)
  ρ PROVENANCE    CostHereditaryMatchedFramesProvenancedAlignment
  cost-layer iteration BOUNDARY  CostIterationPolicyCorollary       (rhoCostLayerIteration_boundary_package)
  QUOTE BOUNDARY  QuoteBoundaryDivergence            (the two reset disciplines)
  COLOUR TAGS     ColourTagSeparation                (base ≠ wrapped, so the gap is live)
  APEX (2-INDEX)  TwoDepthRestorationApex            (TwoDepthApex + embedding)
```

## The two quotation disciplines

A multi-presentation profile carries two notions of "quotation boundary":
restoration resets at *any* presentation's quote, keying resets only at
*this declaration's*.  `QuoteBoundaryDivergence` proves they diverge at a
foreign quote, and that no single depth index can follow both.
`TwoDepthRestorationApex` carries them separately, with the one-index
apex embedded as its diagonal under the agreement hypothesis.

## Deliberate exclusions

The uncorrected reified-stop path (`CostStaticPlanCanonicalReifiedStop`
and its congruence) is **not** re-exported: its replacement is
`CostStaticPlanProvenancedStop`, whose `sourceFVar` arm carries membership
evidence on both sides.  No compatibility alias is provided, deliberately.

## Status

Green as imported here.  The umbrella exports the unconditional,
proof-relevant `rhoHereditaryCostLayer : Cost.Layer`.
`Cost.Construction` supplies the laws structure and the ρ development
supplies every terminal it needs.

The per-colour semantic-cut provider is proved from four node-local
obligations by
`rhoCanonicalStaticPair_hasSemanticCut_of_exposureA2x`, and the
domain object follows by
`rhoHereditaryCostLayer_ofExposureRestorationObligations`.  The four
inputs are

* `RhoAlignedPlanStops.HaveCommonRestoration`,
* `RhoCollapsingPlanStops.HaveCommonRestoration`,
* `RhoCollapsingCrossColorViewsLeafExposuresInDomain`,
* `RhoCollapsingLeaf.HasExposure`,

each quantified over both colours, and all four are inhabited.  They are
stated in *apex* form on the
static branches because that is the evidence the cut constructors actually
consume: `leftStaticEnclosing` asks for a `RhoMatchedStaticFramesApex`, not
for whole-frame restoration alignment.  The exported domain object packages
the four inhabitants through the restoration provider.

Two routes are retained but **non-critical**, and must not be mistaken for
the live path:

* the *source-form* residual (`RhoAlignedViewsRestorationAlignedInDomain`
  and `RhoStaticNonBoundaryPlanStopSourceAligned`) is strictly stronger than
  its consumer requires, with no route back — see the note in
  `CostHereditaryAlignedRestoration`.  Its cell analysis remains useful and
  its source-variable cells are proved;
* the three-classification route to `RhoCollapsingLeaf.HasExposure` is
  **refuted**: `not_rhoCollapsingLeafClassifications` shows its hypotheses
  are jointly uninhabited, because `RhoCollapsingApplyLeafBoundary` is false
  at both colours (`not_rhoCollapsingApplyLeafBoundary`, witnessed by the
  empty parallel, whose canonical form is the declared unit — an application
  — at a node carrying no boundary at all).  The implication itself is valid
  and therefore compiles; it is nonetheless unusable, and obligation B must
  be reached through its route types with the partner's
  `rootIsStatic = false` premise retained.

On the foreign-colour arm: `QuoteBoundaryDivergence` and
`ColourTagSeparation` establish that the restoration and keying disciplines
differ at a foreign quote, and that this is live for every two-colour Cost
language.  That does **not** make the one-index apex unsatisfiable — it is
inhabited at every depth, and its foreign-quote application case is proved by
`CommonRestorationApex.of_canonicalRootAligned_languageQuoteHead`.  A second
index is required only at bare `parallel`, where the apex's index is also a
canonicalization depth; `TwoDepthRestorationApex` supplies it there.

`CommonRestorationApex.toTwoDepth` is **not** a migration route over Cost:
its `QuoteStatusAgrees` premise is refuted by `not_quoteStatusAgrees_costStatic`.
-/

@[expose] public section
