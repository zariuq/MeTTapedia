module

public import Mettapedia.OSLF.CoreMain
public import Mettapedia.OSLF.Framework.AssumptionNecessity
public import Mettapedia.OSLF.Framework.NTTClaimTracker

/-!
# Paper-Claim Tracker

One row per verifiable claim in the three OSLF source papers.
Each row references a concrete Lean theorem or counterexample.

Important scope note:
- NTT rows below are the OSLF-facing NTT subset.
- Strict theorem-number keyed NTT parity is tracked separately in
  `Mettapedia/OSLF/Framework/NTTClaimTracker.lean`.

## Papers
- [OSLF] Meredith & Stay, "Operational Semantics in Logical Form"
- [NTT] Williams & Stay, "Native Type Theory" (ACT 2021)
- [TOGL] Meredith & Radestock, "A Formal Theory of Graphs"
-/

@[expose] public section

namespace Mettapedia.OSLF.Framework.PaperClaimTracker

/-- Status of a paper-level claim relative to the Lean formalization. -/
inductive ClaimStatus where
  | proven          -- fully formalized as a theorem
  | assumptionScoped -- proven under explicit, necessity-audited assumptions
  | counterexample  -- paper claim is too strong; counterexample shows failure
  | partiallyFormalized -- related endpoint exists, but full source action or laws do not
  deriving DecidableEq, Repr

/-- A single paper claim with its formalization status. -/
structure PaperClaim where
  paper : String
  loc : String        -- paper section/theorem number
  claim : String
  leanRef : String
  status : ClaimStatus
  deriving DecidableEq, Repr

/-- All verifiable claims from the three OSLF papers. -/
def paperClaimList : List PaperClaim :=
  -- OSLF paper (oslf.pdf)
  [ ⟨"oslf.pdf", "Def 1", "Rewrite system: sorts, terms, one-step reduction",
    "RewriteSystem", .proven⟩
  , ⟨"oslf.pdf", "§3", "Step-future operator ◇",
    "semanticDiamond / langDiamond", .proven⟩
  , ⟨"oslf.pdf", "§3", "Step-past operator □",
    "semanticBox / langBox", .proven⟩
  , ⟨"oslf.pdf", "§4", "Galois connection ◇ ⊣ □",
    "semanticGalois / langGalois", .proven⟩
  , ⟨"oslf.pdf", "§6", "OSLF type system output (frame + modalities)",
    "OSLFTypeSystem / langOSLF", .proven⟩
  , ⟨"oslf.pdf", "Thm 1", "Behavioral equiv → same native types (forward)",
    "theorem1_substitutability_forward", .proven⟩
  , ⟨"oslf.pdf", "Thm 1", "Full substitutability equivalence (image-finite)",
    "theorem1_substitutability_imageFinite; necessity: AssumptionNecessity.not_global_hPredFinite_rhoStep", .assumptionScoped⟩
  , ⟨"oslf.pdf", "§11", "ρ-calculus instance",
    "rhoOSLF", .proven⟩
  , ⟨"oslf.pdf", "§11", "λ-calculus instance",
    "lambdaOSLF", .proven⟩
  , ⟨"oslf.pdf", "§11", "Petri net instance",
    "petriOSLF", .proven⟩
  , ⟨"oslf.pdf", "§12.1", "Compile-time firewall worked example",
    "compile_time_firewall_worked_example", .proven⟩
  , ⟨"oslf.pdf", "§12.2", "Race detection worked example",
    "race_detection_worked_example", .proven⟩
  , ⟨"oslf.pdf", "§12.3", "Secrecy worked example",
    "secrecy_worked_example", .proven⟩
  , ⟨"oslf.pdf", "§13.1", "Dependent/parametric type extension",
    "DepHolds / depHolds_subst / depPi_intro / depPi_elim / depSigma_intro / depSigma_elim / SortParamHolds / sortParamHolds_instantiate / askDep_proved / askDep_refuted / askSortParam_proved / askSortParam_refuted", .proven⟩
  -- Native Type Theory paper (Native_Type_Theory.pdf), OSLF-facing subset
  , ⟨"NTT.pdf", "§3", "Native type = (sort, predicate) pair",
    "NativeTypeOf / NativeType / NativeTypeFiber", .proven⟩
  , ⟨"NTT.pdf", "§3-§5 (endpoint subset)", "Full presheaf Grothendieck category endpoint",
    "fullPresheafGrothendieckCategory", .proven⟩
  , ⟨"NTT.pdf", "§3-§5 (endpoint subset)", "Scoped ↔ full presheaf comparison endpoint",
    "scoped_full_scoped_obj_roundtrip / full_route_restriction_equivalence_package", .proven⟩
  , ⟨"NTT.pdf", "§4 (fiber-logic subset)", "Internal language: ⊤/⊥/∧/∨ in fibers",
    "topos_full_internal_logic_bridge_package", .proven⟩
  , ⟨"NTT.pdf", "§4 (fiber-logic subset)", "Frame-derived →/¬ in fibers",
    "topos_full_internal_logic_bridge_package (Heyting clause)", .proven⟩
  , ⟨"NTT.pdf", "§4 (endpoint subset)", "Representable Π/Σ transport package; closure/fixpoint wrappers require their own strength and transport hypotheses, not general evidence-to-strength",
    "topos_representable_patternPred_piSigma_transport_pack_via_rulePack / topos_representable_patternPred_piSigma_transport_via_rulePack / topos_representable_patternPred_piSigma_transport_pack_via_prop12 / topos_representable_patternPred_piSigma_transport_via_prop12_pack / canonical_rulePack_transport_pack_and_fixpoint_endpoint_of_goal / canonical_prop12_transport_pack_and_fixpoint_endpoint_of_goal / canonical_rulePack_transport_pack_and_fixpoint_endpoint_of_transportGoal / canonical_prop12_transport_pack_and_fixpoint_endpoint_of_transportGoal / canonical_rulePack_transport_piSigma_and_fixpoint_of_transportGoal / canonical_prop12_transport_piSigma_and_fixpoint_of_transportGoal", .proven⟩
  , ⟨"NTT.pdf", "§5", "Theory translation by presheaf precomposition; Π/Ω preservation needs additional hypotheses",
    "LogicalTransport.restrictPresheaves / restrictPredicate / restrictPredicate_preimage / restrictPredicate_image / restrict_implication_le / restrict_forall_le / LiftsRestrictions; ClassifierRestriction.comparison / characteristic / comparisonIso; PresheafTheoryActionControls.Reversal.implication_not_preserved", .proven⟩
  , ⟨"NTT.pdf", "§5", "Colax Π/Σ/Prop rules for the source theory-translation action",
    "LogicalTransport.restrict_implication_le / restrict_forall_le / restrict_implication_eq / restrict_forall_eq; PresheafNativeLogicalAction.sum_family_composition / product_family_composition / truthDisplay / characteristic_contextual_square; NTTClaimTracker Sec 5", .proven⟩
  -- TOGL paper (togl.pdf)
  , ⟨"togl.pdf", "§2", "Graph reduction structure",
    "reductionGraphObjUsing", .proven⟩
  , ⟨"togl.pdf", "§3", "Graph-modal bridge: edges ↔ ◇/□",
    "togl_graph_modal_bridge_package", .proven⟩
  , ⟨"togl.pdf", "§4", "N-step graph paths ↔ n-fold relational composition",
    "graphChainN_iff_relCompN", .proven⟩
  , ⟨"togl.pdf", "§4", "Modal iteration ◇ⁿ ↔ graph chains",
    "diamondIterN_iff_graphChainN", .proven⟩
  , ⟨"togl.pdf", "§5", "Internal subfunctor ↔ graph-object correspondence",
    "togl_internal_graph_correspondence_layer", .proven⟩
  ]

/-- Number of claims by status. -/
def claimCountByStatus (s : ClaimStatus) : Nat :=
  (paperClaimList.filter (fun c => c.status == s)).length

/-- No source action of this endpoint-subset inventory remains unresolved. -/
theorem paperClaimList_remaining_locations :
    (paperClaimList.filter (fun c => c.status == .partiallyFormalized)).map
      (fun c => (c.paper, c.loc)) = [] := by
  decide

/-- Count of fully proven claims. -/
theorem provenCount_eq : claimCountByStatus .proven = 26 := by decide

/-- Count of endpoint rows whose full source action remains unproved. -/
theorem partialCount_eq : claimCountByStatus .partiallyFormalized = 0 := by decide

/-- Count of assumption-scoped claims. -/
theorem assumptionScopedCount_eq : claimCountByStatus .assumptionScoped = 1 := by decide

/-- The OSLF-facing subset does not close the strict NTT source obligations. -/
theorem strictNTTParity_open :
    Mettapedia.OSLF.Framework.NTTClaimTracker.nttRemainingCount ≠ 0 :=
  Mettapedia.OSLF.Framework.NTTClaimTracker.fullNTTParity_open

/-! ## Code-Reference Anchors -/

-- Theory translation by precomposition
#check @Mettapedia.GSLT.Topos.LogicalTransport.restrictPredicate
#check @Mettapedia.GSLT.Topos.LogicalTransport.restrict_implication_le
#check @Mettapedia.GSLT.Topos.LogicalTransport.restrict_forall_le
#check @Mettapedia.GSLT.Topos.ClassifierRestriction.characteristic
#check @Mettapedia.GSLT.Topos.PresheafTheoryActionControls.Reversal.implication_not_preserved
#check @Mettapedia.TypeTheory.PresheafNativeLogicalAction.characteristic_contextual_square

-- OSLF core
#check @RewriteSystem
#check @OSLFTypeSystem
#check @Mettapedia.OSLF.Framework.TypeSynthesis.langDiamond
#check @Mettapedia.OSLF.Framework.TypeSynthesis.langBox
#check @Mettapedia.OSLF.Framework.TypeSynthesis.langGalois
#check @Mettapedia.OSLF.Framework.TypeSynthesis.langOSLF
#check @Mettapedia.OSLF.Framework.RhoInstance.rhoOSLF
#check @Mettapedia.OSLF.Framework.RhoInstance.rho_mathlib_galois
#check @Mettapedia.OSLF.Framework.Theorem1SubstitutabilityEquiv
#check @Mettapedia.OSLF.Framework.theorem1_substitutability_forward
#check @Mettapedia.OSLF.Framework.theorem1_substitutability_imageFinite
#check @Mettapedia.OSLF.Framework.RhoInstance.rhoOSLF
#check @Mettapedia.OSLF.Framework.LambdaInstance.lambdaOSLF
#check @Mettapedia.OSLF.Framework.PetriNetInstance.petriOSLF
#check @Mettapedia.OSLF.Framework.GeneratedTyping.dependent_parametric_generated_type_system_extension

-- Native Type Theory
#check @Mettapedia.OSLF.PresheafNativeType.NativeTypeFiber
#check @Mettapedia.OSLF.PresheafNativeType.fullPresheafGrothendieckCategory
#check @Mettapedia.OSLF.PresheafNativeType.scoped_full_scoped_obj_roundtrip
#check @Mettapedia.OSLF.PresheafNativeType.full_route_restriction_equivalence_package
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.topos_full_internal_logic_bridge_package
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.topos_representable_patternPred_piSigma_transport_via_rulePack
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.topos_representable_patternPred_piSigma_transport_pack_via_rulePack
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.topos_representable_patternPred_piSigma_transport_pack_via_prop12
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.topos_representable_patternPred_piSigma_transport_via_prop12_pack
#check @Mettapedia.OSLF.PresheafNativeType.TheoryMorphism.piOmega_translation_endpoint
#check @Mettapedia.OSLF.PresheafNativeType.TheoryMorphism.piSigmaOmegaProp_translation_endpoint
#check @Mettapedia.OSLF.PresheafNativeType.TheoryMorphism.piProp_colax_rules
#check @Mettapedia.OSLF.PresheafNativeType.TheoryMorphism.piSigmaProp_colax_rules

-- TOGL
#check @Mettapedia.OSLF.Framework.ToposReduction.reductionGraphObjUsing
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.togl_graph_modal_bridge_package
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.graphChainN_iff_relCompN
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.diamondIterN_iff_graphChainN
#check @Mettapedia.OSLF.Framework.ToposTOGLBridge.togl_internal_graph_correspondence_layer

-- Assumption necessity
#check @Mettapedia.OSLF.Framework.AssumptionNecessity.types_nonempty_necessary_for_piSigma
#check @Mettapedia.OSLF.Framework.AssumptionNecessity.hClosed_necessary_for_fragment
#check @Mettapedia.OSLF.Framework.AssumptionNecessity.not_global_hImageFinite_rhoCoreStarRel
#check @Mettapedia.OSLF.Framework.AssumptionNecessity.not_global_hPredFinite_rhoStep
#check @strictNTTParity_open

-- Unified endpoint
#check @Mettapedia.OSLF.coreMain_paper_parity_full_package

end Mettapedia.OSLF.Framework.PaperClaimTracker
