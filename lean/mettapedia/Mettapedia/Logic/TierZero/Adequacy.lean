module

public import Mettapedia.Logic.TierZero.Adequacy.MM0
public import Mettapedia.Logic.TierZero.Adequacy.MM0Worlds
public import Mettapedia.Logic.TierZero.Adequacy.HOLPres
public import Mettapedia.Logic.TierZero.Adequacy.HOLWorlds
public import Mettapedia.Logic.TierZero.Adequacy.HOLEnc
public import Mettapedia.Logic.TierZero.Adequacy.HOLOps
public import Mettapedia.Logic.TierZero.Adequacy.CertificateGSLT
public import Mettapedia.Logic.TierZero.Adequacy.CertificateGSLTControls
public import Mettapedia.Logic.TierZero.Adequacy.NativeRulePresentations

public import Mettapedia.Logic.TierZero.Adequacy.MMBCompiler
public import Mettapedia.Logic.TierZero.Adequacy.MM0HOLEquality
public import Mettapedia.Logic.TierZero.Adequacy.Dedukti
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeViews
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeBindingPlaces
public import Mettapedia.Logic.TierZero.SideEvidenceDAG
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonManifest
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeContentHash
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonBorrowedInference
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLazyLocal
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLocalSoundness
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonIndexEvidence
public import Mettapedia.Logic.TierZero.Adequacy.MicromathFrames
public import Mettapedia.Logic.TierZero.Adequacy.MicromathIndexedReplay
public import Mettapedia.Logic.TierZero.Adequacy.MicromathProfileMap
public import Mettapedia.Logic.TierZero.Adequacy.MicromathLeibniz
public import Mettapedia.Logic.TierZero.Adequacy.MicromathGrantSlice
public import Mettapedia.Logic.TierZero.Adequacy.MicromathCitedExchange
public import Mettapedia.Logic.TierZero.Adequacy.MicromathModuleCrossing
public import Mettapedia.Logic.TierZero.Adequacy.SuperpositionInterpretation
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphImports
public import Mettapedia.Logic.TierZero.Adequacy.HOLBindingCompilation
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHostedSoundness
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalTrans
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalBeta
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeViews
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeFixedTheory
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHOLLightSession
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredDeclarationComplete
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection
public import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaScopes
public import Mettapedia.Languages.HOLLight.NativeAxiomUnion
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightOccurrenceHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresKernel
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresControls
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtKernel
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtControls
public import Mettapedia.Logic.TierZero.Adequacy.RhoPresAdequacy
public import Mettapedia.Logic.TierZero.Adequacy.RhoPresControls
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresDeclCore
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresDeclControls

/-!
# Adequacy of the tier-0 kernel for proof systems

* `Adequacy.MM0`: Mettapedia's MM0 kernel. Bound variables are scope formals and regular
  variables are names over their dependencies' names, so the names in an encoded term are its MM0
  support; `derivable_iff_derives` and `kernel_accepts_iff_derives`.
* `Adequacy.MM0Worlds`: MM0 claims with bound variables as worlds of the logical framework, for
  running the Lean kernel and the MeTTa kernel on identical inputs (`Controls.nfWorld`).
* `Adequacy.HOLPres`: HOL Light's kernel (`fusion.ml`) as rules, `holRules`, with its extension
  operations as rule generators. For the ten source operations under an explicit axiom policy,
  `NativeRulePresentations.holLight` gives exact acceptance on the shared walk.
* `Adequacy.HOLWorlds`: HOL Light proofs as worlds of the logical framework (`Controls.holWorld`:
  the ten primitive inferences, `TRUTH` from `T_DEF`, and refused controls).
* `Adequacy.HOLEnc`: the specification's HOL Light types and de Bruijn terms as kernel terms
  (`encTy`, `encDB`, `EncSet`); encoded checked terms are locally closed; the type encoding is
  injective over a signature.
* `Adequacy.HOLOps`: the kernel's `open` is the specification's beta instantiation on encoded
  terms (`openT_encDB`).
* `NativeRulePresentations` compares the same walk to MM0, HOL Light, Megalodon and Micromath
  at their native proof judgments. The HOL policy comparison retains axiom provenance.
* `CertificateGSLT` characterizes all open GSLT proof judgments and identifies closed
  acceptance with an actual run of the protected Transform authority system.
* `Adequacy.LeanPres`: Lean's core logic, lean4lean's `VEnv.IsDefEq`, as rules with the
  environment's constants and equations as owner-admitted generators; `derivable_iff_isDefEq`,
  `accepts_iff_isDefEq`.
* `Adequacy.LeanPresExt`: Lean's extensions (`let`, literals, projections, structure eta,
  environment equations) beside the core, whose quotient computation is a core equation installed
  by the quotient's declaration, adequate both ways to the
  typed specification `Languages.Lean.Spec`; `derivable_iff_typedDefEq`,
  `accepts_iff_typedDefEq`.
* `Adequacy.LeanPresDecl`: declarations as owner-admitted rule generators: the owner's walk reaches
  exactly the admitted environments, the rule table only grows, and adequacy holds in every
  admitted environment.
* `Adequacy.RhoPres`: the rho calculus as rules, adequate both ways to its reference semantics
  for sealed closed processes: structural congruence, name equivalence, substitution, steps
  and runs.
-/

@[expose] public section
