import Mettapedia.Logic.TierZero.Adequacy.MM0
import Mettapedia.Logic.TierZero.Adequacy.MM0Worlds
import Mettapedia.Logic.TierZero.Adequacy.HOLPres
import Mettapedia.Logic.TierZero.Adequacy.HOLWorlds
import Mettapedia.Logic.TierZero.Adequacy.HOLEnc
import Mettapedia.Logic.TierZero.Adequacy.HOLOps
import Mettapedia.Logic.TierZero.Adequacy.CertificateGSLT
import Mettapedia.Logic.TierZero.Adequacy.CertificateGSLTControls
import Mettapedia.Logic.TierZero.Adequacy.NativeRulePresentations

import Mettapedia.Logic.TierZero.Adequacy.MMBCompiler
import Mettapedia.Logic.TierZero.Adequacy.MM0HOLEquality
import Mettapedia.Logic.TierZero.Adequacy.Dedukti
import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeViews
import Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations
import Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeBindingPlaces
import Mettapedia.Logic.TierZero.SideEvidenceDAG
import Mettapedia.Logic.TierZero.Adequacy.MegalodonManifest
import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeContentHash
import Mettapedia.Logic.TierZero.Adequacy.MegalodonBorrowedInference
import Mettapedia.Logic.TierZero.Adequacy.MegalodonLazyLocal
import Mettapedia.Logic.TierZero.Adequacy.MegalodonLocalSoundness
import Mettapedia.Logic.TierZero.Adequacy.MegalodonIndexEvidence
import Mettapedia.Logic.TierZero.Adequacy.MicromathFrames
import Mettapedia.Logic.TierZero.Adequacy.MicromathIndexedReplay
import Mettapedia.Logic.TierZero.Adequacy.MicromathProfileMap
import Mettapedia.Logic.TierZero.Adequacy.MicromathLeibniz
import Mettapedia.Logic.TierZero.Adequacy.MicromathGrantSlice
import Mettapedia.Logic.TierZero.Adequacy.MicromathCitedExchange
import Mettapedia.Logic.TierZero.Adequacy.MicromathModuleCrossing
import Mettapedia.Logic.TierZero.Adequacy.SuperpositionInterpretation
import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphImports
import Mettapedia.Logic.TierZero.Adequacy.HOLBindingCompilation
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHostedSoundness
import Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalTrans
import Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalBeta
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeViews
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeFixedTheory
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHOLLightSession
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredDeclarationComplete
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection
import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaScopes
import Mettapedia.Languages.HOLLight.NativeAxiomUnion
import Mettapedia.Logic.TierZero.Adequacy.HOLLightOccurrenceHistory

/-!
# Adequacy of the tier-0 kernel for proof systems

* `Adequacy.MM0`: Mettapedia's MM0 kernel. Bound variables are scope formals and regular
  variables are names over their dependencies' names, so the names in an encoded term are its MM0
  support; `derivable_iff_derives` and `kernel_accepts_iff_derives`.
* `Adequacy.MM0Worlds`: MM0 claims with bound variables as kernel-v2 worlds, for running the Lean
  kernel and the MeTTa kernel on identical inputs (`Controls.nfWorld`).
* `Adequacy.HOLPres`: HOL Light's kernel (`fusion.ml`) as rules, `holRules`, with its extension
  operations as rule generators. For the ten source operations under an explicit axiom policy,
  `NativeRulePresentations.holLight` gives exact acceptance on the shared walk.
* `Adequacy.HOLWorlds`: HOL Light proofs as kernel-v2 worlds (`Controls.holWorld`: the ten
  primitive inferences, `TRUTH` from `T_DEF`, and refused controls).
* `Adequacy.HOLEnc`: the specification's HOL Light types and de Bruijn terms as kernel terms
  (`encTy`, `encDB`, `EncSet`); encoded checked terms are locally closed; the type encoding is
  injective over a signature.
* `Adequacy.HOLOps`: the kernel's `open` is the specification's beta instantiation on encoded
  terms (`openT_encDB`).
* `NativeRulePresentations` compares the same walk to MM0, HOL Light, Megalodon and Micromath
  at their native proof judgments. The HOL policy comparison retains axiom provenance.
* `CertificateGSLT` characterizes all open GSLT proof judgments and identifies closed
  acceptance with an actual run of the protected Transform authority system.
-/
