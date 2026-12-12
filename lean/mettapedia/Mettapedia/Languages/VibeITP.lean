module

public import Mettapedia.Languages.VibeITP.Spec.Basic
public import Mettapedia.Languages.VibeITP.Spec.Kernel
public import Mettapedia.Languages.VibeITP.Spec.Derivation
public import Mettapedia.Languages.VibeITP.Spec.Instr
public import Mettapedia.Languages.VibeITP.Spec.Encode
public import Mettapedia.Languages.VibeITP.Spec.Protocol
public import Mettapedia.Languages.VibeITP.Spec.Controls
public import Mettapedia.GSLT.LanguageDef.FirstOrderRules
public import Mettapedia.Languages.VibeITP.Presentation.Syntax
public import Mettapedia.Languages.VibeITP.Presentation.Rules
public import Mettapedia.Languages.VibeITP.Presentation.Package
public import Mettapedia.Languages.VibeITP.Presentation.Authority
public import Mettapedia.Languages.VibeITP.Presentation.Decode
public import Mettapedia.Languages.VibeITP.Presentation.Instances
public import Mettapedia.Languages.VibeITP.Presentation.SpecFacts
public import Mettapedia.Languages.VibeITP.Presentation.Meaning
public import Mettapedia.Languages.VibeITP.Presentation.RuleShapes
public import Mettapedia.Languages.VibeITP.Presentation.Theory
public import Mettapedia.Languages.VibeITP.Presentation.SoundArith
public import Mettapedia.Languages.VibeITP.Presentation.SoundTerms
public import Mettapedia.Languages.VibeITP.Presentation.SoundTheorems
public import Mettapedia.Languages.VibeITP.Presentation.SoundDefinitions
public import Mettapedia.Languages.VibeITP.Presentation.SoundAdmissions
public import Mettapedia.Languages.VibeITP.Presentation.KernelSoundness
public import Mettapedia.Languages.VibeITP.Presentation.Validation
public import Mettapedia.Languages.VibeITP.Presentation.Soundness
public import Mettapedia.Languages.VibeITP.Presentation.TermShape
public import Mettapedia.Languages.VibeITP.Presentation.CompleteArithmetic
public import Mettapedia.Languages.VibeITP.Presentation.CompleteLists
public import Mettapedia.Languages.VibeITP.Presentation.CompleteTerms
public import Mettapedia.Languages.VibeITP.Presentation.OperationsWf
public import Mettapedia.Languages.VibeITP.Presentation.CompleteLiterals
public import Mettapedia.Languages.VibeITP.Presentation.CompleteShift
public import Mettapedia.Languages.VibeITP.Presentation.CompleteSubstitution
public import Mettapedia.Languages.VibeITP.Presentation.CompleteInstantiation
public import Mettapedia.Languages.VibeITP.Presentation.CompleteDefinitions
public import Mettapedia.Languages.VibeITP.Presentation.DerivedTermShape
public import Mettapedia.Languages.VibeITP.Presentation.CompleteCorrespondence
public import Mettapedia.Languages.VibeITP.Presentation.KernelControls
public import Mettapedia.Languages.VibeITP.Presentation.OSLFBridge
public import Mettapedia.Languages.VibeITP.CheckingMachine

@[expose] public section

/-!
# Vibe-ITP

An independent specification of the Vibe-ITP proof kernel and its binary
checker protocol (`Spec`), and the kernel as an admitted SemanticService rule package
with soundness, constructive completeness, exact term-operation correspondence
and raw-article controls (`Presentation`). Static kernel derivability is
equivalent to acceptance by the actual theory-extended SemanticService checker.
-/

end
