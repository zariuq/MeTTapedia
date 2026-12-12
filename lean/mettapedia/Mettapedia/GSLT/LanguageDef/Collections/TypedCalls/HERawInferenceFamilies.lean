module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypes
public import Mettapedia.Languages.MeTTa.HE.RawReducedTypes
public import Mettapedia.Languages.MeTTa.HE.AtomComparison

@[expose] public section

/-!
# Serving recursive HE type families with raw binding classes

The same service is used by imported operator inference and by the
completed (non-symbolic) operand profile. The symbolic iterator does not
need to complete a recursive comparison to deliver its earlier prefix.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERawInferenceFamilies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open HEInferenceFamilies (Matcher)
open HEImportedPullApplicability (TypeSource)
open RawBindingScopeExit (Frame)

def matcher (object : RawReducedTypes.UndefinedObject) (profile : RawBindingReconciliation.Profile)
    (comparisonDepth : Nat) : Matcher Frame :=
  ⟨[],RawReducedTypes.compare object profile comparisonDepth,RawReducedTypes.readRange⟩

def source (object : RawReducedTypes.UndefinedObject) (profile : RawBindingReconciliation.Profile)
    (comparisonDepth : Nat) (external : RetainedTypePayloads.ExternalView) (freshName : String)
    (alpha : Atom → Atom → Bool) (probes : Nat) : TypeSource Frame :=
  { external := external
    freshName := freshName
    comparisons := .structural alpha
    probes := probes
    matcher := matcher object profile comparisonDepth }

/-- The default grounding-space instance uses the ordered query for both
annotations and supertypes. It does not freshen the resulting type again:
the space has already opened the stored occurrence. -/
def indexedSource (object : RawReducedTypes.UndefinedObject) (profile : RawBindingReconciliation.Profile)
    (comparisonDepth : Nat) (external : RetainedTypePayloads.ExternalView) (freshName : String)
    (ground : AtomComparison.GroundEquality) (probes : Nat) : TypeSource Frame :=
  { external := external
    freshName := freshName
    comparisons := ⟨AtomComparison.literal ground,AtomComparison.equivalent ground⟩
    probes := probes
    matcher := matcher object profile comparisonDepth
    lookup := some (HEImportedRawTypes.lookup freshName) }

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERawInferenceFamilies

end
