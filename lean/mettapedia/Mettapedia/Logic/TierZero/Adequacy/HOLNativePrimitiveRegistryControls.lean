module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveRegistryHistory
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchInstanceControls

/-! Independent fixed-world controls for primitive allocation licensing. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveRegistryControls
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeSignature HOLNativeInference
open HOLNativeHosted

/-- REFLEXIVITY constructs three levels of the equality spine. A receiver
whose equality slot instead declares bool refuses that fresh head. Both
runs see exactly the same raw theorem and graph. -/
def equalityPublication : Bool := (do
  let (g,a) ← mkType {} (.var (.global "A"))
  let (g,b) := boolTy g
  let (g,inner) ← mkArrow g a b
  let (g,schema) ← mkArrow g a inner
  let (g,p) ← mkFree g (.global "p") b
  let reg : Registry := ⟨#[2,0],#[schema]⟩
  let wrong : Registry := ⟨#[2,0],#[b]⟩
  let out ← step #[] ⟨g,#[],#[]⟩ ⟨.refl p,[],("schema",0)⟩
  let published ← view out 0
  let rolesCorrect := licensedGraph reg g && licensedGraph reg out.graph
  return rolesCorrect && !licensedGraph wrong g && !licensedGraph wrong out.graph &&
    out.graph.terms.size > g.terms.size &&
    licensedSince reg g.types.size g.terms.size out.graph &&
    !licensedSince wrong g.types.size g.terms.size out.graph &&
    (destEq? out.graph published.conclusion == some (p,p))).getD false

#guard equalityPublication

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveRegistryControls
