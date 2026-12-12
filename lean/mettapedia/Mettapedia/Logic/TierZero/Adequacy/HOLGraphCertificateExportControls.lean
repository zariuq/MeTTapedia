module

public import Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport
public import Mettapedia.Logic.TierZero.Adequacy.HOLGraphInferenceControls
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightBinderPublication
public import Mettapedia.Languages.HOLLight.ProofDataEncoding
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLGraphInferenceControls
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLLightBinderPublication
public meta import Mettapedia.Languages.HOLLight.ProofDataEncoding

/-! Live control on the complete five-inference stock binder publication.
The source corpus also covers the other primitive requests and refusal paths. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLGraphInference ProofExecution
open DefinitionAdapters SignatureFormation

protected abbrev binderCert := HOLLightBinderPublication.certificate
open Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport.Controls (binderCert)
protected abbrev binderClaim := HOLLightBinderPublication.claim .bool
open Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport.Controls (binderClaim)

theorem binder_roundtrip :
    let img := emit binderClaim binderCert
    projectSource img.syntaxRows img.certificate = some (binderClaim,binderCert) :=
  emit_roundtrip _ _ (links_of_accepted emptyAxiomPolicy HOLLightBinderPublication.replay)

theorem binder_acceptance :
    let img := emit binderClaim binderCert
    checkSource emptyAxiomPolicy img.syntaxRows img.certificate = true :=
  (export_acceptance emptyAxiomPolicy binderClaim binderCert
    (links_of_accepted emptyAxiomPolicy HOLLightBinderPublication.replay)).trans HOLLightBinderPublication.replay

protected def context : TheoryContext :=
  ContextControls.coreContext.addConstant (.mk (Name.global "cross_pred") .undefined)
    (.function (.var (Name.global "A")) .bool)
    ((typeFormedB_eq_true_iff _ _).mp (by decide +kernel)) (by decide +kernel)
open Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport.Controls (context)

protected def require (name : String) (ok : Bool) : IO Unit := unless ok do throw (IO.userError name)
open Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport.Controls (require)

protected def same (img : Image) (claim : Theorem) (c : ProofSystem.Certificate) : Bool := Id.run do
  let some (out,got) := projectSource img.syntaxRows img.certificate | return false
  return out.structuralSame claim && ProofDataEncoding.certificateCodec.put got == ProofDataEncoding.certificateCodec.put c
open Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport.Controls (same)

def controls : IO Unit := do
  let some img := export? binderClaim binderCert | throw (IO.userError "binder links")
  require "binder projection" (same img binderClaim binderCert)
  for b in [HOLLightTransport.Backend.dag,.flat,.frames] do
    require "registered binder" (registeredCheck emptyAxiomPolicy b context 4 binderClaim img)
    require "wrong externally expected root"
      (!(registeredCheck emptyAxiomPolicy b context 3 binderClaim img))
    require "unregistered binder" (!(registeredCheck emptyAxiomPolicy b ContextControls.coreContext 4 binderClaim img))
  let r : Receipt := ⟨binderClaim,.inference (.refl binderClaim.sequent.concl),[],("false-result",9)⟩
  let falseClaim : ProofSystem.Certificate := ([r],0)
  let some bad := export? binderClaim falseClaim | throw (IO.userError "discarded submitted false claim")
  require "false result/origin changed" (same bad binderClaim falseClaim)
  require "false result accepted" (!checkSource emptyAxiomPolicy bad.syntaxRows bad.certificate)
  for b in [HOLLightTransport.Backend.dag,.flat,.frames] do
    require "false result registered" (!(registeredCheck emptyAxiomPolicy b context 0 binderClaim bad))
  let future := {r with witness := .inference (.trans binderClaim binderClaim), parents := [0,0]}
  match exportChecked binderClaim ([future],0) with
  | .error m =>
    require "incorrect diagnostic" (m.position == 0 && m.submitted.parents == [0,0] && m.resolved.isNone)
  | .ok _ => throw (IO.userError "admitted self citation")
  let dangling : ProofSystem.Certificate := (binderCert.1,1000)
  let some wrongRoot := export? binderClaim dangling | throw (IO.userError "discarded submitted root")
  require "missing root changed" (same wrongRoot binderClaim dangling)
  require "missing root accepted" (!checkSource emptyAxiomPolicy wrongRoot.syntaxRows wrongRoot.certificate)
  for mode in [HOLGraphInference.Controls.Change.none,.extraAxiom,.wrongSupport,.nonvariableKey,.alphaBeta,.badShadow,
      .reverseTypeMap] do
    let original := HOLGraphInference.Controls.exampleGraph mode
    let some (claim,c) := projectSource original.1 original.2 | throw (IO.userError s!"unprojectable control {repr mode}")
    let some image := export? claim c | throw (IO.userError s!"incoherent control {repr mode}")
    require "named maplet or other source syntax changed" (same image claim c)
    require "empty policy changed" (checkSource emptyAxiomPolicy image.syntaxRows image.certificate ==
      checkSource emptyAxiomPolicy original.1 original.2)
    require "explicit axiom policy changed" (checkSource (fun _ => True) image.syntaxRows image.certificate ==
      checkSource (fun _ => True) original.1 original.2)
  IO.println s!"ordinary binder certificate: {img.syntaxRows.length} syntax rows, {img.certificate.tables.length} table rows, {img.certificate.nodes.length} proof nodes, root {img.certificate.root}; three registered checks and refusal controls passed"

#print axioms binder_roundtrip
#print axioms binder_acceptance

#eval controls

end Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport.Controls

