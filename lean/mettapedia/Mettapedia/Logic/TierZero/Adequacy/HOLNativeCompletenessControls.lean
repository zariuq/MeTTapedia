module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessHosted
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessDomain
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightBinderPublication
public import Mettapedia.Languages.HOLLight.ExportReplay
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessHosted
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessDomain
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLLightBinderPublication
public meta import Mettapedia.Languages.HOLLight.ExportReplay

/-! Source-first agreement and refusal controls on native certificate compilation. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeInference Compiler
open HOLNativeTermGraph (Id)
protected def p := CanonicalTerm.free ⟨.global "p",Ty.bool⟩
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls (p)
protected def q := CanonicalTerm.free ⟨.global "q",Ty.bool⟩
protected def eqPQ := CanonicalTerm.equalityOfSameType p Controls.q rfl
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls (eqPQ)
protected def permission : Sequent := ⟨∅,eqPQ⟩
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls (permission)
protected def policy (s : Sequent) := s = permission
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls (policy)
protected instance : DecidablePred policy := fun s => inferInstanceAs (Decidable (s = permission))

protected def append (prior : List ProofExecution.Receipt) (parents : List Id) (r : RuleRequest) :
    Option (List ProofExecution.Receipt) := do
  let out ← r.check policy
  return prior ++ [⟨out,r,parents,("independent-source",prior.length)⟩]
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls (append)

protected def sample : Option (Theorem × ProofSystem.Certificate) := do
  let a := Ty.var (.global "A")
  let x := CanonicalTerm.free ⟨.global "x",a⟩
  let f := CanonicalTerm.free ⟨.global "f",Ty.function Ty.bool Ty.bool⟩
  let src : SourceTerm := .var (.global "p") Ty.bool
  let dst : SourceTerm := .var (.global "q") Ty.bool
  let named ← ExportReplay.checkedSource? (.app (.abs (.global "p") Ty.bool src) src)
  let replaceQ ← ExportReplay.checkedSource? dst
  let es ← append [] [] (.axiom permission)
  let es ← append es [] (.inference (.assume p))
  let es ← append es [0,1] (.inference (.eqMp (← es[0]?).conclusion (← es[1]?).conclusion))
  let es ← append es [1,2] (.inference (.deductAntisym (← es[1]?).conclusion (← es[2]?).conclusion))
  let es ← append es [] (.inference (.refl f))
  let es ← append es [] (.inference (.refl p))
  let es ← append es [5,5] (.inference (.trans (← es[5]?).conclusion (← es[5]?).conclusion))
  let es ← append es [4,6] (.inference (.mkComb (← es[4]?).conclusion (← es[6]?).conclusion))
  let es ← append es [7] (.inference (.abs ⟨.global "p",Ty.bool⟩ (← es[7]?).conclusion))
  let es ← append es [] (.inference (.beta named))
  let es ← append es [2] (.inference (.inst [(replaceQ,src)] (← es[2]?).conclusion))
  let es ← append es [] (.inference (.refl x))
  let es ← append es [11] (.inference (.instType [(Ty.bool,a)] (← es[11]?).conclusion))
  return ((← es[8]?).conclusion,es,8)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls (sample)

protected def routes (img : Image) : Bool := (do
  let codes := img.events.map Event.code
  let s ← replay img
  let keys := (codes.map Instruction.rule).toArray
  let fs ← runFlat img.grants keys ⟨img.graph,#[],#[]⟩
    (codes.zipIdx.map fun entry : Instruction × Nat => FlatOp.mk entry.2 entry.1.parents entry.1.origin)
  let fr ← runFrames img.grants ⟨img.graph,#[],#[]⟩ (codes.flatMap frameBlock)
  return s.proofs == fs.proofs && s.proofs == fr.proofs && s.sequents == fs.sequents &&
    s.sequents == fr.sequents && s.graph.terms == fs.graph.terms && s.graph.terms == fr.graph.terms).getD false
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls (routes)

def allPrimitives := (do
  let (claim,cert) ← sample
  guard ((ProofSystem.checker policy).check claim cert)
  let img ← compile {} #[permission] claim cert
  let native ← replay img
  let row : ProofNode ← native.proofs[6]?
  return routes img && native.proofs.size == cert.1.length && row.parents == [5,5] &&
    row.origin == ("independent-source",6) && (← view native 2).grants == [0] &&
    (← view native 10).grants == [0]).getD false

def independentBinder := (do
  let v : Vocabulary := {constants := #[Const.equality,.mk (.global "cross_pred") .undefined]}
  let img ← compile v #[] (HOLLightBinderPublication.claim Ty.bool) HOLLightBinderPublication.certificate
  return routes img).getD false

def controls := (do
  let (claim,cert) ← sample
  let img ← compile {} #[permission] claim cert
  let (rows,root) := cert
  let first : ProofExecution.Receipt ← rows[0]?
  let middle : ProofExecution.Receipt ← rows[2]?
  let last : ProofExecution.Receipt ← rows[12]?
  let revoked := (compile {} #[] claim cert).isNone
  let duplicateGrant := (compile {} #[permission,permission] claim cert).isNone
  let wrongParents := (compile {} #[permission] claim (rows.set 2 {middle with parents := [1,0]},root)).isNone
  let falseUnused ← compile {} #[permission] claim (rows.set 12 {last with conclusion := first.conclusion},root)
  let wrongResult := (replay falseUnused).isNone
  let beyond := (replay {img with root := rows.length}).isNone
  let wrongGoal ← compile {} #[permission] first.conclusion cert
  return revoked && duplicateGrant && wrongParents && wrongResult && beyond && (replay wrongGoal).isNone &&
    (compile {} #[] (HOLLightBinderPublication.claim Ty.bool) HOLLightBinderPublication.certificate).isNone).getD false

protected def hasSameStore (a b : State) := a.graph.types == b.graph.types && a.graph.terms == b.graph.terms &&
  a.graph.named == b.graph.named && a.sequents == b.sequents && a.proofs == b.proofs
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls (hasSameStore)

def registeredControls := (do
  let (claim,cert) ← sample
  let registry := {Manifest.prim with grants := #[permission]}
  let a ← fixedReplay .dag registry claim cert
  let b ← fixedReplay .flat registry claim cert
  let c ← fixedReplay .frames registry claim cert
  let pred : Const := .mk (.global "cross_pred") .undefined
  let declared := {Manifest.prim with constants := Manifest.prim.constants.push (pred,Ty.function (.var (.global "A")) Ty.bool)}
  let actual := HOLLightBinderPublication.certificate
  let root := HOLLightBinderPublication.claim Ty.bool
  let binder ← fixedReplay .dag declared root actual
  let wrongType := {declared with constants := Manifest.prim.constants.push (pred,Ty.bool)}
  let duplicate := {declared with constants := declared.constants.push (pred,Ty.bool)}
  let forged : Const := .mk (.global "cross_pred") (.defined (.var (.global "x") Ty.bool))
  let falseOrigin := {declared with constants := Manifest.prim.constants.push (forged,Ty.function (.var (.global "A")) Ty.bool)}
  return hasSameStore a b && hasSameStore b c && binder.proofs.size == 5 &&
    (fixedReplay .dag wrongType root actual).isNone && (fixedReplay .flat duplicate root actual).isNone &&
    (fixedReplay .frames falseOrigin root actual).isNone).getD false

def linkedControls := (do
  let (claim,cert) ← sample
  let linked ← Link.compile? {} #[permission] claim cert
  let img := linked.image
  let shared : Event ← img.events[6]?
  let shorten := {shared with code := {shared.code with parents := [5]}}
  let replaceOrigin := {shared with code := {shared.code with origin := ("same-rule",6)}}
  let graph := img.graph
  let beta : Event ← img.events[9]?
  let .beta index := beta.code.rule | none
  let redex ← graph.named[index]?
  let .app fn _ := redex.key | none
  let binder ← graph.named[fn]?
  let .abs _ ty b := binder.key | none
  let changed := {binder with key := HOLNativeTermGraph.NamedKey.abs (.global "q") ty b}
  let badGraph := {graph with named := graph.named.set! fn changed}
  let refused (i : Image) := (Link.check? {} #[permission] cert i).isNone
  let v : Vocabulary := {constants := #[Const.equality,.mk (.global "cross_pred") .undefined]}
  let other ← Link.compile? v #[] (HOLLightBinderPublication.claim Ty.bool) HOLLightBinderPublication.certificate
  return other.image.events.length == 5 && img.events.length == 13 && refused {img with graph := badGraph} &&
    refused {img with root := 0} && refused {img with grants := #[]} &&
    refused {img with events := img.events.set 6 shorten} && refused {img with events := img.events.set 6 replaceOrigin}).getD false

/-- The source formation gate and the source proof gate exercise independent
conditions. A validly named program can still cite the wrong theorem. -/
def sourceDomainControls := (do
  let (claim,cert) ← sample
  let actual ← Domain.check? {} #[permission] claim cert
  let row : ProofExecution.Receipt ← cert.1[6]?
  let bad : ProofSystem.Certificate := (cert.1.set 6 {row with parents := [0,0]},cert.2)
  let sourceOK := (ProofSystem.checker policy).check claim cert
  let shapeOK := (Domain.check? {} #[permission] claim bad).isSome
  let failsProof := !(ProofSystem.checker policy).check claim bad
  let v : Vocabulary := {constants := #[Const.equality,.mk (.global "cross_pred") .undefined]}
  let binder := HOLLightBinderPublication.certificate
  let bclaim := HOLLightBinderPublication.claim Ty.bool
  let modelOK := (Domain.check? v #[] bclaim binder).isSome
  return actual.val.fnOp != actual.val.boolOp && sourceOK && shapeOK && failsProof && modelOK &&
    (Domain.check? {} #[] bclaim binder).isNone && (Domain.check? {} #[] claim cert).isNone &&
    (Domain.check? {} #[permission,permission] claim cert).isNone).getD false

#guard sourceDomainControls
#guard linkedControls
#guard registeredControls
#guard allPrimitives
#guard independentBinder
#guard controls

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Controls
