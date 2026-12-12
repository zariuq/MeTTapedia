module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.ScopedSharedEvidence

/-!
# Executable optional declared-calculus rho comparison

The request and response alphabet is `0`, `1`, `e`, `a`, `p`, without
whitespace. Requests bind the installed declarations, complete source context,
service role and actual native fields. Successful execution returns the
original request together with the computed result. Equality evidence and
selected native execution remain distinct requests.
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices

open Mettapedia.OSLF.Binding RhoSchema
open Mettapedia.OSLF.Binding.WireCodec Binary
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open ScopedRepresentation ScopedRepresentation.DeclarationProfile
open ScopedServices
open ScopedServiceWire

namespace ExplicitRuntime
open ScopedRepresentation.Operations ScopedRepresentation.Conversion
open Mettapedia.OSLF.NativeTypes.Certificates

protected def require (name : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError ("explicit rho: " ++ name))

protected def z {n : Nat} : NativeTerm n := .const zeroName
protected def qz {n : Nat} : NativeTerm n := quote ExplicitRuntime.z
protected def dz {n : Nat} : NativeTerm n := drop ExplicitRuntime.qz
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (dz)

protected def proofs : List (Σ claim : Explicit.Claim, Explicit.Derivation claim) :=
  [ ⟨_, Explicit.reflexivity (context := []) (sort := .pr) ExplicitRuntime.z⟩
  , ⟨_, Explicit.symmetry (Explicit.unit (context := []) ExplicitRuntime.z)⟩
  , ⟨_, Explicit.transitivity (Explicit.unit (context := []) ExplicitRuntime.z) (Explicit.reflexivity ExplicitRuntime.z)⟩
  , ⟨_, Explicit.commutativity (context := []) ExplicitRuntime.z dz⟩
  , ⟨_, Explicit.associativity (context := []) ExplicitRuntime.z ExplicitRuntime.z dz⟩
  , ⟨_, Explicit.unit (context := []) ExplicitRuntime.z⟩
  , ⟨_, Explicit.eta (context := []) ExplicitRuntime.qz⟩
  , ⟨_, Explicit.parallelCongruence (Explicit.unit (context := []) ExplicitRuntime.z) (Explicit.reflexivity dz)⟩
  , ⟨_, Explicit.outputCongruence (Explicit.eta (context := []) ExplicitRuntime.qz) (Explicit.unit ExplicitRuntime.z)⟩
  , ⟨_, Explicit.inputCongruence (Explicit.eta (context := []) ExplicitRuntime.qz)
      (Explicit.reflexivity (context := [.nm]) (sort := .pr) (drop (.var 0) : NativeTerm 1))⟩
  , ⟨_, Explicit.quoteCongruence (Explicit.unit (context := []) ExplicitRuntime.z)⟩
  , ⟨_, Explicit.dropCongruence (Explicit.eta (context := []) ExplicitRuntime.qz)⟩
  ]
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (proofs)

protected def captureSource : NativeTerm 1 :=
  input (.var 0) (parallel (drop (.var 0)) (drop (quote (drop (.var 1)))))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (captureSource)
protected def captureDestination : NativeTerm 1 :=
  input (.var 0) (parallel (drop (.var 0)) (drop (.var 1)))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (captureDestination)
protected def captureProof : Explicit.Derivation
    ⟨[.nm], .pr, captureSource, captureDestination⟩ :=
  Explicit.inputCongruence (Explicit.reflexivity (.var 0))
    (Explicit.parallelCongruence (Explicit.reflexivity (drop (.var 0)))
      (Explicit.dropCongruence (Explicit.eta (.var 1))))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (captureProof)
protected def captureAction : Presentation.Sub Tower.Head 1 0 := fun _ => ExplicitRuntime.qz
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (captureAction)
protected def captureAfterSource : NativeTerm 0 :=
  input ExplicitRuntime.qz (parallel (drop (.var 0)) (drop (quote (drop ExplicitRuntime.qz))))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (captureAfterSource)
protected def captureAfterTarget : NativeTerm 0 :=
  input ExplicitRuntime.qz (parallel (drop (.var 0)) (drop ExplicitRuntime.qz))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (captureAfterTarget)
protected def capturedCounterfeit : NativeTerm 0 :=
  input ExplicitRuntime.qz (parallel (drop ExplicitRuntime.qz) (drop ExplicitRuntime.qz))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (capturedCounterfeit)

def termRequest (context : Mettapedia.OSLF.Binding.Ctx sig) (sort : Srt)
    (term : NativeTerm context.length) : TermRequest context.length where
  context := BindingSignatureEmbedding.context names context
  type := BindingSignatureEmbedding.sortType names sort
  term := term

protected def binary (first second : Explicit.Certificate) : Fin 2 → Explicit.Certificate :=
  Fin.cases first (fun smaller => Fin.cases second (fun impossible => Fin.elim0 impossible) smaller)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (binary)

protected def forgedMiddle : Explicit.Certificate :=
  .node (.trans [] .pr (parallel ExplicitRuntime.z ExplicitRuntime.z) ExplicitRuntime.z dz)
    (binary (Tree.erase (Explicit.unit (context := []) ExplicitRuntime.z))
      (Tree.erase (Explicit.reflexivity (context := []) (sort := .pr) dz)))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (forgedMiddle)

protected def compactMismatch : EquationEvidence [] .pr :=
  .trans (.refl (.op .nil .nil)) (.refl (.op .drp (.cons (.op .quo (.cons (.op .nil .nil) .nil)) .nil)))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (compactMismatch)

protected def sourceZero {context : Mettapedia.OSLF.Binding.Ctx sig} : Term sig context .pr :=
  .op .nil .nil
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (sourceZero)
protected def sourceQuoteZero {context : Mettapedia.OSLF.Binding.Ctx sig} : Term sig context .nm :=
  .op .quo (.cons sourceZero .nil)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (sourceQuoteZero)
protected def sourceDropZero {context : Mettapedia.OSLF.Binding.Ctx sig} : Term sig context .pr :=
  .op .drp (.cons sourceQuoteZero .nil)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (sourceDropZero)
protected def bodies : EqualityCertificates.Bodies sig [] metas := .cons sourceZero .nil
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (bodies)
protected def etaProof {context : Mettapedia.OSLF.Binding.Ctx sig} (name : Term sig context .nm) :
    EquationEvidence context .nm := .axiom ⟨3, by decide⟩ bodies .nil (.cons name .nil)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (etaProof)
protected def commProof : EquationEvidence [] .pr :=
  .axiom ⟨0, by decide⟩ bodies .nil (.cons sourceZero (.cons sourceDropZero .nil))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (commProof)
protected def assocProof : EquationEvidence [] .pr :=
  .axiom ⟨1, by decide⟩ bodies .nil
    (.cons sourceZero (.cons sourceDropZero
      (.cons (.op .par (.cons sourceZero (.cons sourceZero .nil))) .nil)))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (assocProof)
protected def unitProof : EquationEvidence [] .pr :=
  .axiom ⟨2, by decide⟩ bodies .nil (.cons sourceDropZero .nil)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (unitProof)

protected def compactCapture : EquationEvidence [.nm] .pr :=
  .cong .inp (.cons (.refl (.var .zero))
    (.cons (.cong .par (.cons (.refl (.op .drp (.cons (.var .zero) .nil)))
      (.cons (.cong .drp (.cons (etaProof (.var (.succ .zero))) .nil)) .nil))) .nil))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (compactCapture)
protected def compactCaptureClosed : EquationEvidence [] .pr :=
  .substitute (.cons sourceQuoteZero .nil) compactCapture
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (compactCaptureClosed)

protected def closedCompact : List (Σ sort : Srt, EquationEvidence [] sort) :=
  [ ⟨.pr, commProof⟩, ⟨.pr, assocProof⟩, ⟨.pr, unitProof⟩,
    ⟨.nm, etaProof sourceQuoteZero⟩,
    ⟨.pr, .cong .par (.cons assocProof (.cons unitProof .nil))⟩,
    ⟨.pr, .cong .out (.cons (etaProof sourceQuoteZero) (.cons unitProof .nil))⟩,
    ⟨.nm, .cong .quo (.cons commProof .nil)⟩,
    ⟨.pr, .cong .drp (.cons (etaProof sourceQuoteZero) .nil)⟩,
    ⟨.pr, .symm commProof⟩,
    ⟨.pr, .trans unitProof (.symm unitProof)⟩ ]
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.ExplicitRuntime (closedCompact)

/-- Actual external packets exercise each explicit native structural rule. -/
def externalControls : List (String × Packet × Option Data) :=
  (proofs.mapIdx fun index sample =>
    let input := (termRequest sample.1.context sample.1.sort sample.1.first,
      termRequest sample.1.context sample.1.sort sample.1.second)
    (s!"native-rule-{index}",
      ⟨sample.1.context, .nativeEquation,
        ⟨sample.1.sort, input, Tree.encodeDerivation sample.2⟩⟩, some (.atom 0))) ++
  [ ("native-open-name", ⟨[.nm], .nativeEquation, ⟨.nm,
      (termRequest [.nm] .nm (.var 0), termRequest [.nm] .nm (.var 0)),
      Tree.encodeDerivation (Explicit.reflexivity (context := [.nm]) (sort := .nm) (.var 0))⟩⟩,
      some (.atom 0))
  , ("native-capture-aware", ⟨[], .nativeEquation, ⟨.pr,
      (termRequest [] .pr captureAfterSource, termRequest [] .pr captureAfterTarget),
      Tree.encodeDerivation (Explicit.substitute captureProof [] captureAction)⟩⟩, some (.atom 0))
  , ("native-capture-forgery", ⟨[], .nativeEquation, ⟨.pr,
      (termRequest [] .pr captureAfterSource, termRequest [] .pr capturedCounterfeit),
      Tree.encodeDerivation (Explicit.substitute captureProof [] captureAction)⟩⟩, none)
  , ("native-wrong-displayed-type", ⟨[], .nativeEquation, ⟨.pr,
      (termRequest [] .nm ExplicitRuntime.z, termRequest [] .pr ExplicitRuntime.z),
      Tree.encodeDerivation (Explicit.reflexivity (context := []) (sort := .pr) ExplicitRuntime.z)⟩⟩, none)
  , ("native-wrong-sort", ⟨[], .nativeEquation, ⟨.nm,
      (termRequest [] .pr ExplicitRuntime.z, termRequest [] .pr ExplicitRuntime.z),
      Tree.encodeDerivation (Explicit.reflexivity (context := []) (sort := .pr) ExplicitRuntime.z)⟩⟩, none)
  , ("native-wrong-metadata-context", ⟨[.pr], .nativeEquation, ⟨.pr,
      (termRequest [.nm] .pr ExplicitRuntime.z, termRequest [.nm] .pr ExplicitRuntime.z),
      Tree.encodeDerivation (Explicit.reflexivity (context := [.pr]) (sort := .pr) ExplicitRuntime.z)⟩⟩, none)
  , ("native-wrong-proof-context", ⟨[.pr], .nativeEquation, ⟨.pr,
      (termRequest [.pr] .pr ExplicitRuntime.z, termRequest [.pr] .pr ExplicitRuntime.z),
      Tree.encodeDerivation (Explicit.reflexivity (context := [.nm]) (sort := .pr) ExplicitRuntime.z)⟩⟩, none)
  , ("native-unknown-head", ⟨[], .nativeEquation, ⟨.pr,
      (termRequest [] .pr (.const `rho.unknown), termRequest [] .pr (.const `rho.unknown)),
      Tree.encodeDerivation (Explicit.reflexivity (context := []) (sort := .pr) (.const `rho.unknown))⟩⟩, none)
  , ("native-directed-drop-is-no-equation", ⟨[], .nativeEquation, ⟨.pr,
      (termRequest [] .pr dz, termRequest [] .pr ExplicitRuntime.z),
      Tree.encodeDerivation (Explicit.reflexivity (context := []) (sort := .pr) dz)⟩⟩, none)
  , ("native-forged-intermediate", ⟨[], .nativeEquation, ⟨.pr,
      (termRequest [] .pr (parallel ExplicitRuntime.z ExplicitRuntime.z), termRequest [] .pr dz),
      .node (.trans [] .pr (parallel ExplicitRuntime.z ExplicitRuntime.z) ExplicitRuntime.z dz)
        [Tree.encodeDerivation (Explicit.unit (context := []) ExplicitRuntime.z),
          Tree.encodeDerivation (Explicit.reflexivity (context := []) (sort := .pr) dz)]⟩⟩, none)
  , ("native-missing-child", ⟨[], .nativeEquation, ⟨.pr,
      (termRequest [] .pr ExplicitRuntime.z, termRequest [] .pr ExplicitRuntime.z), .node (.symm [] .pr ExplicitRuntime.z ExplicitRuntime.z) []⟩⟩, none)
  , ("native-extra-child", ⟨[], .nativeEquation, ⟨.pr,
      (termRequest [] .pr ExplicitRuntime.z, termRequest [] .pr ExplicitRuntime.z), .node (.refl [] .pr ExplicitRuntime.z)
        [Tree.encodeDerivation (Explicit.reflexivity (context := []) (sort := .pr) ExplicitRuntime.z)]⟩⟩, none)
  ]

def run : IO Nat := do
  let mut count := 0
  for sample in proofs do
    let proof := Tree.erase sample.2
    ExplicitRuntime.require "original rule" (Explicit.check sample.1 proof)
    let wrong := { sample.1 with sort := match sample.1.sort with | .nm => .pr | .pr => .nm }
    ExplicitRuntime.require "wrong literal sort" (!(Explicit.check wrong proof))
    let input := (termRequest sample.1.context sample.1.sort sample.1.first,
      termRequest sample.1.context sample.1.sort sample.1.second)
    ExplicitRuntime.require "registered native proof route"
      ((invokeRouted (nativeEquationRequest (sort := sample.1.sort) input proof)).acceptedValue.isSome)
    let wire := Tree.encodeDerivation sample.2
    ExplicitRuntime.require "literal rule codec"
      ((NativeEquations.rule.get (NativeEquations.rule.put (match proof with | .node code _ => code))).map NativeEquations.rule.put ==
        some (NativeEquations.rule.put (match proof with | .node code _ => code)))
    ExplicitRuntime.require "original proof history through wire"
      ((Tree.decodeDerivation wire).map (fun original => NativeEquations.proof.put
        (Tree.encodeDerivation original.2)) == some (NativeEquations.proof.put wire))
    count := count + 5
  ExplicitRuntime.require "forged middle" (!(Explicit.check ⟨[], .pr, parallel ExplicitRuntime.z ExplicitRuntime.z, dz⟩ forgedMiddle))
  let variableProof := Tree.erase (Explicit.reflexivity (context := [.nm]) (sort := .nm) (.var 0))
  ExplicitRuntime.require "wrong context with equal length" (!(Explicit.check ⟨[.pr], .nm, .var 0, .var 0⟩ variableProof))
  ExplicitRuntime.require "directed drop refused as equality"
    (!(Explicit.check ⟨[], .pr, dz, ExplicitRuntime.z⟩ (Tree.erase (Explicit.reflexivity (context := []) (sort := .pr) dz))))
  count := count + 3
  let substituted := Tree.erase (Explicit.substitute captureProof [] captureAction)
  ExplicitRuntime.require "lifted capture result" (Explicit.check ⟨[], .pr, captureAfterSource, captureAfterTarget⟩ substituted)
  ExplicitRuntime.require "bound variable not captured" (!(Explicit.check ⟨[], .pr, captureAfterSource, capturedCounterfeit⟩ substituted))
  ExplicitRuntime.require "substitution keeps proof occurrences" (decide (substituted.nodeCount = 6))
  let pair := (termRequest [] .pr captureAfterSource, termRequest [] .pr captureAfterTarget)
  ExplicitRuntime.require "native proof service capture" (ExplicitEquations.check [] .pr pair substituted)
  ExplicitRuntime.require "native proof invocation capture"
    (Mettapedia.GSLT.LanguageDef.SemanticServiceInvocation.invoke
      (ExplicitEquations.request (sort := .pr) pair substituted)).acceptedValue.isSome
  count := count + 5
  let reflexivity := Tree.erase (Explicit.reflexivity (context := []) (sort := .pr) ExplicitRuntime.z)
  let good := termRequest [] .pr ExplicitRuntime.z
  ExplicitRuntime.require "native explicit service" (ExplicitEquations.check [] .pr (good, good) reflexivity)
  let wrongType := { good with type := BindingSignatureEmbedding.sortType names .nm }
  ExplicitRuntime.require "native proof wrong displayed type"
    (!(ExplicitEquations.check [] .pr (wrongType, good) reflexivity))
  let unknown : NativeTerm 0 := .const (Lean.Name.str .anonymous "unknown-rho-head")
  let unknownRequest := termRequest [] .pr unknown
  let unknownProof := Tree.erase (Explicit.reflexivity (context := []) (sort := .pr) unknown)
  ExplicitRuntime.require "independent structural refl on arbitrary syntax" (Explicit.check ⟨[], .pr, unknown, unknown⟩ unknownProof)
  ExplicitRuntime.require "native proof unknown head refuses"
    (!(ExplicitEquations.check [] .pr (unknownRequest, unknownRequest) unknownProof))
  ExplicitRuntime.require "compact mismatch refuses expansion" ((Explicit.expand? compactMismatch).isNone)
  count := count + 5
  match readback [] .pr captureAfterSource, readback [] .pr captureAfterTarget with
  | some first, some second =>
      ExplicitRuntime.require "compact substitution under native input"
        (EqualityCertificates.check compactCaptureClosed first second)
      match Explicit.expand? compactCaptureClosed with
      | none => throw (IO.userError "explicit rho: compact capture expansion failed")
      | some output =>
          ExplicitRuntime.require "compiled binder-lifted literal output"
            (Explicit.check ⟨[], .pr, captureAfterSource, captureAfterTarget⟩ output)
          ExplicitRuntime.require "compiled capture counterfeit refused"
            (!(Explicit.check ⟨[], .pr, captureAfterSource, capturedCounterfeit⟩ output))
          ExplicitRuntime.require "compiled capture admitted native proof"
            (ExplicitEquations.check [] .pr pair output)
  | _, _ => throw (IO.userError "explicit rho: capture source readback failed")
  count := count + 4
  for sample in closedCompact do
    match EqualityCertificates.replay sample.2 with
    | none => throw (IO.userError "explicit rho: original closed sample refused")
    | some result =>
        match Explicit.expand? sample.2 with
        | none => throw (IO.userError "explicit rho: closed template expansion failed")
        | some output =>
            let actual := Explicit.sourceClaim result.left result.right
            let wrong := { actual with sort := match sample.1 with | .nm => .pr | .pr => .nm }
            ExplicitRuntime.require "closed axiom/congruence expansion" (Explicit.check actual output)
            ExplicitRuntime.require "closed expansion wrong-sort refusal" (!(Explicit.check wrong output))
            ExplicitRuntime.require "closed expansion native proof service"
              (ExplicitEquations.check [] sample.1
                (sourceRequest result.left, sourceRequest result.right) output)
    count := count + 3
  for n in List.range 9 do
    let source := Explicit.ExpansionControls.doubled n
    let compact := Explicit.ExpansionControls.compact n
    ExplicitRuntime.require "compact original endpoints" (EqualityCertificates.check compact source source)
    match Explicit.expand? compact with
    | none => throw (IO.userError "explicit rho: compact expansion failed")
    | some output =>
        ExplicitRuntime.require "compiled literal endpoints" (Explicit.check (Explicit.sourceClaim source source) output)
        ExplicitRuntime.require "proof-node count excludes term payload" (decide (output.nodeCount = 1))
        ExplicitRuntime.require "exponential literal source payload" (decide (termSize source + 1 = 2^(n+1)))
        ExplicitRuntime.require "compiled native proof service"
          (ExplicitEquations.check [.pr] .pr (sourceRequest source, sourceRequest source) output)
    count := count + 5
  return count

end ExplicitRuntime

protected def nilP {context : Mettapedia.OSLF.Binding.Ctx sig} : Term sig context Srt.pr := .op .nil .nil
protected def par {context : Mettapedia.OSLF.Binding.Ctx sig}
    (first second : Term sig context Srt.pr) : Term sig context Srt.pr :=
  .op .par (.cons first (.cons second .nil))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (par)
protected def quo {context : Mettapedia.OSLF.Binding.Ctx sig}
    (process : Term sig context Srt.pr) : Term sig context Srt.nm := .op .quo (.cons process .nil)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (quo)
protected def drp {context : Mettapedia.OSLF.Binding.Ctx sig}
    (name : Term sig context Srt.nm) : Term sig context Srt.pr := .op .drp (.cons name .nil)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (drp)

protected def closedUnitProof : EquationEvidence [] Srt.pr :=
  .axiom ⟨2, by decide⟩ (.cons CheckCandidateServices.nilP .nil) .nil (.cons CheckCandidateServices.nilP .nil)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (closedUnitProof)

protected def openChannel : Term sig [Srt.nm, Srt.pr] Srt.nm := .var .zero
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (openChannel)
protected def openPayload : Term sig [Srt.nm, Srt.pr] Srt.pr := .var (.succ .zero)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (openPayload)
protected def openBody : Term sig [Srt.nm, Srt.nm, Srt.pr] Srt.pr :=
  par (drp (.var .zero)) (drp (quo (drp (.var (.succ .zero)))))
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (openBody)
protected def openCommunication : OperationRequest [Srt.nm, Srt.pr] :=
  AuthoredAdapter.communicationRequest openChannel openPayload openBody
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (openCommunication)
protected def openResult : Operations.NativeTerm 2 :=
  Inversion.E (RhoSemanticRulePolynomial.commTarget
    (BindingCloneAlgebra.terms sig) openPayload openBody)
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (openResult)

protected def controls : List (String × Packet × Option Data) :=
  [ ("empty-admission", ⟨[], .admission, ⟨.pr, Controls.emptyRequest⟩⟩, some (.atom 0))
  , ("open-quoted-admission", ⟨[.nm], .admission, ⟨.pr, Controls.openRequest⟩⟩, some (.atom 0))
  , ("wrong-sort", ⟨[], .admission, ⟨.pr, Controls.wrongSortRequest⟩⟩, none)
  , ("wrong-context", ⟨[.nm], .admission, ⟨.pr, Controls.wrongContextRequest⟩⟩, none)
  , ("unknown-head", ⟨[], .admission, ⟨.pr, Controls.unknownHeadRequest⟩⟩, none)
  , ("unicode-unknown-head", ⟨[], .admission, ⟨.pr,
        { Controls.emptyRequest with term := .const (.str .anonymous "ρ-🌈") }⟩⟩, none)
  , ("sort-labeled-name", ⟨[], .admission, ⟨.nm, sourceRequest (quo CheckCandidateServices.nilP)⟩⟩, some (.atom 0))
  , ("sort-label-mismatch", ⟨[], .admission, ⟨.pr, sourceRequest (quo CheckCandidateServices.nilP)⟩⟩, none)
  , ("reflexivity", ⟨[], .equation, ⟨.pr,
        (Controls.emptyRequest, Controls.emptyRequest), .refl CheckCandidateServices.nilP⟩⟩, some (.atom 0))
  , ("unit-equation", ⟨[], .equation, ⟨.pr,
        (sourceRequest (par CheckCandidateServices.nilP CheckCandidateServices.nilP), Controls.emptyRequest), closedUnitProof⟩⟩, some (.atom 0))
  , ("forged-reflexivity", ⟨[], .equation, ⟨.pr,
        (sourceRequest (par CheckCandidateServices.nilP CheckCandidateServices.nilP), Controls.emptyRequest), .refl CheckCandidateServices.nilP⟩⟩, none)
  , ("wrong-equation-sort", ⟨[], .equation, ⟨.pr,
        (sourceRequest (quo CheckCandidateServices.nilP), sourceRequest (quo CheckCandidateServices.nilP)), .refl CheckCandidateServices.nilP⟩⟩, none)
  , ("directed-drop", ⟨[], .execution, Controls.dropRequest⟩,
        some ((nativeTerm 0).put (.const zeroName)))
  , ("drop-is-no-equation", ⟨[], .equation, ⟨.pr,
        (Controls.dropRequest.argument, Controls.emptyRequest), .refl CheckCandidateServices.nilP⟩⟩, none)
  , ("open-communication", ⟨[.nm, .pr], .execution, openCommunication⟩,
        some ((nativeTerm 2).put openResult))
  , ("actual-proposed-result", ⟨[.nm, .pr], .proposedResult, (openCommunication, openResult)⟩,
        some (.atom 0))
  , ("forged-result", ⟨[.nm, .pr], .proposedResult,
        (openCommunication, .const `rho.unknown)⟩, none)
  , ("wrong-address", ⟨[], .execution, { Controls.dropRequest with address := [false] }⟩, none)
  , ("quoted-redex", ⟨[], .execution,
        ⟨sourceRequest (quo (drp (quo CheckCandidateServices.nilP))), []⟩⟩, none)
  , ("unadmitted-execution", ⟨[], .execution, ⟨Controls.unknownHeadRequest, []⟩⟩, none)
  ] ++ ExplicitRuntime.externalControls
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (controls)

protected def nativeExample : Packet :=
  ⟨[], .nativeEquation, ⟨.pr, (Controls.emptyRequest, Controls.emptyRequest),
    Mettapedia.OSLF.NativeTypes.Certificates.Tree.encodeDerivation
      (ScopedRepresentation.Conversion.Explicit.reflexivity (context := []) (sort := .pr)
        (.const zeroName))⟩⟩
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (nativeExample)

protected def withRole (value : Packet) (role : Nat) : List Alphabet :=
  match packet.put value with
  | .pair header (.pair context (.pair _ fields)) =>
      encodeData (.pair header (.pair context (.pair (.atom role) fields)))
  | _ => encodeRequest value
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (withRole)

protected def withForeignHeader (value : Packet) : List Alphabet :=
  match packet.put value with
  | .pair _ fields => encodeData (.pair (.atom 999) fields)
  | _ => encodeRequest value
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (withForeignHeader)

protected def withRawNativeProof (proof : Data) : List Alphabet :=
  match packet.put nativeExample with
  | .pair header (.pair context (.pair role (.pair sort (.pair input _)))) =>
      encodeData (.pair header (.pair context (.pair role (.pair sort (.pair input proof)))))
  | _ => encodeRequest nativeExample
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (withRawNativeProof)

protected def badBodyScope : Data :=
  let name : Operations.NativeTerm 0 := Operations.quote (.const zeroName)
  let body : Operations.NativeTerm 1 := Operations.drop (.var 0)
  let original := NativeEquations.rule.put (.inputCong [] name name body body)
  match original with
  | .pair context (.pair kind (.pair name (.pair name' (.pair _ remaining)))) =>
      let outside : Operations.NativeTerm 2 := .var ⟨1, by decide⟩
      .pair context (.pair kind (.pair name (.pair name' (.pair ((nativeTerm 2).put outside) remaining))))
  | _ => original
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (badBodyScope)

protected def extraRuleField : Data :=
  let original := NativeEquations.rule.put (.refl [] .pr (.const zeroName))
  match original with
  | .pair context (.pair kind (.pair sort (.pair term _))) =>
      .pair context (.pair kind (.pair sort (.pair term (.pair (.atom 0) (.atom 0)))))
  | _ => original
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (extraRuleField)

protected def malformedWords : List (String × List Alphabet) :=
  let word := encodeRequest ⟨[], .admission, ⟨.pr, Controls.emptyRequest⟩⟩
  [ ("empty-word", [])
  , ("truncated-word", word.take (word.length - 1))
  , ("trailing-word", word ++ [0])
  , ("foreign-environment", encodeData (.pair (.atom 999) (.atom 0)))
  , ("wrong-service-fields", encodeData (.pair declarationHeader (.atom 0)))
  , ("extra-packet-field", encodeData (.pair (.pair declarationHeader (.atom 0)) (.atom 0)))
  , ("native-as-compact", withRole nativeExample 1)
  , ("native-as-execution", withRole nativeExample 2)
  , ("native-as-proposed-result", withRole nativeExample 3)
  , ("native-unknown-role", withRole nativeExample 99)
  , ("native-foreign-header", withForeignHeader nativeExample)
  , ("compact-as-native", withRole
      ⟨[], .equation, ⟨.pr, (Controls.emptyRequest, Controls.emptyRequest), .refl CheckCandidateServices.nilP⟩⟩ 4)
  , ("native-body-outside-scope", withRawNativeProof (.pair badBodyScope (.atom 0)))
  , ("native-extra-rule-field", withRawNativeProof (.pair extraRuleField (.atom 0)))
  ]
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (malformedWords)

protected def require (name : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError ("failed: " ++ name))

namespace SharedRuntime
open ScopedRepresentation.Operations ScopedRepresentation.Conversion
open Mettapedia.OSLF.NativeTypes.Certificates

protected def fromDerivation
    (sample : Σ claim : Explicit.Claim, Explicit.Derivation claim) :
    ScopedSharedEvidence.Storage.Packet :=
  ⟨sample.1.context, sample.1.sort,
    (ExplicitRuntime.termRequest sample.1.context sample.1.sort sample.1.first,
      ExplicitRuntime.termRequest sample.1.context sample.1.sort sample.1.second),
    Shared.emit sample.2⟩
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.SharedRuntime (fromDerivation)

protected def z {n : Nat} : NativeTerm n := .const zeroName
protected def qz {n : Nat} : NativeTerm n := quote SharedRuntime.z
protected def nilRow : ScopedSharedEvidence.Row :=
  ⟨.refl [] .pr SharedRuntime.z, fun impossible => Fin.elim0 impossible⟩
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.SharedRuntime (nilRow)
protected def symmetryRow (reference : Nat) : ScopedSharedEvidence.Row :=
  ⟨.symm [] .pr SharedRuntime.z SharedRuntime.z, fun _ => reference⟩
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.SharedRuntime (symmetryRow)
protected def identity : ScopedSharedEvidence.Storage.Packet :=
  fromDerivation ⟨_, Explicit.reflexivity (context := []) (sort := .pr) SharedRuntime.z⟩
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.SharedRuntime (identity)
protected def withProof (proof : ScopedSharedEvidence.Proof) :
    ScopedSharedEvidence.Storage.Packet :=
  ⟨[], .pr, identity.2.2.1, proof⟩
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.SharedRuntime (withProof)

protected def graphCases : List (String × ScopedSharedEvidence.Storage.Packet × Bool) :=
  (ExplicitRuntime.proofs.mapIdx fun index sample =>
    (s!"graph-rule-{index}", fromDerivation sample, true)) ++
  [("graph-under-binder", fromDerivation ⟨_, ExplicitRuntime.captureProof⟩, true),
   ("graph-open-name", fromDerivation ⟨_,
      Explicit.reflexivity (context := [.nm]) (sort := .nm) (.var 0)⟩, true),
   ("graph-unused-valid-row", withProof ⟨[nilRow, symmetryRow 0], 0⟩, true),
   ("graph-shared-child", withProof ⟨[nilRow,
      ⟨.trans [] .pr SharedRuntime.z SharedRuntime.z SharedRuntime.z, Fin.cases 0 (fun _ => 0)⟩], 1⟩, true),
   ("graph-unused-invalid-row", withProof ⟨[nilRow, symmetryRow 99], 0⟩, false),
   ("graph-forward-reference", withProof ⟨[symmetryRow 1, nilRow], 1⟩, false),
   ("graph-cyclic-reference", withProof ⟨[symmetryRow 0], 0⟩, false),
   ("graph-empty-table", withProof ⟨[], 0⟩, false),
   ("graph-root-outside-table", withProof ⟨[nilRow], 1⟩, false),
   ("graph-wrong-sort", ⟨[], .nm, identity.2.2.1, identity.2.2.2⟩, false),
   ("graph-wrong-endpoint", ⟨[], .pr,
      (identity.2.2.1.1, ExplicitRuntime.termRequest [] .pr (output SharedRuntime.qz SharedRuntime.z)), identity.2.2.2⟩, false),
   ("graph-wrong-native-type", ⟨[], .pr,
      ({identity.2.2.1.1 with type := BindingSignatureEmbedding.sortType names .nm}, identity.2.2.1.2), identity.2.2.2⟩, false)]
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.SharedRuntime (graphCases)

protected def malformed : List (String × List Alphabet) :=
  let encoded := ScopedSharedEvidence.Storage.encodeRequest identity
  [("graph-empty-input", []), ("graph-truncated", encoded.dropLast),
   ("graph-trailing", encoded ++ [0]),
   ("graph-old-header", match ScopedSharedEvidence.Storage.packet.put identity with
      | .pair _ body => encodeData (.pair declarationHeader body)
      | other => encodeData other),
   ("graph-stale-header", match ScopedSharedEvidence.Storage.packet.put identity with
      | .pair _ body => encodeData (.pair (.atom 999) body)
      | other => encodeData other)]
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.SharedRuntime (malformed)

def runControls : IO UInt32 := do
  let mut count : Nat := 0
  for (name, request, expected) in graphCases do
    let word := ScopedSharedEvidence.Storage.encodeRequest request
    let result := ScopedSharedEvidence.Storage.runRouted word
    CheckCandidateServices.require (name ++ " admission") (result.isSome == expected)
    CheckCandidateServices.require (name ++ " reply")
      (result == if expected then some (ScopedSharedEvidence.Storage.reply request) else none)
    CheckCandidateServices.require (name ++ " distinct role") ((ScopedServiceWire.decodeRequest word).isNone)
    CheckCandidateServices.require (name ++ " exact text") (Text.parse (Text.render word) == some word)
    count := count + 4
  for (name, word) in malformed do
    CheckCandidateServices.require name ((ScopedSharedEvidence.Storage.runRouted word).isNone)
    count := count + 1
  for (name, request, _) in controls do
    let word := ScopedServiceWire.encodeRequest request
    CheckCandidateServices.require (name ++ " original reply")
      (ScopedSharedEvidence.Storage.runRouted word == ScopedServiceWire.run word)
    CheckCandidateServices.require (name ++ " original role")
      ((ScopedSharedEvidence.Storage.decodeRequest word).isNone)
    count := count + 2
  IO.println s!"shared declared-calculus rho comparison: {count} controls PASS"
  return 0

def exportControls (directory : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll directory
  let mut rows := ["file\texpected"]
  for (name, request, expected) in graphCases do
    let file := name ++ ".rho-service"
    IO.FS.writeFile (directory / file) (Text.render (ScopedSharedEvidence.Storage.encodeRequest request))
    rows := rows ++ [file ++ "\t" ++ if expected then "accepted" else "refused"]
  for (name, word) in malformed do
    let file := name ++ ".rho-service"
    IO.FS.writeFile (directory / file) (Text.render word)
    rows := rows ++ [file ++ "\trefused"]
  IO.FS.writeFile (directory / "controls.tsv") (String.intercalate "\n" rows ++ "\n")
  IO.println s!"exported {graphCases.length + malformed.length} graph requests"
  return 0
end SharedRuntime

protected def runControls : IO UInt32 := do
  let mut count := 0
  for (name, request, expected) in controls do
    let word := encodeRequest request
    CheckCandidateServices.require (name ++ " text") (Text.parse (Text.render word) == some word)
    CheckCandidateServices.require (name ++ " complete packet")
      ((decodeRequest word).map packet.put == some (packet.put request))
    CheckCandidateServices.require (name ++ " result")
      (ScopedServiceWire.run word == expected.map (fun output => encodeData (.pair (packet.put request) output)))
    CheckCandidateServices.require (name ++ " trailing") ((ScopedServiceWire.run (word ++ [0])).isNone)
    count := count + 4
  for (name, word) in malformedWords do
    CheckCandidateServices.require name ((ScopedServiceWire.run word).isNone)
    count := count + 1
  let wideVariable : Operations.NativeTerm 257 := .var ⟨256, by decide⟩
  CheckCandidateServices.require "wide scoped index" ((nativeTerm 257).get ((nativeTerm 257).put wideVariable) == some wideVariable)
  CheckCandidateServices.require "scope is checked" (((nativeTerm 256).get ((nativeTerm 257).put wideVariable)).isNone)
  let unicodeConstant : Operations.NativeTerm 0 := .const (.num (.str .anonymous "ρ-🌈") (2 ^ 64))
  CheckCandidateServices.require "unicode and large name" ((nativeTerm 0).get ((nativeTerm 0).put unicodeConstant) == some unicodeConstant)
  CheckCandidateServices.require "compact unicode storage" ((encodeWith (nativeTerm 0) unicodeConstant).length < 20000)
  let legacy := Mettapedia.GSLT.LanguageDef.CertificateDataEncoding.patternCodec.put
    (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec.encodeTm
      Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec.towerHeadCodec wideVariable)
  CheckCandidateServices.require "mixed scalar format is refused" (((nativeTerm 257).get legacy).isNone)
  CheckCandidateServices.require "unsafe authored adapter refuses" ((AuthoredAdapter.execute? AuthoredAdapter.unsafeArguments).isNone)
  CheckCandidateServices.require "same intrinsic operation executes"
    ((invokeOperation? (AuthoredAdapter.request AuthoredAdapter.unsafeArguments)).isSome)
  CheckCandidateServices.require "invalid alphabet" ((Text.parse "?").isNone)
  CheckCandidateServices.require "whitespace is refused" ((Text.parse " ").isNone)
  count := count + 9
  CheckCandidateServices.require "seven required service roles" (decide (requiredServices.length = 7))
  CheckCandidateServices.require "name native-proof role required" (requiredServices.contains (.nativeEquation .nm))
  CheckCandidateServices.require "process native-proof role required" (requiredServices.contains (.nativeEquation .pr))
  CheckCandidateServices.require "native name interface retained"
    (decide ((requiredInterface [] (.nativeEquation .nm)).face = .nativeProof))
  CheckCandidateServices.require "native process interface retained"
    (decide ((requiredInterface [] (.nativeEquation .pr)).face = .nativeProof))
  CheckCandidateServices.require "compact equation interface retained"
    (decide ((requiredInterface [] (.equation .pr)).face = .certificateBoundary))
  CheckCandidateServices.require "native input body scope checked" ((NativeEquations.rule.get badBodyScope).isNone)
  CheckCandidateServices.require "native rule extra field checked" ((NativeEquations.rule.get extraRuleField).isNone)
  count := count + 8
  let explicit ← ExplicitRuntime.run
  count := count + explicit
  IO.println s!"declared-calculus rho comparison: {count} controls PASS"
  return 0
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (runControls)

protected def exportControls (directory : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll directory
  let mut rows := ["file\texpected"]
  for (name, request, expected) in controls do
    let file := name ++ ".rho-service"
    IO.FS.writeFile (directory / file) (Text.render (encodeRequest request))
    rows := rows ++ [file ++ "\t" ++ if expected.isSome then "accepted" else "refused"]
  for (name, word) in malformedWords do
    let file := name ++ ".rho-service"
    IO.FS.writeFile (directory / file) (Text.render word)
    rows := rows ++ [file ++ "\trefused"]
  IO.FS.writeFile (directory / "controls.tsv") (String.intercalate "\n" rows ++ "\n")
  IO.println s!"exported {controls.length + malformedWords.length} requests"
  return 0
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (exportControls)

protected def checkFile (file : System.FilePath) (replyFile : Option System.FilePath) : IO UInt32 := do
  match Text.parse (← IO.FS.readFile file) with
  | none => IO.eprintln "invalid request alphabet"; return 2
  | some word =>
      match ScopedSharedEvidence.Storage.runRouted word with
      | none => IO.println "refused"; return 1
      | some reply =>
          if let some destination := replyFile then IO.FS.writeFile destination (Text.render reply)
          IO.println "accepted"
          return 0
open Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices (checkFile)

def run (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["controls"] => CheckCandidateServices.runControls
  | ["graph-controls"] => SharedRuntime.runControls
  | ["export-graph-controls", directory] => SharedRuntime.exportControls directory
  | ["export-controls", directory] => CheckCandidateServices.exportControls directory
  | ["check", file] => checkFile file none
  | ["run", file, reply] => checkFile file (some reply)
  | _ =>
      IO.println "rhoCandidateServices controls | graph-controls | export-controls <directory> | export-graph-controls <directory> | check <request> | run <request> <reply>"
      return 2

end Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices

def main (arguments : List String) : IO UInt32 :=
  Mettapedia.Languages.MeTTa.PrimeComparisons.Rho.CheckCandidateServices.run arguments
