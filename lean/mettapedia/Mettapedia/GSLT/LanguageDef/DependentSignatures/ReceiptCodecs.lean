module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Receipts
public import Mettapedia.GSLT.LanguageDef.CertificateDataEncoding
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec

/-!
# Executable codes for dependent rewrite receipts

The ambient arity comes from the decoder. Child certificates below a binder
are decoded at the successor arity; a declaration's formation certificate is
decoded at arity zero. The wire carries finite data and the ordinary receipt
checker remains responsible for the actual typing and conversion claims.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.ReceiptCodecs
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.Binding.WireCodec
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

/-- The primitive effective data of the selected ambient presentation. -/
structure Symbols (H : Type) (Root : Nat → Type) where
  head : Codec H
  term : (n : Nat) → Codec (Tm H n)
  root : (n : Nat) → Codec (Root n)

def throughPattern {α : Type} (c : KernelAuthority.Checker.PartialCodec α Pattern) : Codec α :=
  CertificateDataEncoding.patternCodec.mapped c.encode c.decode c.decode_encode

def symbolsOf {H : Type} {Root : Nat → Type} (head : KernelAuthority.Checker.PartialCodec H Pattern)
    (root : (n : Nat) → Codec (Root n)) : Symbols H Root where
  head := throughPattern head
  term n := throughPattern (PatternCodec.WithScalars.tmCodec PatternCodec.binaryScalars head n)
  root := root

variable {H : Type} {Root : Nat → Type} (z : Symbols H Root)

def putStep : {n : Nat} → StructuralConversionCode.StepCode H Root n → Data
  | _, .betaPi body arg => .pair (.atom 0) (.pair ((z.term _).put body) ((z.term _).put arg))
  | _, .betaSigmaFst fstTerm sndTerm => .pair (.atom 1) (.pair ((z.term _).put fstTerm) ((z.term _).put sndTerm))
  | _, .betaSigmaSnd fstTerm sndTerm => .pair (.atom 2) (.pair ((z.term _).put fstTerm) ((z.term _).put sndTerm))
  | _, .head lhs rhs => .pair (.atom 3) (.pair (z.head.put lhs) (z.head.put rhs))
  | _, .root payload => .pair (.atom 4) ((z.root _).put payload)
  | _, .congPiDom step codomain => .pair (.atom 5) (.pair (putStep step) ((z.term _).put codomain))
  | _, .congPiCod domain step => .pair (.atom 6) (.pair ((z.term _).put domain) (putStep step))
  | _, .congSigmaDom step codomain => .pair (.atom 7) (.pair (putStep step) ((z.term _).put codomain))
  | _, .congSigmaCod domain step => .pair (.atom 8) (.pair ((z.term _).put domain) (putStep step))
  | _, .congIdTy step lhs rhs => .pair (.atom 9) (.pair (putStep step) (.pair ((z.term _).put lhs) ((z.term _).put rhs)))
  | _, .congIdLeft ty step rhs => .pair (.atom 10) (.pair ((z.term _).put ty) (.pair (putStep step) ((z.term _).put rhs)))
  | _, .congIdRight ty lhs step => .pair (.atom 11) (.pair ((z.term _).put ty) (.pair ((z.term _).put lhs) (putStep step)))
  | _, .congLam body => .pair (.atom 12) (putStep body)
  | _, .congAppFun step arg => .pair (.atom 13) (.pair (putStep step) ((z.term _).put arg))
  | _, .congAppArg fn step => .pair (.atom 14) (.pair ((z.term _).put fn) (putStep step))
  | _, .congPairFst step sndTerm => .pair (.atom 15) (.pair (putStep step) ((z.term _).put sndTerm))
  | _, .congPairSnd fstTerm step => .pair (.atom 16) (.pair ((z.term _).put fstTerm) (putStep step))
  | _, .congFst step => .pair (.atom 17) (putStep step)
  | _, .congSnd step => .pair (.atom 18) (putStep step)
  | _, .congRefl step => .pair (.atom 19) (putStep step)

def readStep : (n : Nat) → Data → Option (StructuralConversionCode.StepCode H Root n)
  | n, .pair (.atom 0) (.pair body arg) => do
      return .betaPi (← (z.term (n+1)).get body) (← (z.term n).get arg)
  | n, .pair (.atom 1) (.pair fstTerm sndTerm) => do
      return .betaSigmaFst (← (z.term n).get fstTerm) (← (z.term n).get sndTerm)
  | n, .pair (.atom 2) (.pair fstTerm sndTerm) => do
      return .betaSigmaSnd (← (z.term n).get fstTerm) (← (z.term n).get sndTerm)
  | _, .pair (.atom 3) (.pair lhs rhs) => do
      return .head (← z.head.get lhs) (← z.head.get rhs)
  | n, .pair (.atom 4) payload => do
      return .root (← (z.root n).get payload)
  | n, .pair (.atom 5) (.pair step codomain) => do
      return .congPiDom (← readStep n step) (← (z.term (n+1)).get codomain)
  | n, .pair (.atom 6) (.pair domain step) => do
      return .congPiCod (← (z.term n).get domain) (← readStep (n+1) step)
  | n, .pair (.atom 7) (.pair step codomain) => do
      return .congSigmaDom (← readStep n step) (← (z.term (n+1)).get codomain)
  | n, .pair (.atom 8) (.pair domain step) => do
      return .congSigmaCod (← (z.term n).get domain) (← readStep (n+1) step)
  | n, .pair (.atom 9) (.pair step (.pair lhs rhs)) => do
      return .congIdTy (← readStep n step) (← (z.term n).get lhs) (← (z.term n).get rhs)
  | n, .pair (.atom 10) (.pair ty (.pair step rhs)) => do
      return .congIdLeft (← (z.term n).get ty) (← readStep n step) (← (z.term n).get rhs)
  | n, .pair (.atom 11) (.pair ty (.pair lhs step)) => do
      return .congIdRight (← (z.term n).get ty) (← (z.term n).get lhs) (← readStep n step)
  | n, .pair (.atom 12) body => do
      return .congLam (← readStep (n+1) body)
  | n, .pair (.atom 13) (.pair step arg) => do
      return .congAppFun (← readStep n step) (← (z.term n).get arg)
  | n, .pair (.atom 14) (.pair fn step) => do
      return .congAppArg (← (z.term n).get fn) (← readStep n step)
  | n, .pair (.atom 15) (.pair step sndTerm) => do
      return .congPairFst (← readStep n step) (← (z.term n).get sndTerm)
  | n, .pair (.atom 16) (.pair fstTerm step) => do
      return .congPairSnd (← (z.term n).get fstTerm) (← readStep n step)
  | n, .pair (.atom 17) step => do
      return .congFst (← readStep n step)
  | n, .pair (.atom 18) step => do
      return .congSnd (← readStep n step)
  | n, .pair (.atom 19) step => do
      return .congRefl (← readStep n step)
  | _, _ => none

theorem readStep_put {n : Nat} (p : StructuralConversionCode.StepCode H Root n) : readStep z n (putStep z p) = some p := by
  induction p <;> simp_all [putStep,readStep,Codec.get_put]

def putConversion : {n : Nat} → StructuralConversionCode.Code H Root n → Data
  | _, .single step => .pair (.atom 0) (putStep z step)
  | _, .refl term => .pair (.atom 1) ((z.term _).put term)
  | _, .symm proof => .pair (.atom 2) (putConversion proof)
  | _, .trans first second => .pair (.atom 3) (.pair (putConversion first) (putConversion second))

def readConversion : (n : Nat) → Data → Option (StructuralConversionCode.Code H Root n)
  | n, .pair (.atom 0) step => do
      return .single (← readStep z n step)
  | n, .pair (.atom 1) term => do
      return .refl (← (z.term n).get term)
  | n, .pair (.atom 2) proof => do
      return .symm (← readConversion n proof)
  | n, .pair (.atom 3) (.pair first second) => do
      return .trans (← readConversion n first) (← readConversion n second)
  | _, _ => none

theorem readConversion_put {n : Nat} (p : StructuralConversionCode.Code H Root n) : readConversion z n (putConversion z p) = some p := by
  induction p <;> simp_all [putConversion,readConversion,readStep_put,Codec.get_put]

def putTyping : {n : Nat} → StructuralTypingReplay.Code H (StructuralConversionCode.Code H Root) n → Data
  | _, .headType => .atom 0
  | _, .var => .atom 1
  | _, .const level formation => .pair (.atom 2) (.pair (z.head.put level) (putTyping formation))
  | _, .piForm domLevel bodyLevel domain body => .pair (.atom 3) (.pair (z.head.put domLevel) (.pair (z.head.put bodyLevel) (.pair (putTyping domain) (putTyping body))))
  | _, .sigmaForm domLevel bodyLevel domain body => .pair (.atom 4) (.pair (z.head.put domLevel) (.pair (z.head.put bodyLevel) (.pair (putTyping domain) (putTyping body))))
  | _, .lamIntro level formation body => .pair (.atom 5) (.pair (z.head.put level) (.pair (putTyping formation) (putTyping body)))
  | _, .appElim domain body fn arg => .pair (.atom 6) (.pair ((z.term _).put domain) (.pair ((z.term _).put body) (.pair (putTyping fn) (putTyping arg))))
  | _, .pairIntro level formation lhs rhs => .pair (.atom 7) (.pair (z.head.put level) (.pair (putTyping formation) (.pair (putTyping lhs) (putTyping rhs))))
  | _, .fstElim body pair => .pair (.atom 8) (.pair ((z.term _).put body) (putTyping pair))
  | _, .sndElim domain body pair => .pair (.atom 9) (.pair ((z.term _).put domain) (.pair ((z.term _).put body) (putTyping pair)))
  | _, .idForm level formation lhs rhs => .pair (.atom 10) (.pair (z.head.put level) (.pair (putTyping formation) (.pair (putTyping lhs) (putTyping rhs))))
  | _, .reflIntro ty term => .pair (.atom 11) (.pair ((z.term _).put ty) (putTyping term))
  | _, .cumul level term => .pair (.atom 12) (.pair (z.head.put level) (putTyping term))
  | _, .convert srcType level src formation conversion => .pair (.atom 13) (.pair ((z.term _).put srcType) (.pair (z.head.put level) (.pair (putTyping src) (.pair (putTyping formation) (putConversion z conversion)))))

def readTyping : (n : Nat) → Data → Option (StructuralTypingReplay.Code H (StructuralConversionCode.Code H Root) n)
  | _, .atom 0 => some .headType
  | _, .atom 1 => some .var
  | _, .pair (.atom 2) (.pair level formation) => do
      return .const (← z.head.get level) (← readTyping 0 formation)
  | n, .pair (.atom 3) (.pair domLevel (.pair bodyLevel (.pair domain body))) => do
      return .piForm (← z.head.get domLevel) (← z.head.get bodyLevel) (← readTyping n domain) (← readTyping (n+1) body)
  | n, .pair (.atom 4) (.pair domLevel (.pair bodyLevel (.pair domain body))) => do
      return .sigmaForm (← z.head.get domLevel) (← z.head.get bodyLevel) (← readTyping n domain) (← readTyping (n+1) body)
  | n, .pair (.atom 5) (.pair level (.pair formation body)) => do
      return .lamIntro (← z.head.get level) (← readTyping n formation) (← readTyping (n+1) body)
  | n, .pair (.atom 6) (.pair domain (.pair body (.pair fn arg))) => do
      return .appElim (← (z.term n).get domain) (← (z.term (n+1)).get body) (← readTyping n fn) (← readTyping n arg)
  | n, .pair (.atom 7) (.pair level (.pair formation (.pair lhs rhs))) => do
      return .pairIntro (← z.head.get level) (← readTyping n formation) (← readTyping n lhs) (← readTyping n rhs)
  | n, .pair (.atom 8) (.pair body pair) => do
      return .fstElim (← (z.term (n+1)).get body) (← readTyping n pair)
  | n, .pair (.atom 9) (.pair domain (.pair body pair)) => do
      return .sndElim (← (z.term n).get domain) (← (z.term (n+1)).get body) (← readTyping n pair)
  | n, .pair (.atom 10) (.pair level (.pair formation (.pair lhs rhs))) => do
      return .idForm (← z.head.get level) (← readTyping n formation) (← readTyping n lhs) (← readTyping n rhs)
  | n, .pair (.atom 11) (.pair ty term) => do
      return .reflIntro (← (z.term n).get ty) (← readTyping n term)
  | n, .pair (.atom 12) (.pair level term) => do
      return .cumul (← z.head.get level) (← readTyping n term)
  | n, .pair (.atom 13) (.pair srcType (.pair level (.pair src (.pair formation conversion)))) => do
      return .convert (← (z.term n).get srcType) (← z.head.get level) (← readTyping n src) (← readTyping n formation) (← readConversion z n conversion)
  | _, _ => none

theorem readTyping_put {n : Nat} (p : StructuralTypingReplay.Code H (StructuralConversionCode.Code H Root) n) : readTyping z n (putTyping z p) = some p := by
  induction p <;> simp_all [putTyping,readTyping,readConversion_put,Codec.get_put]



abbrev ConvData (H : Type) (Root : Nat → Type) := StructuralConversionCode.Code H Root
abbrev TypeData (H : Type) (Root : Nat → Type) := StructuralTypingReplay.Code H (ConvData H Root)
abbrev ContextData (H : Type) (Root : Nat → Type) := StructuralTypingReplay.ContextCode H (ConvData H Root)

def conversion (n : Nat) : Codec (ConvData H Root n) := ⟨putConversion z,readConversion z n,readConversion_put z⟩

def typing (n : Nat) : Codec (TypeData H Root n) := ⟨putTyping z,readTyping z n,readTyping_put z⟩

def putContext : {n : Nat} → ContextData H Root n → Data
  | _,.nil => .atom 0
  | _,.snoc previous level formation => .pair (putContext previous) (.pair (z.head.put level) (putTyping z formation))

def readContext : (n : Nat) → Data → Option (ContextData H Root n)
  | 0,.atom 0 => some .nil
  | n+1,.pair previous (.pair level formation) => do
    return .snoc (← readContext n previous) (← z.head.get level) (← readTyping z n formation)
  | _,_ => none

theorem readContext_put {n : Nat} (p : ContextData H Root n) : readContext z n (putContext z p) = some p := by
  induction p <;> simp_all [putContext,readContext,Codec.get_put,readTyping_put]

def context (n : Nat) : Codec (ContextData H Root n) := ⟨putContext z,readContext z n,readContext_put z⟩

/-- Validate the supplied list length before reconstructing its scope-indexed function. -/
def slots {X : Type} (values : Codec X) (k : Nat) : Codec (Fin k → X) :=
  (Codec.list values).mapped List.ofFn
    (fun xs => if h : xs.length = k then some (fun i => xs[i.val]'(h.symm ▸ i.isLt)) else none)
    (fun _ => by simp [List.length_ofFn])

section Instances
variable {R : Rules H} {n : Nat} (D : StructuralConversionCode.RootDecoder R.computation)
variable (atoms : Symbols H D.Code) (P : List (Schema H)) (Γ : Ctx H n)

abbrev Payload (i : Fin P.length) := (Sub H P[i].arity n) ×
  (ContextData H D.Code n × ((Fin P[i].arity → TypeData H D.Code n) × ConvData H D.Code n))

def payloadCodec (i : Fin P.length) : Codec (Payload (n := n) D P i) :=
  Codec.prod (slots (atoms.term n) P[i].arity)
    (Codec.prod (context atoms n) (Codec.prod (slots (typing atoms n) P[i].arity) (conversion atoms n)))

def instanceCodec : Codec (Receipts.Instance D P Γ) :=
  (Codec.sigma (Codec.fin P.length) (payloadCodec (n := n) D atoms P)).mapped
    (fun c => ⟨c.index,c.assignment,c.arguments.context,c.arguments.arguments,c.conversion⟩)
    (fun ⟨i,σ,ambient,args,conv⟩ => some ⟨i,σ,⟨ambient,args⟩,conv⟩)
    (fun ⟨_,_,⟨_,_⟩,_⟩ => rfl)
end Instances

variable {X C : Type} (term : Codec X) (root : Codec C)

def putEquation : Receipts.Equation X C → Data
  | .generator proof => .pair (.atom 0) (root.put proof)
  | .refl x => .pair (.atom 1) (term.put x)
  | .symm p => .pair (.atom 2) (putEquation p)
  | .trans p q => .pair (.atom 3) (.pair (putEquation p) (putEquation q))

def readEquation : Data → Option (Receipts.Equation X C)
  | .pair (.atom 0) d => (root.get d).map .generator
  | .pair (.atom 1) x => (term.get x).map .refl
  | .pair (.atom 2) p => (readEquation p).map .symm
  | .pair (.atom 3) (.pair p q) => do return .trans (← readEquation p) (← readEquation q)
  | _ => none

theorem readEquation_put (p : Receipts.Equation X C) : readEquation term root (putEquation term root p) = some p := by
  induction p <;> simp_all [readEquation,putEquation,Codec.get_put]

def equation : Codec (Receipts.Equation X C) :=
  ⟨putEquation term root,readEquation term root,readEquation_put term root⟩

def moveCodec {R : Rules H} {n : Nat} (D : StructuralConversionCode.RootDecoder R.computation)
    (atoms : Symbols H D.Code) (E P : List (Schema H)) (Γ : Ctx H n) : Codec (Receipts.Move D E P Γ) :=
  let eq := equation (atoms.term n) (instanceCodec D atoms E Γ)
  (Codec.prod eq (Codec.prod (instanceCodec D atoms P Γ) eq)).mapped
    (fun c => (c.before,c.firing,c.after)) (fun (p,r,q) => some ⟨p,r,q⟩) (fun _ => rfl)

end Mettapedia.GSLT.LanguageDef.DependentSignatures.ReceiptCodecs
