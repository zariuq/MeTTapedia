module

public import Mettapedia.Logic.TierZero.SharedPayloadTransform
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightNativeReplay
public import Mettapedia.Languages.HOLLight.ProofDataEncoding

/-! Lossless exchange of complete primitive HOL certificates as addressed atom
and pair nodes. Constructor incidences include the terms in the premises,
source names, type annotations, origin and symbol provenance. The receiver
supplies the theory, axiom policy, expected proof root and theorem. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLSharedCertificate

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open SharedPayload

structure Packet where
  rows : List Row
  entry : Nat

def encode (cert : ProofSystem.Certificate) : Packet :=
  let (arena,root) := pack ProofDataEncoding.certificateCodec cert
  ⟨arena.rows.toList,root⟩

def decode (p : Packet) : Option ProofSystem.Certificate :=
  unpack ProofDataEncoding.certificateCodec p.rows p.entry

theorem decode_encode (cert : ProofSystem.Certificate) : decode (encode cert) = some cert :=
  unpack_pack _ cert

abbrev Context := DefinitionAdapters.TheoryContext
abbrev Backend := HOLLightTransport.Backend

def commands (ctx : Context) (cert : ProofSystem.Certificate) : List ProofExecution.Registered.Command :=
  let witnesses := ExportReplay.instanceCertificates ctx.signature
  cert.1.map (fun r => .proof r witnesses)

def rootMatches (expected : Nat) (claim : Theorem) (pos : Nat)
    (s : Option ProofExecution.Registered.State) : Bool :=
  pos == expected && s.any (fun out => out.cache[expected]? == some claim)

def check (policy : AxiomPolicy) [DecidablePred policy] (ctx : Context) (b : Backend)
    (expected : Nat) (claim : Theorem) (p : Packet) : Bool :=
  (decode p).any fun cert => rootMatches expected claim cert.2
    (HOLLightTransport.replayRegistered policy b (ProofExecution.Registered.empty ctx) (commands ctx cert))

theorem check_triangle (policy : AxiomPolicy) [DecidablePred policy] (ctx : Context) (b : Backend)
    (expected : Nat) (claim : Theorem) (cert : ProofSystem.Certificate) :
    check policy ctx b expected claim (encode cert) = rootMatches expected claim cert.2
      (ProofExecution.Registered.replayFrom policy (ProofExecution.Registered.empty ctx) (commands ctx cert)) := by
  simp [check, decode_encode, HOLLightTransport.replayRegistered_eq]

theorem check_agrees (policy : AxiomPolicy) [DecidablePred policy] (ctx : Context) (a b : Backend)
    (expected : Nat) (claim : Theorem) (p : Packet) :
    check policy ctx a expected claim p = check policy ctx b expected claim p := by
  simp [check, HOLLightTransport.replayRegistered_eq]

open Mettapedia.OSLF.Binding.WireCodec
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Scoped.Physical (Store bag)

/-- The constructor carrier has a direct Transform execution. The acceptance
observation includes the receiving LCF check, which is independently selected
and can reject even a perfectly well-formed carrier. -/
theorem accepted_iff_physical (policy : AxiomPolicy) [DecidablePred policy] (ctx : Context)
    (b : Backend) (root : Nat) (claim : Theorem) (p : Packet) (s : Store Physical.Cell)
    (initial : bag s = Physical.image #[])
    (consistent : (GroundAtomEffects.action Physical.Cell).Consistent s.equations) :
    check policy ctx b root claim p = true ↔
      ∃ (t : Store Physical.Cell) (values : Array Data) (wire : Data) (cert : ProofSystem.Certificate),
        Physical.Path 0 s p.rows t ∧ bag t = Physical.image values ∧
        values[p.entry]? = some wire ∧
        ProofDataEncoding.certificateCodec.get wire = some cert ∧
        rootMatches root claim cert.2 (ProofExecution.Registered.replayFrom policy
          (ProofExecution.Registered.empty ctx) (commands ctx cert)) = true := by
  unfold check decode unpack
  simp only [HOLLightTransport.replayRegistered_eq,Option.any_eq_true]
  constructor
  · rintro ⟨cert,decoded,ok⟩
    obtain ⟨vs,replayed,tail⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨wire,found,read⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨t,path,store⟩ := Physical.path_complete #[] vs s p.rows initial consistent replayed
    exact ⟨t,vs,wire,cert,path,store,found,read,ok⟩
  · rintro ⟨t,vs,wire,cert,path,store,found,read,ok⟩
    obtain ⟨after,replayed,image⟩ := Physical.path_sound #[] initial path
    have eq := Physical.image_injective (image.symm.trans store)
    subst after
    exact ⟨cert,by simp [replayed,found,read],ok⟩

#print axioms decode_encode
#print axioms check_triangle
#print axioms accepted_iff_physical
end Mettapedia.Logic.TierZero.Adequacy.HOLSharedCertificate
