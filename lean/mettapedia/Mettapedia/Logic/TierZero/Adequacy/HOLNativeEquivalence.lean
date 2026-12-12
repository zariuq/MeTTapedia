module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveRegistryHistory
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationSession
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessDomain
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionModels

/-! Source-to-public-session correspondence. The source certificate supplies
its own addressed program. A receiver owns its signature and can inspect
new syntax independently before accepting that program in any view. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeEquivalence
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeInference HOLNativeCompleteness Compiler
open HOLNativeSessionCompleteness (coldAudit)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness (fresh_session)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Link (indices)

theorem source_to_public {v ms claim cert ops} {policy : AxiomPolicy} [DecidablePred policy]
    (domain : SourceDomain v ms claim cert ops) (accepted : (ProofSystem.checker policy).check claim cert = true) :
    ∃ img, Compiler.compile v ms claim cert = some img ∧
      ∀ reg, let cs := img.events.map Event.code
             let world : HOLNativeHosted.World := ⟨reg,img.graph,img.grants⟩
             HOLNativeHosted.licensedGraph reg img.graph = true →
             ∃ s out parts, HOLNativeSession.start world = some s ∧
               cs.foldlM HOLNativeSession.Session.issue s = some out ∧
               (Link.flatTape 0 cs).foldlM (fun t r => HOLNativeSession.Session.flat t
                 (cs.map Instruction.rule).toArray r) s = some out ∧
               HOLNativeSession.frameRun s (cs.flatMap frameBlock) = some out ∧
               coldAudit world s.store cs = some out.store ∧ view out.store img.root = some parts ∧
               Exact v out.store.graph ms parts claim ∧ identityOf out.store = cs ∧ out.frames = [] := by
  obtain ⟨authored,emitted⟩ := compile_complete domain accepted
  refine ⟨authored.linked.image,emitted,?_⟩
  intro reg
  dsimp only
  intro signature
  let cs := authored.linked.image.events.map Event.code
  have indexed := indices (cs.map Instruction.rule).toArray cs 0 (fun i r seen => by simp [seen])
  let w : HOLNativeHosted.World := ⟨reg,authored.linked.image.graph,authored.linked.image.grants⟩
  obtain ⟨s,start,st,empty⟩ := fresh_session w signature authored.author.admitted authored.grantRows
  obtain ⟨cache,history,root⟩ := (ProofSystem.checker_check_iff policy ..).mp accepted
  have roles : Roles v s.store.graph := by rw [st]; exact authored.linked.roles
  have first : Aligned v ms s.store #[] := by rw [st]; exact ⟨rfl,by simp⟩
  have rows : List.Forall₂ (RowLink v s.store.graph ms w.grants) cs cert.1 := by rw [st]; exact authored.linked.rows
  have authority := HOLNativePrimitiveLicensing.registered_history_of_licensedGraph (w := w) s.store cs s.machine.cache.checked (st ▸ signature)
  obtain ⟨out,dag,fl,fr,cold,sound,ids,stack⟩ := HOLNativeDemandFormation.public_triangle
    (w := w) authored.grantsLength.ge empty roles first rows history authority indexed
  obtain ⟨p,seen,meaning⟩ := sound.row cert.2 claim root
  exact ⟨s,out,p,start,dag,fl,fr,cold,authored.linked.root ▸ seen,meaning,by simpa [st,identityOf] using ids,stack⟩

#print axioms source_to_public
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeEquivalence
