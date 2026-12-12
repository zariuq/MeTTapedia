module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationSession

/-! # Public replay of an independently linked source certificate

The flat schedule is generated from the actual instruction addresses. After
startup the only external per-step evidence is the receiving declaration
registry; all structural and binder facts are constructed from the source.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Logic.DerivationGraph HOLNativeTermGraph HOLNativeInference HOLNativeCompleteness
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeSessionCompleteness (fresh_session)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Link (indices)

theorem linked_triangle {v ms cert} {policy : AxiomPolicy} [DecidablePred policy] (x : Link.Checked v ms cert)
    (reg : HOLNativeSignature.Registry) (extent : ms.size ≤ x.image.grants.size)
    (licensed : HOLNativeHosted.licensedGraph reg x.image.graph = true)
    (admitted : (admitSyntax x.image.graph).isSome = true)
    (sealedRows : x.image.grants.all (isBoolean x.image.graph) = true)
    (source : (ProofSystem.checker policy).check claim cert = true)
    (registered : RegisteredHistory ⟨reg,x.image.graph,x.image.grants⟩ ⟨x.image.graph,#[],#[]⟩
      (x.image.events.map Compiler.Event.code)) :
    let cs := x.image.events.map Compiler.Event.code
    let w : HOLNativeHosted.World := ⟨reg,x.image.graph,x.image.grants⟩
    let keys := (cs.map Instruction.rule).toArray
    ∃ s out parts, HOLNativeSession.start w = some s ∧
      cs.foldlM HOLNativeSession.Session.issue s = some out ∧
      (Link.flatTape 0 cs).foldlM (fun t r => HOLNativeSession.Session.flat t keys r) s = some out ∧
      HOLNativeSession.frameRun s (cs.flatMap frameBlock) = some out ∧
      HOLNativeSessionCompleteness.coldAudit w s.store cs = some out.store ∧
      view out.store x.image.root = some parts ∧ Exact v out.store.graph ms parts claim ∧
      identityOf out.store = cs ∧ out.frames = [] := by
  dsimp only
  let w : HOLNativeHosted.World := ⟨reg,x.image.graph,x.image.grants⟩
  let cs := x.image.events.map Compiler.Event.code
  obtain ⟨s,start,st,em⟩ := fresh_session w licensed admitted sealedRows
  obtain ⟨cache,ran,root⟩ := (ProofSystem.checker_check_iff policy ..).mp source
  have prefixRows : Aligned v ms s.store #[] := by rw [st]; exact ⟨rfl,by simp⟩
  have roles : Roles v s.store.graph := by rw [st]; exact x.roles
  have rows : List.Forall₂ (RowLink v s.store.graph ms w.grants) cs cert.1 := by rw [st]; exact x.rows
  have flat := indices (cs.map Instruction.rule).toArray cs 0 (fun i r seen => by simp [seen])
  obtain ⟨out,dag,fl,fr,cold,aligned,journal,empty⟩ :=
    public_triangle extent em roles prefixRows rows ran (st ▸ registered) flat
  obtain ⟨p,seen,proof⟩ := aligned.row cert.2 claim root
  exact ⟨s,out,p,start,dag,fl,fr,cold,x.root ▸ seen,proof,by rw [journal,st]; rfl,empty⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
