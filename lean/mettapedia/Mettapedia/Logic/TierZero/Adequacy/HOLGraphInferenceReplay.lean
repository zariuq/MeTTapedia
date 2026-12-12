module

public import Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference

/-! # Source observations and semantic authority for addressed HOL replay -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Logic
open ProofExecution (Origin Receipt)

/-- Every published receipt retains precisely its source occurrence's result,
ordered premise addresses and origin, even for an unused row after the root. -/
theorem projection_observations {atoms : HOLSyntaxArena.Cache} {db : Tables}
    {prior : Array Theorem} {ns : List Node} {rs : List Receipt}
    (made : projectFrom atoms db prior ns = some rs) :
    List.Forall₂ (fun (n : Node) (r : Receipt) =>
      r.parents = n.op.parents ∧ r.origin = n.origin ∧ db.theorems[n.result]? = some r.conclusion) ns rs := by
  induction ns generalizing prior rs with
  | nil => cases made; exact .nil
  | cons n ns ih =>
    obtain ⟨r, first, tail⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨rows, rest, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    obtain ⟨edges, source, claim, _⟩ := Node.observations first
    exact .cons ⟨edges,source,claim⟩ (ih rest)

/-- The graph checker starts by validating *all* authored arena rows. -/
def checkSource (policy : AxiomPolicy) [DecidablePred policy] (syntaxRows : List HOLSyntaxArena.Row)
    (g : Certificate) : Bool :=
  (HOLSyntaxArena.replay syntaxRows).any fun atoms => check policy atoms g

def projectSource (syntaxRows : List HOLSyntaxArena.Row) (g : Certificate) :
    Option (Theorem × ProofSystem.Certificate) := (HOLSyntaxArena.replay syntaxRows).bind (project · g)

theorem checkSource_iff (policy : AxiomPolicy) [DecidablePred policy] (rows : List HOLSyntaxArena.Row)
    (g : Certificate) :
    checkSource policy rows g = true ↔ ∃ claim cert, projectSource rows g = some (claim,cert) ∧
      (ProofSystem.checker policy).check claim cert = true := by
  cases h : HOLSyntaxArena.replay rows with
  | none => simp [checkSource,projectSource,h]
  | some atoms => simpa [checkSource,projectSource,h] using check_iff policy atoms g

theorem derives_of_check (policy : AxiomPolicy) [DecidablePred policy] {rows : List HOLSyntaxArena.Row}
    {g : Certificate} {claim : Theorem} {cert : ProofSystem.Certificate}
    (projected : projectSource rows g = some (claim,cert)) (accepted : checkSource policy rows g = true) :
    Derives (Rule policy) claim := by
  obtain ⟨th,c,other,ok⟩ := (checkSource_iff ..).mp accepted
  cases Option.some.inj (projected.symm.trans other)
  exact (ProofSystem.checker_authority policy).sound _ _ ok

/-- Only the receiving theorem authority and original HOL model theorem
contribute semantic force. Every syntax and origin in the transport is data. -/
theorem emptyPolicy_models {rows : List HOLSyntaxArena.Row} {g : Certificate} {claim : Theorem} {cert : ProofSystem.Certificate}
    (projected : projectSource rows g = some (claim,cert)) (accepted : checkSource emptyAxiomPolicy rows g = true)
    (model : HOL.HenkinModel AtomicTy Symbol) (extensional : model.FunctionsRespectEqv) :
    ∃ φ, Translates [] claim.sequent.concl.term .prop φ ∧
      ((∀ ψ ∈ translatedHypotheses claim.sequent.hyp, model.models ψ) → model.models φ) := by
  obtain ⟨th,c,other,ok⟩ := (checkSource_iff ..).mp accepted
  cases Option.some.inj (projected.symm.trans other)
  exact ProofSystem.checker_models ok model extensional

/-- A registered proof step appends one result while preserving its current
signature; declaration events in an outer tape may change the state between
such steps. The receipt contains the exact checked witness and both data and
proof edges can be inspected through `Node.observations`. -/
theorem registered_observations (policy : AxiomPolicy) [DecidablePred policy] (b : HOLLightTransport.Backend)
    {atoms : HOLSyntaxArena.Cache} {db : Tables} {before after : ProofExecution.Registered.State} {n : Node}
    (ok : stepRegistered policy b atoms db before n = some after) :
    ∃ r : Receipt, n.read atoms db before.cache = some r ∧
      r.parents = n.op.parents ∧ r.origin = n.origin ∧ db.theorems[n.result]? = some r.conclusion ∧
      DerivationGraph.lookupPremises before.cache r.parents = some r.witness.premises ∧
      r.witness.check policy = some r.conclusion ∧ after.context = before.context ∧
      after.cache = before.cache.push r.conclusion ∧
      after.receipts = before.receipts.push ⟨.proof r (ExportReplay.instanceCertificates before.context.signature),[r.conclusion]⟩ := by
  rw [stepRegistered_eq] at ok
  obtain ⟨cmd, projection, ran⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r, read, request⟩ := Option.bind_eq_some_iff.mp projection
  cases Option.some.inj request
  obtain ⟨output, checked, context, cache, journal⟩ := ProofExecution.Registered.apply_result policy ran
  obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp checked
  split at rest
  · cases Option.some.inj rest
    obtain ⟨edges,origin,result,parents⟩ := Node.observations read
    have primitive := ((ProofSystem.node_replay_iff policy ..).mp step).2.1
    exact ⟨r, read, edges, origin, result, parents, primitive, context, by simpa using cache, journal⟩
  · contradiction

end Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference
