module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoReplicationExtension
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedNamed
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.EarlyTransitions

@[expose] public section

/-!
# Guarded input and restriction through rho definitions

This lowering uses the maintained compiler for the continuations. It matches
a replicated pi reception with one primitive guarded reception, and lowers a
restricted continuation to a call to the stateful rho allocator. The
continuations in these clauses are restriction- and replication-free.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoDefinedPi

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus (ReducesN semanticCommSubst)
open Mettapedia.GSLT.Meredith.RhoExample (rhoGSLT)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.ForwardSimulation
open RhoEncodingTyping (rhoAtomicNameContext)
open RhoScopedNamed (atomicChannel namedHandler)
open RhoScopedServers (Channel parallel send)
open RhoScopedAllocation (allocatedName)
open RhoReplicationExtension

/-- Compile the guarded replication constructor with an explicit code
channel. Subsequent requests supply the name for the input binder. -/
def compileReplicate {body : Process} (free : RestrictionFree body)
    (self channel binder namespaceName valueName : Name) : Term rhoAtomicNameContext :=
  .persistentInput (atomicChannel self) (atomicChannel channel)
    (namedHandler free binder namespaceName valueName)

/-- The pi computation retains the actual server and substitutes the
transmitted name. The fused rho reception reaches the corresponding
translated state, modulo the base equations for quotation and drop. -/
theorem replicated_communication {body : Process} (free : RestrictionFree body)
    (self channel binder datum namespaceName valueName : Name)
    (different : binder ≠ datum) (convention : BarendregtFor binder datum body) :
    Nonempty (Reduces (.par (.replicate channel binder body) (.output channel datum))
      (.par (body.substitute binder datum) (.replicate channel binder body))) ∧
    (theory rhoAtomicNameContext).Step
      (.par [.core (encode (.output channel datum) namespaceName valueName),
        compileReplicate free self channel binder namespaceName valueName])
      (.par [compileReplicate free self channel binder namespaceName valueName,
        .core (encode (body.substitute binder datum) namespaceName valueName)]) := by
  refine ⟨receive_reduces (.inr ⟨binder, body, rfl⟩) datum, ?_⟩
  let handler := namedHandler free binder namespaceName valueName
  let payload := Pattern.apply "PDrop" [.fvar datum]
  have fired := persistent_receive_step (atomicChannel self) (atomicChannel channel) handler payload
  refine (theory rhoAtomicNameContext).rewrites_resp_right fired ?_
  change rhoGSLT.Equiv (expand _) (expand _)
  simp only [compileReplicate, expand, List.map_cons, List.map_nil]
  have substituted := RhoEndpoint.contractum_equations free binder datum namespaceName valueName
    different convention
  refine .par_cong _ _ rfl ?_
  intro index sourceRange _
  have member : index = 0 ∨ index = 1 := by simp at sourceRange; omega
  rcases member with rfl | rfl
  · exact .refl _
  · exact substituted

/-- Compile `(ν binder) body` at an active occurrence. The handler binds the
answer, and the allocator retains its advanced seed for the next call. -/
def compileRestriction {body : Process} (free : RestrictionFree body)
    (self state request reply : Channel rhoAtomicNameContext)
    (binder namespaceName valueName : Name) (index : Nat) : Term rhoAtomicNameContext :=
  allocationRequest self state request reply (namedHandler free binder namespaceName valueName) index

/-- A restricted continuation runs with the actual allocated name. A
previous seed cannot give an equivalent name, even modulo rho's equations. -/
theorem restriction_allocates {body : Process} (free : RestrictionFree body)
    (self state request reply : Channel rhoAtomicNameContext)
    (binder namespaceName valueName : Name) (index : Nat) :
    let handler := namedHandler free binder namespaceName valueName
    let source := compileRestriction free self state request reply binder namespaceName valueName index
    let target := allocationResult self state request handler index
    (theory rhoAtomicNameContext).Step source target ∧
      Nonempty (ReducesN 4 (expand source) (expand target)) ∧
      ∀ previous < index, ¬ RhoCalculus.StructuralCongruence
        (allocatedName previous) (allocatedName index) := by
  dsimp only
  refine ⟨allocate_step self state request reply _ index, ?_, ?_⟩
  · simpa only [compileRestriction, allocationRequest, allocationResult, expand, List.map_cons, List.map_nil,
      RhoScopedAllocation.clientInvocation, RhoScopedAllocation.clientReturned, RhoScopedAllocation.server]
      using RhoScopedAllocation.client_reduces self state request reply
        (namedHandler free binder namespaceName valueName) index
  · intro previous earlier
    rw [RhoScopedAllocation.allocatedName_equiv_iff]
    exact Nat.ne_of_lt earlier

end Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoDefinedPi
