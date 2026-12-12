module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoDefinedPi
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedAllocationRuns

/-!
# A restriction inside a replicated input

The source service `!ask(reply). (ν private) reply<private>` creates a new
restriction in each continuation. Its realization leaves allocation below
the guard: the persistent input forwards each actual reply address to one
stateful allocator. An arbitrary finite batch retains its multiplicity and
produces a different quoted name for each request, including requests with
the same reply address.

Executions select the supplied request order. The caller chooses which
channels are included in the public observation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedReplication

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus (ReducesN reducesN_concat)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.ForwardSimulation (RestrictionFree)
open RhoEncodingTyping (rhoAtomicNameContext)
open RhoScopedNamed (atomicChannel namedServer named_request_reduces)
open RhoScopedServers (parallel send Channel)
open RhoScopedAllocation (allocatedName server stateToken)
open RhoScopedAllocationRuns (requestMessages replyMessages)
open RhoDefinedPi (compileReplicate)

/-- The restriction is inside, so every reception releases its own binder. -/
def sourceService (request binder privateName : Name) : Process :=
  .replicate request binder (.nu privateName (.output binder privateName))

theorem source_receive_allocates_scope (request binder privateName reply : Name)
    (binderDifferent : privateName ≠ binder) (replyDifferent : privateName ≠ reply) :
    Nonempty (Reduces (.par (sourceService request binder privateName) (.output request reply))
      (.par (.nu privateName (.output reply privateName)) (sourceService request binder privateName))) := by
  have communicates := receive_reduces (x := request) (receiver := sourceService request binder privateName)
    (.inr ⟨binder, .nu privateName (.output binder privateName), rfl⟩) reply
  simpa [sourceService, PiCalculus.receive, Process.substitute_nu_of_disjoint _ _ _ _
    binderDifferent replyDifferent, Process.substitute, binderDifferent] using communicates

/-- Moving the restriction outside changes the interface. The response
and the retained server both remain under the same binder. -/
theorem source_receive_shares_scope (request binder privateName reply : Name)
    (binderDifferent : privateName ≠ binder) (requestDifferent : privateName ≠ request)
    (replyDifferent : privateName ≠ reply) :
    let service := Process.replicate request binder (.output binder privateName)
    Nonempty (Reduces (.par (.nu privateName service) (.output request reply))
      (.nu privateName (.par (.output reply privateName) service))) := by
  dsimp only
  let service := Process.replicate request binder (.output binder privateName)
  have communicates := receive_reduces (x := request) (receiver := service)
    (.inr ⟨binder, .output binder privateName, rfl⟩) reply
  have inner : Nonempty (Reduces (.par service (.output request reply))
      (.par (.output reply privateName) service)) := by
    simpa [service, PiCalculus.receive, Process.substitute, binderDifferent] using communicates
  obtain ⟨firing⟩ := inner
  have fresh : privateName ∉ (Process.output request reply).freeNames := by
    simp [Process.freeNames, requestDifferent, replyDifferent]
  exact ⟨.struct _ _ _ _
    (.symm _ _ (.nu_par privateName service (.output request reply) fresh))
    (.res privateName _ _ firing) (.refl _)⟩

/-- The guarded handler sends the received reply address to the allocator. -/
def forwardingServer (self request allocation binder : Name) : RhoReplicationExtension.Term rhoAtomicNameContext :=
  compileReplicate (body := .output allocation binder) (by trivial) self request binder "" ""

abbrev forwardingCode (self request allocation binder : Name) : Pattern :=
  RhoReplicationExtension.expand (forwardingServer self request allocation binder)

abbrev messages (request : Name) (replies : List Name) : List Pattern :=
  requestMessages (atomicChannel request) (replies.map atomicChannel)

/-- The compiled service and all its current request occurrences, with one
allocator seed shared by the service rather than copied into its handler. -/
def compileFreshService (self request allocation binder allocatorCode allocatorState : Name)
    (index : Nat) (replies : List Name) : RhoReplicationExtension.Term rhoAtomicNameContext :=
  .par ((messages request replies).map RhoReplicationExtension.Term.core ++
    [forwardingServer self request allocation binder,
      .persistentInput (atomicChannel allocatorCode) (atomicChannel allocation)
        (RhoScopedAllocation.allocationHandler (atomicChannel allocatorState)),
      .core (stateToken (atomicChannel allocatorState) index)])

theorem expand_compileFreshService (self request allocation binder allocatorCode allocatorState : Name)
    (index : Nat) (replies : List Name) :
    RhoReplicationExtension.expand
        (compileFreshService self request allocation binder allocatorCode allocatorState index replies) =
      parallel (messages request replies ++
        [forwardingCode self request allocation binder,
          server (atomicChannel allocatorCode) (atomicChannel allocatorState) (atomicChannel allocation),
          stateToken (atomicChannel allocatorState) index]) := by
  simp [compileFreshService, RhoReplicationExtension.expand, List.map_map, Function.comp_def,
    RhoScopedAllocation.server]

private theorem forward_one (self request allocation binder reply : Name)
    (different : binder ≠ reply) (allocationDifferent : allocation ≠ binder) :
    Nonempty (ReducesN 2
      (parallel (messages request [reply] ++ [forwardingCode self request allocation binder]))
      (parallel ([forwardingCode self request allocation binder] ++ messages allocation [reply]))) := by
  have path := named_request_reduces (body := .output allocation binder) (by trivial)
    self request binder reply "" "" different trivial
  simpa [forwardingCode, forwardingServer, compileReplicate, RhoReplicationExtension.expand,
    namedServer, requestMessages, atomicChannel, Process.substitute, allocationDifferent,
    encode, rhoOutput, rhoDrop, piNameToRhoName] using path

private noncomputable def splicePath {count : Nat} {source target : List Pattern}
    (path : ReducesN count (parallel source) (parallel target)) (before after : List Pattern) :
    ReducesN count (parallel (before ++ source ++ after)) (parallel (before ++ target ++ after)) := by
  cases count with
  | zero =>
      have same := (ReducesN.zero_iff_eq _ _).mp ⟨path⟩
      have sameList : source = target := by injection same
      subst target
      exact .zero _
  | succ _ => exact path.splice before after

/-- Every dispatch preserves the server and all previously dispatched
requests in the bag. Each dispatch takes two core communications. -/
theorem forwards_requests (self request allocation binder : Name) (replies : List Name) (frame : List Pattern)
    (different : ∀ reply ∈ replies, binder ≠ reply)
    (allocationDifferent : allocation ≠ binder) :
    Nonempty (ReducesN (2 * replies.length)
      (parallel (messages request replies ++ [forwardingCode self request allocation binder] ++ frame))
      (parallel (messages allocation replies ++ [forwardingCode self request allocation binder] ++ frame))) := by
  let persistent := forwardingCode self request allocation binder
  induction replies with
  | nil =>
      exact ⟨.zero _⟩
  | cons reply rest ih =>
      let input := send (.fvar request) (.apply "PDrop" [.fvar reply])
      let output := send (.fvar allocation) (.apply "PDrop" [.fvar reply])
      obtain ⟨first⟩ := forward_one self request allocation binder reply
        (different reply (by simp)) allocationDifferent
      have firstFramed := first.splice [] (messages request rest ++ frame)
      have before : RhoCalculus.StructuralCongruence
          (parallel (messages request (reply :: rest) ++ [persistent] ++ frame))
          (parallel ([input, persistent] ++ (messages request rest ++ frame))) := by
        apply RhoCalculus.StructuralCongruence.par_perm
        have move := (List.perm_middle (a := persistent)
          (l₁ := messages request rest) (l₂ := [])).cons input
        simpa only [messages, requestMessages, List.map_cons, List.cons_append, List.nil_append,
          List.append_assoc, List.singleton_append, input, persistent, atomicChannel] using move.append_right frame
      have after : RhoCalculus.StructuralCongruence
          (parallel ([persistent, output] ++ (messages request rest ++ frame)))
          (parallel ([output] ++ (messages request rest ++ [persistent] ++ frame))) := by
        apply RhoCalculus.StructuralCongruence.par_perm
        have swap : List.Perm (persistent :: output :: (messages request rest ++ frame))
            (output :: persistent :: (messages request rest ++ frame)) := .swap _ _ _
        have move := ((List.perm_middle (a := persistent)
          (l₁ := messages request rest) (l₂ := [])).symm.append_right frame).cons output
        exact swap.trans (by
          simpa only [List.append_nil, List.nil_append, List.cons_append, List.singleton_append] using move)
      have selected : ReducesN 2
          (parallel (messages request (reply :: rest) ++ [persistent] ++ frame))
          (parallel ([output] ++ (messages request rest ++ [persistent] ++ frame))) :=
        (by simpa only [messages, requestMessages, List.map_cons, List.map_nil, List.singleton_append,
          List.cons_append, List.nil_append, input, output, persistent, atomicChannel]
          using firstFramed :
          ReducesN 2 (parallel ([input, persistent] ++ (messages request rest ++ frame)))
            (parallel ([persistent, output] ++ (messages request rest ++ frame)))).transport before after
      obtain ⟨remaining⟩ := ih (fun name member => different name (List.mem_cons_of_mem _ member))
      have restFramed : ReducesN (2 * rest.length)
          (parallel ([output] ++ (messages request rest ++ [persistent] ++ frame)))
          (parallel ([output] ++ (messages allocation rest ++ [persistent] ++ frame))) := by
        simpa only [List.append_nil, List.append_assoc, persistent] using splicePath remaining [output] []
      have joined := reducesN_concat selected restFramed
      have length : 2 + 2 * rest.length = 2 * (reply :: rest).length := by simp; omega
      rw [length] at joined
      exact ⟨by simpa only [messages, requestMessages, List.map_cons, List.cons_append,
        List.singleton_append, List.nil_append, List.append_nil, List.append_assoc, output, persistent,
        atomicChannel] using joined⟩

/-- A batch of actual receptions implements the restriction inside the
replicated guard. The allocator advances once per request. It returns
pairwise inequivalent names and avoids any supplied public namespace below
the starting seed. -/
theorem fresh_service (self request allocation binder allocatorCode allocatorState : Name)
    (index : Nat) (replies : List Name) (publicNames : List Pattern)
    (different : ∀ reply ∈ replies, binder ≠ reply)
    (allocationDifferent : allocation ≠ binder)
    (publicBound : ∀ name ∈ publicNames, RhoCalculus.Reduction.ioCount name < index) :
    let persistent := forwardingCode self request allocation binder
    let nameServer := server (atomicChannel allocatorCode) (atomicChannel allocatorState) (atomicChannel allocation)
    Nonempty (ReducesN (5 * replies.length)
      (RhoReplicationExtension.expand
        (compileFreshService self request allocation binder allocatorCode allocatorState index replies))
      (parallel ([persistent, nameServer, stateToken (atomicChannel allocatorState) (index + replies.length)] ++
        replyMessages index (replies.map atomicChannel)))) ∧
    (∀ first second : Nat, first ≠ second →
      ¬ RhoCalculus.StructuralCongruence (allocatedName (index + first)) (allocatedName (index + second))) ∧
    (∀ position : Nat, ∀ name ∈ publicNames,
      ¬ RhoCalculus.StructuralCongruence (allocatedName (index + position)) name) := by
  dsimp only
  let persistent := forwardingCode self request allocation binder
  let nameServer := server (atomicChannel allocatorCode) (atomicChannel allocatorState) (atomicChannel allocation)
  let token := stateToken (atomicChannel allocatorState) index
  refine ⟨?_, ?_, ?_⟩
  · rw [expand_compileFreshService]
    cases replies with
    | nil => exact ⟨.zero _⟩
    | cons reply rest =>
        let replies := reply :: rest
        obtain ⟨dispatch⟩ := forwards_requests self request allocation binder replies [nameServer, token]
          different allocationDifferent
        have order : RhoCalculus.StructuralCongruence
            (parallel (messages allocation replies ++ [persistent] ++ [nameServer, token]))
            (parallel (messages allocation replies ++ [nameServer, token] ++ [persistent])) := by
          apply RhoCalculus.StructuralCongruence.par_perm
          simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁ := [persistent]) (l₂ := [nameServer, token])).append_left
              (messages allocation replies)
        obtain ⟨allocate⟩ := RhoScopedAllocationRuns.service_reduces_retaining
          (atomicChannel allocatorCode) (atomicChannel allocatorState) (atomicChannel allocation)
          index (replies.map atomicChannel) [persistent]
        have finalOrder : RhoCalculus.StructuralCongruence
            (parallel ([nameServer, stateToken (atomicChannel allocatorState) (index + replies.length)] ++
              ([persistent] ++ replyMessages index (replies.map atomicChannel))))
            (parallel ([persistent, nameServer, stateToken (atomicChannel allocatorState) (index + replies.length)] ++
              replyMessages index (replies.map atomicChannel))) :=
          .par_perm _ _ List.perm_middle
        have dispatched := (Nat.mul_succ 2 rest.length) ▸ dispatch
        have allocated := (Nat.mul_succ 3 rest.length) ▸
          (show ReducesN (3 * replies.length) _ _ from by simpa only [List.length_map] using allocate)
        have joined := reducesN_concat ((show ReducesN (2 * rest.length + 1 + 1) _ _ from dispatched).transport
          (.refl _) order) ((show ReducesN (3 * rest.length + 2 + 1) _ _ from allocated).transport
            (.refl _) finalOrder)
        have length : 2 * rest.length + 1 + 1 + (3 * rest.length + 2 + 1) =
            5 * (reply :: rest).length := by simp; omega
        exact ⟨by simpa [length, replies, persistent, nameServer, token] using joined⟩
  · intro first second distinct
    rw [RhoScopedAllocation.allocatedName_equiv_iff]
    exact fun equal => distinct (Nat.add_left_cancel equal)
  · intro position
    exact RhoScopedAllocation.fresh_above_namespace_bound publicNames index _
      publicBound (Nat.le_add_right index position)

end Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedReplication
