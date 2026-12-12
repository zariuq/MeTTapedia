module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationBranch
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RetainedTransferPublication

/-! # Publishing one original HE equation alternative after a store edit

The frontier belongs to the lookup that produced it. The selected declaration
must retain its occurrence identity. The pending control, its readiness and
the permission for the proposed output are properties of the reached store.
No check here executes a body or obtains an alternative by rerunning it. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveEquationCommit
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed Spec.Eval.Steps
open RecursiveTasks.Contextual (Control)
open RecursiveMachine.Contextual (LocalStepWith)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues
open HEAddressedEquationBranch
open Mettapedia.Machines.ReadOnlyQuery (run)
variable {C : Type}

/-- Retaining an occurrence is stronger than rediscovering its old value at
the same index. Unrelated declarations and the destination's siblings may
change. A retained immutable object is another possible implementation. -/
def keeps (origin : Nat) (ws : List (Write Nat)) :=
  ws.all (fun e => separated e.address (origin,[]))

theorem pin_survives {s t : Store Nat} {ws can} (batch : Batch can s ws t)
    {snap : Space} {id : Nat → Nat} (held : Held snap s id) {i a}
    (member : snap.atoms[i]? = some a) (kept : keeps (id i) ws = true) :
    t.read (id i,[]) = some (atomCode a) := by
  obtain ⟨live,at_⟩ := held.atIndex i a member
  rw [read_batch batch _ (List.all_eq_true.mp kept)]
  simp [Store.read,part?,live,at_]

structure Branch where
  call : Call
  head : EquationWork
  tail : List EquationWork
  frame : Frame
  policy : Completed.Policy

def Branch.old (b : Branch) := packet (pending b.call (b.head::b.tail)) b.call.stack
def Branch.next (b : Branch) := packet (producer b.policy b.call b.head b.frame) (later b.call b.tail)
def Branch.decl (b : Branch) := atomCode (raw b.head)

def candidate (b : Branch) (origin : Nat) (dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool) :
    LiveAddressed.Checked.Item (ScopedTransferFiring.code b.decl b.old b.next) C :=
  ⟨ScopedTransferFiring.prepared (origin,[]) dst b.decl b.old b.next,dst,strategy,writer⟩

/-- The selected literal transfer under a real writer. Its successful result
is exactly a path copy, not a reconstruction that can reorder siblings.
The precondition on the decision establishes both descent and contraction. -/
theorem transfer_exact (b : Branch) (origin : Nat) (dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (s t : Store Nat) (k : EquationStore Tree)
    (pin : s.read (origin,[]) = some b.decl) (apart : origin ≠ dst.1)
    (focus : (TracedFiringPolicy.decision strategy s dst).answer.2 = some b.old)
    (consistent : ground.Models (a:=()) (b:=()) () k) :
    LiveAddressed.Commit s k (candidate b origin dst strategy writer) t ↔
      (run (StrategyReads.store s) (writer (.put dst b.next))).answer = true ∧
      apply? s (.put dst b.next) = some t := by
  have source : origin ∈ s.live := by
    by_contra absent
    simp [Store.read,absent] at pin
  have atSrc : s.label origin = b.decl := by simpa [Store.read,part?,source] using pin
  have exact_ := LiveAddressed.Transfer.commit_exact b.decl b.old b.next (origin,[]) dst strategy writer s t k
    source (fun h => apart (congrArg Prod.fst h)) (by simpa [RulePositions.probe] using atSrc) consistent
  exact ⟨fun h => (exact_.mp h).2,fun h => exact_.mpr ⟨focus,h⟩⟩

/-- No origin certificate, checked but not published, or a published result.
On the first outcome a client needs the retained original, not another
lookup in today's space. Neither negative outcome denotes an empty HE answer. -/
def publish? (b : Branch) (id : Nat → Nat) (dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    {s : Store Nat} (atCommit : LiveAddressed.Checked.World Nat)
    (saved : LiveAddressed.Checked.Saved (candidate b (id b.head.position) dst strategy writer) s)
    {es can} (batch : Batch can s es atCommit.storage) : Option (Option (LiveAddressed.Checked.World Nat)) :=
  if keeps (id b.head.position) es then
    some (LiveAddressed.Checked.resumeAt _ (id b.head.position) atCommit saved batch b.old) else none

/-- Two independent meanings: on the left an original HE contextual unifier
and a concrete ground Transform publication; on the right an HE scheduling
step, live contraction and writer permission, and a single path-copy edit.
The pure demand decision may be reused or recomputed. Neither the body nor
any pending alternative is executed by this comparison. -/
theorem after_edit (b : Branch) (svc : ArgumentService) (now snap : Space)
    (dispatch : Spec.Eval.GroundedDispatch) (lookup : CastLookup)
    (id : Nat → Nat) (dst : Address Nat) (retained : List String) (seed fuel : Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (s : Store Nat) (atCommit : LiveAddressed.Checked.World Nat) (outStore : Store Nat)
    (saved : LiveAddressed.Checked.Saved (candidate b (id b.head.position) dst strategy writer) s)
    {es can} (batch : Batch can s es atCommit.storage) (held : Held snap s id)
    (captured : compareWord snap b.call retained seed fuel id dst
      (tickets id dst (b.head::b.tail)) = some true)
    (different : id b.head.position ≠ dst.1)
    (consistent : ground.Models (a:=()) (b:=()) () atCommit.knowledge) :
    (HEAddressedEquationBranch.ready b.policy b.call b.head b.frame ∧
      ∃ out, publish? b id dst strategy writer atCommit saved batch = some (some out) ∧
        out.storage = outStore) ↔
    keeps (id b.head.position) es = true ∧
      LocalStepWith svc now dispatch lookup b.policy
        (.work (pending b.call (b.head::b.tail)),b.call.stack)
        (.work (producer b.policy b.call b.head b.frame),later b.call b.tail) ∧
      (TracedFiringPolicy.decision strategy atCommit.storage dst).answer.2 = some b.old ∧
      (run (StrategyReads.store atCommit.storage) (writer (.put dst b.next))).answer = true ∧
      apply? atCommit.storage (.put dst b.next) = some outStore := by
  let f := candidate b (id b.head.position) dst strategy writer
  obtain ⟨_,occ⟩ := (frontier_of_comparison captured).occurrence (List.mem_cons_self (a:=b.head) (l:=b.tail))
  rw [schedules_iff]
  unfold publish?
  by_cases kept : keeps (id b.head.position) es = true
  · simp only [kept,ite_true,Option.some.injEq,true_and,LiveAddressed.Checked.resumeAt_exact]
    change _ ↔ HEAddressedEquationBranch.ready .. ∧ _ ∧ _ ∧ _
    by_cases focus : (TracedFiringPolicy.decision strategy atCommit.storage dst).answer.2 = some b.old
    · have pin : atCommit.storage.read (id b.head.position,[]) = some b.decl :=
        pin_survives batch held occ.stored kept
      have exact_ := transfer_exact b (id b.head.position) dst strategy writer atCommit.storage outStore atCommit.knowledge
        pin different focus consistent
      simp only [candidate,focus,ite_true,true_and]
      constructor
      · rintro ⟨valid,out,ok,rfl⟩
        exact ⟨valid,exact_.mp ((LiveAddressed.Checked.fire_exact ..).mp ok).commit⟩
      · rintro ⟨valid,right,copy⟩
        have commit := exact_.mpr ⟨right,copy⟩
        let target : LiveAddressed.Checked.World Nat := ⟨atCommit.knowledge ++ LiveAddressed.delta atCommit.storage f,
          outStore,(id b.head.position,LiveAddressed.reads atCommit.storage f)::atCommit.log⟩
        exact ⟨valid,target,(LiveAddressed.Checked.fire_exact ..).mpr ⟨commit,rfl,rfl⟩,rfl⟩
    · simp [candidate,focus]
  · simp [kept]

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveEquationCommit
