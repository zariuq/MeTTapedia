module

public import Mettapedia.Logic.TierZero.QDag
public import Mettapedia.Logic.TierZero.Certification.Systems.HOLProofs
public import Mettapedia.Languages.HOLLight.HOLRDeliveries

/-!
# Shared proof components for HOL Light

Within a fixed theory, an instruction cites the exact ordered premises
of a HOL inference, or introduces a sequent licensed by the axiom policy.
References are to previously justified theorems. The semantic witness
includes the proposed conclusion. No repetition of that conclusion in a
physical byte stream is required. Term and type arguments live inside
the checked requests. This section concerns the theorem sort.

The store law returns the same theorem, including hypotheses and axiom
dependencies. It connects the postorder semantics to the compact proof
language, the proof graph interpretation and shared OpenTheory. Theory
extensions, changes of policy and deliveries are ordered barriers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.QDag

open Mettapedia.Languages.OpenTheory Mettapedia.Logic
open Mettapedia.Logic.TierZero.QDag
open Mettapedia.Logic.TierZero.Certification.ProofLanguage
open Mettapedia.Logic.TierZero.Certification.Systems.HOLProofs

abbrev Memory := Store Unit Theorem

variable (policy : AxiomPolicy) [DecidablePred policy]

abbrev Component := Authority.Proof (ruleWitness policy) Unit

/-- The extension of a shared segment is measured by its observable
output. Its private stack cannot change any earlier proof. -/
def Yields (m : Memory) (claim : Theorem) : Prop :=
  ∃ tree : Component policy, Authority.evaluate (ruleWitness policy) m tree = some (claim,m)

theorem yields_iff (m : Memory) (prior : Authority.Licensed (Rule policy) m.bank)
    (claim : Theorem) :
    Yields policy m claim ↔ Derives (Rule policy) claim :=
  Authority.exact_at (ruleWitness policy) (fun _ => ()) m prior claim

/-- A new segment can read the previously checked outputs but cannot use
the bank to increase the authority of the compact language. -/
theorem compact_iff (m : Memory) (prior : Authority.Licensed (Rule policy) m.bank)
    (claim : Theorem) :
    Yields policy m claim ↔ Obtained host definition Value.states (Axiom policy) claim :=
  (yields_iff policy m prior claim).trans (obtained_iff policy claim).symm

theorem shared {m : Memory} (prior : Authority.Licensed (Rule policy) m.bank)
    {claim : Theorem} (h : Yields policy m claim) :
    Derives (PolicyPrimitiveRule policy) claim :=
  obtained_shared policy ((compact_iff policy m prior claim).mp h)

/-- The reference graph and the sorted-stack presentation have exactly
the same possible theorem outputs. A particular graph and a particular
program need not use the same amount of sharing. -/
theorem graph_iff (m : Memory) (prior : Authority.Licensed (Rule policy) m.bank)
    (claim : Theorem) :
    Yields policy m claim ↔
      ∃ cert, (ProofSystem.checker policy).check claim cert = true := by
  rw [yields_iff policy m prior]
  exact ⟨(ProofSystem.checker_authority policy).complete claim,
    fun ⟨cert,h⟩ => (ProofSystem.checker_authority policy).sound claim cert h⟩

/-- Only the result of a successful computation may serve as a new cut
input. No authority is attached to a reused slot number. -/
theorem retain {m : Memory} (prior : Authority.Licensed (Rule policy) m.bank)
    {claim : Theorem} (h : Yields policy m claim) :
    Authority.Licensed (Rule policy) (m.write ((),.save) claim).bank := by
  obtain ⟨tree,ok⟩ := h
  exact Authority.save (ruleWitness policy) prior ok ()

/-- Reusing slots and taking last references preserves the result of the
very same proof graph, including refusal. Labels are occurrence addresses.
The routing hypothesis is purely about numbers, never about whether an
inference is true. -/
theorem same_graph {k : Nat} {z : Store Unit (Fin k)}
    {nodes : List ProofExecution.Receipt} {rows : List (Layout.Row Unit Theorem RuleRequest)}
    (layout : Layout.Routes (Store.empty : Store Unit (Fin 0)) nodes rows z)
    {p : Port Unit} {i : Fin k} {rest : Store Unit (Fin k)}
    (root : z.read p = some (i,rest)) (claim : Theorem) :
    (∃ m u, Layout.run (ruleWitness policy) Store.empty rows = some m ∧
      m.read p = some (claim,u)) ↔
      (ProofSystem.checker policy).check claim (nodes, i.val) = true :=
  (Layout.root_iff (ruleWitness policy) layout root claim).trans
    (ProofSystem.checker_check_iff policy claim (nodes,i.val)).symm

/-- Canonical live mode within one fixed theory. First check the whole
graph. Then restrict to its least dependency-closed slice and place the
retained nodes in a last-use bank. Both directions refer to the original
root and the complete theorem, including its axiom dependencies. -/
theorem checked_slice_iff (nodes : List ProofExecution.Receipt) (root : Nat)
    (claim : Theorem) :
    (ProofSystem.checker policy).check claim (nodes,root) = true ↔
      ∃ (kept : List ProofExecution.Receipt) (k : Nat)
        (p : Layout.Placement (ruleWitness policy) (fun _ => ()) kept k),
        TierZero.CheckedProofSlice.exportRoot (ruleWitness policy) nodes root = some (kept,k) ∧
        ∃ m u, Layout.run (ruleWitness policy) Store.empty p.rows = some m ∧
          m.read ((),.take p.slot) = some (claim,u) :=
  (ProofSystem.checker_check_iff policy claim (nodes,root)).trans
    (Layout.slice_and_place (ruleWitness policy) (fun _ => ()) nodes root claim)

/-- A delivery snapshots the theorem, so slot recycling cannot change
it. A label and an unnamed delivery have the same lifetime behavior. -/
abbrev Deliveries := List (HOLRDeliveries.Out Theorem)

abbrev Stream := State Unit Deliveries Theorem

def observe (name : Option String) (p : Access) : Record Unit Deliveries Theorem where
  inputs := [((),p)]
  outputs := []
  perform := fun _ log xs =>
    match xs with
    | [a] => .done (log ++ [⟨name,a⟩]) []
    | _ => .refuse

theorem observed {b : Stream} {p : Access} {a : Theorem} {m}
    (read : b.cells.read ((),p) = some (some a,m)) (name : Option String) (probe : Bool) :
    step probe (observe name p) b =
      .commit ⟨b.world ++ [⟨name,a⟩], .success, m⟩ := by
  simp [step, observe, Store.fetch, read, values, finish, publish]

/-- Equality of one observable step in the ID table semantics and the
stack/bank semantics, for any two addresses naming the same theorem. -/
theorem observation_agrees (v1 : HOLRDeliveries.State Theorem) (b : Stream)
    (same : v1.delivered = b.world) (name : Option String) (id : Nat) (p : Access)
    (a : Theorem) (m : Store Unit (Option Theorem))
    (old : HOLRDeliveries.live v1.table id = some a)
    (new : b.cells.read ((),p) = some (some a,m)) (probe : Bool) :
    ∃ out after, HOLRDeliveries.output v1 name id = .ok out ∧
      step probe (observe name p) b = .commit after ∧
      out.delivered = after.world ∧ after.cells = m := by
  rw [observed new, HOLRDeliveries.output, old]
  simp [same]

/-- Two occurrences may cite the same stack top. The final consuming
read removes it without losing or coalescing either delivery. -/
theorem twice (b : Stream) (a : Theorem) (probe : Bool) :
    Commits probe { b with cells := b.cells.write ((),.push) (some a) }
      [observe none .borrow, observe none .pop]
      ⟨b.world ++ [⟨none,a⟩,⟨none,a⟩], .success, b.cells⟩ := by
  refine .cons (observed (Store.borrow_push b.cells () (some a)) _ _) ?_
  refine .cons (observed (Store.pop_push b.cells () (some a)) _ _) ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact .nil _

/-- After last-use placement takes care of storage, an old DROP still
has an observable effect: it was the preceding successful record. -/
def boundary : Record Unit Deliveries Theorem :=
  ⟨[],[],fun _ log _ => .done log []⟩

/-- In a probe a failed assertion is recorded separately.
Only logical refusal or dependent failure supports EXPECT_REFUSED. -/
def expectRefused : Record Unit Deliveries Theorem :=
  ⟨[],[],fun previous log _ =>
    match previous with
    | .refused | .dependent => .done log []
    | .success | .checkFailed => .checkFailed⟩

theorem boundary_step (probe : Bool) (b : Stream) :
    step probe boundary b = .commit {b with previous := .success} := rfl

theorem boundary_run (probe : Bool) (b : Stream) (n : Nat) :
    Commits probe b (List.replicate (n+1) boundary) {b with previous := .success} := by
  induction n generalizing b with
  | zero => exact .cons (boundary_step probe b) (.nil _)
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (boundary_step probe b) (ih _)

/-- Compressing any positive run of residual DROP effects to one marker
preserves the outcome under every further sequence of records. -/
theorem one_marker (probe : Bool) (b z : Stream) (n : Nat)
    (tail : List (Record Unit Deliveries Theorem)) :
    Commits probe b (List.replicate (n+1) boundary ++ tail) z ↔
      Commits probe b (boundary :: tail) z := by
  constructor
  · intro run
    obtain ⟨u,left,right⟩ := append_iff.mp run
    have eq := left.deterministic (boundary_run probe b n)
    subst u
    exact .cons (boundary_step probe b) right
  · intro run
    cases run with
    | cons h rest =>
      rw [boundary_step] at h
      cases h
      exact (boundary_run probe b n).append rest

/-- Omitting the last marker entirely can turn a failed check into a
successful one. This remains observable even when no storage changes. -/
theorem marker_matters (b : Stream) :
    step true expectRefused {b with previous := .refused} =
      .commit {b with previous := .success} ∧
    step true expectRefused ((step true boundary {b with previous := .refused}).state b) =
      .commit {b with previous := .checkFailed} ∧
    step true expectRefused {b with previous := .checkFailed} =
      .commit {b with previous := .checkFailed} ∧
    step true expectRefused {b with previous := .dependent} =
      .commit {b with previous := .success} := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Mettapedia.Languages.HOLLight.QDag
