module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientTypedPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedAddressedCommit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralTakePlan

@[expose] public section

/-!
# A retained ambient choice checks authority in the reached store

An occurrence map transports structural selection only. The current
checked firing tests exact input, evaluation demand, the crossing
condition, and the writer for its one enclosing edit.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.LivePublication

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication RuleDomains.Interchange RuleDomains.ClosedValues
open LiveAddressed StrategyReads
open Mettapedia.Machines.ReadOnlyQuery (run)
open LiteralTakePlan (Plan)
open NestedAlignment (TypedObject BagSame Transport typed_transport)
open Search (Key Read offered result)

def structural (_ _ _ _ : Pattern) : Bool := true

private theorem structural_respects : NestedAlignment.Respects structural := by
  unfold NestedAlignment.Respects
  intros
  rfl

abbrev CrossingCheck := Read → Pattern → Q Nat Bool

/-- This witness does not contain a grant or readiness verdict. -/
structure Selected (xs : List Pattern) (d : Direction) (choice : Key) where
  payload : Read
  carried : Pattern
  seen : offered structural xs d choice = some (payload,carried)

variable {xs ys : List Pattern} {d : Direction} {choice : Key} {C I : Type}

def Selected.next (p : Selected xs d choice) : Pattern :=
  Search.patch xs choice p.payload p.carried d

theorem Selected.result (p : Selected xs d choice) :
    Search.result structural xs d choice = some p.next := by
  simp only [Search.result,p.seen,Option.map_some,Selected.next]

def select (xs : List Pattern) (d : Direction) (choice : Key) : Option (Selected xs d choice) :=
  match h : offered structural xs d choice with
  | none => none
  | some (r,c) => some ⟨r,c,h⟩

/-- Produce a new structural witness at the transported slot. No
permission observations are transported by this theorem. -/
theorem Selected.transport (p : Selected xs d choice) (t : Transport xs ys) :
    ∃ q : Selected ys d (t.key d choice), Same p.next q.next := by
  have seen := NestedAlignment.result_transport structural structural_respects t d choice
  rw [p.result] at seen
  cases next : offered structural ys d (t.key d choice) with
  | none => rw [Search.result,next] at seen; cases seen
  | some payload =>
    rcases payload with ⟨r,c⟩
    let q : Selected ys d (t.key d choice) := ⟨r,c,next⟩
    rw [q.result] at seen
    exact ⟨q,Option.some.inj seen⟩

theorem Selected.transport_typed {free : FreeTypeContext} {bound : List TypeExpr}
    (p : Selected xs d choice) (typed : ∀ a ∈ xs, TypedObject free bound a) (equal : BagSame xs ys) :
    ∃ t : Transport xs ys, ∃ q : Selected ys d (t.key d choice), Same p.next q.next := by
  obtain ⟨t⟩ := typed_transport typed equal
  exact ⟨t,p.transport t⟩

def Selected.plan (p : Selected xs d choice) (dst : Address Nat) : Plan Nat :=
  ⟨[(dst,wire (bag xs))],[(.atTake 0,.output dst,wire p.next)]⟩

def Selected.item (p : Selected xs d choice) (dst : Address Nat)
    (policy : TracedFiringPolicy.Strategy Nat C) (crossing : CrossingCheck)
    (writer : Write Nat → Q Nat Bool) :
    Checked.Item (CollectionPublication.program (Search.rule structural d choice)) C :=
  { plan := (p.plan dst).prepare ⟨bag xs,p.next,Option.mem_toList.mpr p.result,rfl⟩
      [.put dst (wire p.next)]
      (by simp [Selected.plan,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed])
      (by simp [Selected.plan,Plan.selection,Plan.values,writes?,takeWrite,makeWrite,Write.address])
    site := dst
    policy := TracedFiringPolicy.requiring policy (crossing p.payload p.carried)
    writer := writer }

/-- A successful attempt used the live crossing grant, the live
writer, and an exact check of the reached parent. The read word
belongs to that attempt. -/
theorem Selected.committed (p : Selected xs d choice) (dst : Address Nat)
    (policy : TracedFiringPolicy.Strategy Nat C) (crossing : CrossingCheck)
    (writer : Write Nat → Q Nat Bool) (i : I) (s t : Checked.World I)
    (success : Checked.fire (p.item dst policy crossing writer) i s = some t) :
    let f := p.item dst policy crossing writer
    (run (store s.storage) (crossing p.payload p.carried)).answer = true ∧
    (run (store s.storage) (writer (.put dst (wire p.next)))).answer = true ∧
    Batch (grant s.storage f) s.storage [.put dst (wire p.next)] t.storage ∧
    t.log = (i,reads s.storage f)::s.log ∧
    Fires (E := CollectionPublication.E) (.parts (policyAt s.storage f)
      (CollectionPublication.program (Search.rule structural d choice))) ground
      (state () s.knowledge s.storage) (state () t.knowledge t.storage) (grant s.storage f) := by
  intro f
  have happened := (Checked.fire_exact ..).mp success
  have authorized := (batch_permissions ..).mp happened.commit.writes
  have write : grant s.storage f (.put dst (wire p.next)) = true := by
    simpa only [f,Selected.item,Plan.prepare,List.all_cons,List.all_nil,Bool.and_true] using authorized.1
  have crossing_ := TracedFiringPolicy.required_at_decision policy (crossing p.payload p.carried)
    s.storage dst happened.commit.demanded
  exact ⟨crossing_,write,happened.commit.writes,happened.observations,happened.fires⟩

theorem Selected.crossing_revoked (p : Selected xs d choice) (dst : Address Nat)
    (policy : TracedFiringPolicy.Strategy Nat C) (crossing : CrossingCheck)
    (writer : Write Nat → Q Nat Bool) (i : I) (s : Checked.World I)
    (blocked : (run (store s.storage) (crossing p.payload p.carried)).answer = false) :
    Checked.fire (p.item dst policy crossing writer) i s = none := by
  cases h : Checked.fire (p.item dst policy crossing writer) i s with
  | none => rfl
  | some v =>
    have yes := (p.committed dst policy crossing writer i s v h).1
    rw [blocked] at yes
    cases yes

/-- With the literal input still at its address, saved strategy
reads may save work but cannot change a fresh firing's answer.
The existing resume operation validates those reads and asks the
live writer in either case. A reordered input uses a new item. -/
theorem Selected.resume_fresh (p : Selected xs d choice) (dst : Address Nat)
    (policy : TracedFiringPolicy.Strategy Nat C) (crossing : CrossingCheck)
    (writer : Write Nat → Q Nat Bool) (i : I) (s : Checked.World I) (origin : Store Nat)
    (saved : Checked.Saved (p.item dst policy crossing writer) origin)
    {can : Write Nat → Bool} {edits : List (Write Nat)} (batch : Batch can origin edits s.storage)
    (reached : s.storage.read dst = some (wire (bag xs))) :
    Checked.resumeAt (p.item dst policy crossing writer) i s saved batch (wire (bag xs)) =
      Checked.fire (p.item dst policy crossing writer) i s := by
  rw [Checked.resumeAt_exact]
  cases h : Checked.fire (p.item dst policy crossing writer) i s with
  | none => split <;> rfl
  | some out =>
    have demand := ((Checked.fire_exact ..).mp h).commit.demanded
    obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp demand
    have real : s.storage.read dst = some v := TracedFiringPolicy.value_at_decision _ _ _ seen
    have eq := Option.some.inj (real.symm.trans reached)
    rw [eq] at seen
    simp only [seen,ite_true]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.LivePublication

end
