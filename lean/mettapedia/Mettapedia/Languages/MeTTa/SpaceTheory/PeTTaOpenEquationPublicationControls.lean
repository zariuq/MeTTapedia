module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication
-- rfl on PeTTaOpenEquationOrigins.select/freshName needs Nat.repr and String.Basic from Init
import all Init.Data.Repr
import all Init.Data.String.Basic

/-!
# A retained open result at a live nested port

Two original clauses have identical output syntax and different
bindings for the caller. The second clause has been removed. The
private receipt and the current destination intentionally share the
same numeric root label, but not the same address.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues
open PeTTaOpenEquationOrigins (Opening)
open Unifying (Configuration)

protected def left : SpaceSemantics.Equation :=
  ⟨"protocol",[.symbol "left",.var "seed"],.var "seed"⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (left)
protected def right : SpaceSemantics.Equation :=
  ⟨"protocol",[.symbol "right",.var "seed"],.var "seed"⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (right)
protected def leftOpening : Opening :=
  ⟨⟨.stored 0,left⟩,4,[("seed#4",.symbol "payload"),("goal#1",.symbol "left")]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (leftOpening)
protected def rightOpening : Opening :=
  ⟨⟨.stored 1,right⟩,5,[("seed#5",.symbol "payload"),("goal#1",.symbol "right")]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (rightOpening)

protected theorem captured_original :
    PeTTaOpenEquationOrigins.select [] [.var "goal#1",.symbol "payload"] 4
      (({ atoms := [left.toAtom,right.toAtom], installed := [] } : PeTTaOpenEquationOrigins.View).candidates "protocol" 2) =
      some [leftOpening,rightOpening] := by rfl

protected def captured : Entry :=
  { lookup := (17,2)
    view := ⟨[left.toAtom,right.toAtom],[]⟩
    head := "protocol"
    actual := [.var "goal#1",.symbol "payload"]
    bindings := []
    base := 4
    word := [leftOpening,rightOpening]
    original := Controls.captured_original }
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (captured)

protected def later : Cut captured :=
  ⟨1,rightOpening,[],rfl,[⟨.symbol "payload",leftOpening.bindings⟩]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (later)

protected def now : Configuration :=
  { state := { Effects.empty with core := [left.toAtom,.symbol "new-data"] }
    control := .sequence [rightOpening.control] later.earned
    uses := 9
    output := [.symbol "previous"] }
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (now)

protected def dst : Address Nat := (1,[1])
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (dst)
protected def old := (later.packet now).code false
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (old)
protected def fresh := (later.packet now).code true
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (fresh)
protected def cite := (later.packet now).cite
protected def evidence := (later.packet now).receipt
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (evidence)
protected def bank : Store Nat := ⟨{1},fun _ => evidence⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (bank)

protected def flag (b : Bool) : Tree := .leaf [b]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (flag)
protected def sealed : Tree := .leaf [false,false]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (sealed)
protected def keep : Tree := .leaf [true,true,true]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (keep)
protected def root (ready authority : Bool) (at_ : Tree) : Tree :=
  .node [] [flag ready,at_,flag authority,keep]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (root)

protected def guest (ready authority : Bool) (at_ : Tree) : Store Nat :=
  ⟨{1},fun i => if i=1 then root ready authority at_ else sealed⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (guest)

protected def readyAnswer : Option Tree → Bool
  | some (.leaf [true]) => true
  | _ => false
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (readyAnswer)

protected def policy : TracedFiringPolicy.Strategy Nat (Option Tree) :=
  ⟨TracedFiringPolicy.full (1,[0]),fun _ _ _ _ => .pure true,fun r _ _ => .pure (readyAnswer r)⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (policy)

protected def writer : Write Nat → StrategyReads.Q Nat Bool
  | .put site _ => .read ((1,[2]),.value) fun r =>
      .pure (site == dst && match r with | some (.value (.leaf [true])) => true | _ => false)
  | _ => .pure false
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (writer)

protected def attempt (reached : Configuration) (claim : Citation) (pins data : Store Nat) :=
  publish later reached claim 1 dst policy writer pins ⟨[],data,[]⟩

protected def allowed := Controls.attempt now Controls.cite bank (guest true true old)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (allowed)

protected def status (answer : Option (Option (LiveAddressed.Checked.World Citation))) : Option Bool :=
  answer.map Option.isSome
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (status)

protected def currentRead (out : LiveAddressed.Checked.World Citation) (a : Address Nat) :=
  out.storage.read (RetainedSpace.liveAt a)
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (currentRead)

protected abbrev Plan := later.plan now 1 dst policy writer
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (Plan)
protected def world (s : Store Nat) : LiveAddressed.Checked.World Citation := ⟨[],s,[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (world)
private def joined (p s : Store Nat) : LiveAddressed.Checked.World Citation := world (RetainedSpace.join p s)
local instance : DecidableEq Tree := Ground.structuralEq

private theorem update_one (old new : Tree) :
    Function.update (fun i => if i=1 then old else sealed) 1 new =
      (fun i => if i=1 then new else sealed) := by
  funext n
  by_cases h : n=1 <;> simp [h]

private theorem guest_edit (mode auth mode' auth' : Bool) (x x' value : Tree) (path : Path)
    (edit : replace? (root mode auth x) path value = some (root mode' auth' x')) :
    apply? (guest mode auth x) (.put (1,path) value) = some (guest mode' auth' x') := by
  simp [apply?,guest,edit,update_one]

/-- The selected continuation is independently a genuine source move.
Physical refusal is not an empty source selection. -/
theorem selected_source_move :
    Unifying.Transition {equations := [],declarations := []} now
      (PeTTaOpenEquationOrigins.enter now rightOpening [] later.earned) :=
  (PeTTaOpenEquationOrigins.resume_exact _ now rightOpening [] later.earned _).mpr rfl

/-- The selected old body can replace exactly the nested continuation,
while its private witness, both policy fields and the unrelated part
remain present. The writer's read is in the recorded ordered word. -/
theorem opens_only_the_selected_part :
    (allowed.join.map fun out =>
      (currentRead out dst,currentRead out (1,[0]),currentRead out (1,[2]),
        currentRead out (1,[3]),out.storage.read (RetainedSpace.savedId 1,[]),out.log.map Prod.fst,
        out.log.head?.bind (fun e => e.2.getLast?.map Prod.fst))) =
      some (some fresh,some (flag true),some (flag true),some keep,some evidence,[Controls.cite],
        some (RetainedSpace.key ((1,[2]),.value))) := by
  have move := (publish_exact later now (PeTTaOpenEquationOrigins.enter now rightOpening [] later.earned)
    Controls.cite 1 dst policy writer bank (world (guest true true old)) (guest true true fresh)
    {equations := [],declarations := []} (by decide) rfl (fun _ h => nomatch h)).mpr
      ⟨rfl,by decide +kernel,selected_source_move,rfl,rfl,guest_edit true true true true old fresh fresh [1] rfl⟩
  obtain ⟨t,done_,storage⟩ := move.1
  have trace := (publication_firing later now Controls.cite 1 dst policy writer bank
    (world (guest true true old)) t done_).2
  change allowed = some (some t) at done_
  rw [done_]
  change some (currentRead t dst,currentRead t (1,[0]),currentRead t (1,[2]),currentRead t (1,[3]),
    t.storage.read (RetainedSpace.savedId 1,[]),t.log.map Prod.fst,
    t.log.head?.bind (fun e => e.2.getLast?.map Prod.fst)) = _
  simp only [currentRead,storage,trace]
  rfl

private theorem refuses (pins data : Store Nat)
    (impossible : ∀ t, ¬ LiveAddressed.Commit (RetainedSpace.join pins data) [] Plan t) :
    status (Controls.attempt now Controls.cite pins data) = some false := by
  change some (LiveAddressed.Checked.fire Plan Controls.cite (joined pins data)).isSome = some false
  cases done_ : LiveAddressed.Checked.fire Plan Controls.cite (joined pins data) with
  | none => rfl
  | some t => exact (impossible t.storage ((LiveAddressed.Checked.fire_exact ..).mp done_).commit).elim

private theorem damaged_pin :
    status (Controls.attempt now Controls.cite ⟨{1},fun _ => sealed⟩ (guest true true old)) = some false := by
  apply refuses
  intro t bad
  have pin := LiveAddressed.Transfer.receipt_at_root bad
  change (RetainedSpace.join ⟨{1},fun _ => sealed⟩ (guest true true old)).label (RetainedSpace.savedId 1) =
    evidence at pin
  rw [RetainedSpace.saved_label] at pin
  exact (show sealed ≠ evidence by decide +kernel) pin

private theorem wrong_packet :
    let data := (guest true true (Packet.code false {(later.packet now) with earned := []}))
    status (Controls.attempt now Controls.cite bank data) = some false := by
  intro data
  apply refuses
  intro t bad
  have focus := LiveAddressed.Transfer.old_packet bad
  change (TracedFiringPolicy.decision (RetainedSpace.strategy policy) (RetainedSpace.join bank data)
    (RetainedSpace.liveAt dst)).answer.2 = some old at focus
  rw [RetainedSpace.decision_exact] at focus
  exact (show (TracedFiringPolicy.decision policy data dst).answer.2 ≠ some old by decide +kernel) focus

/-- Receiving the same syntax and return value does not authenticate
the source, the ordered continuation, or a fresh scope supply. -/
theorem rejects_wrong_source_frame_and_supply :
    status (Controls.attempt now {Controls.cite with lookup := (18,2)} bank (guest true true old)) = none ∧
    status (Controls.attempt {now with uses := 5} Controls.cite bank (guest true true ((later.packet {now with uses := 5}).code false))) = none ∧
    status (Controls.attempt now Controls.cite ⟨{1},fun _ => sealed⟩ (guest true true old)) = some false ∧
    status (Controls.attempt now Controls.cite bank
      (guest true true (Packet.code false {(later.packet now) with earned := []}))) = some false :=
  ⟨rfl,rfl,damaged_pin,wrong_packet⟩

private theorem held : status (Controls.attempt now Controls.cite bank (guest false true old)) = some false := by
  apply refuses
  intro t bad
  have focus := LiveAddressed.Transfer.old_packet bad
  change (TracedFiringPolicy.decision (RetainedSpace.strategy policy)
    (RetainedSpace.join bank (guest false true old)) (RetainedSpace.liveAt dst)).answer.2 = some old at focus
  rw [RetainedSpace.decision_exact] at focus
  exact (show (TracedFiringPolicy.decision policy (guest false true old) dst).answer.2 ≠ some old by decide +kernel) focus

private theorem denied : status (Controls.attempt now Controls.cite bank (guest true false old)) = some false := by
  apply refuses
  intro t bad
  have grant := (LiveAddressed.Transfer.granted_edit bad).1
  change (Mettapedia.Machines.ReadOnlyQuery.run (StrategyReads.store (RetainedSpace.join bank (guest true false old)))
    (RetainedSpace.writer writer (.put (RetainedSpace.liveAt dst) fresh))).answer = true at grant
  rw [RetainedSpace.writer_live] at grant
  exact (show (Mettapedia.Machines.ReadOnlyQuery.run (StrategyReads.store (guest true false old))
    (writer (.put dst fresh))).answer ≠ true by decide +kernel) grant

/-- Changing only a live sibling can withhold readiness or grant, with
no change to the original receipt or pending control. Neither refusal
publishes the successor. -/
theorem decline_reads_the_reached_fields :
    status (Controls.attempt now Controls.cite bank (guest false true old)) = some false ∧
    status (Controls.attempt now Controls.cite bank (guest true false old)) = some false :=
  ⟨held,denied⟩

protected theorem revoke_while_waiting :
    Batch (fun _ => true) (RetainedSpace.join bank (guest true true old))
      [.put (RetainedSpace.liveAt (1,[2])) (flag false)]
      (RetainedSpace.join bank (guest true false old)) := by
  apply (batch_exact ..).mp
  have edit := guest_edit true true true false old old (flag false) [2] rfl
  simp [stage,RetainedSpace.put_live,edit]
open Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls (revoke_while_waiting)

/-- A saved positive demand observation survives a write to the
separate permission part. The actual writer still sees the revocation. -/
theorem cached_demand_does_not_cache_authority :
    status (publishSaved later now Controls.cite 1 dst policy writer bank (world (guest true false old))
      (LiveAddressed.Checked.remember Plan (RetainedSpace.join bank (guest true true old)))
      revoke_while_waiting) = some false := by
  have same := publishSaved_exact later now Controls.cite 1 dst policy writer bank (world (guest true false old))
    (LiveAddressed.Checked.remember Plan (RetainedSpace.join bank (guest true true old))) revoke_while_waiting
  exact (congrArg status same).trans denied

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication.Controls
