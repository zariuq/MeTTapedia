module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLightOccurrenceReplay
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightNativeReplay

/-! # The registered semantics of occurrence-gated HOL instructions

The submitted program and the licensed HOL instructions are separate inputs.
Source addresses resolve to previously issued occurrence identities. The same
HOL command is presented to the registered checker after the selected control
kernel accepts the proposed step. This relates the Lean control interface to
registered semantics; byte decoding and the implementation of a foreign HOL
primitive remain at the implementation boundary.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightOccurrenceHistory
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open ProofExecution.Registered (Command Output)
open Scoped.HOLLightOccurrenceReplay
open HOLLightTransport (Backend)

structure Instruction where
  position : UInt64
  operation : UInt8
  reads : List Nat

def opcode : Command → UInt8
  | .proof r _ => match r.witness with
    | .axiom _ => 0x22
    | .inference req => match req.kind with
      | .refl => 0x10 | .trans => 0x11 | .mkComb => 0x12 | .abs => 0x13
      | .beta => 0x14 | .assume => 0x15 | .eqMp => 0x16 | .deductAntisym => 0x17
      | .instType => 0x18 | .inst => 0x19
  | .constant .. => 0x23
  | .typeDefinition .. => 0x24

def compile (position : UInt64) (cmd : Command) : Instruction :=
  ⟨position,opcode cmd,cmd.parents⟩

def controls (b : Backend) (e : Interface) (op : UInt8) (lib : List UInt64) (goal : UInt64) : Bool :=
  let mode := match b with | .dag => Mode.dag | .flat => Mode.flat | .frames => Mode.frames
  dispatch mode e op lib goal

theorem controls_iff (b : Backend) (e : Interface) (op : UInt8) (lib : List UInt64) (goal : UInt64) :
    controls b e op lib goal = true ↔ op = e.operation ∧ lib = e.premises ∧ e.conclusion = goal := by
  unfold controls
  exact dispatch_iff ..

variable (policy : AxiomPolicy) [DecidablePred policy]

def check (b : Backend) (s : ProofExecution.Registered.State) (read : Nat → Option UInt64) (position : UInt64)
    (cmd : Command) (code : Instruction) : Option Output := do
  let licensed ← cmd.parents.mapM read
  let supplied ← code.reads.mapM read
  guard (controls b ⟨opcode cmd,licensed,position⟩ code.operation supplied code.position)
  HOLLightTransport.checkRegistered policy b s cmd

/-- All the recorded reads must resolve, including each repeated occurrence.
No successful certificate claims a dropped slot. Native refusal of the
semantic command is preserved even if the submitted control code agrees. -/
theorem check_eq (b : Backend) (s : ProofExecution.Registered.State) (read : Nat → Option UInt64) (pos : UInt64)
    (cmd : Command) (code : Instruction) :
    check policy b s read pos cmd code = (do
      let licensed ← cmd.parents.mapM read
      let supplied ← code.reads.mapM read
      guard (code.operation = opcode cmd ∧ supplied = licensed ∧ pos = code.position)
      cmd.check policy s.context s.cache) := by
  unfold check
  cases h : cmd.parents.mapM read with
  | none => rfl
  | some licensed =>
    cases t : code.reads.mapM read with
    | none => rfl
    | some supplied =>
      simp only [Option.bind_some,bind,HOLLightTransport.checkRegistered_eq]
      have eq := controls_iff b ⟨opcode cmd,licensed,pos⟩ code.operation supplied code.position
      by_cases good : code.operation = opcode cmd ∧ supplied = licensed ∧ pos = code.position
      · rw [eq.mpr good]
        simp [good]
      · have bad : controls b ⟨opcode cmd,licensed,pos⟩ code.operation supplied code.position = false :=
          Bool.eq_false_iff.mpr (fun x => good (eq.mp x))
        simp [bad,good]

theorem compiled_command (b : Backend) (s : ProofExecution.Registered.State) (read : Nat → Option UInt64) (pos : UInt64)
    (cmd : Command) {origins : List UInt64} (live : cmd.parents.mapM read = some origins) :
    check policy b s read pos cmd (compile pos cmd) = cmd.check policy s.context s.cache := by
  simp [check_eq,compile,live]

theorem exchange (a b : Backend) (s : ProofExecution.Registered.State) (read : Nat → Option UInt64) (pos : UInt64)
    (cmd : Command) (code : Instruction) :
    check policy a s read pos cmd code = check policy b s read pos cmd code := by
  rw [check_eq,check_eq]

/-- Semantic state and the live wire-address map have distinct lifetimes:
dropping a citation right does not erase the existing registered history. -/
structure Cursor where
  registered : ProofExecution.Registered.State
  origins : Array (Option UInt64)

inductive Item where
  | apply (position : UInt64) (cmd : Command) (code : Instruction)
  | drop (address : Nat)

def advance (b : Backend) (c : Cursor) : Item → Option Cursor
  | .drop i => do
    let _ ← c.origins[i]?.join
    return {c with origins := c.origins.set! i none}
  | .apply position cmd code => do
    let output ← check policy b c.registered (fun i => c.origins[i]?.join) position cmd code
    guard (position.toNat < 2^63-1 ∧ output.theorems.length ≤ 2)
    let port := fun i : Nat => some ((2 * (position.toNat+1) + i).toUInt64)
    let after : ProofExecution.Registered.State := ⟨output.context,
      c.registered.cache ++ output.theorems.toArray,
      c.registered.receipts.push ⟨cmd,output.theorems⟩⟩
    return ⟨after,c.origins ++ ((List.range output.theorems.length).map port).toArray⟩

theorem advance_exchange (a b : Backend) (c : Cursor) (item : Item) :
    advance policy a c item = advance policy b c item := by
  cases item with
  | drop => rfl
  | apply pos cmd code => simp only [advance,exchange policy a b]

/-- The projections agree on the entire cache, theory, journal and live
occurrence ledger or on refusal, including runs with interleaved drops. -/
theorem history_exchange (a b : Backend) (c : Cursor) (items : List Item) :
    items.foldlM (advance policy a) c = items.foldlM (advance policy b) c := by
  have eq : advance policy a = advance policy b := by
    funext state item
    exact advance_exchange policy a b state item
  rw [eq]

end Mettapedia.Logic.TierZero.Adequacy.HOLLightOccurrenceHistory
