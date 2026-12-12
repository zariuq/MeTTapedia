module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSourceSpecialization
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledEquationEntry

/-!
# Work charged by PeTTa slot regions

A charge counts the instructions executed, the slots read, and constructors
materialized on the selected path. Observation work is a separate price
depending on the actual operands and reached world. Preparation is shared
across calls. Source-transition debits stay distinct from these charges.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRegionCost

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open PeTTaSourceSpecialization (Code ValueCode compileAt)
open PeTTaOccurrenceSlots (SlotTerm force capture constructorWrites openSpine spineCode sourceVisits)

def slotReads : SlotTerm → Nat
  | .literal _ => 0
  | .read _ => 1
  | .node children => reads children
where
  reads : List SlotTerm → Nat
    | [] => 0
    | item :: rest => slotReads item + reads rest

structure Prices where
  metatype : Effects.State → Atom → Nat
  equal : Atom → Atom → Nat
  sequenceSize : Atom → Nat

/-- Count a lowered read using the exact same value operations. The two
arguments to a comparison are charged from those already read values. -/
def readCosted {layout : List String} {written : Atom} (prices : Prices) (world : Effects.State)
    (slots : Array Atom) : ValueCode layout written → Option (Atom × Nat)
  | .slot term _ _ => (force slots term).map fun value => (value, 1 + slotReads term + constructorWrites term)
  | .emptyExpression => some (.expression [], 1)
  | .equal first second => do
      let (left, firstCost) ← readCosted prices world slots first
      let (right, secondCost) ← readCosted prices world slots second
      pure (Effects.boolean (left == right), firstCost + secondCost + 1 + prices.equal left right)
  | .metatype child => do
      let (value, cost) ← readCosted prices world slots child
      pure (StdLib.metatype world value, cost + 1 + prices.metatype world value)
  | .sequenceSize child => do
      let (value, cost) ← readCosted prices world slots child
      let answer ← PeTTaOccurrenceSlots.ReadySequence.Operation.size.read value
      pure (answer, cost + 1 + prices.sequenceSize value)

theorem readCosted_exact {layout : List String} {written : Atom} (code : ValueCode layout written)
    (prices : Prices) (world : Effects.State) (slots : Array Atom) :
    (readCosted prices world slots code).map Prod.fst = code.read world slots := by
  induction code with
  | slot term passive lowered =>
      rw [readCosted, ValueCode.read]
      cases force slots term <;> rfl
  | emptyExpression => rfl
  | equal first second ihFirst ihSecond =>
      rw [readCosted, ValueCode.read, ← ihFirst, ← ihSecond]
      cases readCosted prices world slots first with
      | none => rfl
      | some left =>
          cases left
          cases readCosted prices world slots second with
          | none => rfl
          | some right => cases right; rfl
  | metatype child ih =>
      rw [readCosted, ValueCode.read, ← ih]
      cases readCosted prices world slots child with
      | none => rfl
      | some value => cases value; rfl
  | sequenceSize child ih =>
      rw [readCosted, ValueCode.read, ← ih]
      cases readCosted prices world slots child with
      | none => rfl
      | some observed =>
          obtain ⟨value, _⟩ := observed
          cases sized : PeTTaOccurrenceSlots.ReadySequence.Operation.size.read value <;> simp [sized]

/-- Charge the observed selection, including its selected pure child.
Returned None marks a boundary where this cost model hands back to the
source evaluator. -/
def regionCost {layout : List String} {written : Atom} (prices : Prices) (world : Effects.State)
    (slots : Array Atom) : Code layout written → Option Nat
  | .value value => (readCosted prices world slots value).map Prod.snd
  | .branch (some guard) yes no => do
      let (choice, tested) ← readCosted prices world slots guard
      let selected ← if choice == Effects.boolean true then
          regionCost prices world slots yes
        else
          regionCost prices world slots no
      pure (tested + 1 + selected)
  | _ => none

def constantPrices : Prices :=
  ⟨fun _ _ => 1, fun _ _ => 1, fun _ => 1⟩

def world : Effects.State := NamedSpaces.Store.new [] []
def saved : Subst := [("value", .symbol "witness")]
def caller : Eval.Configuration := Eval.start world (.symbol "start")

def selected : Atom := .symbol "kept"

def exampleSource (n : Nat) : Atom :=
  let observed := .expression [.symbol "get-metatype", .var "value"]
  let condition := .expression [.symbol "==", observed, .symbol "Symbol"]
  .expression [.symbol "if", condition, selected, openSpine n]

/-- Every length of the untaken open branch selects the same compiled work.
The eager model additionally visits that branch before dispatch. Shared
head matching has an arbitrary fixed charge. -/
theorem skipped_branch_cost (headWork n : Nat) :
    let program := compileAt 4 ["value"] (exampleSource n)
    let drove := program.enter caller saved 25
    let measured := regionCost constantPrices world (capture ["value"] saved.lookup) program
    drove.used = 25 ∧ drove.target.control = .returned [selected] ∧ measured = some 9 ∧
      headWork + 9 < headWork + 9 + sourceVisits (openSpine n) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [PeTTaOccurrenceSlots.openSpine_visits]
  omega

/-- Returning the spine calls the shared materializer on every constructor.
The model charges those n writes and one read of the captured leaf. -/
def materializeCosted (slots : Array Atom) (code : SlotTerm) : Option (Atom × Nat) :=
  (force slots code).map fun value => (value, slotReads code + constructorWrites code)

theorem materialized_spine_cost (n : Nat) :
    materializeCosted (capture ["value"] saved.lookup) (spineCode n) =
      some (applySubst saved (openSpine n), n + 1) := by
  obtain ⟨materialized, writes⟩ := PeTTaOccurrenceSlots.materialized_spine saved n
  have oneRead : slotReads (spineCode n) = 1 := by
    clear materialized writes
    induction n with
    | zero => rfl
    | succ n ih => simp only [spineCode, slotReads, slotReads.reads, Nat.add_zero, ih]
  simp only [materializeCosted, materialized, writes, oneRead, Option.map_some, Nat.add_comm]

open PeTTaCompiledEquationEntry in
/-- The scheduler reads a fixed head and degree for this open operand.
Its eager substitution can build an arbitrarily large value solely to make
the same preparation decision. -/
theorem open_operand_demand_cost (n : Nat) :
    let written := Atom.expression [.symbol "work", openSpine n]
    let code := SlotTerm.node [.literal (.symbol "work"), spineCode n]
    PeTTaOccurrenceSlots.lower ["value"] written = some code ∧
      ArgumentDemand.defers false code = true ∧ constructorWrites code = n + 1 := by
  simp [PeTTaOccurrenceSlots.lower, PeTTaOccurrenceSlots.lower.lowerArgs,
    PeTTaOccurrenceSlots.openSpine_lower, ArgumentDemand.defers, ArgumentDemand.fixedSymbolShape,
    ArgumentDemand.symbolValueHead, constructorWrites, constructorWrites.listWrites,
    PeTTaOccurrenceSlots.spineCode_writes, Nat.add_comm]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRegionCost
