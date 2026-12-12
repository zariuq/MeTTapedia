module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplication
public import Mettapedia.Logic.LP.FiniteNameFloor

/-!
# PeTTa's declaration choice before call execution

The input is the ordered type-assignment word returned by a completed lookup
for an already recognized call head. Each assignment answer has its copied
variable identities. Arity exclusion tests for a *literal* arrow of known
length. Opening the selected declaration as an arrow is a later operation
and can bind its head. A translation rejection is not an ordinary plan.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationPlanning

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm named)
open IndependentTypeOutput (elements isArrow row)
open MainlineOpenTypeGuard (Chain Spec ground)
open MainlineOpenApplication (GuardRoute Phase Plan Request)
open MainlineCaptureEvidence (Carrier Evidence)

inductive Head where
  | written (function : TypeTerm)
  | captured (value : Carrier) (evidence : Option Evidence)

def Head.carrier : Head → Carrier
  | .written function => ⟨function, []⟩
  | .captured value _ => value

def Head.fromPartial : Head → Bool
  | .written _ => false
  | .captured .. => true

def Head.evidence : Head → Option Evidence
  | .written _ => none
  | .captured _ evidence => evidence

structure Call where
  head : Head
  supplied : List TypeTerm
  arities : List Nat

def Call.count (call : Call) : Nat := call.head.carrier.bound.length + call.supplied.length
def Call.phase (call : Call) : Phase := MainlineOpenApplication.classify call.arities call.count

/-- Count the fields after a literal arrow, including the result position.
An arrow with no fields therefore has count zero, rather than being kept as
a non-arrow. No variable is bound by this test. -/
def literalFields (annotation : TypeTerm) : Option Nat :=
  match elements annotation with
  | some (marker :: fields) => if isArrow marker then some fields.length else none
  | _ => none

def eligible (complete : Bool) («given» : Nat) (annotation : TypeTerm) : Bool :=
  match literalFields annotation with
  | none => true
  | some fields => decide («given» < fields) && (!complete || decide (fields ≤ «given» + 1))

def selected (call : Call) (visible : List TypeTerm) : List TypeTerm :=
  visible.eraseDups.filter (eligible (call.phase == .saturated) call.count)

theorem selected_iff (call : Call) (visible : List TypeTerm) (annotation : TypeTerm) :
    annotation ∈ selected call visible ↔ annotation ∈ visible ∧
      match literalFields annotation with
      | none => True
      | some fields => call.count < fields ∧ (call.phase = .saturated → fields ≤ call.count + 1) := by
  have retained : annotation ∈ selected call visible ↔
      annotation ∈ visible ∧ eligible (call.phase == .saturated) call.count annotation = true := by
    simp [selected, List.mem_eraseDups]
  rw [retained]
  cases read : literalFields annotation with
  | none => simp [eligible, read]
  | some count =>
    cases call.phase <;> simp [eligible, read, Bool.and_eq_true]

theorem singleton_route_uses_raw_groundness (call : Call) (annotation : TypeTerm) :
    (!call.head.fromPartial && (call.phase == .saturated) && ground annotation) = true ↔
      call.head.fromPartial = false ∧ call.phase = .saturated ∧ ground annotation = true := by
  simp [Bool.and_eq_true, and_assoc]

def route (call : Call) : List TypeTerm → GuardRoute
  | [annotation] =>
    if !call.head.fromPartial && (call.phase == .saturated) && ground annotation then .direct else .grouped
  | _ => .grouped

def chain (domains : List TypeTerm) (range : TypeTerm) : Chain :=
  ⟨domains.map Spec.ofType, Spec.ofType range⟩

def decodeFields (fields : List TypeTerm) : Option Chain :=
  match fields.reverse with
  | [] => none
  | result :: revInputs => some (chain revInputs.reverse result)

inductive Decode where
  | finite (shape : Chain)
  | refusal
  | free (name : Nat)

def decode (raw : TypeTerm) : Decode :=
  match raw with
  | .var name => .free name
  | _ =>
    match elements raw with
    | some (.var marker :: fields) =>
      let bindArrow := Subst.single (σ := signature) marker (named "->")
      (decodeFields (fields.map bindArrow.applyTerm)).elim .refusal .finite
    | some (marker :: fields) => if isArrow marker then (decodeFields fields).elim .refusal .finite else .refusal
    | _ => .refusal

theorem arrow_variable_reaches_the_other_fields (raw : TypeTerm) (name : Nat) (fields : List TypeTerm)
    (shape : elements raw = some (.var name :: fields)) :
    decode raw = ((decodeFields (fields.map (Subst.single (σ := signature) name (named "->")).applyTerm)).elim .refusal .finite) := by
  cases raw with
  | var _ | const _ => cases shape
  | app _ _ => simp [decode, shape]

def Call.request (call : Call) (choice : GuardRoute) (entry : List Chain) : Request :=
  { callee := call.head.carrier
    evidence := call.head.evidence
    fromPartial := call.head.fromPartial
    supplied := call.supplied
    callable := call.arities
    declarations := entry
    prepared := some choice }

theorem prepared_family_is_not_filtered_again (call : Call) (choice : GuardRoute) (entry : List Chain) :
    (call.request choice entry).entry = entry := rfl

theorem plan_refinement_keeps_route (call : Call) (choice : GuardRoute) (entry : List Chain)
    (changes : Subst signature) :
    ((call.request choice entry).refine changes).entry = entry.map (Chain.map changes.applyTerm) ∧
    ((call.request choice entry).refine changes).direct = (call.request choice entry).direct := by
  cases choice <;> exact ⟨rfl, rfl⟩

/-- The selected family is never filtered again. A failed initialization or
captured-prefix split after committing to a typed family refuses translation;
it does not resume the ordinary translation path. -/
inductive Family where
  | ready (contracts : List Chain)
  | refused
  | openDeclaration (annotation : TypeTerm)

def decodeFamily : List TypeTerm → Family
  | [] => .ready []
  | raw :: rest =>
    match decode raw with
    | .refusal => .refused
    | .free _ => .openDeclaration raw
    | .finite shape =>
      match decodeFamily rest with
      | .ready chains => .ready (shape :: chains)
      | .refused => .refused
      | .openDeclaration annotation => .openDeclaration annotation

/-- Relational clauses for the fully decoded family. The initializations
are in declaration order and none can be skipped. -/
inductive Decodes : List TypeTerm → List Chain → Prop where
  | nil : Decodes [] []
  | cons {raw : TypeTerm} {rest : List TypeTerm} {shape : Chain} {more : List Chain}
      (this : decode raw = .finite shape) (later : Decodes rest more) : Decodes (raw :: rest) (shape :: more)

theorem decoded_family_exact (raw : List TypeTerm) (entry : List Chain) :
    decodeFamily raw = .ready entry ↔ Decodes raw entry := by
  constructor
  · induction raw generalizing entry with
    | nil => intro found; cases found; exact .nil
    | cons first tail ih =>
      intro found
      cases scanned : decode first with
      | refusal | free _ => simp [decodeFamily, scanned] at found
      | finite driver =>
        cases later : decodeFamily tail with
        | refused | openDeclaration _ => simp [decodeFamily, scanned, later] at found
        | ready shapes =>
          simp only [decodeFamily, scanned, later, Family.ready.injEq] at found
          subst entry
          exact .cons scanned (ih _ later)
  · intro existsDecode
    induction existsDecode with
    | nil => rfl
    | cons here _ ih => simp [decodeFamily, here, ih]

def checkedAt {Code : Type} (headGoals : Option Code) (request : Request) : Plan Code :=
  headGoals.elim (.checked request) (fun head => .checkedAfter head request)

def decodedPlan {Code : Type} (call : Call) (headGoals : Option Code) (choice : GuardRoute)
    (entry : List Chain) : Plan Code :=
  if entry.all (fun chain => decide (call.head.carrier.bound.length ≤ chain.parameters.length)) then
    checkedAt headGoals (call.request choice entry)
  else .refused

def plan {Code : Type} (call : Call) (visible : List TypeTerm) (headGoals : Option Code) (ordinary : Code) : Plan Code :=
  let entry := selected call visible
  if entry.isEmpty then .ordinary ordinary else
    if call.phase = .overapplied then checkedAt headGoals (call.request .grouped []) else
      match decodeFamily entry with
      | .ready contracts => decodedPlan call headGoals (route call entry) contracts
      | .refused => .refused
      | .openDeclaration annotation => .suspendedDeclaration annotation

theorem empty_family_delegates {Code : Type} (call : Call) (visible : List TypeTerm) (headGoals : Option Code)
    (ordinary : Code) (none : selected call visible = []) : plan call visible headGoals ordinary = .ordinary ordinary := by
  simp [plan, none]

theorem excess_is_decided_before_decoding {Code : Type} (call : Call) (visible : List TypeTerm) (headGoals : Option Code)
    (ordinary : Code) (nonempty : selected call visible ≠ []) (exceeds : call.phase = .overapplied) :
    plan call visible headGoals ordinary = checkedAt headGoals (call.request .grouped []) := by
  simp [plan, nonempty, exceeds]

theorem cannot_fall_back_after_a_failed_decode {Code : Type} (call : Call) (visible : List TypeTerm) (headGoals : Option Code)
    (ordinary : Code) (decodeFailed : decodeFamily (selected call visible) = .refused) (notExcess : call.phase ≠ .overapplied) :
    plan call visible headGoals ordinary = .refused := by
  have nonempty : selected call visible ≠ [] := by intro empty; simp [empty, decodeFamily] at decodeFailed
  simp [plan, nonempty, notExcess, decodeFailed]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationPlanning
