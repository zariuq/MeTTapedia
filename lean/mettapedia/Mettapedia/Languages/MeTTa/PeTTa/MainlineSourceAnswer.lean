module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenTypeGuard
public import Mettapedia.Logic.Prolog.RuntimeClauseDecode
public import Mettapedia.Logic.LP.RuntimeQuery
public import Mettapedia.Logic.LP.FiniteNameFloor

import all Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenTypeGuard
import all Mettapedia.Logic.Prolog.RuntimeClauseDecode
import all Mettapedia.Logic.LP.RuntimeQuery
import all Mettapedia.Logic.LP.FiniteNameFloor
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
import all Init.Control.Basic
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
@[expose] public section

/-!
# Joint source answers at the PeTTa typed boundary

An open source answer has a returned term and the images of the caller
variables. Decode them under one finite name map. Separate returns may
use separate maps, but separate fields of a return may not: a caller can
observe when two fields refer to the same variable.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceAnswer

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeMaterialize (BuilderState)
open Mettapedia.Logic.LP.RuntimeTerm (Addr)
open Mettapedia.Logic.LP.RuntimeQuery (Answer)
open Mettapedia.Logic.Prolog
open IntrinsicTypeFacts (Scalar TypeTerm signature)
open IndependentTypeOutput (elements row)
open MainlineOpenTypeGuard (Bindings)

abbrev Sigma := SourceSignature.signature
abbrev Key := ScopedVar SourceSignature.Variable
abbrev ReachedTerm := Term Sigma.scoped

inductive Issue where
  | missingPort (key : Key)
  | readback (reason : RuntimeReadback.ReadbackError)
  | noncanonicalScalar (value : Scalar)
  | opaqueConstant (value : SourceSignature.Constant)
  | opaqueCompound (symbol : SourceSignature.CompoundIndicator)
  | nonListTail
  | nonSymbolHead (head : TypeTerm)

def callerPort (name : Nat) : SourceSignature.Variable := ⟨"Caller", name⟩

def callerKey (scope name : Nat) : Key := .at scope (callerPort name)

def booleanOrSymbol : String → Scalar
  | "true" => .boolean true
  | "false" => .boolean false
  | name => .symbol name

def encodeScalar : Scalar → Except Issue SourceSignature.Constant
  | .symbol name =>
    if booleanOrSymbol name = .symbol name then .ok (.atom name)
    else .error (.noncanonicalScalar (.symbol name))
  | .number spelling =>
    match spelling.toInt? with
    | some value => if toString value = spelling then .ok (.integer value)
        else .error (.noncanonicalScalar (.number spelling))
    | none => .error (.noncanonicalScalar (.number spelling))
  | .string value => .ok (.string value)
  | .boolean value => .ok (.atom (if value then "true" else "false"))

def decodeConstant : SourceSignature.Constant → Except Issue TypeTerm
  | .nil => .ok (row [])
  | .atom name => .ok (.const (booleanOrSymbol name))
  | .integer value => .ok (.const (.number (toString value)))
  | .string value => .ok (.const (.string value))
  | other => .error (.opaqueConstant other)

theorem scalar_round_trip (scalar : Scalar) {encoded : SourceSignature.Constant}
    (encodedAs : encodeScalar scalar = .ok encoded) : decodeConstant encoded = .ok (.const scalar) := by
  cases scalar with
  | symbol name =>
    simp only [encodeScalar] at encodedAs
    split at encodedAs
    · rename_i canonical
      cases encodedAs
      simp only [decodeConstant, canonical]
    · cases encodedAs
  | number spelling =>
    simp only [encodeScalar] at encodedAs
    split at encodedAs
    · split at encodedAs
      · rename_i canonical
        cases encodedAs
        simp only [decodeConstant, canonical]
      · cases encodedAs
    · cases encodedAs
  | string value => cases encodedAs; rfl
  | boolean value => cases value <;> cases encodedAs <;> rfl

def encode : TypeTerm → Except Issue SourceSignature.Term
  | .var name => .ok (.var (callerPort name))
  | .const constant => (encodeScalar constant).map Term.const
  | .app arity children => do
    let encoded ← (List.finRange arity).mapM fun index => encode (children index)
    pure (SourceSignature.list encoded)
termination_by term => term.size
decreasing_by exact Term.size_subterm _

def decode (names : Key → Nat) : ReachedTerm → Except Issue TypeTerm
  | .var identity => .ok (.var (names identity))
  | .const constant => decodeConstant constant
  | .app ⟨"[|]", 2⟩ children => do
    let head ← decode names (children 0)
    let tail ← decode names (children 1)
    match elements tail with
    | some rest => pure (row (head :: rest))
    | none => .error .nonListTail
  | .app symbol _ => .error (.opaqueCompound symbol)
termination_by term => term.size
decreasing_by all_goals exact Term.size_subterm _

theorem decode_cons (names : Key → Nat) (scope : Nat) (first tail : SourceSignature.Term)
    (value : TypeTerm) (rest : List TypeTerm) (readHead : decode names (first.atScope scope) = .ok value)
    (readTail : decode names (tail.atScope scope) = .ok (row rest)) :
    decode names ((SourceSignature.cons first tail).atScope scope) = .ok (row (value :: rest)) := by
  change decode names (.app ⟨"[|]", 2⟩ (fun index => (([first, tail] : List SourceSignature.Term).get index).atScope scope)) = _
  rw [decode]
  change (do
    let head ← decode names (first.atScope scope)
    let decodedTail ← decode names (tail.atScope scope)
    match elements decodedTail with
    | some members => pure (row (head :: members))
    | none => .error .nonListTail) = _
  simp [readHead, readTail, Bind.bind, Except.bind, pure, Except.pure, elements, row]

private theorem decode_vector {arity : Nat} (names : Key → Nat) (scope : Nat)
    (children : Fin arity → TypeTerm) (indices : List (Fin arity)) (word : List SourceSignature.Term)
    (properties : ∀ index ∈ indices, ∀ source, encode (children index) = .ok source →
      decode names (source.atScope scope) = .ok (children index))
    (encoded : (indices.mapM fun index => encode (children index)) = .ok word) :
    decode names ((SourceSignature.list word).atScope scope) = .ok (row (indices.map children)) := by
  induction indices generalizing word with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at encoded
    subst word
    change decode names (.const .nil) = .ok (row [])
    simp only [decode, decodeConstant]
  | cons index rest ih =>
    have childRoot (source : SourceSignature.Term) (built : encode (children index) = .ok source) :
        decode names (source.atScope scope) = .ok (children index) :=
      properties index (List.mem_cons_self) source built
    have later := fun j member => properties j (List.mem_cons_of_mem index member)
    cases entry : encode (children index) with
    | error _ => simp [List.mapM_cons, entry, Bind.bind, Except.bind] at encoded
    | ok first =>
      cases after : rest.mapM (fun j => encode (children j)) with
      | error _ => simp [List.mapM_cons, entry, after, Bind.bind, Except.bind] at encoded
      | ok tail =>
        simp only [List.mapM_cons, entry, after, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at encoded
        subst word
        change decode names ((SourceSignature.cons first (SourceSignature.list tail)).atScope scope) = _
        exact decode_cons names scope first (SourceSignature.list tail) _ _ (childRoot _ entry) (ih tail later after)

private theorem row_ofFn {arity : Nat} (children : Fin arity → TypeTerm) :
    row (List.ofFn children) = .app arity children := by
  have count : (List.ofFn children).length = arity := List.length_ofFn
  simp only [row, Term.app.injEq]
  refine ⟨count, (Fin.heq_fun_iff count).mpr ?_⟩
  intro index
  change (List.ofFn children)[index.val]'(index.isLt) = _
  rw [List.getElem_ofFn]

/-- Reification of a typed term cannot manufacture or lose variable
sharing, even for nested lists. Only the names used by the original term
need to be reserved. -/
theorem decode_encode (names : Key → Nat) (scope : Nat) (term : TypeTerm) (source : SourceSignature.Term)
    (anchor : ∀ name ∈ term.freeVars, names (callerKey scope name) = name)
    (encoded : encode term = .ok source) : decode names (source.atScope scope) = .ok term := by
  induction term generalizing source with
  | var name =>
    simp only [encode, Except.ok.injEq] at encoded
    subst source
    have fixed := anchor name (by simp [Term.freeVars])
    change decode names (.var (callerKey scope name)) = _
    simp only [decode, fixed]
  | const scalar =>
    cases chosen : encodeScalar scalar with
    | error _ => simp [encode, chosen, Except.map] at encoded
    | ok constant =>
      simp only [encode, chosen, Except.map, Except.ok.injEq] at encoded
      subst source
      simpa only [Term.atScope, Term.renameVars_const, decode] using scalar_round_trip scalar chosen
  | app arity children ih =>
    cases chosen : (List.finRange arity).mapM (fun index => encode (children index)) with
    | error _ =>
      simp only [encode, chosen, Bind.bind, Except.bind] at encoded
      cases encoded
    | ok word =>
      simp only [encode, chosen, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at encoded
      subst source
      have childRoot (index : Fin arity) (_ : index ∈ List.finRange arity) (raw : SourceSignature.Term)
          (built : encode (children index) = .ok raw) : decode names (raw.atScope scope) = .ok (children index) :=
        ih index raw (fun name member => anchor name (by
          simp only [Term.freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨index, member⟩)) built
      have vector := decode_vector names scope children (List.finRange arity) word childRoot chosen
      have indices : (List.finRange arity).map children = List.ofFn children := by
        rw [List.finRange, List.map_ofFn]
        exact congrArg List.ofFn (by funext index; rfl)
      rwa [indices, row_ofFn] at vector

def namesIn : TypeTerm → List Nat
  | .var name => [name]
  | .const _ => []
  | .app _ children => (List.ofFn fun index => namesIn (children index)).flatten

theorem namesIn_exact (term : TypeTerm) (name : Nat) : name ∈ namesIn term ↔ name ∈ term.freeVars := by
  induction term with
  | var _ => simp [namesIn, Term.freeVars]
  | const _ => simp [namesIn, Term.freeVars]
  | app arity children ih =>
    simp only [namesIn, List.mem_flatten, List.mem_ofFn, Term.freeVars, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨index, rfl⟩, member⟩ => ⟨index, (ih index).mp member⟩,
      fun ⟨index, member⟩ => ⟨namesIn (children index), ⟨index, rfl⟩, (ih index).mpr member⟩⟩

def callerSupport (terms : List TypeTerm) : List Nat := (terms.flatMap namesIn).eraseDups

theorem callerSupport_exact (terms : List TypeTerm) (name : Nat) :
    name ∈ callerSupport terms ↔ ∃ term ∈ terms, name ∈ term.freeVars := by
  simp only [callerSupport, List.mem_eraseDups, List.mem_flatMap, namesIn_exact]

structure Names where
  scope : Nat
  caller : List Nat
  reached : List Key
  firstPrivate : Nat

def Names.anchored (names : Names) (identity : Key) : Prop :=
  identity = callerKey names.scope identity.name.occurrence ∧ identity.name.occurrence ∈ names.caller

instance (names : Names) (identity : Key) : Decidable (names.anchored identity) := by
  unfold Names.anchored
  infer_instance

def Names.read (names : Names) (identity : Key) : Nat :=
  if names.anchored identity then identity.name.occurrence else names.firstPrivate + names.reached.idxOf identity

theorem Names.read_caller (names : Names) {name : Nat} (reserved : name ∈ names.caller) :
    names.read (callerKey names.scope name) = name := by
  have isAnchor : names.anchored (callerKey names.scope name) := ⟨rfl, reserved⟩
  exact ite_eq_left isAnchor

theorem Names.read_injective_on_reached (names : Names) (room : ∀ name ∈ names.caller, name < names.firstPrivate)
    {left right : Key} (present : left ∈ names.reached) : names.read left = names.read right ↔ left = right := by
  refine ⟨?_, congrArg names.read⟩
  intro equal
  by_cases leftAnchor : names.anchored left
  · by_cases rightAnchor : names.anchored right
    · simp only [Names.read, leftAnchor, rightAnchor, ite_true] at equal
      exact leftAnchor.1.trans ((congrArg (callerKey names.scope) equal).trans rightAnchor.1.symm)
    · simp only [Names.read, leftAnchor, rightAnchor, ite_true, ite_false] at equal
      have inside := room _ leftAnchor.2
      omega
  · by_cases rightAnchor : names.anchored right
    · simp only [Names.read, leftAnchor, rightAnchor, ite_true, ite_false] at equal
      have inside := room _ rightAnchor.2
      omega
    · simp only [Names.read, leftAnchor, rightAnchor, ite_false] at equal
      exact (List.idxOf_inj present).mp (Nat.add_left_cancel equal)

structure Raw where
  value : ReachedTerm
  caller : List (Nat × ReachedTerm)

def Raw.support (raw : Raw) : List Key :=
  (RuntimeClauseDecode.termVariables raw.value ++
    raw.caller.flatMap fun entry => RuntimeClauseDecode.termVariables entry.2).eraseDups

private theorem source_variables_exact (term : ReachedTerm) (identity : Key) :
    identity ∈ RuntimeClauseDecode.termVariables term ↔ identity ∈ term.freeVars := by
  induction term with
  | var _ => simp [RuntimeClauseDecode.termVariables, Term.freeVars]
  | const _ => simp [RuntimeClauseDecode.termVariables, Term.freeVars]
  | app symbol children ih =>
    simp only [RuntimeClauseDecode.termVariables, List.mem_flatten, List.mem_ofFn, Term.freeVars, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨index, rfl⟩, member⟩ => ⟨index, (ih index).mp member⟩,
      fun ⟨index, member⟩ => ⟨RuntimeClauseDecode.termVariables (children index), ⟨index, rfl⟩, (ih index).mpr member⟩⟩

theorem Raw.support_exact (raw : Raw) (identity : Key) : identity ∈ raw.support ↔
    identity ∈ raw.value.freeVars ∨ ∃ entry ∈ raw.caller, identity ∈ entry.2.freeVars := by
  simp only [Raw.support, List.mem_eraseDups, List.mem_append, List.mem_flatMap, source_variables_exact]

def privateFloor (next : Nat) (live : List TypeTerm) (ports : List Nat) : Nat :=
  max next (FiniteNameFloor.floor (σ := signature) id (live ++ ports.map (Term.var (σ := signature))))

theorem caller_below_private_floor (next : Nat) (live : List TypeTerm) (ports : List Nat)
    {name : Nat} (reserved : name ∈ ports) : name < privateFloor next live ports := by
  have below : name < FiniteNameFloor.floor (σ := signature) id (live ++ ports.map (Term.var (σ := signature))) :=
    FiniteNameFloor.below (σ := signature) (coordinate := id)
      (List.mem_append_right _ (List.mem_map.mpr ⟨name, reserved, rfl⟩))
      (by simp [Term.freeVars])
  exact below.trans_le (Nat.le_max_right _ _)

def readNames (scope next : Nat) (live : List TypeTerm) (ports : List Nat) (raw : Raw) : Names :=
  ⟨scope, ports, raw.support, privateFloor next live ports⟩

theorem read_names_preserve_reached_sharing (scope next : Nat) (live : List TypeTerm) (ports : List Nat)
    (raw : Raw) {left right : Key} (present : left ∈ raw.support) :
    (readNames scope next live ports raw).read left = (readNames scope next live ports raw).read right ↔ left = right :=
  Names.read_injective_on_reached _ (fun _ => caller_below_private_floor next live ports) present

theorem reserved_operand_round_trip (scope next : Nat) (live actuals : List TypeTerm) (raw : Raw)
    (operand : TypeTerm) (present : operand ∈ actuals) (encoded : SourceSignature.Term)
    (built : encode operand = .ok encoded) :
    decode (readNames scope next live (callerSupport actuals) raw).read (encoded.atScope scope) = .ok operand := by
  apply decode_encode _ scope operand encoded _ built
  intro name used
  exact Names.read_caller _ ((callerSupport_exact actuals name).mpr ⟨operand, present, used⟩)

def readPort (answer : Answer Sigma) (key : Key) : Except Issue ReachedTerm :=
  match BuilderState.lookup (σ := Sigma.scoped) answer.queryVarMap key with
  | none => .error (.missingPort key)
  | some address => (RuntimeReadback.Heap.readTerm answer.memory.heap address).mapError .readback

def captureWith (scope : Nat) (ports : List Nat) (answer : Answer Sigma) (returned : ReachedTerm) : Except Issue Raw := do
  let caller ← ports.mapM fun name => (readPort answer (callerKey scope name)).map (name, ·)
  pure ⟨returned, caller⟩

def capture (scope : Nat) (ports : List Nat) (value : SourceSignature.Variable) (answer : Answer Sigma) :
    Except Issue Raw := do
  let returned ← readPort answer (.at scope value)
  captureWith scope ports answer returned

def substitution (pairs : List (Nat × TypeTerm)) : Bindings :=
  fun name => ((pairs.find? fun entry => entry.1 == name).map Prod.snd).getD (.var name)

theorem substitution_outside (pairs : List (Nat × TypeTerm)) (name : Nat)
    (missing : ∀ entry ∈ pairs, entry.1 ≠ name) : substitution pairs name = .var name := by
  have absent : (pairs.find? fun entry => entry.1 == name) = none := by
    rw [List.find?_eq_none]
    simpa only [beq_iff_eq] using missing
  simp only [substitution, absent, Option.map_none, Option.getD_none]

structure Refined where
  value : TypeTerm
  bindings : Bindings
  nextName : Nat

def refine (scope next : Nat) (live : List TypeTerm) (ports : List Nat) (raw : Raw) : Except Issue Refined := do
  let names := readNames scope next live ports raw
  let result ← decode names.read raw.value
  let caller ← raw.caller.mapM fun (name, term) => (decode names.read term).map (name, ·)
  pure ⟨result, substitution caller, names.firstPrivate + names.reached.length⟩

def observe (scope next : Nat) (live : List TypeTerm) (ports : List Nat) (value : SourceSignature.Variable)
    (answer : Answer Sigma) : Except Issue Refined := do
  let raw ← capture scope ports value answer
  refine scope next live ports raw

/-- The graph result already has an address, which need not be a query
variable. Its caller ports remain those of the producer that reached it. -/
def observeAt (scope next : Nat) (live : List TypeTerm) (ports : List Nat)
    (result : Addr) (answer : Answer Sigma) : Except Issue Refined := do
  let returned ← (RuntimeReadback.Heap.readTerm answer.memory.heap result).mapError .readback
  let raw ← captureWith scope ports answer returned
  refine scope next live ports raw

end Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceAnswer

end
