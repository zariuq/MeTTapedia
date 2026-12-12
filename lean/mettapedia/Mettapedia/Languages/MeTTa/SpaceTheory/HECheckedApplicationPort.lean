module

public import Mettapedia.Languages.MeTTa.HE.CheckedInvocationSelection
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAtomCatalogue
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance

/-!
# Application entry through the checked type port

An exact ordered type selection supplies the selected, fallback or failed
reply. A singleton undefined type also supplies the directly licensed tuple
reply. The latter is a different continuation from fallback, not a duplicate
that may be erased. Both feed the existing Transform entry rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Eval Spec.Eval.Completed
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open CheckedInvocationSelection (Profile)
open HEAtomEntry (Request Reply Licensed)
open HEAtomCatalogue (Catalogue)

protected local instance (atom : Atom) : Decidable (IsEmptyOrErrorRel atom) :=
  decidable_of_iff _ (Conformance.isEmptyOrErrorRel_iff_isEmptyOrError atom).symm

def selectionReply (head : Entry.Value) (arguments : List Entry.Value) : InvocationSelection → Reply
  | .selected signature frames => .selected head arguments signature frames
  | .exhausted errors true => .fallback head arguments errors
  | .exhausted errors false => .failed head arguments errors

theorem singleton_undefined (space : Space) (head : Atom) :
    getAtomTypes space head = [Atom.undefinedType] ↔
      TypeOccurrencesRel (space.atoms : Multiset Atom) head {Atom.undefinedType} :=
  ⟨fun same => (StorageTypesRel.undefined_iff_occurrences space head).mp
      (same ▸ CheckedCastBatch.literal_query space head),
    fun present => (CheckedCastBatch.literal_query space head).unique
      ((StorageTypesRel.undefined_iff_occurrences space head).mpr present)⟩

private theorem arguments_exact {p : Policy} {request : Request} {status : Entry.Status}
    {head first : Entry.Value} {arguments rest : List Entry.Value}
    (shape : request.read p = .expression status (head :: arguments))
    (seen : request.expression p first rest) : first = head ∧ rest = arguments := by
  obtain ⟨_, seen⟩ := seen
  exact List.cons.inj (Entry.Value.expression.inj (seen.symm.trans shape)).2

protected def tuples (space : Space) (head : Entry.Value) (arguments : List Entry.Value) : List Reply :=
  if getAtomTypes space head.erase = [Atom.undefinedType] then [.tuple head arguments] else []
open Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort (tuples)

private theorem mem_tuples (space : Space) (head : Entry.Value) (arguments : List Entry.Value) (reply : Reply) :
    reply ∈ tuples space head arguments ↔
      reply = .tuple head arguments ∧ TypeOccurrencesRel (space.atoms : Multiset Atom) head.erase {Atom.undefinedType} := by
  by_cases single : getAtomTypes space head.erase = [Atom.undefinedType]
  · simp only [tuples, single, if_true, List.mem_singleton, ← singleton_undefined, and_true]
  · simp [tuples, single, ← singleton_undefined]

def ofSelection (service : ArgumentService) (space : Space) (p : Policy) (request : Request)
    {view : CastLookup}
    (head : Entry.Value) (arguments : List Entry.Value) (status : Entry.Status)
    (shape : request.read p = .expression status (head :: arguments))
    (active : request.action p .interpret)
    (selected : Cover (service.selection space view p request.live request.scope
      (request.read p).erase head.erase request.expected request.frame)) :
    Catalogue service space p request view :=
  ⟨active, tuples space head arguments ++ selected.values.map (selectionReply head arguments), fun reply => by
    simp only [List.mem_append, List.mem_map, selected.exact, mem_tuples]
    constructor
    · rintro (⟨rfl, undefined⟩ | ⟨result, source, rfl⟩)
      · exact ⟨active, ⟨status, shape⟩, undefined⟩
      · cases result with
        | selected signature frames => exact ⟨active, ⟨status, shape⟩, source⟩
        | exhausted errors possible =>
          cases possible <;> exact ⟨active, ⟨status, shape⟩, source⟩
    · intro license
      cases reply with
      | deliver => cases Entry.functional active license.1
      | cast _ => cases Entry.functional active license.1
      | tuple observed operands =>
        obtain ⟨rfl, rfl⟩ := arguments_exact shape license.2.1
        exact Or.inl ⟨rfl, license.2.2⟩
      | selected observed operands signature frames =>
        obtain ⟨sameHead, sameOperands⟩ := arguments_exact shape license.2.1
        subst observed
        subst operands
        exact Or.inr ⟨.selected signature frames, license.2.2, rfl⟩
      | fallback observed operands errors =>
        obtain ⟨sameHead, sameOperands⟩ := arguments_exact shape license.2.1
        subst observed
        subst operands
        exact Or.inr ⟨.exhausted errors true, license.2.2, rfl⟩
      | failed observed operands errors =>
        obtain ⟨sameHead, sameOperands⟩ := arguments_exact shape license.2.1
        subst observed
        subst operands
        exact Or.inr ⟨.exhausted errors false, license.2.2, rfl⟩⟩

def compileWith (profile : Profile) (space : Space) (p : Policy) (request : Request)
    {view : CastLookup} (choose : ∀ head : Atom, ∀ operands : List Atom,
      Option (Cover (profile.service.selection space view p request.live request.scope
        (.expression (head :: operands)) head request.expected request.frame))) :
    Option (Catalogue profile.service space p request view) :=
  match readEq : request.read p with
  | .expression status (head :: arguments) =>
    let expression := Atom.expression (head.erase :: arguments.map Entry.Value.erase)
    if clean : ¬IsEmptyOrErrorRel expression then
      if typed : ¬(request.expected = Atom.atomType ∨ request.expected = Atom.expressionType ∨
          Atom.expressionType = Atom.variableType) then
        if ready : p.reentry = .reinterpret ∨ status = .active then do
          let selected ← choose head.erase (arguments.map Entry.Value.erase)
          let active : request.action p .interpret := by
            unfold Request.action
            rw [readEq]
            simpa only [Entry.Value.status, Entry.Value.erase, List.map_cons] using
              (Entry.Rel.expression clean typed ready)
          return ofSelection profile.service space p request head arguments status readEq active
            (by simpa only [readEq, Entry.Value.erase, List.map_cons] using selected)
        else none
      else none
    else none
  | _ => none

def compile (profile : Profile) (space : Space) (p : Policy) (request : Request)
    (allowance : Nat) : Option (Catalogue profile.service space p request) :=
  compileWith profile space p request (fun head args =>
    CheckedInvocationSelection.selectLiteral profile space p request.live request.scope head args
      request.expected request.frame allowance)

end Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort
