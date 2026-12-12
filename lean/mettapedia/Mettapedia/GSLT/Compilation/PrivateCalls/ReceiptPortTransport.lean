module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Compile

/-! # Named fields in a compiled receipt

Read a constructor port against its emitted layout. A permutation of
declarations and their named parameters supplies a new code for the same
source field. The transport uses the source declarations and the checked
compiler output on both sides.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.ReceiptPortTransport

open Mettapedia.OSLF.MeTTaIL Syntax
open Compile (Artifact compile emitted_signature)

def readPort (artifact : Artifact) (constructor port : Nat) : Option (String × String) := do
  let head ← artifact.constructors[constructor]?
  let names ← artifact.receipts.ports[constructor]?
  let name ← names[port]?
  return (head.name, name)

private theorem relatedAt {A B : Type} {rel : A → B → Prop} {xs : List A} {ys : List B}
    (aligned : List.Forall₂ rel xs ys) {i : Nat} {item : A} (source : xs[i]? = some item) :
    ∃ target, ys[i]? = some target ∧ rel item target := by
  induction aligned generalizing i item with
  | nil => simp at source
  | @cons x y xs ys relates tail ih =>
    cases i with
    | zero =>
      simp at source
      subst item
      exact ⟨y, rfl, relates⟩
    | succ i =>
      obtain ⟨target, read, relation⟩ := ih (by simpa using source)
      exact ⟨target, by simpa using read, relation⟩

theorem readPort_of_compile {p : EvaluationLocalWords.Program} {mode : String} {meter : Bool}
    {artifact : Artifact} (built : compile p mode meter = .ok artifact)
    {constructor port : Nat} {g : GrammarRule} {param : TermParam}
    (atConstructor : p.presentation.terms[constructor]? = some g) (atPort : g.params[port]? = some param) :
    readPort artifact constructor port = some (g.label, param.bodyName) := by
  obtain ⟨_, names, aligned⟩ := emitted_signature built
  obtain ⟨head, found, described⟩ := relatedAt aligned atConstructor
  simp [readPort, found, names, List.getElem?_map, atConstructor, atPort, described.1]

theorem emittedField_of_compile {p : EvaluationLocalWords.Program} {mode : String} {meter : Bool}
    {artifact : Artifact} (built : compile p mode meter = .ok artifact)
    {constructor port : Nat} {g : GrammarRule} {param : TermParam}
    (atConstructor : p.presentation.terms[constructor]? = some g) (atPort : g.params[port]? = some param) :
    ∃ head field, artifact.constructors[constructor]? = some head ∧ head.fields[port]? = some field ∧
      field.Describes artifact.sorts param := by
  obtain ⟨_, _, aligned⟩ := emitted_signature built
  obtain ⟨head, atHead, described⟩ := relatedAt aligned atConstructor
  obtain ⟨field, atField, describes⟩ := relatedAt described.2.2 atPort
  exact ⟨head, field, atHead, atField, describes⟩

private theorem source_of_readPort {p : EvaluationLocalWords.Program} {mode : String} {meter : Bool}
    {artifact : Artifact} (built : compile p mode meter = .ok artifact)
    {constructor port : Nat} {headName fieldName : String}
    (observed : readPort artifact constructor port = some (headName, fieldName)) :
    ∃ g param, p.presentation.terms[constructor]? = some g ∧ g.params[port]? = some param ∧
      g.label = headName ∧ param.bodyName = fieldName := by
  obtain ⟨_, names, aligned⟩ := emitted_signature built
  cases atConstructor : p.presentation.terms[constructor]? with
  | none =>
    cases atHead : artifact.constructors[constructor]? <;>
      simp [readPort, names, List.getElem?_map, atConstructor, atHead] at observed
  | some g =>
    obtain ⟨head, atHead, described⟩ := relatedAt aligned atConstructor
    cases atField : g.params[port]? with
    | none => simp [readPort, names, List.getElem?_map, atConstructor, atHead, atField] at observed
    | some param =>
      have same := Option.some.inj ((readPort_of_compile built atConstructor atField).symm.trans observed)
      exact ⟨g, param, rfl, atField, congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem readPort_unique {p : EvaluationLocalWords.Program} {mode : String} {meter : Bool}
    {artifact : Artifact} (built : compile p mode meter = .ok artifact)
    (heads : (p.presentation.terms.map GrammarRule.label).Nodup)
    (fields : ∀ g ∈ p.presentation.terms, (g.params.map TermParam.bodyName).Nodup)
    {c d i j : Nat} {headName fieldName : String}
    (first : readPort artifact c i = some (headName, fieldName))
    (second : readPort artifact d j = some (headName, fieldName)) : c = d ∧ i = j := by
  obtain ⟨g, a, atC, atI, cName, iName⟩ := source_of_readPort built first
  obtain ⟨h, b, atD, atJ, dName, jName⟩ := source_of_readPort built second
  have cRead : (p.presentation.terms.map GrammarRule.label)[c]? = some headName := by
    simp [List.getElem?_map, atC, cName]
  have dRead : (p.presentation.terms.map GrammarRule.label)[d]? = some headName := by
    simp [List.getElem?_map, atD, dName]
  have sameHead := heads.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp cRead).1 (cRead.trans dRead.symm)
  subst d
  have sameGrammar := Option.some.inj (atC.symm.trans atD)
  subst h
  have iRead : (g.params.map TermParam.bodyName)[i]? = some fieldName := by
    simp [List.getElem?_map, atI, iName]
  have jRead : (g.params.map TermParam.bodyName)[j]? = some fieldName := by
    simp [List.getElem?_map, atJ, jName]
  exact ⟨rfl, (fields g (List.mem_iff_getElem?.mpr ⟨c, atC⟩)).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp iRead).1 (iRead.trans jRead.symm)⟩

theorem readPort_transport {p q : EvaluationLocalWords.Program} {first second : String} {meter : Bool}
    {leftImage rightImage : Artifact} (left : compile p first meter = .ok leftImage)
    (right : compile q second meter = .ok rightImage)
    (constructors : List.Perm (p.presentation.terms.map GrammarRule.label)
                              (q.presentation.terms.map GrammarRule.label))
    (ports : ∀ g ∈ p.presentation.terms, ∀ h ∈ q.presentation.terms, g.label = h.label →
      List.Perm g.params h.params)
    {constructor port : Nat} {g : GrammarRule} {param : TermParam}
    (atConstructor : p.presentation.terms[constructor]? = some g) (atPort : g.params[port]? = some param) :
    ∃ newConstructor newPort,
      readPort leftImage constructor port = some (g.label, param.bodyName) ∧
      readPort rightImage newConstructor newPort = some (g.label, param.bodyName) := by
  have source := List.mem_iff_getElem?.mpr ⟨_, atConstructor⟩
  have name := constructors.mem_iff.mp (List.mem_map.mpr ⟨g, source, rfl⟩)
  obtain ⟨h, present, same⟩ := List.mem_map.mp name
  obtain ⟨newConstructor, readConstructor⟩ := List.mem_iff_getElem?.mp present
  have moved := ports g source h present same.symm
  obtain ⟨newPort, readField⟩ := List.mem_iff_getElem?.mp
    (moved.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨_, atPort⟩))
  exact ⟨newConstructor, newPort, readPort_of_compile left atConstructor atPort,
    by simpa [same] using readPort_of_compile right readConstructor readField⟩

theorem readPort_transport_unique {p q : EvaluationLocalWords.Program} {first second : String} {meter : Bool}
    {leftImage rightImage : Artifact} (left : compile p first meter = .ok leftImage)
    (right : compile q second meter = .ok rightImage)
    (constructors : List.Perm (p.presentation.terms.map GrammarRule.label)
                              (q.presentation.terms.map GrammarRule.label))
    (ports : ∀ g ∈ p.presentation.terms, ∀ h ∈ q.presentation.terms, g.label = h.label →
      List.Perm g.params h.params)
    (heads : (q.presentation.terms.map GrammarRule.label).Nodup)
    (fields : ∀ g ∈ q.presentation.terms, (g.params.map TermParam.bodyName).Nodup)
    {constructor port : Nat} {g : GrammarRule} {param : TermParam}
    (atConstructor : p.presentation.terms[constructor]? = some g) (atPort : g.params[port]? = some param) :
    ∃! address : Nat × Nat,
      readPort rightImage address.1 address.2 = some (g.label, param.bodyName) := by
  obtain ⟨target, slot, _, found⟩ := readPort_transport left right constructors ports atConstructor atPort
  refine ⟨(target, slot), found, ?_⟩
  rintro ⟨candidate, index_⟩ source
  obtain ⟨rfl, rfl⟩ := readPort_unique right heads fields source found
  rfl

#print axioms readPort_of_compile
#print axioms emittedField_of_compile
#print axioms readPort_unique
#print axioms readPort_transport
#print axioms readPort_transport_unique

end Mettapedia.GSLT.Compilation.PrivateCalls.ReceiptPortTransport
