module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-!
# Raw HE invocation syntax and equation eligibility

The ordinary HE query profile refuses an application whose leftmost
operator is still a variable after readout. A variable atom itself is
not an application. A minimal evalc names a space for one invocation;
it does not replace the surrounding context of a returned function.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE (getMetaType)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval (IsEmptyOrErrorRel metaTypeRel_iff)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Entry (Value Status ReentryPolicy Action Rel)

inductive VariableAtHead : Atom → Prop where
  | variable (name : String) : VariableAtHead (.var name)
  | application {head : Atom} (arguments : List Atom) :
      VariableAtHead head → VariableAtHead (.expression (head :: arguments))

def variableAtHead : Atom → Bool
  | .var _ => true
  | .expression (head :: _) => variableAtHead head
  | _ => false
termination_by atom => sizeOf atom

def refusesQuery : Atom → Bool
  | .expression (head :: _) => variableAtHead head
  | _ => false

theorem variable_at_head_exact (atom : Atom) :
    variableAtHead atom = true ↔ VariableAtHead atom := by
  cases atom with
  | var name => exact ⟨fun _ => .variable name, fun _ => by simp [variableAtHead]⟩
  | symbol _ | grounded _ =>
    simp only [variableAtHead, Bool.false_eq_true, false_iff]
    intro impossible
    cases impossible
  | expression atoms =>
    cases atoms with
    | nil =>
      simp only [variableAtHead, Bool.false_eq_true, false_iff]
      intro impossible
      cases impossible
    | cons head arguments =>
      simp only [variableAtHead]
      constructor
      · intro qualified
        exact .application arguments ((variable_at_head_exact head).mp qualified)
      · intro qualified
        cases qualified with
        | application _ parent => exact (variable_at_head_exact head).mpr parent
termination_by sizeOf atom

inductive Refuses : Atom → Prop where
  | application {head : Atom} (arguments : List Atom) :
    VariableAtHead head → Refuses (.expression (head :: arguments))

theorem refuses_query_exact (atom : Atom) :
    refusesQuery atom = true ↔ Refuses atom := by
  cases atom with
  | symbol _ | var _ | grounded _ =>
    simp only [refusesQuery, Bool.false_eq_true, false_iff]
    intro impossible
    cases impossible
  | expression atoms =>
    cases atoms with
    | nil =>
      simp only [refusesQuery, Bool.false_eq_true, false_iff]
      intro impossible
      cases impossible
    | cons head arguments =>
      rw [refusesQuery, variable_at_head_exact]
      exact ⟨Refuses.application arguments, fun proof => by cases proof; assumption⟩

inductive Target (Context : Type) where
  | current
  | named (label : Context)

def Target.read {Context : Type} (current : Context) : Target Context → Context
  | .current => current
  | .named label => label

/-- An opaque space payload must identify the reached context. No
global injectivity is required for contexts the request does not name. -/
structure Identifies {Context : Type} (payload : Context → GroundedValue) (token : GroundedValue)
    (label : Context) : Prop where
  names : payload label = token
  unique : ∀ other, payload other = token → other = label

inductive MinimalEval {Context : Type} (payload : Context → GroundedValue) :
    Value → Value → Target Context → Prop where
  | eval {status operand} :
    MinimalEval payload (.expression status [.symbol "eval",operand]) operand .current
  | evalc {status operand token label} :
    Identifies payload token label →
    MinimalEval payload (.expression status [.symbol "evalc",operand,.grounded token]) operand (.named label)

theorem eval_context_unique {Context : Type} {payload : Context → GroundedValue}
    {input first second : Value} {firstTarget secondTarget : Target Context}
    (left : MinimalEval payload input first firstTarget) (right : MinimalEval payload input second secondTarget) :
    first = second ∧ firstTarget = secondTarget := by
  generalize firstIs : input = readFirst at left
  generalize secondIs : input = readSecond at right
  cases left with
  | eval =>
    cases right with
    | eval =>
      have shape := (Value.expression.inj (firstIs.symm.trans secondIs)).2
      exact ⟨(List.cons.inj (List.cons.inj shape).2).1,rfl⟩
    | evalc _ => have different := firstIs.symm.trans secondIs; simp at different
  | evalc firstRead =>
    cases right with
    | eval => have different := firstIs.symm.trans secondIs; simp at different
    | evalc secondRead =>
      have shape := (Value.expression.inj (firstIs.symm.trans secondIs)).2
      obtain ⟨operands, last⟩ := List.cons.inj (List.cons.inj shape).2
      have same := Value.grounded.inj (List.cons.inj last).1
      exact ⟨operands, congrArg Target.named (firstRead.unique _ (secondRead.names.trans same.symm)).symm⟩

/-- The typed primitive takes the operand and demand as they actually
arrived. Only the space handle is interpreted at this boundary. -/
inductive TypedMetta {Context : Type} (payload : Context → GroundedValue) :
    Value → Value → Atom → Context → Prop where
  | named {status operand expected token context} :
      Identifies payload token context →
      TypedMetta payload (.expression status [.symbol "metta",operand,expected,.grounded token])
        operand expected.erase context

theorem TypedMetta.embedded {Context : Type} {payload : Context → GroundedValue}
    {input operand : Value} {expected : Atom} {context : Context}
    (entered : TypedMetta payload input operand expected context) :
    Mettapedia.Languages.MeTTa.HE.Spec.Eval.Minimal.embeddedInstruction input.erase = true := by
  cases entered
  simp [Value.erase, Mettapedia.Languages.MeTTa.HE.Spec.Eval.Minimal.embeddedInstruction]

theorem typed_metta_target_unique {Context : Type} {payload : Context → GroundedValue}
    {input first second : Value} {leftType rightType : Atom} {leftContext rightContext : Context}
    (left : TypedMetta payload input first leftType leftContext)
    (right : TypedMetta payload input second rightType rightContext) :
    first = second ∧ leftType = rightType ∧ leftContext = rightContext := by
  generalize firstIs : input = readingLeft at left
  generalize secondIs : input = readingRight at right
  cases left with
  | named leftSpace =>
    cases right with
    | named rightSpace =>
      obtain ⟨operands, tail⟩ := List.cons.inj (List.cons.inj
        (Value.expression.inj (firstIs.symm.trans secondIs)).2).2
      obtain ⟨demands, addresses⟩ := List.cons.inj tail
      have same := Value.grounded.inj (List.cons.inj addresses).1
      exact ⟨operands,congrArg Value.erase demands,(leftSpace.unique _ (rightSpace.names.trans same.symm)).symm⟩

/-- Unlike a call-result gate, primitive typed entry does not propagate
a failure merely because that syntax is its operand. It checks the
metatype and the mark, then casts scalars/unit or opens an expression. -/
def mettaEntryAction (policy : ReentryPolicy) (status : Status) (atom expected : Atom) : Action :=
  if expected = Atom.atomType ∨ expected = getMetaType atom ∨ getMetaType atom = Atom.variableType then .deliver
  else match atom with
    | .expression atoms =>
      if policy = .reuse ∧ status = .held then .deliver
      else if atoms.isEmpty then .cast else .interpret
    | _ => .cast

theorem metta_atom_demand (policy : ReentryPolicy) (status : Status) (atom : Atom) :
    mettaEntryAction policy status atom Atom.atomType = .deliver := by simp [mettaEntryAction]

theorem metta_entry_agrees_on_nonfailure {policy : ReentryPolicy} {status : Status}
    {atom expected : Atom} {action : Action} (clean : ¬IsEmptyOrErrorRel atom)
    (entered : Rel policy status atom expected action) :
    mettaEntryAction policy status atom expected = action := by
  cases entered with
  | stopped bad => exact (clean bad).elim
  | pass _ typed keeps =>
    simp only [mettaEntryAction, (metaTypeRel_iff.mp typed), ite_eq_left keeps]
  | held _ refused reused held =>
    have retained : policy = .reuse ∧ status = .held := ⟨reused,held⟩
    simp only [mettaEntryAction,getMetaType,ite_eq_right refused,ite_eq_left retained]
  | cast _ typed refused scalar allowed =>
    unfold mettaEntryAction
    rw [metaTypeRel_iff.mp typed,ite_eq_right refused]
    rcases scalar with ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl
    · rfl
    · rfl
    · have active := allowed rfl
      cases policy <;> cases status <;> simp_all [Atom.unit]
  | expression _ refused active =>
    simp only [mettaEntryAction,getMetaType,ite_eq_right refused,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    cases policy <;> cases status <;> simp_all

theorem metta_entry_exact_on_nonfailure {policy : ReentryPolicy} {status : Status}
    {atom expected : Atom} {action : Action} (clean : ¬IsEmptyOrErrorRel atom) :
    mettaEntryAction policy status atom expected = action ↔ Rel policy status atom expected action := by
  constructor
  · intro classified
    obtain ⟨other,entered⟩ := Mettapedia.Languages.MeTTa.HE.Spec.Eval.Entry.total policy status atom expected
    have same := (metta_entry_agrees_on_nonfailure clean entered).symm.trans classified
    rwa [same] at entered
  · exact metta_entry_agrees_on_nonfailure clean

theorem metta_entry_differs_from_call_return_at_literal_empty :
    mettaEntryAction .reuse .active Atom.empty Atom.undefinedType = .cast ∧
      Rel .reuse .active Atom.empty Atom.undefinedType .deliver := by
  constructor
  · decide
  · exact .stopped (Or.inl rfl)

/-- Local minimal operations at the actual annotated operand, with no
additional type or evaluator invocation. An explicit evalc space is
irrelevant to context-space, which reads the interpreter context. -/
inductive LocalMinimal (current : GroundedValue) : Value → Value → Prop where
  | cons {status head tailStatus tail} :
      LocalMinimal current (.expression status [.symbol "cons-atom",head,.expression tailStatus tail])
        (.expression .active (head :: tail))
  | decons {status head tailStatus tail} :
      LocalMinimal current (.expression status [.symbol "decons-atom",.expression tailStatus (head :: tail)])
        (.expression .active [head,.expression .active tail])
  | contextSpace {status} :
      LocalMinimal current (.expression status [.symbol "context-space"]) (.grounded current)

theorem LocalMinimal.embedded {current : GroundedValue} {input output : Value}
    (localStep : LocalMinimal current input output) :
    Mettapedia.Languages.MeTTa.HE.Spec.Eval.Minimal.embeddedInstruction input.erase = true := by
  cases localStep <;>
    simp [Value.erase, Mettapedia.Languages.MeTTa.HE.Spec.Eval.Minimal.embeddedInstruction]

#print axioms variable_at_head_exact
#print axioms refuses_query_exact
#print axioms eval_context_unique
#print axioms TypedMetta.embedded
#print axioms typed_metta_target_unique
#print axioms metta_atom_demand
#print axioms metta_entry_agrees_on_nonfailure
#print axioms metta_entry_exact_on_nonfailure
#print axioms metta_entry_differs_from_call_return_at_literal_empty
#print axioms LocalMinimal.embedded

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax
