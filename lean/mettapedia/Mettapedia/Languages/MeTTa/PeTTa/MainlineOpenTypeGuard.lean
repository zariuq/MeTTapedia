module

public import Mettapedia.Languages.MeTTa.PeTTa.DeclarationTypeCandidates
public import Mettapedia.Languages.MeTTa.PeTTa.IndependentTypeOutput
public import Mettapedia.Logic.ConstraintTypes.Execution
public import Mettapedia.Logic.LP.TermEquality
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-!
# Binding-producing type guards for PeTTa calls

The mode is chosen when a declaration enters a call. A checked type can
subsequently become `Atom` or `%Undefined%` without changing that mode.
A guard takes both its subject and requested type in the reached frame,
and returns refinements of their shared variables, not a Boolean witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenTypeGuard

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (Scalar signature TypeTerm named undefinedType)
open JointSchemeContracts (Equations)

abbrev Bindings := Subst signature
abbrev Annotation := DeclarationTypeCandidates.Declaration signature

inductive Spec where
  | atom
  | unchecked
  | checked (type : TypeTerm)

def Spec.ofType (type : TypeTerm) : Spec :=
  if type = named "Atom" then .atom
  else if type = undefinedType ∨ type = named "_" then .unchecked
  else .checked type

def Spec.isAtom : Spec → Bool
  | .atom => true
  | _ => false

def Spec.map (f : TypeTerm → TypeTerm) : Spec → Spec
  | .atom => .atom
  | .unchecked => .unchecked
  | .checked type => .checked (f type)

structure Chain where
  parameters : List Spec
  range : Spec

def Chain.map (f : TypeTerm → TypeTerm) (chain : Chain) : Chain :=
  ⟨chain.parameters.map (Spec.map f), chain.range.map f⟩

def heldAt (entry : List Chain) (position : Nat) : Bool :=
  !entry.isEmpty && entry.all fun chain => (chain.parameters[position]?).any Spec.isAtom

theorem map_keeps_mode (spec : Spec) (change : TypeTerm → TypeTerm) :
    (spec.map change).isAtom = spec.isAtom := by cases spec <;> rfl

theorem held_from_entry_even_after_refinement (entry : List Chain) (position : Nat)
    (change : TypeTerm → TypeTerm) : heldAt (entry.map (Chain.map change)) position = heldAt entry position := by
  simp only [heldAt, List.isEmpty_map]
  congr 1
  simp only [List.all_map, Function.comp_def, Chain.map, List.getElem?_map]
  induction entry with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.all_cons, ih]
    cases first.parameters[position]? with
    | none => rfl
    | some spec => simp only [Option.map_some, Option.any_some, map_keeps_mode]

abbrev Offers (Fault : Type) := Trace Bindings Fault Empty
/-- The live support reserves caller coordinates which do not happen to
occur in the current subject or expected type. -/
abbrev Query (World Fault : Type) := World → List TypeTerm → TypeTerm → TypeTerm → Offers Fault

/-- If the type query has any answer, the metatype query is not entered.
Only the ground case cuts the remaining type answers. A failed or unfinished
type search is not a completed type search with no answer. -/
def preferType {Fault : Type} (cut : Bool) (type : Offers Fault) (metatype : Unit → Offers Fault) : Offers Fault :=
  match type with
  | .done => metatype ()
  | .answer first rest => if cut then .answer first .done else .answer first rest
  | .fault fault => .fault fault
  | .effect impossible _ => nomatch impossible

def ground (term : TypeTerm) : Bool := decide (term.freeVars = ∅)

def valueMatches {World Fault : Type} (type metatype : Query World Fault)
    (world : World) (live : List TypeTerm) (value : TypeTerm) : Spec → Offers Fault
  | .atom | .unchecked => .answer (Subst.id signature) .done
  | .checked expected => preferType (ground value && ground expected)
      (type world live value expected) (fun () => metatype world live value expected)

theorem ground_commits_first_type {Fault : Type} (first : Bindings) (remaining : Offers Fault)
    (metatype : Unit → Offers Fault) : preferType true (.answer first remaining) metatype = .answer first .done := rfl

theorem open_type_keeps_every_offer {Fault : Type} (first : Bindings) (remaining : Offers Fault)
    (metatype : Unit → Offers Fault) : preferType false (.answer first remaining) metatype = .answer first remaining := rfl

theorem unfinished_type_does_not_try_metatype {Fault : Type} (failed : Fault) (cut : Bool)
    (metatype : Unit → Offers Fault) : preferType cut (.fault failed) metatype = .fault failed := rfl

/-- An annotation is one subject/type instance. The two equations are
solved together, with the same substitution, before the guard returns. -/
def annotationProblem (subject expected : TypeTerm) (decl : Annotation) : Equations signature :=
  [(subject, decl.subject), (decl.type, expected)]

def annotationRefinements (declarations : List Annotation) (subject expected : TypeTerm) : List Bindings :=
  declarations.filterMap fun decl => unifyTotalStructural (annotationProblem subject expected decl)

theorem annotation_witness (declarations : List Annotation) (subject expected : TypeTerm) (answer : Bindings)
    (present : answer ∈ annotationRefinements declarations subject expected) :
    DeclarationTypeCandidates.Declared answer ⟨subject, declarations⟩ expected := by
  obtain ⟨decl, row, solved⟩ := List.mem_filterMap.mp present
  rw [unifyTotalStructural_eq_unifyTotal (σ := signature) (annotationProblem subject expected decl)] at solved
  exact .annotation row (unifyTotal_sound _ _ solved _ List.mem_cons_self)
    (unifyTotal_sound _ _ solved _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Each source annotation solution is an instance of a reported joint
refinement. In particular this does not project away a binding of the
subject just because the requested type itself was ground. -/
theorem annotation_complete (declarations : List Annotation) (subject expected : TypeTerm) (solution : Bindings)
    (declared : DeclarationTypeCandidates.Declared solution ⟨subject, declarations⟩ expected) :
    ∃ answer ∈ annotationRefinements declarations subject expected, ∃ later : Bindings,
      solution = Subst.comp later answer := by
  cases declared with
  | @annotation decl present subjectMatch typeMatch =>
    have unifies : Unifies solution (annotationProblem subject expected decl) := by
      intro pair atPair
      simp only [annotationProblem, List.mem_cons, List.not_mem_nil, or_false] at atPair
      rcases atPair with rfl | rfl
      · exact subjectMatch
      · exact typeMatch
    cases result : unifyTotal (annotationProblem subject expected decl) with
    | none => exact ((unifyTotal_none_iff_not_unifiable (annotationProblem subject expected decl)).mp result
        ⟨solution, unifies⟩).elim
    | some answer =>
      obtain ⟨later, factor⟩ := unifyTotal_mgu _ _ result solution unifies
      exact ⟨answer, List.mem_filterMap.mpr ⟨decl, present,
        (unifyTotalStructural_eq_unifyTotal (σ := signature) _).trans result⟩, later, funext factor⟩

open DeclarationTypeCandidates (Declared)

theorem annotation_preserves_subject_type_sharing (declarations : List Annotation)
    (subject expected : TypeTerm) (answer : Bindings)
    (present : answer ∈ annotationRefinements declarations subject expected) :
    ∃ decl ∈ declarations,
      answer.applyTerm subject = answer.applyTerm decl.subject ∧
      answer.applyTerm expected = answer.applyTerm decl.type := by
  have checked : Declared answer ⟨subject, declarations⟩ expected :=
    annotation_witness declarations subject expected answer present
  cases checked with
  | annotation row left right => exact ⟨_, row, left, right.symm⟩

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenTypeGuard
