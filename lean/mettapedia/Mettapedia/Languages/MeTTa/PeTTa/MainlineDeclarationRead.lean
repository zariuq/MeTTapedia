module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationAlternatives
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeCorrespondence

/-!
# Reading the authored assignments that feed PeTTa call planning

Read raw answers of the ordered annotation query. The output of this query
is private and is copied separately for each solution, as by `findall`.
Neither reading nor copying presupposes an arrow. A stopped lookup is not
permission to plan against a truncated set of declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Logic.ConstraintTypes.OrderedSearch (traceOf)
open IntrinsicTypeFacts (signature TypeTerm)
open MainlineOpenTypeGuard (Annotation)
open MainlineOpenApplication (Plan)
open MainlineDeclarationPlanning (Call)
open MainlineRecursiveTypeQuery (Frame Issue scan declarationCandidate)
open MainlineRecursiveTypeSource (annotationClause disjoin primitive)

variable {Code Fault Effect : Type}

def read (graphFuel : Nat) (frame : Frame) (head output : TypeTerm) (library : List Annotation) :
    Trace TypeTerm Issue Empty :=
  (scan (declarationCandidate graphFuel frame head output) library).map (fun reached => reached.read output)

theorem read_is_the_annotation_word (graphFuel : Nat) (frame : Frame) (head output : TypeTerm)
    (library : List Annotation) :
    read graphFuel frame head output library =
      (traceOf (primitive graphFuel) (disjoin (annotationClause frame head output) library)).map (fun reached => reached.read output) := by
  rw [MainlineRecursiveTypeSource.annotation_word_exact]
  rfl

def span (term : TypeTerm) : Nat := FiniteNameFloor.floor (σ := signature) id [term]

def copyWord : Nat → List TypeTerm → List TypeTerm
  | _, [] => []
  | first, term :: rest => rename (σ := signature) (first + ·) term :: copyWord (first + span term) rest

theorem copy_retains_the_number_of_occurrences (first : Nat) (raw : List TypeTerm) :
    (copyWord first raw).length = raw.length := by
  induction raw generalizing first with
  | nil => rfl
  | cons term rest ih => simp [copyWord, ih]

private theorem copied_name {first name : Nat} {term : TypeTerm}
    (found : name ∈ (rename (σ := signature) (first + ·) term).freeVars) :
    first ≤ name ∧ name < first + span term := by
  obtain ⟨prior, present, image⟩ := (StructuralTestRenaming.mem_freeVars_rename (σ := signature)).mp found
  have reserve := FiniteNameFloor.below (σ := signature) (coordinate := id) (word := [term]) (List.mem_singleton_self term) present
  change prior < span term at reserve
  change name = first + prior at image
  rw [image]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left reserve _⟩

/-- No copied assignment shares a variable with a different copied answer,
or with the coordinates reserved below `first`. Repetitions within one
answer still refer to the same variable. -/
theorem copies_are_independent (first : Nat) (raw : List TypeTerm) :
    (∀ term ∈ copyWord first raw, ∀ name ∈ term.freeVars, first ≤ name) ∧
      (copyWord first raw).Pairwise (fun left right => Disjoint left.freeVars right.freeVars) := by
  induction raw generalizing first with
  | nil => simp [copyWord]
  | cons term rest ih =>
    obtain ⟨later, apart⟩ := ih (first + span term)
    constructor
    · intro copy present name occurs
      simp only [copyWord, List.mem_cons] at present
      rcases present with same | inRest
      · subst copy
        exact (copied_name occurs).1
      · exact (Nat.le_add_right _ _).trans (later copy inRest name occurs)
    · simp only [copyWord, List.pairwise_cons]
      refine ⟨?_, apart⟩
      intro other present
      apply Finset.disjoint_left.mpr
      intro name firstCopy secondCopy
      exact (Nat.not_lt_of_ge (later other present name secondCopy)) (copied_name firstCopy).2

def rawAnswers (graphFuel : Nat) (call : Call) (live : List TypeTerm) (library : List Annotation) : Trace TypeTerm Issue Empty :=
  let next := MainlineDeclarationAlternatives.firstName call [] live
  let frame : Frame := ⟨[], Subst.id signature, next + 1⟩
  read graphFuel frame call.head.carrier.base (.var next) library

def compileCompleted (openStop : TypeTerm → Fault) (window : Nat) (call : Call)
    (live : List TypeTerm) (headGoals : Option Code) (ordinary : Code) (word : List TypeTerm) :
    Trace (Plan Code) Fault Effect :=
  let copies := copyWord (MainlineDeclarationAlternatives.firstName call word live) word
  MainlineDeclarationAlternatives.planWindow openStop window call copies live headGoals ordinary

def compileRead (lookupStop : Issue → Fault) (openStop : TypeTerm → Fault) (window : Nat) (call : Call)
    (live : List TypeTerm) (headGoals : Option Code) (ordinary : Code) (lookup : Trace TypeTerm Issue Empty) :
    Trace (Plan Code) Fault Effect :=
  match lookup.terminalFault with
  | some issue => .fault (lookupStop issue)
  | none => compileCompleted openStop window call live headGoals ordinary lookup.answers

theorem stopped_lookup_does_not_compile_a_prefix (lookupStop : Issue → Fault) (openStop : TypeTerm → Fault)
    (window : Nat) (call : Call) (live : List TypeTerm) (headGoals : Option Code) (ordinary : Code)
    (lookup : Trace TypeTerm Issue Empty) (issue : Issue) (stopped : lookup.terminalFault = some issue) :
    compileRead (Effect := Effect) lookupStop openStop window call live headGoals ordinary lookup = .fault (lookupStop issue) := by
  simp [compileRead, stopped]

def compile (graphFuel : Nat) (lookupStop : Issue → Fault) (openStop : TypeTerm → Fault) (window : Nat)
    (call : Call) (live : List TypeTerm) (library : List Annotation) (headGoals : Option Code) (ordinary : Code) :
    Trace (Plan Code) Fault Effect :=
  compileRead lookupStop openStop window call live headGoals ordinary (rawAnswers graphFuel call live library)

end Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead
