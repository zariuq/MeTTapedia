module

public import Mettapedia.Languages.MeTTa.PeTTa.Eval
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingPatternDecides
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingTransform

/-!
# Compiling rigid tests for PeTTa heads

Compile ordinary constructor structure and written symbols once per equation.
Surviving hits use the exact matcher, including the list view and repeated
variables. Selection preserves the ordered list of entered bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRigidHead

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)

inductive RigidShape where
  | any
  | symbol (name : String)
  | tuple (fields : List RigidShape)

def compile : Atom → RigidShape
  | .symbol name => .symbol name
  | .expression items => if Unifying.consView items then .any else .tuple (compileFields items)
  | _ => .any
where
  compileFields : List Atom → List RigidShape
    | [] => []
    | first :: rest => compile first :: compileFields rest

def admits : RigidShape → Atom → Bool
  | .any, _ => true
  | .symbol expected, .symbol found => expected == found
  | .tuple patterns, .expression values => admitsFields patterns values
  | _, _ => false
where
  admitsFields : List RigidShape → List Atom → Bool
    | [], [] => true
    | pattern :: patterns, value :: values => admits pattern value && admitsFields patterns values
    | _, _ => false

/-- Reject only facts an open value already contradicts. A variable may
acquire any shape, so the exact unifier still owns that comparison. -/
def mayAdmit : RigidShape → Atom → Bool
  | .any, _ | _, .var _ => true
  | .symbol expected, .symbol found => expected == found
  | .tuple patterns, .expression values => mayAdmitFields patterns values
  | _, _ => false
where
  mayAdmitFields : List RigidShape → List Atom → Bool
    | [], [] => true
    | first :: rest, value :: values => mayAdmit first value && mayAdmitFields rest values
    | _, _ => false

open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (subst)

mutual
  theorem keeps_substitution (bindings : SubstitutionAlgebra.Subst) (shape : RigidShape)
      (value : Atom) (admitted : mayAdmit shape (subst bindings value) = true) :
      mayAdmit shape value = true := by
    cases shape with
    | any => rfl
    | symbol expected =>
        cases value with
        | var => rfl
        | symbol => exact admitted
        | grounded => exact admitted
        | expression => exact admitted
    | tuple patterns =>
        cases value with
        | var => rfl
        | symbol => exact admitted
        | grounded => exact admitted
        | expression values => exact keeps_substitution_fields bindings patterns values admitted
  termination_by sizeOf shape

  theorem keeps_substitution_fields (bindings : SubstitutionAlgebra.Subst) (shapes : List RigidShape)
      (values : List Atom) (admitted : mayAdmit.mayAdmitFields shapes (subst.substList bindings values) = true) :
      mayAdmit.mayAdmitFields shapes values = true := by
    cases shapes with
    | nil => cases values <;> exact admitted
    | cons shape shapes =>
        cases values with
        | nil => exact admitted
        | cons value values =>
            simp only [subst.substList, mayAdmit.mayAdmitFields, Bool.and_eq_true] at admitted ⊢
            exact ⟨keeps_substitution bindings shape value admitted.1,
              keeps_substitution_fields bindings shapes values admitted.2⟩
  termination_by sizeOf shapes
end

mutual
  theorem admits_instance (bindings : SubstitutionAlgebra.Subst) (pattern : Atom) :
      mayAdmit (compile pattern) (subst bindings pattern) = true := by
    cases pattern with
    | symbol name => simp [compile, mayAdmit, subst]
    | var => rfl
    | grounded => rfl
    | expression patterns =>
        simp only [compile]
        split
        · rfl
        · exact admits_instance_fields bindings patterns
  termination_by sizeOf pattern

  theorem admits_instance_fields (bindings : SubstitutionAlgebra.Subst) (patterns : List Atom) :
      mayAdmit.mayAdmitFields (compile.compileFields patterns) (subst.substList bindings patterns) = true := by
    cases patterns with
    | nil => rfl
    | cons first rest =>
        simp only [compile.compileFields, subst.substList, mayAdmit.mayAdmitFields,
          admits_instance bindings first, admits_instance_fields bindings rest, Bool.and_self]
  termination_by sizeOf patterns
end

namespace Open

open Unifying
open UnifyingTransform (consView_renameList renameList_eq_map)
open Mettapedia.Languages.ProcessCalculi.MORK (applySubst_eq_subst)

mutual
  theorem compile_rename (use : Nat) (pattern : Atom) :
      compile (rename use pattern) = compile pattern := by
    cases pattern with
    | var | symbol | grounded => rfl
    | expression patterns =>
        simp only [rename, compile, consView_renameList, compile_rename_fields use patterns]
  termination_by sizeOf pattern

  theorem compile_rename_fields (use : Nat) (patterns : List Atom) :
      compile.compileFields (rename.renameList use patterns) = compile.compileFields patterns := by
    cases patterns with
    | nil => rfl
    | cons first rest =>
        simp only [rename.renameList, compile.compileFields, compile_rename use first,
          compile_rename_fields use rest]
  termination_by sizeOf patterns
end

theorem keeps_refinement {earlier later : Subst} (refinement : Refines earlier later)
    (shape : RigidShape) (value : Atom) (admitted : mayAdmit shape (resolve later value) = true) :
    mayAdmit shape (resolve earlier value) = true := by
  apply keeps_substitution later.lookup shape (resolve earlier value)
  simpa only [← applySubst_eq_subst, ← refinement value] using admitted

/-- A successful exact unification must pass the shape test on the earlier
view. The test only reads the caller bindings and never creates bindings. -/
theorem keeps_unifyTerms {fuel : Nat} {bindings bound : Subst} {pattern value : Atom}
    (valid : Idempotent bindings) (unified : unifyTerms fuel bindings pattern value = .ok bound) :
    mayAdmit (compile pattern) (resolve bindings value) = true := by
  obtain ⟨_, refinement, equal⟩ := unifyTerms_sound fuel bindings bound pattern value valid unified
  apply keeps_refinement refinement
  rw [← equal]
  simpa only [← applySubst_eq_subst] using admits_instance bound.lookup pattern

private theorem keeps_unifyLists (unifier : Subst → Atom → Atom → Unified)
    (keeps : ∀ bindings bound pattern value, Idempotent bindings →
      unifier bindings pattern value = .ok bound →
        mayAdmit (compile pattern) (resolve bindings value) = true)
    (refines : ∀ bindings bound pattern value, Idempotent bindings →
      unifier bindings pattern value = .ok bound →
        Idempotent bound ∧ Refines bindings bound) :
    ∀ (patterns values : List Atom) (bindings bound : Subst), Idempotent bindings →
      unifyLists unifier bindings patterns values = .ok bound →
        mayAdmit (.tuple (compile.compileFields patterns)) (resolve bindings (.expression values)) = true := by
  intro patterns
  induction patterns with
  | nil =>
      intro values bindings bound valid unified
      cases values with
      | nil => rfl
      | cons => cases unified
  | cons first rest ih =>
      intro values bindings bound valid unified
      cases values with
      | nil => cases unified
      | cons value more =>
          simp only [unifyLists] at unified
          cases head : unifier bindings first value with
          | clash => simp [head] at unified
          | exhausted => simp [head] at unified
          | ok middle =>
              rw [head, Unified.ok_andThen] at unified
              obtain ⟨middleValid, refinement⟩ := refines bindings middle first value valid head
              have tail := ih more middle bound middleValid unified
              change (mayAdmit (compile first) (resolve bindings value) &&
                mayAdmit (.tuple (compile.compileFields rest)) (resolve bindings (.expression more))) = true
              rw [Bool.and_eq_true]
              exact ⟨keeps bindings middle first value valid head, keeps_refinement refinement _ _ tail⟩

/-- Consult nested rigid tests before PeTTa's pattern unifier. Its special
`cons` view compiles to an unrestricted test. -/
theorem keeps_unifyPattern (fuel : Nat) :
    ∀ (bindings bound : Subst) (pattern value : Atom), Idempotent bindings →
      unifyPattern fuel bindings pattern value = .ok bound →
        mayAdmit (compile pattern) (resolve bindings value) = true := by
  induction fuel with
  | zero => intro bindings bound pattern value valid unified; cases unified
  | succ fuel ih =>
      intro bindings bound pattern value valid unified
      rw [unifyPattern_succ] at unified
      split at unified
      · rfl
      · rfl
      · cases unified
      · rename_i _ patterns values _ _ resolved
        have admitted := keeps_unifyLists (unifyPattern fuel) ih
          (unifyPattern_refines fuel) patterns values bindings bound valid unified
        have fixed : resolve bindings (.expression values) = .expression values := by
          simpa only [resolved] using resolve_idem valid value
        rw [fixed] at admitted
        simp only [compile]
        split
        · rfl
        · rw [resolved]
          exact admitted
      · exact keeps_unifyTerms valid unified
      · cases unified
      · exact keeps_unifyTerms valid unified

def admitsArguments (patterns values : List Atom) (bindings : Subst) : Bool :=
  mayAdmit (.tuple (compile.compileFields patterns)) (resolve bindings (.expression values))

theorem admitsArguments_rename (patterns values : List Atom) (bindings : Subst) (use : Nat) :
    admitsArguments (patterns.map (rename use)) values bindings = admitsArguments patterns values bindings := by
  rw [← renameList_eq_map, admitsArguments, compile_rename_fields]
  rfl

/-- A rejected argument vector has exactly the source clash result. The
unifier's own exhaustion bound supplies the distinction from interruption. -/
theorem rejected_arguments_clash {bindings : Subst} {patterns values : List Atom}
    (valid : Idempotent bindings) (rejected : admitsArguments patterns values bindings = false) :
    unifyArguments bindings patterns values = .clash := by
  cases unified : unifyArguments bindings patterns values with
  | clash => rfl
  | exhausted => exact (unifyArguments_decides bindings patterns values valid unified).elim
  | ok bound =>
      have admitted := keeps_unifyLists _ (keeps_unifyPattern _) (unifyPattern_refines _)
        patterns values bindings bound valid unified
      rw [admitsArguments] at rejected
      rw [rejected] at admitted
      cases admitted

/-- Inspect an argument in the activation that owns its syntax. Only a
variable consults the substitution. A value obtained there is already in
the caller's coordinates, so it must not be renamed a second time. -/
def probeInFrame (bindings : Subst) (owner : Nat) : RigidShape → Atom → Bool
  | shape, .var x => mayAdmit shape (resolve bindings (.var (freshName owner x)))
  | .tuple shapes, .expression values => fields shapes values
  | shape, value => mayAdmit shape value
where
  fields : List RigidShape → List Atom → Bool
    | [], [] => true
    | p :: ps, v :: vs => probeInFrame bindings owner p v && fields ps vs
    | _, _ => false

open Mettapedia.Languages.ProcessCalculi.MORK (applySubst)

mutual
  /-- Following just the tested fields gives the same decision as renaming
  and resolving the whole argument before testing it. -/
  theorem probeInFrame_exact (bindings : Subst) (owner : Nat) (shape : RigidShape) (value : Atom) :
      probeInFrame bindings owner shape value =
        mayAdmit shape (resolve bindings (rename owner value)) := by
    cases shape <;> cases value <;> try rfl
    exact probeFields_exact bindings owner _ _
  termination_by sizeOf shape

  theorem probeFields_exact (bindings : Subst) (owner : Nat)
      (shapes : List RigidShape) (values : List Atom) :
      probeInFrame.fields bindings owner shapes values =
        mayAdmit.mayAdmitFields shapes (applySubst.applySubstList bindings (rename.renameList owner values)) := by
    cases shapes with
    | nil => cases values <;> rfl
    | cons p ps =>
        cases values with
        | nil => rfl
        | cons v vs =>
            simp only [probeInFrame.fields, rename.renameList, applySubst.applySubstList,
              mayAdmit.mayAdmitFields, probeInFrame_exact bindings owner p v,
              probeFields_exact bindings owner ps vs]
  termination_by sizeOf shapes
end

/-- The tested arguments belong to the caller. The candidate's own use
number is irrelevant to its rigid shape. -/
theorem probeArguments_exact (bindings : Subst) (owner use : Nat) (patterns arguments : List Atom) :
    probeInFrame.fields bindings owner (compile.compileFields patterns) arguments =
      admitsArguments (patterns.map (rename use)) (arguments.map (rename owner)) bindings := by
  rw [admitsArguments_rename, ← renameList_eq_map, probeFields_exact]
  rfl

/-- A scoped rejection is a clash, even when the candidate equation is
freshened in a different activation from the caller. -/
theorem rejected_in_frame_clash {bindings : Subst} (valid : Idempotent bindings)
    (owner use : Nat) (patterns arguments : List Atom)
    (rejected : probeInFrame.fields bindings owner (compile.compileFields patterns) arguments = false) :
    unifyArguments bindings (patterns.map (rename use)) (arguments.map (rename owner)) = .clash := by
  rw [probeArguments_exact bindings owner use] at rejected
  exact rejected_arguments_clash valid rejected

/-- The caller's x is unrelated to x in the forwarded argument. Consulting
the former rejects a candidate that the actual unifier accepts. -/
theorem unscoped_probe_loses_answer (owner : Nat) :
    let box := Atom.expression [.symbol "Box", .symbol "ok"]
    let bindings : Subst := [("x", .symbol "other"), (freshName owner "x", box)]
    admitsArguments [box] [.var "x"] bindings = false ∧
      probeInFrame bindings owner (compile box) (.var "x") = true ∧
      unifyArguments bindings [box] [rename owner (.var "x")] = .ok bindings := by
  have distinct : ("x" == freshName owner "x") = false := by
    refine beq_eq_false_iff_ne.mpr fun eq => ?_
    have h := congrArg String.length eq
    simp [freshName] at h
    change 1 = 2 + _ at h
    omega
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · rw [probeInFrame]
    simp only [resolve, applySubst, Subst.lookup, List.find?_cons, distinct, beq_self_eq_true]
    rfl
  · simp only [unifyArguments, unifyLists, rename, fuelFor, unifyPattern, resolve,
      applySubst, applySubst.applySubstList, Subst.lookup, List.find?_cons, distinct,
      beq_self_eq_true, Option.map_some, Option.getD_some]
    rfl

end Open

mutual
  theorem keeps_match {initial final : Subst} {pattern value : Atom}
      (matched : SpaceSemantics.ValueMatch initial pattern value final) :
      admits (compile pattern) value = true := by
    cases matched with
    | cons first rest => rfl
    | expression _ fields =>
        simp only [compile]
        split
        · rfl
        · exact keeps_fields fields
    | atomic noFields same =>
        cases same with
        | var_fresh _ | var_bound _ => rfl
        | symbol => simp [compile, admits]
        | grounded => rfl
        | expr_nil => exact (noFields [] rfl).elim
        | expr_cons _ _ => exact (noFields _ rfl).elim
    termination_by sizeOf pattern

  theorem keeps_fields {initial final : Subst} {patterns values : List Atom}
      (matched : SpaceSemantics.ValueMatches initial patterns values final) :
      admits.admitsFields (compile.compileFields patterns) values = true := by
    cases matched with
    | nil => rfl
    | cons first rest =>
        simp only [compile.compileFields, admits.admitsFields, keeps_match first, keeps_fields rest, Bool.and_self]
    termination_by sizeOf patterns
end

structure Clause where
  source : SpaceSemantics.Equation
  patterns : List RigidShape

def compileClause (source : SpaceSemantics.Equation) : Clause :=
  ⟨source, compile.compileFields source.arguments⟩

def compileProgram (program : SpaceSemantics.Program) : List Clause :=
  program.equations.map compileClause

namespace Open

open Unifying

/-- Reject incompatible candidates before renaming their heads, keeping the
same use number for every surviving equation. -/
def selections (bindings : Subst) (values : List Atom) :
    Nat → List Clause → Option (List Unifying.Control)
  | _, [] => some []
  | use, clause :: rest => do
      let others ← selections bindings values (use + 1) rest
      if mayAdmit (.tuple clause.patterns) (resolve bindings (.expression values)) then
        match unifyArguments bindings (clause.source.arguments.map (rename use)) values with
        | .ok bound => some (.evaluate bound (rename use clause.source.body) :: others)
        | .clash => some others
        | .exhausted => none
      else some others

/-- The source selects the same continuations in order, including repeated
equations, with the same captures and fresh-use ordinals. -/
theorem selections_exact (bindings : Subst) (values : List Atom) (valid : Idempotent bindings)
    (equations : List SpaceSemantics.Equation) (use : Nat) :
    selections bindings values use (equations.map compileClause) =
      Unifying.selections bindings values use equations := by
  induction equations generalizing use with
  | nil => rfl
  | cons equation rest ih =>
      simp only [List.map_cons, selections, Unifying.selections, ih (use + 1), compileClause]
      change (do
        let others ← Unifying.selections bindings values (use + 1) rest
        if admitsArguments equation.arguments values bindings then _
        else some others) = _
      cases admitted : admitsArguments equation.arguments values bindings with
      | true => rfl
      | false =>
          have rejected : admitsArguments (equation.arguments.map (rename use)) values bindings = false := by
            rw [admitsArguments_rename, admitted]
          simp only [Bool.false_eq_true, ↓reduceIte, rejected_arguments_clash valid rejected]

/-- At an entered authored call, skipping rigid clashes leaves the source's
ordered continuation and charged use count intact. -/
theorem entered_application_exact (registry : SpaceSemantics.Program)
    (live : List SpaceSemantics.Equation) (head : String) (values : List Atom)
    (bindings : Subst) (valid : Idempotent bindings) (use : Nat)
    (entered : values.length ∈ Eval.arities registry head) :
    let candidates := Unifying.candidates live head values.length
    (selections bindings values use (candidates.map compileClause)).map
        (fun selected => (Unifying.Control.sequence selected [], candidates.length)) =
      application registry live head values bindings use := by
  dsimp only
  rw [selections_exact bindings values valid, application, ite_eq_left entered]

end Open

def matchExact (source : SpaceSemantics.Equation) (head : String) (values : List Atom) : Option Eval.Control :=
  if source.head = head then
    (SpaceSemantics.matchValue.matchValues [] source.arguments values).map
      fun captured => .evaluate captured source.body
  else none

def Clause.run (clause : Clause) (head : String) (values : List Atom) : Option Eval.Control :=
  if admits.admitsFields clause.patterns values then matchExact clause.source head values else none

theorem compiled_clause_exact (source : SpaceSemantics.Equation) (head : String) (values : List Atom) :
    (compileClause source).run head values = matchExact source head values := by
  by_cases admitsShape : admits.admitsFields (compile.compileFields source.arguments) values = true
  · simp [Clause.run, compileClause, admitsShape]
  · have cannotMatch : SpaceSemantics.matchValue.matchValues [] source.arguments values = none := by
      cases matched : SpaceSemantics.matchValue.matchValues [] source.arguments values with
      | none => rfl
      | some found => exact (admitsShape (keeps_fields (SpaceSemantics.matchValues_sound matched))).elim
    simp [Clause.run, compileClause, admitsShape, matchExact, cannotMatch]

def run (clauses : List Clause) (head : String) (values : List Atom) : List Eval.Control :=
  clauses.filterMap fun clause => clause.run head values

/-- Source ordering, duplicate equations, and lexical captures survive pruning. -/
theorem compiled_clauses_exact (program : SpaceSemantics.Program) (head : String) (values : List Atom) :
    run (compileProgram program) head values = Eval.clauses program head values := by
  simp [run, compileProgram, Eval.clauses, List.filterMap_map, Function.comp_def, compiled_clause_exact, matchExact]

/-- Derived code with a witness identifying its authored equation stream. -/
structure CompiledAt (program : SpaceSemantics.Program) where
  clauses : List Clause
  emitted : clauses = compileProgram program

def prepare (program : SpaceSemantics.Program) : CompiledAt program :=
  ⟨compileProgram program, rfl⟩

def select (program : SpaceSemantics.Program) (compiled : Option (CompiledAt program))
    (head : String) (values : List Atom) : List Eval.Control :=
  match compiled with
  | some ready => run ready.clauses head values
  | none => Eval.clauses program head values

theorem select_exact (program : SpaceSemantics.Program) (compiled : Option (CompiledAt program))
    (head : String) (values : List Atom) : select program compiled head values = Eval.clauses program head values := by
  cases compiled with
  | none => rfl
  | some ready =>
      simp only [select, ready.emitted, compiled_clauses_exact]

/-- The rigid tests at a callsite use the ordered equations for the reached
head. Construction reads that subsequence once and preserves its duplicates. -/
def compileHead (program : SpaceSemantics.Program) (head : String) : List Clause :=
  compileProgram { program with equations := program.equations.filter (·.head == head) }

theorem compileHead_exact (program : SpaceSemantics.Program) (head : String) (values : List Atom) :
    run (compileHead program head) head values = Eval.clauses program head values := by
  rw [compileHead, compiled_clauses_exact, Eval.clauses_use_only_the_named_equations,
    Eval.clauses_use_only_the_named_equations]
  simp [List.filter_filter]

/-- A change to another head leaves this plan usable. The agreement is
ordered equality of this head's source equations. -/
theorem reuse_compiled_head (initial current : SpaceSemantics.Program)
    (head : String) (values : List Atom)
    (same : initial.equations.filter (·.head == head) = current.equations.filter (·.head == head)) :
    run (compileHead initial head) head values = Eval.clauses current head values := by
  have currentHead : compileHead initial head = compileHead current head := by
    simp only [compileHead, compileProgram, same]
  rw [currentHead, compileHead_exact]

def choiceBody (body : String) : SpaceSemantics.Equation :=
  ⟨"pick", [], .symbol body⟩

/-- A permutation of a selected head's clauses changes its first answer. -/
theorem reordered_head_changes_first :
    let first := choiceBody "first"
    let second := choiceBody "second"
    let original : SpaceSemantics.Program := { equations := [first, second], declarations := [] }
    let reordered : SpaceSemantics.Program := { equations := [second, first], declarations := [] }
    (run (compileHead original "pick") "pick" []).head? = some (.evaluate [] (.symbol "first")) ∧
      (Eval.clauses reordered "pick" []).head? = some (.evaluate [] (.symbol "second")) := by
  dsimp only
  rw [← compileHead_exact]
  simp [compileHead, compileProgram, run, Clause.run, compileClause, matchExact, choiceBody,
    compile.compileFields, admits.admitsFields, SpaceSemantics.matchValue.matchValues]

def nestedPattern : Atom := .expression [.symbol "Pair", .expression [.symbol "Left", .var "value"]]

theorem nested_prefix_accepts :
    admits (compile nestedPattern) (.expression [.symbol "Pair", .expression [.symbol "Left", .symbol "seed"]]) = true := rfl

theorem nested_prefix_rejects :
    admits (compile nestedPattern) (.expression [.symbol "Pair", .expression [.symbol "Right", .symbol "seed"]]) = false := rfl

theorem open_prefix_defers :
    mayAdmit (compile nestedPattern) (.expression [.symbol "Pair", .var "query"]) = true ∧
      admits (compile nestedPattern) (.expression [.symbol "Pair", .var "query"]) = false := by
  decide

theorem open_prefix_rejects_known_mismatch :
    mayAdmit (compile nestedPattern) (.expression [.symbol "Pair", .expression [.symbol "Right", .var "query"]]) =
      false := rfl

theorem open_prefix_defers_to_binding :
    ∃ bound, Unifying.unifyArguments [] [nestedPattern] [.expression [.symbol "Pair", .var "query"]] = .ok bound ∧
      Unifying.resolve bound (.var "query") = .expression [.symbol "Left", .var "value"] := by
  exact ⟨_, rfl, rfl⟩

theorem list_view_keeps_exact_matcher (value : Atom) :
    admits (compile (.expression [.symbol "cons", .var "head", .var "tail"])) value = true := rfl

def referenceMatcherCalls (program : SpaceSemantics.Program) (head : String) : Nat :=
  (program.equations.filter (·.head == head)).length

def compiledMatcherCalls (clauses : List Clause) (head : String) (values : List Atom) : Nat :=
  (clauses.filter (fun clause => clause.source.head == head && admits.admitsFields clause.patterns values)).length

def rigidFamily (size : Nat) : SpaceSemantics.Program :=
  let rejected := Atom.expression [.symbol "Pair", .expression [.symbol "Right", .var "value"]]
  { equations := List.replicate size ⟨"pick", [rejected], .symbol "wrong"⟩ ++
      [⟨"pick", [nestedPattern], .var "value"⟩], declarations := [] }

def rigidInput : List Atom := [.expression [.symbol "Pair", .expression [.symbol "Left", .symbol "seed"]]]

/-- A growing run of disjoint nested heads uses one exact matcher call. The
cheap shape tests still run on the rejected clauses. -/
theorem rigid_family_matcher_calls (size : Nat) :
    referenceMatcherCalls (rigidFamily size) "pick" = size + 1 ∧
      compiledMatcherCalls (compileProgram (rigidFamily size)) "pick" rigidInput = 1 := by
  induction size with
  | zero => exact ⟨rfl, rfl⟩
  | succ size ih =>
      rcases ih with ⟨reference, compiled⟩
      constructor
      · simp only [referenceMatcherCalls, rigidFamily, List.replicate_succ, List.cons_append, List.filter_cons,
          beq_self_eq_true, ↓reduceIte, List.length_cons] at reference ⊢
        rw [reference]
      · exact compiled

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRigidHead
