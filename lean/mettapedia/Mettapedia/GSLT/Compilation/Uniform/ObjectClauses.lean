module

public import Mettapedia.GSLT.Compilation.Uniform.TypingClauses
public import Mettapedia.GSLT.LanguageDef.WellSortedOccurrenceReplacement

/-!
# Object terms at a place, and replacements that keep a binder's form, as clauses

Two guards a clause program asks of terms it builds rather than reads.

* **An object term at a place.** The relation of objects (`objectRelation`) reads the row of a binder context and of a
  term, and holds exactly when the term has no explicit substitution, no open rest and no free name, every index is
  below the length of the context, and every binder carries canonical metadata (`object_iff`). Beside the clause of
  typing at the context, it decides the open object carrier of the place: the two hold of a term exactly when it is an
  object term of the place's type under its binders, in the empty free context (`placedObject_iff`). Typing alone
  admits free names and indices beyond the context; the relation of objects excludes them.
* **A replacement that keeps a binder's form.** Replacing a term in a context keeps the representation an authored
  parameter asks of the filled term only when a binder with no display name goes to one, and a binder of several names
  with none to one (`representationCompatible_iff`). The relation of compatibility (`compatibleRelation`) reads two
  terms and holds exactly then, for a canonical first term (`compatible_iff`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.ObjectClauses

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (symTerm appTerm encode encodeList numeral optionRow namesRow labelCode)
open DemandTransformation (Goal Clause Moded goalHolds DerivesAt Derives derives_of_clause pick)
open UnificationClauses (listRow unit)
open PatternRows (numeral_zero_inv numeral_succ_inv encode_bvar_inv encode_apply_inv encode_lambda_inv
  encode_multiLambda_inv encode_collection_inv encodeList_nil_inv encodeList_cons_inv)
open Mettapedia.OSLF.MeTTaIL.PatternCode (collectionCode)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType ArgumentsHaveTypes ElementsHaveType FreeTypeContext
  OpenPatternWellSorted isObjectPattern isObjectPatternList RepresentationCompatible MatchesParameterRepresentation
  matchesParameterRepresentation_abstractionNamed_iff matchesParameterRepresentation_multiAbstractionNamed_iff)

/-! ## Object terms within a depth -/

/-- **An object term within a binder depth**: no explicit substitution and no open rest, ground at the depth (no free
name, every index below it), and canonical binder metadata. -/
def ObjectAt (depth : ℕ) (p : Pattern) : Prop :=
  isObjectPattern p = true ∧ p.isGroundAt depth = true ∧ p.hasCanonicalBinderMetadata = true

/-- Object terms within a binder depth, as a list. -/
def ObjectListAt (depth : ℕ) (ps : List Pattern) : Prop :=
  isObjectPatternList ps = true ∧ Pattern.isGroundListAt depth ps = true ∧
    Pattern.hasCanonicalBinderMetadataList ps = true

theorem objectAt_bvar {depth index : ℕ} : ObjectAt depth (.bvar index) ↔ index < depth := by
  simp [ObjectAt, isObjectPattern, Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata]

theorem not_objectAt_fvar {depth : ℕ} {name : String} : ¬ ObjectAt depth (.fvar name) := by
  simp [ObjectAt, Pattern.isGroundAt]

theorem objectAt_apply {depth : ℕ} {label : String} {arguments : List Pattern} :
    ObjectAt depth (.apply label arguments) ↔ ObjectListAt depth arguments := by
  simp [ObjectAt, ObjectListAt, isObjectPattern, Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata]

theorem objectAt_lambda {depth : ℕ} {binder : Option String} {body : Pattern} :
    ObjectAt depth (.lambda binder body) ↔ binder = none ∧ ObjectAt (depth + 1) body := by
  simp only [ObjectAt, isObjectPattern, Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true,
    Option.isNone_iff_eq_none]
  tauto

theorem objectAt_multiLambda {depth arity : ℕ} {binders : List String} {body : Pattern} :
    ObjectAt depth (.multiLambda arity binders body) ↔ binders = [] ∧ ObjectAt (depth + arity) body := by
  simp only [ObjectAt, isObjectPattern, Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true,
    List.isEmpty_iff]
  tauto

theorem not_objectAt_subst {depth : ℕ} {body replacement : Pattern} :
    ¬ ObjectAt depth (.subst body replacement) := by
  simp [ObjectAt, isObjectPattern]

theorem objectAt_collection {depth : ℕ} {kind : CollType} {elements : List Pattern} {rest : Option String} :
    ObjectAt depth (.collection kind elements rest) ↔ rest = none ∧ ObjectListAt depth elements := by
  simp only [ObjectAt, ObjectListAt, isObjectPattern, Pattern.isGroundAt, Pattern.hasCanonicalBinderMetadata,
    Bool.and_eq_true, Option.isNone_iff_eq_none]
  tauto

theorem objectListAt_nil {depth : ℕ} : ObjectListAt depth [] := by
  simp [ObjectListAt, isObjectPatternList, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadataList]

theorem objectListAt_cons {depth : ℕ} {p : Pattern} {ps : List Pattern} :
    ObjectListAt depth (p :: ps) ↔ ObjectAt depth p ∧ ObjectListAt depth ps := by
  simp only [ObjectAt, ObjectListAt, isObjectPatternList, Pattern.isGroundListAt,
    Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true]
  tauto

/-! ## The clauses of objects -/

/-- The relation from the row of a context and of a term to the unit, for an object term within the context. -/
def objectRelation : ℕ := 46

/-- The relation from the row of a context and of a list of terms to the unit, for object terms within it. -/
def objectListRelation : ℕ := 47

/-- The relation from the row of a context and a number to the unit, for a number below its length. -/
def belowRelation : ℕ := 48

/-- The relation from a number and the row of a context to the context with that many entries before it. -/
def padRelation : ℕ := 49

/-- The relation from the rows of two terms to the unit, for a replacement that keeps a binder's form. -/
def compatibleRelation : ℕ := 50

def objectBvar : Clause :=
  { relation := objectRelation, input := appTerm (.var 0) (appTerm (symTerm 0) (.var 1)), output := unit,
    body := [.ask belowRelation (appTerm (.var 0) (.var 1)) unit] }

def objectApply : Clause :=
  { relation := objectRelation, input := appTerm (.var 0) (appTerm (symTerm 2) (appTerm (.var 1) (.var 2))),
    output := unit, body := [.ask objectListRelation (appTerm (.var 0) (.var 2)) unit] }

/-- A binder with no display name: its body is an object within one more binder. -/
def objectLambda : Clause :=
  { relation := objectRelation, input := appTerm (.var 0) (appTerm (symTerm 3) (appTerm (symTerm 0) (.var 1))),
    output := unit, body := [.ask objectRelation (appTerm (appTerm (symTerm 0) (.var 0)) (.var 1)) unit] }

/-- A binder of several names with none: its body is an object within as many more binders. -/
def objectMultiLambda : Clause :=
  { relation := objectRelation,
    input := appTerm (.var 0) (appTerm (symTerm 4) (appTerm (.var 1) (appTerm (symTerm 0) (.var 2)))),
    output := unit,
    body := [.ask padRelation (appTerm (.var 1) (.var 0)) (.var 3),
      .ask objectRelation (appTerm (.var 3) (.var 2)) unit] }

/-- A collection with no rest: its elements are objects. -/
def objectCollection : Clause :=
  { relation := objectRelation,
    input := appTerm (.var 0) (appTerm (symTerm 6) (appTerm (.var 1) (appTerm (.var 2) (symTerm 0)))),
    output := unit, body := [.ask objectListRelation (appTerm (.var 0) (.var 2)) unit] }

def objectNil : Clause :=
  { relation := objectListRelation, input := appTerm (.var 0) (symTerm 0), output := unit, body := [] }

def objectCons : Clause :=
  { relation := objectListRelation, input := appTerm (.var 0) (appTerm (.var 1) (.var 2)), output := unit,
    body := [.ask objectRelation (appTerm (.var 0) (.var 1)) unit,
      .ask objectListRelation (appTerm (.var 0) (.var 2)) unit] }

def belowHere : Clause :=
  { relation := belowRelation, input := appTerm (appTerm (.var 0) (.var 1)) (symTerm 0), output := unit,
    body := [] }

def belowLater : Clause :=
  { relation := belowRelation, input := appTerm (appTerm (.var 0) (.var 1)) (appTerm (symTerm 1) (.var 2)),
    output := unit, body := [.ask belowRelation (appTerm (.var 1) (.var 2)) unit] }

def padZero : Clause :=
  { relation := padRelation, input := appTerm (symTerm 0) (.var 0), output := .var 0, body := [] }

def padSucc : Clause :=
  { relation := padRelation, input := appTerm (appTerm (symTerm 1) (.var 0)) (.var 1),
    output := appTerm (symTerm 0) (.var 2), body := [.ask padRelation (appTerm (.var 0) (.var 1)) (.var 2)] }

/-- A binder with no display name goes to one. -/
def compatibleLambda : Clause :=
  { relation := compatibleRelation,
    input := appTerm (appTerm (symTerm 3) (appTerm (symTerm 0) (.var 0)))
      (appTerm (symTerm 3) (appTerm (symTerm 0) (.var 1))),
    output := unit, body := [] }

/-- A binder of several names with none goes to one. -/
def compatibleMultiLambda : Clause :=
  { relation := compatibleRelation,
    input := appTerm (appTerm (symTerm 4) (appTerm (.var 0) (appTerm (symTerm 0) (.var 1))))
      (appTerm (symTerm 4) (appTerm (.var 2) (appTerm (symTerm 0) (.var 3)))),
    output := unit, body := [] }

/-- A term whose row starts with a code other than a binder's goes to any term. -/
def compatibleOther (code : ℕ) : Clause :=
  { relation := compatibleRelation, input := appTerm (appTerm (symTerm code) (.var 0)) (.var 1), output := unit,
    body := [] }

/-- **The clauses of objects and of compatibility.** -/
def objectClauses : List Clause :=
  [objectBvar, objectApply, objectLambda, objectMultiLambda, objectCollection, objectNil, objectCons, belowHere,
    belowLater, padZero, padSucc, compatibleLambda, compatibleMultiLambda, compatibleOther 0, compatibleOther 1,
    compatibleOther 2, compatibleOther 5, compatibleOther 6]

theorem objectClauses_moded : ∀ c ∈ objectClauses, Moded c := by
  intro c inside
  simp only [objectClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> exact DemandTransformation.moded_of_check (by decide)

theorem objectClauses_relation : ∀ c ∈ objectClauses, 46 ≤ c.relation ∧ c.relation ≤ 51 := by decide

/-- **A program with the clauses of objects and of compatibility**, and no other clauses of their relations. -/
structure ObjectProgram (program : List Clause) : Prop where
  included : ∀ c ∈ objectClauses, c ∈ program
  only : ∀ c ∈ program, 46 ≤ c.relation → c.relation ≤ 51 → c ∈ objectClauses

/-! ## What the clauses of objects derive -/

section Objects

variable {R : Relations} {program : List Clause}

theorem listRow_cons_inv {rows : List Expr} {a b : Expr} (same : Expr.app a b = listRow rows) :
    ∃ row rest, rows = row :: rest ∧ a = row ∧ b = listRow rest := by
  cases rows with
  | nil => simp [listRow] at same
  | cons row rest =>
      simp only [listRow, Expr.app.injEq] at same
      exact ⟨row, rest, rfl, same.1, same.2⟩

theorem optionRow_none_inv {binder : Option String} (same : Expr.sym 0 = optionRow binder) : binder = none := by
  cases binder <;> simp_all [optionRow]

theorem namesRow_nil_inv {binders : List String} (same : Expr.sym 0 = namesRow binders) : binders = [] := by
  cases binders <;> simp_all [namesRow]

/-- **What the clauses of objects derive**: objects within the context, indices below its length, and padded
contexts. -/
theorem objects_sound (objects : ObjectProgram program) : ∀ depth : ℕ,
    (∀ (rows : List Expr) (p : Pattern) (w : Expr),
      DerivesAt R program depth objectRelation (.app (listRow rows) (encode p)) w → ObjectAt rows.length p) ∧
    (∀ (rows : List Expr) (ps : List Pattern) (w : Expr),
      DerivesAt R program depth objectListRelation (.app (listRow rows) (encodeList ps)) w →
        ObjectListAt rows.length ps) ∧
    (∀ (rows : List Expr) (index : ℕ) (w : Expr),
      DerivesAt R program depth belowRelation (.app (listRow rows) (numeral index)) w → index < rows.length) ∧
    (∀ (count : ℕ) (rows : List Expr) (w : Expr),
      DerivesAt R program depth padRelation (.app (numeral count) (listRow rows)) w →
        w = listRow (List.replicate count (.sym 0) ++ rows))
  | 0 => ⟨fun _ _ _ derived => derived.elim, fun _ _ _ derived => derived.elim, fun _ _ _ derived => derived.elim,
      fun _ _ _ derived => derived.elim⟩
  | depth + 1 => by
      obtain ⟨objectsIh, listsIh, belowIh, padIh⟩ := objects_sound objects depth
      have clauseOf : ∀ {c : Clause} {r : ℕ}, c ∈ program → c.relation = r → 46 ≤ r → r ≤ 51 →
          c ∈ objectClauses := fun member isR low high => objects.only _ member (isR ▸ low) (isR ▸ high)
      refine ⟨fun rows p w derived => ?_, fun rows ps w derived => ?_, fun rows index w derived => ?_,
        fun count rows w derived => ?_⟩
      · obtain ⟨c, member, isR, θ, input, -, goals⟩ := derived
        have inside := clauseOf member isR (by decide) (by decide)
        simp only [objectClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
          try exact absurd isR (by decide)
        · simp only [objectBvar, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input
          obtain ⟨rowsIs, pIs⟩ := input
          obtain ⟨index, rfl, indexIs⟩ := encode_bvar_inv pIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, rowsIs,
            indexIs] at asked
          exact objectAt_bvar.mpr (belowIh rows index _ asked)
        · simp only [objectApply, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input
          obtain ⟨rowsIs, pIs⟩ := input
          obtain ⟨label, arguments, rfl, -, argumentsIs⟩ := encode_apply_inv pIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, rowsIs,
            argumentsIs] at asked
          exact objectAt_apply.mpr (listsIh rows arguments _ asked)
        · simp only [objectLambda, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input
          obtain ⟨rowsIs, pIs⟩ := input
          obtain ⟨binder, body, rfl, binderIs, bodyIs⟩ := encode_lambda_inv pIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, rowsIs, bodyIs] at asked
          exact objectAt_lambda.mpr ⟨optionRow_none_inv binderIs, objectsIh (.sym 0 :: rows) body _ asked⟩
        · simp only [objectMultiLambda, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input
          obtain ⟨rowsIs, pIs⟩ := input
          obtain ⟨arity, binders, body, rfl, arityIs, bindersIs, bodyIs⟩ := encode_multiLambda_inv pIs
          have padded := goals _ List.mem_cons_self
          have asked := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, rowsIs,
            arityIs] at padded
          have paddedIs := padIh arity rows _ padded
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, paddedIs,
            bodyIs] at asked
          have bodyObject := objectsIh _ body _ asked
          rw [List.length_append, List.length_replicate, Nat.add_comm] at bodyObject
          exact objectAt_multiLambda.mpr ⟨namesRow_nil_inv bindersIs, bodyObject⟩
        · simp only [objectCollection, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input
          obtain ⟨rowsIs, pIs⟩ := input
          obtain ⟨kind, elements, rest, rfl, -, elementsIs, restIs⟩ := encode_collection_inv pIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, rowsIs,
            elementsIs] at asked
          exact objectAt_collection.mpr ⟨optionRow_none_inv restIs, listsIh rows elements _ asked⟩
      · obtain ⟨c, member, isR, θ, input, -, goals⟩ := derived
        have inside := clauseOf member isR (by decide) (by decide)
        simp only [objectClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
          try exact absurd isR (by decide)
        · simp only [objectNil, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input
          obtain rfl := encodeList_nil_inv input.2
          exact objectListAt_nil
        · simp only [objectCons, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            Expr.app.injEq] at input
          obtain ⟨rowsIs, psIs⟩ := input
          obtain ⟨x, rest, rfl, xIs, restIs⟩ := encodeList_cons_inv psIs
          have first := goals _ List.mem_cons_self
          have second := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, rowsIs,
            xIs] at first
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, rowsIs,
            restIs] at second
          exact objectListAt_cons.mpr ⟨objectsIh rows x _ first, listsIh rows rest _ second⟩
      · obtain ⟨c, member, isR, θ, input, -, goals⟩ := derived
        have inside := clauseOf member isR (by decide) (by decide)
        simp only [objectClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
          try exact absurd isR (by decide)
        · simp only [belowHere, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input
          obtain ⟨rowsIs, indexIs⟩ := input
          obtain ⟨row, rest, rfl, -, -⟩ := listRow_cons_inv rowsIs
          rw [numeral_zero_inv indexIs]
          simp
        · simp only [belowLater, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input
          obtain ⟨rowsIs, indexIs⟩ := input
          obtain ⟨row, rest, rfl, -, restIs⟩ := listRow_cons_inv rowsIs
          obtain ⟨index', rfl, index'Is⟩ := numeral_succ_inv indexIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, restIs,
            index'Is] at asked
          simpa using belowIh rest index' _ asked
      · obtain ⟨c, member, isR, θ, input, output, goals⟩ := derived
        have inside := clauseOf member isR (by decide) (by decide)
        simp only [objectClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
          try exact absurd isR (by decide)
        · simp only [padZero, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨countIs, rowsIs⟩ := input
          rw [numeral_zero_inv countIs, ← output, rowsIs]
          rfl
        · simp only [padSucc, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨countIs, rowsIs⟩ := input
          obtain ⟨count', rfl, count'Is⟩ := numeral_succ_inv countIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, count'Is,
            rowsIs] at asked
          rw [← output, padIh count' rows _ asked]
          simp [List.replicate_succ, listRow]

theorem below_complete (objects : ObjectProgram program) : ∀ (rows : List Expr) (index : ℕ), index < rows.length →
    Derives R program belowRelation (.app (listRow rows) (numeral index)) (.sym 0)
  | [], _, outside => absurd outside (Nat.not_lt_zero _)
  | row :: rows, 0, _ => by
      have clause := derives_of_clause (R := R) (objects.included belowHere (by simp [objectClauses]))
        (pick [row, listRow rows]) (fun _ inside => absurd inside List.not_mem_nil)
      simpa [belowHere, pick, listRow, numeral, unit] using clause
  | row :: rows, index + 1, inside => by
      have inner := below_complete objects rows index (by simpa using inside)
      have clause := derives_of_clause (R := R) (objects.included belowLater (by simp [objectClauses]))
        (pick [row, listRow rows, numeral index]) (fun g member => by
          simp only [belowLater, List.mem_singleton] at member
          subst member
          simpa [goalHolds, pick, unit] using inner)
      simpa [belowLater, pick, listRow, numeral, unit] using clause

theorem pad_complete (objects : ObjectProgram program) (rows : List Expr) : ∀ count : ℕ,
    Derives R program padRelation (.app (numeral count) (listRow rows))
      (listRow (List.replicate count (.sym 0) ++ rows))
  | 0 => by
      have clause := derives_of_clause (R := R) (objects.included padZero (by simp [objectClauses]))
        (pick [listRow rows]) (fun _ inside => absurd inside List.not_mem_nil)
      simpa [padZero, pick, numeral] using clause
  | count + 1 => by
      have inner := pad_complete objects rows count
      have clause := derives_of_clause (R := R) (objects.included padSucc (by simp [objectClauses]))
        (pick [numeral count, listRow rows, listRow (List.replicate count (.sym 0) ++ rows)]) (fun g member => by
          simp only [padSucc, List.mem_singleton] at member
          subst member
          simpa [goalHolds, pick] using inner)
      simpa [padSucc, pick, numeral, List.replicate_succ, listRow] using clause

/-- **Every object term within a context is derived by the clauses of objects.** -/
theorem object_complete (objects : ObjectProgram program) (p : Pattern) :
    ∀ (rows : List Expr), ObjectAt rows.length p →
      Derives R program objectRelation (.app (listRow rows) (encode p)) (.sym 0) := by
  induction p using Pattern.inductionOn with
  | hbvar index =>
      intro rows object
      have below := below_complete (R := R) objects rows index (objectAt_bvar.mp object)
      have clause := derives_of_clause (R := R) (objects.included objectBvar (by simp [objectClauses]))
        (pick [listRow rows, numeral index]) (fun g member => by
          simp only [objectBvar, List.mem_singleton] at member
          subst member
          simpa [goalHolds, pick, unit] using below)
      simpa [objectBvar, pick, encode, unit] using clause
  | hfvar name => exact fun _ object => absurd object not_objectAt_fvar
  | happly label arguments ih =>
      intro rows object
      have listed : ∀ (items : List Pattern), (∀ q ∈ items, q ∈ arguments) → ObjectListAt rows.length items →
          Derives R program objectListRelation (.app (listRow rows) (encodeList items)) (.sym 0) := by
        intro items
        induction items with
        | nil =>
            intro _ _
            have clause := derives_of_clause (R := R) (objects.included objectNil (by simp [objectClauses]))
              (pick [listRow rows]) (fun _ inside => absurd inside List.not_mem_nil)
            simpa [objectNil, pick, encodeList, unit] using clause
        | cons item items itemsIh =>
            intro within objectsAt
            obtain ⟨itemObject, itemsObject⟩ := objectListAt_cons.mp objectsAt
            have first := ih item (within item List.mem_cons_self) rows itemObject
            have second := itemsIh (fun q member => within q (List.mem_cons_of_mem _ member)) itemsObject
            have clause := derives_of_clause (R := R) (objects.included objectCons (by simp [objectClauses]))
              (pick [listRow rows, encode item, encodeList items]) (fun g member => by
                simp only [objectCons, List.mem_cons, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl
                · simpa [goalHolds, pick, unit] using first
                · simpa [goalHolds, pick, unit] using second)
            simpa [objectCons, pick, encodeList, unit] using clause
      have arguments' := listed arguments (fun _ member => member) (objectAt_apply.mp object)
      have clause := derives_of_clause (R := R) (objects.included objectApply (by simp [objectClauses]))
        (pick [listRow rows, .sym (labelCode label), encodeList arguments]) (fun g member => by
          simp only [objectApply, List.mem_singleton] at member
          subst member
          simpa [goalHolds, pick, unit] using arguments')
      simpa [objectApply, pick, encode, unit] using clause
  | hlambda binder body ih =>
      intro rows object
      obtain ⟨rfl, bodyObject⟩ := objectAt_lambda.mp object
      have inner := ih (.sym 0 :: rows) bodyObject
      have clause := derives_of_clause (R := R) (objects.included objectLambda (by simp [objectClauses]))
        (pick [listRow rows, encode body]) (fun g member => by
          simp only [objectLambda, List.mem_singleton] at member
          subst member
          simpa [goalHolds, pick, unit, listRow] using inner)
      simpa [objectLambda, pick, encode, optionRow, unit] using clause
  | hmultiLambda arity binders body ih =>
      intro rows object
      obtain ⟨rfl, bodyObject⟩ := objectAt_multiLambda.mp object
      have inner := ih (List.replicate arity (.sym 0) ++ rows)
        (by rwa [List.length_append, List.length_replicate, Nat.add_comm])
      have padded := pad_complete (R := R) objects rows arity
      have clause := derives_of_clause (R := R) (objects.included objectMultiLambda (by simp [objectClauses]))
        (pick [listRow rows, numeral arity, encode body, listRow (List.replicate arity (.sym 0) ++ rows)])
        (fun g member => by
          simp only [objectMultiLambda, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · simpa [goalHolds, pick] using padded
          · simpa [goalHolds, pick, unit] using inner)
      simpa [objectMultiLambda, pick, encode, namesRow, unit] using clause
  | hsubst body replacement _ _ => exact fun _ object => absurd object not_objectAt_subst
  | hcollection kind elements rest ih =>
      intro rows object
      obtain ⟨rfl, elementsObject⟩ := objectAt_collection.mp object
      have listed : ∀ (items : List Pattern), (∀ q ∈ items, q ∈ elements) → ObjectListAt rows.length items →
          Derives R program objectListRelation (.app (listRow rows) (encodeList items)) (.sym 0) := by
        intro items
        induction items with
        | nil =>
            intro _ _
            have clause := derives_of_clause (R := R) (objects.included objectNil (by simp [objectClauses]))
              (pick [listRow rows]) (fun _ inside => absurd inside List.not_mem_nil)
            simpa [objectNil, pick, encodeList, unit] using clause
        | cons item items itemsIh =>
            intro within objectsAt
            obtain ⟨itemObject, itemsObject⟩ := objectListAt_cons.mp objectsAt
            have first := ih item (within item List.mem_cons_self) rows itemObject
            have second := itemsIh (fun q member => within q (List.mem_cons_of_mem _ member)) itemsObject
            have clause := derives_of_clause (R := R) (objects.included objectCons (by simp [objectClauses]))
              (pick [listRow rows, encode item, encodeList items]) (fun g member => by
                simp only [objectCons, List.mem_cons, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl
                · simpa [goalHolds, pick, unit] using first
                · simpa [goalHolds, pick, unit] using second)
            simpa [objectCons, pick, encodeList, unit] using clause
      have elements' := listed elements (fun _ member => member) elementsObject
      have clause := derives_of_clause (R := R) (objects.included objectCollection (by simp [objectClauses]))
        (pick [listRow rows, .sym (collectionCode kind), encodeList elements]) (fun g member => by
          simp only [objectCollection, List.mem_singleton] at member
          subst member
          simpa [goalHolds, pick, unit] using elements')
      simpa [objectCollection, pick, encode, optionRow, unit] using clause

/-- **The clauses of objects derive exactly the object terms within a context.** -/
theorem object_iff (objects : ObjectProgram program) (rows : List Expr) (p : Pattern) :
    Derives R program objectRelation (.app (listRow rows) (encode p)) (.sym 0) ↔ ObjectAt rows.length p :=
  ⟨fun ⟨depth, derived⟩ => (objects_sound objects depth).1 rows p _ derived, object_complete objects p rows⟩

end Objects

/-! ## The object terms of a place -/

mutual
  /-- A typing under a context and some binders beyond it is a typing under the context, for a term whose indices are
  below its length. -/
  theorem hasType_of_append {language : LanguageDef.Source} {free : FreeTypeContext} {ctx : List TypeExpr}
      {p : Pattern} {T : TypeExpr} (typed : HasType language free ctx p T) {inner outer : List TypeExpr}
      (split : ctx = inner ++ outer) (withinScope : p.isWellScopedAt inner.length = true) :
      HasType language free inner p T := by
    cases typed with
    | bvar lookup =>
        subst split
        simp only [Pattern.isWellScopedAt, decide_eq_true_eq] at withinScope
        exact .bvar (by rwa [List.getElem?_append_left withinScope] at lookup)
    | fvar lookup => exact .fvar lookup
    | constructor member notBare arguments =>
        exact .constructor member notBare
          (argumentsHaveTypes_of_append arguments split (by simpa [Pattern.isWellScopedAt] using withinScope))
    | lambda body =>
        exact .lambda (hasType_of_append body (inner := _ :: inner) (by rw [split]; rfl)
          (by simpa [Pattern.isWellScopedAt] using withinScope))
    | @multiLambda _ arity _ _ domain _ body =>
        exact .multiLambda (hasType_of_append body (inner := List.replicate arity domain ++ inner)
          (by rw [split, List.append_assoc])
          (by simpa [Pattern.isWellScopedAt, Nat.add_comm] using withinScope))
    | subst body replacement =>
        simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at withinScope
        exact .subst (hasType_of_append body (inner := _ :: inner) (by rw [split]; rfl) withinScope.1)
          (hasType_of_append replacement split withinScope.2)
    | collection elements =>
        exact .collection
          (elementsHaveType_of_append elements split (by simpa [Pattern.isWellScopedAt] using withinScope))
    | collectionConstructor member shape elements =>
        exact .collectionConstructor member shape
          (elementsHaveType_of_append elements split (by simpa [Pattern.isWellScopedAt] using withinScope))

  theorem argumentsHaveTypes_of_append {language : LanguageDef.Source} {free : FreeTypeContext} {ctx : List TypeExpr}
      {arguments : List Pattern} {parameters : List TermParam}
      (typed : ArgumentsHaveTypes language free ctx arguments parameters) {inner outer : List TypeExpr}
      (split : ctx = inner ++ outer) (withinScope : Pattern.isWellScopedListAt inner.length arguments = true) :
      ArgumentsHaveTypes language free inner arguments parameters := by
    cases typed with
    | nil => exact .nil
    | cons representation expected argument rest =>
        simp only [Pattern.isWellScopedListAt, Bool.and_eq_true] at withinScope
        exact .cons representation expected (hasType_of_append argument split withinScope.1)
          (argumentsHaveTypes_of_append rest split withinScope.2)

  theorem elementsHaveType_of_append {language : LanguageDef.Source} {free : FreeTypeContext} {ctx : List TypeExpr}
      {elements : List Pattern} {elementType : TypeExpr}
      (typed : ElementsHaveType language free ctx elements elementType) {inner outer : List TypeExpr}
      (split : ctx = inner ++ outer) (withinScope : Pattern.isWellScopedListAt inner.length elements = true) :
      ElementsHaveType language free inner elements elementType := by
    cases typed with
    | nil => exact .nil _ _
    | cons element rest =>
        simp only [Pattern.isWellScopedListAt, Bool.and_eq_true] at withinScope
        exact .cons (hasType_of_append element split withinScope.1)
          (elementsHaveType_of_append rest split withinScope.2)
end

section Place

variable {language : LanguageDef.Source} {R : Relations} {program : List Clause}

/-- **The clauses of objects and of typing at a context decide the object terms of a place**: a term passes both
exactly when it is an object term of the place's type under its binders, in the empty free context. -/
theorem placedObject_iff (typed : TypingClauses.TypedProgram language R program) (objects : ObjectProgram program)
    (bound : List TypeExpr) (type : TypeExpr) (p : Pattern) :
    (Derives R program objectRelation (.app (TypingClauses.contextRow bound) (encode p)) (.sym 0) ∧
      Derives R program TypingClauses.typedRelation
        (.app (TypingClauses.contextRow bound) (.app (encode p) (TypingClauses.typeRow type))) (.sym 0)) ↔
      OpenPatternWellSorted language FreeTypeContext.empty bound type p := by
  have objectIff := object_iff (R := R) objects (bound.map TypingClauses.typeRow) p
  rw [List.length_map] at objectIff
  constructor
  · rintro ⟨objectDerived, typedDerived⟩
    obtain ⟨object, ground, canonical⟩ := objectIff.mp objectDerived
    obtain ⟨free, extra, typing⟩ := (TypingClauses.typed_iff typed bound p type canonical).mp typedDerived
    have withinScope := Mettapedia.OSLF.MeTTaIL.Substitution.isWellScopedAt_of_isGroundAt ground
    have inner := hasType_of_append typing rfl withinScope
    have noNames := Mettapedia.OSLF.MeTTaIL.Substitution.ground_free_names p bound.length ground
    have emptyTyped : HasType language FreeTypeContext.empty bound p type :=
      inner.recontextualizeFree fun member _ => by simp [noNames] at member
    exact ⟨emptyTyped, canonical, object, withinScope⟩
  · rintro ⟨typing, canonical, object, withinScope⟩
    exact ⟨objectIff.mpr ⟨object, typing.empty_isGroundAt object withinScope, canonical⟩,
      (TypingClauses.typed_iff typed bound p type canonical).mpr ⟨FreeTypeContext.empty, [], by simpa using typing⟩⟩

end Place

/-! ## Replacements that keep a binder's form -/

/-- **A replacement keeps every authored parameter's representation exactly when it keeps a binder's form**: a binder
goes to a binder, and a binder of several names to one of several names; labels are not read. Above the replaced
term, the two fillings share their frame. -/
theorem representationCompatible_iff (p q : Pattern) :
    RepresentationCompatible p q ↔
      ((∃ label body, p = .lambda label body) → ∃ label body, q = .lambda label body) ∧
        ((∃ arity labels body, p = .multiLambda arity labels body) →
          ∃ arity labels body, q = .multiLambda arity labels body) := by
  constructor
  · intro compatible
    refine ⟨?_, ?_⟩
    · rintro ⟨label, body, rfl⟩
      exact (matchesParameterRepresentation_abstractionNamed_iff none "" (.base "") _).mp
        (compatible .hole (.abstractionNamed none "" (.base "")) (by simp [MatchesParameterRepresentation,
          OneHoleContext.fill]))
    · rintro ⟨arity, labels, body, rfl⟩
      exact (matchesParameterRepresentation_multiAbstractionNamed_iff [] "" (.base "") _).mp
        (compatible .hole (.multiAbstractionNamed [] "" (.base "")) (by simp [MatchesParameterRepresentation,
          OneHoleContext.fill]))
  · rintro ⟨lambdaKept, multiKept⟩ context parameter represented
    cases context with
    | hole =>
        cases parameter with
        | simple => trivial
        | abstractionNamed binderName bodyName parameterType =>
            obtain ⟨label, body, rfl⟩ := lambdaKept
              ((matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented)
            exact (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mpr ⟨label, body, rfl⟩
        | multiAbstractionNamed binderNames bodyName parameterType =>
            obtain ⟨arity, labels, body, rfl⟩ := multiKept
              ((matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented)
            exact (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mpr ⟨arity, labels, body, rfl⟩
    | apply _ _ _ _ =>
        clear lambdaKept multiKept
        cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
    | lambda binder _ =>
        clear lambdaKept multiKept
        cases binder <;> cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
    | multiLambda _ binders _ =>
        clear lambdaKept multiKept
        cases binders <;> cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
    | substBody _ _ =>
        clear lambdaKept multiKept
        cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
    | substReplacement _ _ =>
        clear lambdaKept multiKept
        cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
    | collection _ _ _ _ _ =>
        clear lambdaKept multiKept
        cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]

section Compatible

variable {R : Relations} {program : List Clause}

/-- **The clauses of compatibility derive exactly the replacements that keep a binder's form**, between canonical
terms: the clauses read binders without labels. -/
theorem compatible_iff (objects : ObjectProgram program) {p : Pattern}
    (canonical : p.hasCanonicalBinderMetadata = true) {q : Pattern}
    (replacementCanonical : q.hasCanonicalBinderMetadata = true) :
    Derives R program compatibleRelation (.app (encode p) (encode q)) (.sym 0) ↔ RepresentationCompatible p q := by
  rw [representationCompatible_iff]
  constructor
  · rintro ⟨depth, derived⟩
    cases depth with
    | zero => exact derived.elim
    | succ depth =>
      obtain ⟨c, member, isR, θ, input, -, -⟩ := derived
      have inside := objects.only c member (by rw [isR]; decide) (by rw [isR]; decide)
      simp only [objectClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        try exact absurd isR (by decide)
      · simp only [compatibleLambda, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, Expr.app.injEq] at input
        obtain ⟨pIs, qIs⟩ := input
        obtain ⟨_, _, rfl, -, -⟩ := encode_lambda_inv pIs
        obtain ⟨binder, body, rfl, binderIs, -⟩ := encode_lambda_inv qIs
        obtain rfl := optionRow_none_inv binderIs
        exact ⟨fun _ => ⟨none, body, rfl⟩, fun ⟨_, _, _, same⟩ => Pattern.noConfusion same⟩
      · simp only [compatibleMultiLambda, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, Expr.app.injEq] at input
        obtain ⟨pIs, qIs⟩ := input
        obtain ⟨_, _, _, rfl, -, -, -⟩ := encode_multiLambda_inv pIs
        obtain ⟨arity, binders, body, rfl, -, bindersIs, -⟩ := encode_multiLambda_inv qIs
        obtain rfl := namesRow_nil_inv bindersIs
        exact ⟨fun ⟨_, _, same⟩ => Pattern.noConfusion same, fun _ => ⟨arity, [], body, rfl⟩⟩
      all_goals
        simp only [compatibleOther, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, Expr.app.injEq] at input
        obtain ⟨pIs, -⟩ := input
        refine ⟨fun ⟨label, body, same⟩ => ?_, fun ⟨arity, labels, body, same⟩ => ?_⟩ <;> subst same <;>
          simp [encode] at pIs
  · rintro ⟨lambdaKept, multiKept⟩
    cases p with
    | bvar index =>
        have clause := derives_of_clause (R := R) (objects.included (compatibleOther 0) (by simp [objectClauses]))
          (pick [numeral index, encode q]) (fun _ inside => absurd inside List.not_mem_nil)
        simpa [compatibleOther, pick, encode, unit] using clause
    | fvar name =>
        have clause := derives_of_clause (R := R) (objects.included (compatibleOther 1) (by simp [objectClauses]))
          (pick [.sym (labelCode name), encode q]) (fun _ inside => absurd inside List.not_mem_nil)
        simpa [compatibleOther, pick, encode, unit] using clause
    | apply label arguments =>
        have clause := derives_of_clause (R := R) (objects.included (compatibleOther 2) (by simp [objectClauses]))
          (pick [.app (.sym (labelCode label)) (encodeList arguments), encode q])
          (fun _ inside => absurd inside List.not_mem_nil)
        simpa [compatibleOther, pick, encode, unit] using clause
    | subst body replacement =>
        have clause := derives_of_clause (R := R) (objects.included (compatibleOther 5) (by simp [objectClauses]))
          (pick [.app (encode body) (encode replacement), encode q]) (fun _ inside => absurd inside List.not_mem_nil)
        simpa [compatibleOther, pick, encode, unit] using clause
    | collection kind elements rest =>
        have clause := derives_of_clause (R := R) (objects.included (compatibleOther 6) (by simp [objectClauses]))
          (pick [.app (.sym (collectionCode kind)) (.app (encodeList elements) (optionRow rest)), encode q])
          (fun _ inside => absurd inside List.not_mem_nil)
        simpa [compatibleOther, pick, encode, unit] using clause
    | lambda binder body =>
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
        obtain ⟨rfl, -⟩ := canonical
        obtain ⟨label', body', rfl⟩ := lambdaKept ⟨none, body, rfl⟩
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none]
          at replacementCanonical
        obtain ⟨rfl, -⟩ := replacementCanonical
        have clause := derives_of_clause (R := R) (objects.included compatibleLambda (by simp [objectClauses]))
          (pick [encode body, encode body']) (fun _ inside => absurd inside List.not_mem_nil)
        simpa [compatibleLambda, pick, encode, optionRow, unit] using clause
    | multiLambda arity binders body =>
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff] at canonical
        obtain ⟨rfl, -⟩ := canonical
        obtain ⟨arity', labels', body', rfl⟩ := multiKept ⟨arity, [], body, rfl⟩
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff]
          at replacementCanonical
        obtain ⟨rfl, -⟩ := replacementCanonical
        have clause := derives_of_clause (R := R)
          (objects.included compatibleMultiLambda (by simp [objectClauses]))
          (pick [numeral arity, encode body, numeral arity', encode body'])
          (fun _ inside => absurd inside List.not_mem_nil)
        simpa [compatibleMultiLambda, pick, encode, namesRow, unit] using clause

end Compatible

end Mettapedia.GSLT.Compilation.Uniform.ObjectClauses

#print axioms Mettapedia.GSLT.Compilation.Uniform.ObjectClauses.object_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.ObjectClauses.placedObject_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.ObjectClauses.compatible_iff
