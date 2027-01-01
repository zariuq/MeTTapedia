module

public import Mettapedia.OSLF.NativeTypes.Product.Query
public import Mettapedia.OSLF.NativeTypes.Product.LabelledQueries
public import Mettapedia.GSLT.Compilation.RootRewritesOnTheStep

/-!
# Reading a file as an OSLF presentation

The ordinary module reader infers one sort for both ends of a rewrite. A directed
root observation may instead go from one carrier to another. In the latter case
each endpoint must type independently in the same declared variable context.
The root compiler checks that the target uses only source variables and excludes
equations, premises and movement under binders. General rewriting still uses
ordinary elaboration. The observation reading does not provide congruence rules.

The question is about the generated structure on the whole language of patterns,
including past modalities. Admission also checks the initial subject of a root
observation. A subject at a target sort may itself have no outgoing steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Product

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.LanguageDef (WellSorted.FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.ModuleSource

namespace RootObservation

def context (r : RewriteRule) : FreeTypeContext := fun x => r.typeContext.lookup x

/-- Only a unique declared endpoint sort qualifies. -/
def endpoint (l : LanguageDef.Source) (r : RewriteRule) (p : Pattern) : Option String :=
  match l.typeNames.filter (fun s => checkOpenPatternWellSorted l (context r) [] (.base s) p) with
  | [s] => some s
  | _ => none

theorem endpoint_sound {l : LanguageDef.Source} {r : RewriteRule} {p : Pattern} {s : String}
    (h : endpoint l r p = some s) :
    s ∈ l.typeNames ∧ OpenPatternWellSorted l (context r) [] (.base s) p := by
  unfold endpoint at h
  split at h
  · rename_i name eq
    cases h
    have mem : s ∈ l.typeNames.filter
        (fun t => checkOpenPatternWellSorted l (context r) [] (.base t) p) := by simp [eq]
    exact ⟨(List.mem_filter.mp mem).1, checkOpenPatternWellSorted_sound (List.mem_filter.mp mem).2⟩
  · contradiction

def endpoints (l : LanguageDef.Source) (r : RewriteRule) : Option (String × String) :=
  if r.bindings.isNone && (r.typeContext.map Prod.fst).Nodup then
    match endpoint l r r.left, endpoint l r r.right with
    | some a, some b => some (a,b)
    | _, _ => none
  else none

theorem endpoints_sound {l : LanguageDef.Source} {r : RewriteRule} {a b : String}
    (h : endpoints l r = some (a,b)) :
    OpenPatternWellSorted l (context r) [] (.base a) r.left ∧
    OpenPatternWellSorted l (context r) [] (.base b) r.right := by
  unfold endpoints at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i src dst hs ht
  cases h
  exact ⟨(endpoint_sound hs).2, (endpoint_sound ht).2⟩

/-- The extra reading must earn all its endpoint typings and actually cross sorts. -/
def accepts (l : LanguageDef.Source) : Bool :=
  l.validate.isEmpty && (Mettapedia.GSLT.Compilation.RootRewritesOnTheStep.compile l).toOption.isSome &&
    l.rewrites.all (fun r => (endpoints l r).isSome) &&
    l.rewrites.any (fun r => (endpoints l r).any fun (a,b) => a != b)

theorem accepts_typed {l : LanguageDef.Source} (accepted : accepts l = true)
    {r : RewriteRule} (member : r ∈ l.rewrites) :
    ∃ a b : String, OpenPatternWellSorted l (context r) [] (.base a) r.left ∧
      OpenPatternWellSorted l (context r) [] (.base b) r.right := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at accepted
  obtain ⟨⟨a,b⟩, h⟩ := accepted.1.2 r member
  exact ⟨a, b, endpoints_sound h⟩

end RootObservation

inductive FileInput where
  | ordinary (reading : ModuleReading)
  | observation (language : LanguageDef.Source)

/-- Use the same entry application, normalization and authored names as the module elaborator.
The test for a typed root language is independent of the file name. -/
def moduleInput (library : List (String × Module)) (m : Module) (theory : Option Path) :
    Except String FileInput := do
  let selected := match theory with
    | none => m.entry
    | some path => some (path, [])
  let some (path, args) := selected | throw "the module has no entry"
  let (_, raw) ← (applyTheory library m path args).mapError fun e => s!"the module does not elaborate: {repr e}"
  let value := authoredNames raw
  let name := ".".intercalate path
  let ordinary := (elaborateValue name value).map Sigma.fst
  let source := represent name value
  if (BinderArity.first? (flattenRaw name value)).isNone && RootObservation.accepts source then
    return .observation source
  return .ordinary (← issueModule ordinary)

/-- A bad observation subject is a formation failure, separate from a negative answer. -/
def FileInput.atSubject (input : FileInput) (p : Pattern) : Except String LanguageDef.Source :=
  match input with
  | .ordinary reading => .ok reading.presentation
  | .observation l =>
    if l.typeNames.any (fun s => checkCarrierTyped l (.base s) p) then .ok l
    else .error "the subject has no declared carrier in this root observation"

theorem observation_subject {l : LanguageDef.Source} {p : Pattern}
    (h : (FileInput.observation l).atSubject p = .ok l) :
    ∃ s ∈ l.typeNames, CarrierTyped l (.base s) p := by
  simp [FileInput.atSubject, List.any_eq_true, checkCarrierTyped_eq_true_iff] at h
  exact h

def FileInput.ruleNames : FileInput → List String
  | .ordinary reading => reading.ruleNames
  | .observation language => language.rewrites.map (·.name)

theorem FileInput.ruleNames_exact {input : FileInput} {p : Pattern} {language : LanguageDef.Source}
    (h : input.atSubject p = .ok language) :
    input.ruleNames = language.rewrites.map (·.name) := by
  cases input with
  | ordinary reading =>
    cases h
    exact reading.ruleNames_exact
  | observation l =>
    simp only [atSubject] at h
    split at h <;> cases h
    rfl

/-- Single questions and matrix rows share the choice of carrier and the subject check. -/
def readQuestion (loaded : Except String FileInput) (formulaText termText : String)
    (settingWords : List String) : Except String (LanguageDef.Source × Settings × Formula 0 × Pattern) := do
  let input ← loaded
  let settings ← Settings.read settingWords
  let term ← readPattern termText
  let language ← input.atSubject term
  let formula ← readFormula input.ruleNames formulaText
  pure (language, settings, formula, term)

/-- **The report** of the command-line front door. -/
def report (loaded : Except String FileInput) (formulaText termText : String)
    (budgets : List ℕ) (settingWords : List String := []) (definitionsText : Option String := none)
    (tablesText : Option String := none) : IO Unit := do
  match readQuestion loaded formulaText termText settingWords with
  | .error problem => throw (IO.userError s!"oslf: {problem}")
  | .ok (language, settings, formula, term) =>
      if let .ok (.observation _) := loaded then
        IO.println "reading: root observations with independently typed endpoints"
      match scopedQuery settings language with
      | .ok (some (.world relation)) =>
        IO.println s!"reading: {relation} allocates a fresh representative in the supplied world"
      | .ok (some (.lexical _)) =>
        IO.println "reading: typed parallel composition with lexical binders"
      | .ok (some (.restricted _)) =>
        IO.println "reading: typed parallel composition modulo restriction, exchange and scope extrusion"
      | _ => pure ()
      IO.println s!"language {language.name}: {language.terms.length} constructors, {language.rewrites.length} rules, {language.equations.length} equations"
      let (question, labelled) := prepareLabelled language settings formula term
      if labelled then IO.println "Using rule witnesses modulo the declared ρ equations."
      match answersFor settings language question term budgets definitionsText tablesText with
      | .error problem => throw (IO.userError s!"oslf: {problem}")
      | .ok answered =>
        for (budget, answer) in answered do
          IO.println s!"budget {budget}: {display answer}"

/-- **Check rows of the matrix**: each language, formula, term, budget and settings against the expected answer.
Fails when some row does not answer as expected. -/
def checkRows (rows : List (String × Except String FileInput × String ×
    String × ℕ × String × List String × Option String × Option String)) : IO Unit := do
  let mut failures := 0
  let mut total := 0
  for (label, loaded, formulaText, termText, budget, expected, settingWords, definitionsText, tablesText) in rows do
    match readQuestion loaded formulaText termText settingWords with
    | .error problem =>
      failures := failures + 1
      IO.println s!"FAIL {label} {formulaText} {termText}: {problem}"
    | .ok (language, settings, formula, term) =>
      let start ← IO.monoNanosNow
      let answered ← IO.lazyPure fun _ =>
        let question := (prepareLabelled language settings formula term).1
        answerFor settings language question term budget definitionsText tablesText
      let time := ((← IO.monoNanosNow) - start) / 1000
      total := total + time
      match answered with
      | .error problem =>
          failures := failures + 1
          IO.println s!"FAIL {label} {formulaText} {termText}: {problem}"
      | .ok answer =>
          if asExpected expected answer then
            IO.println s!"ok   {label} {formulaText} at {termText}: {display answer} [{time} µs]"
          else
            failures := failures + 1
            IO.println s!"FAIL {label} {formulaText} at {termText}: expected {expected}, {display answer} [{time} µs]"
  IO.println s!"{rows.length - failures} of {rows.length} rows as expected, answered in {total / 1000} ms"
  if failures > 0 then throw (IO.userError s!"{failures} rows did not answer as expected")

end Mettapedia.OSLF.NativeTypes.Product

end
