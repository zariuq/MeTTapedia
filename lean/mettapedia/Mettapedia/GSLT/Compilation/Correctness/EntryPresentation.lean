module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredReadings
public import Mettapedia.GSLT.LanguageDef.NamedPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public import Mettapedia.OSLF.MeTTaIL.BinderPresentation

/-!
# The named presentation of an authored compilation

The selected entry retains the constructor declarations of the actual
theory instance, including full binder groups and concrete syntax. The
curried grammar used for sort inference is obtained by projection. The
source rule and equation positions are unchanged, with the original
occurrence arguments recoverable from the checked declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar ModuleGrammar.Notation

namespace ModuleGrammar.Entry

variable (e : Entry)

/-- A raw operand can be inspected with no expected sort. Make every
operation explicit in the execution signature before resolving names.
The original signature remains the notation for unqualified literals. -/
def operations := BareCollectionSpelling.wrappedGrammar (presented e.name e.value)

open Mettapedia.GSLT.LanguageDef.SchemaSortInference
  (Schema inferTypeContext signatureSorts inferTypeContext_sorted)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (candidates)

/-- Both sides of an equation have the same sort. The notation can
then suggest types for a shared remainder. A rewrite instead supplies
independent endpoint sorts in the occurrence reader. -/
def contextualSorts (l : LanguageDef.Source) (s : Schema) (roots : List TypeExpr) :=
  if (CoreReduction.bareLabels l).isEmpty || (TypedSourceContexts.missing s).isEmpty then s.typeContext
  else (inferTypeContext l (signatureSorts []) s roots).toOption.getD s.typeContext

theorem contextualSorts_keeps {l : LanguageDef.Source} {s : Schema} {roots : List TypeExpr}
    {x : String} {a : TypeExpr} (given : FreeTypeContext.ofList s.typeContext x = some a) :
    FreeTypeContext.ofList (contextualSorts l s roots) x = some a := by
  unfold contextualSorts
  split
  · exact given
  · cases h : inferTypeContext l (signatureSorts []) s roots with
    | error => exact given
    | ok ctx => exact (inferTypeContext_sorted h).1 _ _ given

def spelling : LanguageDef.Source :=
  let written := normalizeSyntax e.operations
  let l := e.language
  {written with
    equations := written.equations.map fun q =>
      {q with typeContext := contextualSorts l (.ofEquation q) (candidates l q)}}

theorem spelling_bodies :
    e.spelling.rewrites = (normalizeSyntax e.operations).rewrites ∧
    e.spelling.equations.map TypedSourceContexts.equationBody =
      (normalizeSyntax e.operations).equations.map TypedSourceContexts.equationBody := by
  refine ⟨rfl,?_⟩
  simp only [spelling,List.map_map]
  rfl

/-- Elaboration of addresses is performed on the term that will be
executed. In particular a retained collection head contributes a port. -/
def presentation : Except String LanguageDef.Source :=
  (ContextualApplications.language e.spelling).map fun l => {l with terms := e.operations.terms}

theorem presentation_grammar {p : LanguageDef.Source} (h : e.presentation = .ok p) :
    p.terms = e.operations.terms ∧
      ContextualApplications.language e.spelling = .ok (CoreReduction.canonicalGrammar p) := by
  unfold presentation at h
  cases read : ContextualApplications.language e.spelling with
  | error msg => simp [read,Except.map] at h
  | ok l =>
    simp only [read,Except.map,Except.ok.injEq] at h
    subst p
    have kept := (ContextualApplications.preserves read).constructors
    change l.terms = e.operations.terms.map CoreReduction.canonicalGrammarRule at kept
    exact ⟨rfl,by simp only [CoreReduction.canonicalGrammar,← kept]⟩

theorem selected_constructor {p : LanguageDef.Source} (h : e.presentation = .ok p)
    {i : Nat} {op : GrammarRule} (used : (presented e.name e.value).terms[i]? = some op) :
    p.terms[i]? = some {op with collectionRepresentation := .wrapped} ∧
      e.language.terms[i]? = some (CoreReduction.canonicalGrammarRule op) := by
  have kept := (ContextualApplications.preserves e.checked).constructors
  change e.language.terms =
    (presented e.name e.value).terms.map CoreReduction.canonicalGrammarRule at kept
  simp [(e.presentation_grammar h).1,operations,BareCollectionSpelling.wrappedGrammar,used,kept]

theorem readback {p : LanguageDef.Source} (h : e.presentation = .ok p) :
    List.Forall₂ ContextualApplications.Represents e.spelling.rewrites p.rewrites ∧
    List.Forall₂ ContextualApplications.RepresentsLaw e.spelling.equations p.equations := by
  have kept := ContextualApplications.preserves (e.presentation_grammar h).2
  exact ⟨kept.rules,kept.laws⟩

theorem lengths {p : LanguageDef.Source} (h : e.presentation = .ok p) :
    p.rewrites.length = e.language.rewrites.length ∧ p.equations.length = e.language.equations.length := by
  obtain ⟨rules,laws⟩ := e.readback h
  rw [← rules.length_eq,← laws.length_eq,← e.original.rules.length_eq,← e.original.laws.length_eq]
  simp only [spelling,Assembled.written,represent,flatten,CoreReduction.unwrapLanguage,
    operations,BareCollectionSpelling.wrappedGrammar,normalizeSyntax,CollectionLiteralKinds.rekindLanguage,
    CoreReduction.explicitSubstLanguage,CoreReduction.bindNamesLanguage,CoreReduction.etaLongLanguage,
    CoreReduction.canonicalGrammar,List.length_map,and_self]

/-- Diagnostics distinguish an ill-addressed application from a failure
of the binding or typing judgment. -/
abbrev Failure := String ⊕ CoreReduction.Failure

def readWith {α : Type} (f : LanguageDef.Source → Except CoreReduction.Failure α) : Except Failure α :=
  match e.presentation with
  | .error msg => .error (.inl msg)
  | .ok p => (f p).mapError Sum.inr

theorem readWith_ok {α : Type} {f : LanguageDef.Source → Except CoreReduction.Failure α} {v : α} :
    e.readWith f = .ok v ↔ ∃ p, e.presentation = .ok p ∧ f p = .ok v := by
  unfold readWith
  cases h : e.presentation with
  | error => simp
  | ok p => cases h' : f p <;> simp [Except.mapError,h']

end ModuleGrammar.Entry

namespace ModuleGrammar

open Mettapedia.GSLT.LanguageDef (NamedPresentation)

/-- A successful reading contains both the author's declaration sites
and their resolved binding arguments. The pattern labels are retained
until projection to the core. -/
structure Resolution where
  source : Entry
  named : NamedPresentation
  accepted : source.readWith NamedPresentation.read = .ok named

namespace Resolution

abbrev core (a : Resolution) := a.named.toCore
/-- Canonical source observation. The executable declaration is a.core.language. -/
abbrev language (a : Resolution) := a.named.nameless

theorem presentation (a : Resolution) : a.core.presentation = a.language := a.named.nameless_exact

def read (e : Entry) : Except Entry.Failure Resolution :=
  match h : e.readWith NamedPresentation.read with
  | .error problem => .error problem
  | .ok named => .ok ⟨e,named,h⟩

theorem read_iff (e : Entry) (a : Resolution) :
    read e = .ok a ↔ a.source = e := by
  constructor
  · unfold read
    split <;> intro ok <;> cases ok
    rfl
  · rintro rfl
    unfold read
    split
    · rename_i h
      rw [a.accepted] at h
      contradiction
    · rename_i n h
      have same := Except.ok.inj (h.symm.trans a.accepted)
      subst n
      rfl

/-- Keeping the named reading neither loses a core nor conceals a
diagnostic from the core reader. -/
theorem read_core (e : Entry) : (read e).map core = e.readWith LanguageDef.Source.toCore := by
  have keep : (read e).map core =
      (e.readWith NamedPresentation.read).map NamedPresentation.toCore := by
    unfold read
    split <;> rename_i v check <;> (conv_rhs => rw [check]) <;> rfl
  rw [keep]
  unfold Entry.readWith
  cases h : e.presentation with
  | error msg => rfl
  | ok l =>
    change ((NamedPresentation.read l).mapError Sum.inr).map NamedPresentation.toCore =
      (LanguageDef.Source.toCore l).mapError Sum.inr
    rw [← NamedPresentation.read_toCore]
    cases NamedPresentation.read l <;> rfl

theorem refused (e : Entry) (reason : Entry.Failure) :
    read e = .error reason ↔ e.readWith LanguageDef.Source.toCore = .error reason := by
  rw [← read_core]
  cases read e <;> simp [Except.map]

def choices (e : Entry) : List Resolution := (read e).toOption.toList

theorem choices_iff (e : Entry) (a : Resolution) : a ∈ choices e ↔ a.source = e := by
  rw [← read_iff, choices]
  cases read e <;> simp [Except.toOption,eq_comm]

/-- At each original site there is exactly the row obtained by
resolving that declaration in the shared grammar. -/
theorem declarations (a : Resolution) :
    ∃ p, a.source.presentation = .ok p ∧
    List.Forall₂ (fun r s => CoreReduction.presentRewrite (CoreReduction.canonicalGrammar p) r = .ok s)
      p.rewrites a.named.language.rewrites ∧
    List.Forall₂ (fun e f => CoreReduction.presentEquation (CoreReduction.canonicalGrammar p) e = .ok f)
      p.equations a.named.language.equations := by
  obtain ⟨p,h,read⟩ := (a.source.readWith_ok).mp a.accepted
  refine ⟨p,h,?_⟩
  have found : CoreReduction.present p = .ok a.named.language := by
    unfold NamedPresentation.read at read
    split at read
    · contradiction
    · rename_i n h
      split at read
      · rw [h, ← Except.ok.inj read]
      · contradiction
  unfold CoreReduction.present at found
  cases rs : p.rewrites.mapM (CoreReduction.presentRewrite (CoreReduction.canonicalGrammar p)) with
  | error => simp only [rs,Bind.bind,Except.bind] at found; contradiction
  | ok rows =>
    cases es : p.equations.mapM (CoreReduction.presentEquation (CoreReduction.canonicalGrammar p)) with
    | error => simp only [rs,es,Bind.bind,Except.bind] at found; contradiction
    | ok laws =>
      simp only [rs,es,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at found
      rw [← found]
      exact ⟨CoreReduction.mapM_forall₂ _ rs, CoreReduction.mapM_forall₂ _ es⟩

theorem counts (a : Resolution) :
    a.language.rewrites.length = a.source.language.rewrites.length ∧
    a.language.equations.length = a.source.language.equations.length := by
  simp only [language,NamedPresentation.nameless,CoreReduction.comparison,List.length_map]
  obtain ⟨p,h,rules,laws⟩ := a.declarations
  rw [← rules.length_eq,← laws.length_eq]
  exact a.source.lengths h

end Resolution
end ModuleGrammar

end Mettapedia.GSLT.Compilation.Correctness

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Entry.contextualSorts_keeps
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Entry.spelling_bodies
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Entry.presentation_grammar
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Entry.readback
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Resolution.declarations
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Resolution.read_core
