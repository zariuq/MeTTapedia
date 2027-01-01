module

public import Mettapedia.GSLT.Compilation.Correctness.EntryPresentation
public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader

/-!
# Collection notation at a declared result sort

A declaration retains the operations available when it was written.
Their origins survive joins and replacements. At each use the expected
sort selects among the available readings. An explicitly wrapped
operation never competes for the literal. The indexed constructor and
all of its algebraic laws remain in the execution signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource

namespace CollectionViews

def uniqueAt (gs : List GrammarRule) (r : GrammarRule) :=
  (kind r).any fun k => !gs.any fun q =>
    q.label != r.label && q.category == r.category && kind q == some k

theorem uniqueAt_iff (gs : List GrammarRule) (r : GrammarRule) :
    uniqueAt gs r ↔ ∃ k, kind r = some k ∧
      ∀ q ∈ gs, q.category = r.category → kind q = some k → q.label = r.label := by
  cases mark : kind r with
  | none => simp [uniqueAt,mark]
  | some k =>
    simp [uniqueAt,mark]
    grind

/-- Resolve names after replacement using the introduction origin.
A shared operation can occur in many scopes. -/
def labelsFor (value : Value) (owners : List Origin) : List String :=
  if owners.isEmpty then [] else
    value.entries.filterMap fun item => do
      let .term op := item.body | none
      if owners.contains item.origin then some op.label else none

def retained (value : Value) : List String :=
  labelsFor value (value.literalScopes.flatMap Prod.snd).eraseDups

theorem labelsFor_iff (value : Value) (owners : List Origin) (x : String) :
    x ∈ labelsFor value owners ↔
      ∃ i ∈ value.entries, i.origin ∈ owners ∧ ∃ op, i.body = .term op ∧ op.label = x := by
  cases owners with
  | nil => simp [labelsFor]
  | cons head more =>
    simp only [labelsFor, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
    refine exists_congr fun item => and_congr_right fun _ => ?_
    cases item.body <;> simp

def literalLabels (name : String) (value : Value) :=
  let all := (presentationGrammar name value).terms
  retained value ++ (value.declaredBare ++ (all.filter (uniqueAt all)).map (·.label))

theorem eligible (name : String) (value : Value) (x : String) :
    x ∈ literalLabels name value ↔ x ∈ retained value ∨ x ∈ value.declaredBare ∨
      ∃ r ∈ (presentationGrammar name value).terms,
        r.label = x ∧ uniqueAt (presentationGrammar name value).terms r := by
  simp only [literalLabels,List.mem_append,List.mem_map,List.mem_filter]
  apply or_congr Iff.rfl
  exact or_congr Iff.rfl (exists_congr fun _ =>
    ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩,fun ⟨a,c,b⟩ => ⟨⟨a,b⟩,c⟩⟩)

def display (xs : List String) (r : GrammarRule) : GrammarRule :=
  {r with collectionRepresentation := if xs.contains r.label then .bare else .wrapped}

theorem display_iff {xs : List String} {r : GrammarRule} {k} :
    kind (display xs r) = some k ↔
      r.label ∈ xs ∧ collectionParameterKind r = some k := by
  unfold display
  split
  · rename_i h
    exact ⟨fun hk => ⟨List.contains_iff_mem.mp h,hk⟩,fun h => h.2⟩
  · rename_i h
    simp [kind,GrammarRule.bareParams,show r.label ∉ xs from fun a => h (List.contains_iff_mem.mpr a)]

end CollectionViews

namespace ModuleGrammar.Entry

open CollectionViews
variable (e : Entry)

/-- Keep rewrite ordinals. Algebra extraction can consume equations,
so identify the surviving laws by their instance-qualified names. -/
def literalScopes : TypedOccurrenceReader.LiteralScopes :=
  let v := e.value
  let labels := fun origin => labelsFor v ((v.literalScopes.lookup origin).getD [])
  let rewrites := v.entries.filterMap fun item =>
    match item.body with
    | .rewrite _ => some (labels item.origin)
    | _ => none
  let laws := v.entries.filterMap fun item =>
    match item.body with
    | .equation q => some (q.name, item.origin)
    | _ => none
  let equations := e.language.equations.map fun q =>
    ((laws.lookup q.name).map labels).getD []
  { rewrites := rewrites.toArray, equations := equations.toArray, marked := v.declaredBare }

def literals : LanguageDef.Source :=
  {e.language with terms := e.language.terms.map (display (literalLabels e.name e.value))}

/-- Resolving every operation as an application gives exactly the
same grammar for both spelling conventions. -/
theorem wrapped :
    BareCollectionSpelling.wrappedGrammar e.literals =
      BareCollectionSpelling.wrappedGrammar e.language := by
  simp only [BareCollectionSpelling.wrappedGrammar,literals,List.map_map]
  rfl

theorem execution {p : LanguageDef.Source} (chosen : e.presentation = .ok p) :
    (CoreReduction.canonicalGrammar p).terms =
      (BareCollectionSpelling.wrappedGrammar e.literals).terms := by
  have kept := (ContextualApplications.preserves e.checked).constructors
  change e.language.terms =
    (presented e.name e.value).terms.map CoreReduction.canonicalGrammarRule at kept
  rw [e.wrapped]
  simp only [CoreReduction.canonicalGrammar,(e.presentation_grammar chosen).1,operations,
    BareCollectionSpelling.wrappedGrammar,kept,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,CoreReduction.canonicalGrammarRule]
  split <;> rfl

theorem literals_at {i : Nat} {r : GrammarRule} (source : e.language.terms[i]? = some r) :
    e.literals.terms[i]? = some (display (literalLabels e.name e.value) r) := by
  rw [literals,List.getElem?_map,source]; rfl

theorem offered (i : Fin e.literals.terms.length) (k : CollType) :
    some i ∈ candidates e.literals k ↔
    ∃ r, e.language.terms[i.val]? = some r ∧ r.label ∈ literalLabels e.name e.value ∧
      collectionParameterKind r = some k := by
  have found := List.getElem?_eq_getElem i.isLt
  have short : i.val < e.language.terms.length := by simpa [literals] using i.isLt
  rw [candidates_iff, List.getElem?_eq_getElem short]
  have atSlot := Option.some.inj (found.symm.trans (e.literals_at (List.getElem?_eq_getElem short)))
  rw [List.get_eq_getElem,atSlot,display_iff]
  simp

#print axioms labelsFor_iff
#print axioms wrapped
#print axioms execution
#print axioms offered
#print axioms uniqueAt_iff

end ModuleGrammar.Entry

end Mettapedia.GSLT.Compilation.Correctness
