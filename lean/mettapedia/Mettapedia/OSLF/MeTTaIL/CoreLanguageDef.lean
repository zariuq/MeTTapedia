module

public import Mettapedia.OSLF.MeTTaIL.CoreConditions
public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryExecution

/-!
# The core of an authored language

The checked form uses de Bruijn indices, canonical collection representations
and admitted binding declarations. Lexical resolution fixes the dependency
arguments before remaining name tests become ordered input-only queries.

Keep the value returned by `LanguageDef.Source.toCore` for execution. Its `language`
projection gives the guard-free declarations in the shared grammar. Its namespace distinguishes generated
tests from authored relations. Use `c.reductsUsing env` for contextual
execution. The scoped compiler and conditional-law reader provide
`c.compile env` and `c.library env`. Use `c.presentation` to recover the
canonical source for a source-level judgment or a new round of authoring.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CoreReduction

open Syntax

/-- Canonical binding and collection form, checked before issuing a
core. The ordered-query pass preserves this predicate. -/
def isResolved (language : LanguageDef.Source) : Bool :=
  language.validate.isEmpty && language.rewrites.all (coreRule language) &&
    language.equations.all (coreEquation language)

/-- Exactly the canonical fragment representable by the executable
conditions. Source guards must be resolved or lowered before this check. -/
def isCore (language : LanguageDef.Source) : Bool :=
  isResolved language && OrderedQueries.noPrimitive language

theorem resolved_of_core {l : LanguageDef.Source} (ok : isCore l) : isResolved l :=
  (Bool.and_eq_true_iff.mp ok).1

def reduceRewrite (grammar : LanguageDef.Source) (r : RewriteRule) : Except Failure RewriteRule :=
  (presentRewrite grammar r).map RewriteRule.eraseBinderMetadata

def reduceEquation (grammar : LanguageDef.Source) (e : Equation) : Except Failure Equation :=
  (presentEquation grammar e).map compareEquation

/-- Canonicalize the authored presentation. This is the intermediate
input of `LanguageDef.Source.toCore`, before its namespace and tests are issued. -/
def reduce (authored : LanguageDef.Source) : Except Failure LanguageDef.Source :=
  (present authored).map comparison

end Mettapedia.OSLF.MeTTaIL.CoreReduction

namespace Mettapedia.OSLF.MeTTaIL

open Syntax

namespace OrderedQueries

open CoreReduction

theorem core_language (k : Nat) {l : LanguageDef.Source} (ok : isResolved l) : isResolved (language k l) := by
  simp only [isResolved,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at ok ⊢
  refine ⟨⟨valid k ok.1.1,?_⟩,?_⟩
  · intro r member
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp member
    exact core_rule k (ok.1.2 x hit)
  · intro e member
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp member
    exact core_rule k (r := ⟨x.name,x.typeContext,x.premises,x.left,x.right,x.bindings⟩) (ok.2 x hit)

end OrderedQueries

/-- The runtime fields have no dependency on the authored premise
type. The issuance certificate keeps the grammar, condition order and
namespace tied to one checked parse. -/
structure CoreLanguageDef where
  name : String
  types : List TypeDecl
  terms : List GrammarRule
  equations : List OrderedQueries.Clause
  rewrites : List OrderedQueries.Clause
  namespaceWidth : Nat
  issued : ∃ source : LanguageDef.Source, CoreReduction.isResolved source = true ∧
    namespaceWidth = OrderedQueries.width source ∧
    name = source.name ∧ types = source.types ∧ terms = source.terms ∧
    equations = source.equations.map (OrderedQueries.Clause.ofLaw namespaceWidth) ∧
    rewrites = source.rewrites.map (OrderedQueries.Clause.ofRule namespaceWidth)

namespace CoreLanguageDef

open OrderedQueries (Clause Condition)

/-- Issue an executable core after the declaration and binding checks. -/
def ofResolved (source : LanguageDef.Source) (checked : CoreReduction.isResolved source = true) : CoreLanguageDef :=
  let k := OrderedQueries.width source
  ⟨source.name,source.types,source.terms,
    source.equations.map (Clause.ofLaw k),source.rewrites.map (Clause.ofRule k),
    k,source,checked,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- View the intrinsic clauses in the existing five-field grammar. -/
def language (c : CoreLanguageDef) : LanguageDef.Source :=
  LanguageDef.Source.ofRows c.name c.types c.terms
    (c.equations.map Clause.equation) (c.rewrites.map Clause.rewrite)

theorem language_ofResolved (source : LanguageDef.Source) (ok : CoreReduction.isResolved source) :
    (ofResolved source ok).language =
      OrderedQueries.language (OrderedQueries.width source) source := by
  simp only [language,ofResolved,List.map_map,Function.comp_def,Clause.project_rule,Clause.project_law]
  rfl

/-- The resolved presentation, for source observations and binding layout. -/
def presentation (c : CoreLanguageDef) : LanguageDef.Source :=
  OrderedQueries.presentation c.namespaceWidth c.language

@[simp] theorem presentation_ofResolved (source : LanguageDef.Source) (ok : CoreReduction.isResolved source) :
    (ofResolved source ok).presentation = source := by
  rw [presentation,language_ofResolved]
  exact OrderedQueries.readback source

theorem induction {motive : CoreLanguageDef → Prop} (c : CoreLanguageDef)
    (step : ∀ (l : LanguageDef.Source) (checked : CoreReduction.isResolved l), motive (ofResolved l checked)) :
    motive c := by
  obtain ⟨_,_,_,_,_,_,source,checked,rfl,rfl,rfl,rfl,rfl,rfl⟩ := c
  exact step source checked

/-- Inspect an issued query by occurrence, retaining coincident rules
and duplicated premises. The depth counts enclosing member quantifiers. -/
def rewriteQuery? (c : CoreLanguageDef) (row slot depth : Nat) : Option OrderedQueries.Call :=
  c.rewrites[row]?.bind fun r => r.queryAt? c.namespaceWidth slot depth

def equationQuery? (c : CoreLanguageDef) (row slot depth : Nat) : Option OrderedQueries.Call :=
  c.equations[row]?.bind fun e => e.queryAt? c.namespaceWidth slot depth

theorem rewriteQuery_exact (c : CoreLanguageDef) (row slot depth : Nat) :
    c.rewriteQuery? row slot depth =
      c.presentation.rewrites[row]?.bind (fun r => OrderedQueries.sourceQuery? r.premises slot depth) := by
  induction c using CoreLanguageDef.induction with
  | step source checked =>
    rw [presentation_ofResolved]
    simp only [rewriteQuery?, ofResolved, List.getElem?_map]
    cases found : source.rewrites[row]? with
    | none => rfl
    | some r =>
      exact OrderedQueries.issued_lookup (ps := r.premises) (width := OrderedQueries.width source)
        slot depth (fun p hp => OrderedQueries.separated
          (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,List.mem_of_getElem? found,hp⟩)))

theorem equationQuery_exact (c : CoreLanguageDef) (row slot depth : Nat) :
    c.equationQuery? row slot depth =
      c.presentation.equations[row]?.bind (fun e => OrderedQueries.sourceQuery? e.premises slot depth) := by
  induction c using CoreLanguageDef.induction with
  | step source checked =>
    rw [presentation_ofResolved]
    simp only [equationQuery?, ofResolved, List.getElem?_map]
    cases found : source.equations[row]? with
    | none => rfl
    | some e =>
      exact OrderedQueries.issued_lookup (ps := e.premises) (width := OrderedQueries.width source)
        slot depth (fun p hp => OrderedQueries.separated
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? found,hp⟩)))

theorem emitted (c : CoreLanguageDef) :
    c.language = OrderedQueries.language c.namespaceWidth c.presentation := by
  induction c using CoreLanguageDef.induction with
  | step source checked =>
    rw [presentation_ofResolved,language_ofResolved]
    rfl

theorem noPrimitive (c : CoreLanguageDef) : OrderedQueries.noPrimitive c.language = true := by
  simp [OrderedQueries.noPrimitive,language,LanguageDef.Source.ofRows,Clause.rewrite,Clause.equation,
    Condition.guard_free]

theorem core (c : CoreLanguageDef) : CoreReduction.isCore c.language = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_, c.noPrimitive⟩
  induction c using CoreLanguageDef.induction with
  | step l h =>
    rw [language_ofResolved]
    exact OrderedQueries.core_language _ h

/-- There are no additional syntactic restrictions on projected
declarations. An authored relation that looks private remains public
when we issue this projection as a new presentation. -/
theorem representable (l : LanguageDef.Source) :
    (∃ c : CoreLanguageDef, c.language = l) ↔ CoreReduction.isCore l := by
  constructor
  · rintro ⟨c,rfl⟩
    exact c.core
  · intro ok
    obtain ⟨resolved,clean⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨ofResolved l resolved,
      (language_ofResolved l resolved).trans (OrderedQueries.already_lowered clean _)⟩

theorem checked (c : CoreLanguageDef) : CoreReduction.isResolved c.presentation = true := by
  induction c using CoreLanguageDef.induction with
  | step l h => simpa only [presentation_ofResolved] using h

@[simp] theorem reissue (c : CoreLanguageDef) : ofResolved c.presentation c.checked = c := by
  induction c using CoreLanguageDef.induction with
  | step l h => simp only [presentation_ofResolved]

theorem presentation_injective : Function.Injective presentation := by
  intro a b same
  calc a = ofResolved a.presentation a.checked := a.reissue.symm
       _ = ofResolved b.presentation b.checked := by congr 1
       _ = b := b.reissue

theorem equality (a b : CoreLanguageDef) :
    a = b ↔ a.language = b.language ∧ a.namespaceWidth = b.namespaceWidth := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨same,span⟩
    apply presentation_injective
    rw [presentation,same,span]
    rfl

open Mettapedia.GSLT.Compilation.Correctness.ResidualQueries (base rewrite_exact)

/-- Contextual execution always includes the private input-only provider. -/
def reductsUsing (c : CoreLanguageDef) (env : Engine.RelationEnv) :=
  ContextualStep.rewriteAt (base c.namespaceWidth env) c.language

theorem reducts_exact (c : CoreLanguageDef) (env : Engine.RelationEnv) (fuel : Nat) (s : Pattern) :
    c.reductsUsing env fuel s = ContextualStep.reductsUsing env c.presentation fuel s := by
  induction c using CoreLanguageDef.induction with
  | step source checked =>
    rw [presentation_ofResolved,reductsUsing,language_ofResolved]
    exact congrFun (rewrite_exact env source fuel) s

end CoreLanguageDef

/-- Resolution and ordered-query compilation form one checked read.
Incorrect source rows are rejected before a query can be mistaken
for a producer of a right-hand variable. -/
def Syntax.LanguageDef.Source.toCore (language : Syntax.LanguageDef.Source) : Except CoreReduction.Failure CoreLanguageDef := do
  let reduced ← CoreReduction.reduce language
  if checked : CoreReduction.isResolved reduced = true then
    return CoreLanguageDef.ofResolved reduced checked
  else
    throw (.notCore language.name)

#print axioms CoreLanguageDef.reducts_exact
#print axioms CoreLanguageDef.noPrimitive
#print axioms CoreLanguageDef.representable
#print axioms CoreLanguageDef.equality
#print axioms CoreLanguageDef.core
#print axioms CoreLanguageDef.language_ofResolved
#print axioms CoreLanguageDef.reissue
#print axioms CoreLanguageDef.presentation_injective

end Mettapedia.OSLF.MeTTaIL
