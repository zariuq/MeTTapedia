module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleCatalogue
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCarriers
public import Mettapedia.GSLT.Compilation.Correctness.TypedFirings
public import Mettapedia.GSLT.Compilation.Correctness.ScopedContexts

/-!
# From a whole module forest to scoped firings

Parsing selects an occurrence at every source file. Assembly enters
the chosen theory. Typing can use either explicitly checked contexts or
the ordinary inference procedure. A typed firing then selects a checked
formation for *each* visited occurrence, including children. The
correspondence is pointwise in this list, so an ambiguity at a call
does not demand a global choice of a principal reading.

Erasing a typed proof preserves its exact schematic witness on the
annotated presentation. The stronger equation policy is a separate
untyped observation here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar

open Mettapedia.OSLF.MeTTaIL
open Syntax Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.LogicExtension (layer)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open TypedSourceContexts (ruleBody checkWithContexts)
open TypedOccurrenceReader (Reading)
open TypedFirings (visits)
open Entry (Choice Annotated)

namespace Entry

/-- Admissibility of the annotations spelled out as judgments
of the source reader. The inferred case runs the full module entry.
The supplied case imposes no successful inference precondition. -/
def Accepts (E : Entry) (policy : ApplicationPolicy) (a : Annotated) : Choice → Prop
  | .inferred => ∃ out : layer.Total,
      elaborateWithLogic (presentations E.files.library) E.files.main.presentation policy = .ok out ∧
        E.infer out.1 = a.language ∧ out.2.1.relationDeclarations = a.relations
  | .supplied declarations contexts =>
      checkWithContexts E.language declarations contexts = .ok a.language ∧ declarations = a.relations

theorem annotation_iff {E : Entry} {policy : ApplicationPolicy} (h : E.Selected policy)
    (a : Annotated) (c : Choice) : E.annotate c = some a ↔ E.Accepts policy a c := by
  obtain ⟨l,rs⟩ := a
  cases c with
  | inferred =>
    rw [Accepts,E.selection_sort h]
    cases r : elaborateValue E.name E.value <;>
      simp [annotate,r,Except.toOption]
  | supplied declarations contexts =>
    cases ok : checkWithContexts E.language declarations contexts <;>
      simp [Accepts,annotate,ok,Except.toOption]

theorem reading_iff (a : Annotated) (r : Reading a.language) :
    TypedOccurrenceReader.read a.language a.relations = .ok r ↔ r.standalone a.relations :=
  TypedOccurrenceReader.readAt_iff ..

/-- A trace names a formation for each visit. For a module those
formations also realize the constructors written at the source. -/
def retains (e : Entry) {l : LanguageDef.Source} (r : Reading l) (ids : List r.Selection) : Bool :=
  ids.all fun k => e.retainsAt l k.position.val k.annotations.collections

def Respects (e : Entry) {l : LanguageDef.Source} (r : Reading l) (ids : List r.Selection) : Prop :=
  ∀ k ∈ ids, e.RespectsAt l k.position.val k.annotations.collections

theorem retains_iff (e : Entry) {l : LanguageDef.Source} (r : Reading l) (ids : List r.Selection) :
    e.retains r ids ↔ e.Respects r ids := by
  simp only [retains,Respects,List.all_eq_true,retainsAt_iff]

end Entry

namespace Reader

variable (R : Reader) (input : Files String) (policy : ApplicationPolicy)
  (E : Entry) (env : RelationEnv)

/-- Exact reading at both choices of internal conversion. -/
theorem raw_iff (mode : ScopedContexts.Reading) (select : Nat → Bool)
    (s : Pattern) (w : Witness) (t : Pattern) :
    (∃ p, R.entry input policy p = some E ∧
      ScopedContexts.fires mode select (ScopedContexts.compile env E.language) s w t) ↔
      R.Selects input policy E ∧
        StepValid env E.language s w t (ScopedContexts.policy env E.language mode) := by
  rw [← entry_iff, ← ScopedContexts.fires_iff env E.language mode select s w t, exists_and_right]

/-- Every checked parse and every admissible formation profile can
issue a program. No proposal or uniqueness test is needed. -/
def Issues (choice : Choice) (a : Annotated) (r : Reading a.language) : Prop :=
  ∃ p, R.entry input policy p = some E ∧ E.annotate choice = some a ∧
    TypedOccurrenceReader.read a.language a.relations = .ok r

theorem issues_iff (choice : Choice) (a : Annotated) (r : Reading a.language) :
    R.Issues input policy E choice a r ↔
      R.Selects input policy E ∧ E.Accepts policy a choice ∧ r.standalone a.relations := by
  rw [Issues,exists_and_right,entry_iff,Entry.reading_iff]
  exact and_congr_right (fun h => and_congr_left fun _ => Entry.annotation_iff h.2 a choice)

variable (choice : Choice) (a : Annotated) (r : Reading a.language) (free : FreeTypeContext)
  (Γ : List TypeExpr) (u v : TypeExpr) (s : Pattern) (w : Witness) (t : Pattern)

def Typed (ids : List r.sites.Site) : Prop :=
  R.Issues input policy E choice a r ∧ E.retains r ids ∧
  TypedFirings.Fires (TypedFirings.compile env r.sites) (TypedFirings.typing a.language free)
    Γ u v s w t ids

/-- A typed trace has exactly the same ordered sites and witness,
for any selected parses of all the imported files. -/
theorem typed_iff (ids : List r.sites.Site) :
    R.Typed input policy E env choice a r free Γ u v s w t ids ↔
      R.Selects input policy E ∧ E.Accepts policy a choice ∧ r.standalone a.relations ∧
      E.Respects r ids ∧ ∃ tr : TypedOccurrences.Trace env a.language r.sites free Γ u v s w t, visits tr = ids := by
  rw [Typed,issues_iff,Entry.retains_iff E r ids,TypedFirings.exact_trace,and_assoc,and_assoc]

theorem forget (ids : List r.sites.Site)
    (run : R.Typed input policy E env choice a r free Γ u v s w t ids) (select : Nat → Bool) :
    ScopedContexts.fires .presentation select (ScopedContexts.compile env a.language) s w t ∧
      checkStep env a.language s w = some t ∧
      HasType a.language free Γ s u ∧ HasType a.language free Γ t v := by
  have source := (TypedFirings.step_iff (env := env) (sites := r.sites) (free := free)).mp ⟨ids,run.2.2⟩
  exact ⟨(ScopedContexts.fires_iff env a.language .presentation select s w t).mpr (source.valid (fun _ => rfl)),
    source.replays (fun _ => rfl),source.typed⟩

/-- The selected formation is independent of the text address. Two
selections of the same declaration execute the same instructions. -/
theorem same_instructions (i j : r.sites.Site) (same : i.position = j.position) :
    (TypedFirings.compile env r.sites).code i = (TypedFirings.compile env r.sites).code j := by
  exact congrArg (fun p => ScopedPremiseCorrespondence.RequestInputs.encode .schematic
    (a.language.rewrites.get p)) same

theorem source_occurrences (ids : List r.sites.Site)
    (run : R.Typed input policy E env choice a r free Γ u v s w t ids) :
    ∀ i ∈ ids, (E.language.rewrites.map ruleBody)[i.position.val]? =
      some (ruleBody (r.sites.rule i)) := by
  obtain ⟨_,_,accepted,_⟩ := run.1
  exact fun i _ => Entry.at_rule (Entry.ordered accepted) i.position

/-- A context may be chosen locally at each visit to a rule. The
raw, represented module is used directly. The shared signature reader
and each site's checker validate the supplied choices, independently
of every proposal procedure. -/
theorem local_iff (declared : List LogicRelationDecl) (reading : Reading E.language)
    (ids : List reading.sites.Site) :
    (∃ p, R.entry input policy p = some E ∧
        TypedOccurrenceReader.read E.language declared = .ok reading ∧
        E.retains reading ids ∧ TypedFirings.Fires (TypedFirings.compile env reading.sites)
          (TypedFirings.typing E.language free) Γ u v s w t ids) ↔
      R.Selects input policy E ∧ reading.standalone declared ∧
      E.Respects reading ids ∧ ∃ tr : TypedOccurrences.Trace env E.language reading.sites free Γ u v s w t,
        visits tr = ids := by
  rw [exists_and_right,entry_iff,Entry.reading_iff ⟨E.language,declared⟩ reading,
    Entry.retains_iff E reading ids,TypedFirings.exact_trace]

/-- Every checked assignment gives a selectable site at exactly the
original instruction. Two such sites can use different dependencies. -/
theorem site_of_check (i : Fin a.language.rewrites.length) (form : TypedOccurrenceReader.Annotations a.language)
    (args : TypedOccurrenceReader.SortChoices
      (ParametricDecode.heads r.source.families)) (code : r.code)
    (h : r.checkAs i form args = .ok code) :
    ∃ k : r.sites.Site, k.annotations = form ∧ k.supplied = args ∧ k.result = code ∧
      k.result.source = a.language.rewrites.get i ∧
      (TypedFirings.compile env r.sites).code k =
        ScopedPremiseCorrespondence.RequestInputs.encode .schematic (a.language.rewrites.get i) := by
  let k : r.Selection := ⟨i,form,args,code,h⟩
  exact ⟨k,rfl,rfl,rfl,TypedOccurrenceReader.Reading.Selection.source_eq r k,rfl⟩

/-- A converged chart captures exactly the admissible typed firings,
including the selected formations for each occurrence. Neither a
unique parse nor a complete annotation proposer is required. -/
theorem chart_iff (rounds : Nat) {es : List (Parse × Entry)}
    (done : R.entries rounds input policy = some es)
    (ids : List r.sites.Site) :
    (∃ p, (p,E) ∈ es ∧ E.annotate choice = some a ∧
        TypedOccurrenceReader.read a.language a.relations = .ok r ∧
        E.retains r ids ∧ TypedFirings.Fires (TypedFirings.compile env r.sites)
          (TypedFirings.typing a.language free) Γ u v s w t ids) ↔
      R.Selects input policy E ∧ E.Accepts policy a choice ∧ r.standalone a.relations ∧
      E.Respects r ids ∧ ∃ tr : TypedOccurrences.Trace env a.language r.sites free Γ u v s w t, visits tr = ids := by
  rw [← typed_iff, Typed, Issues, exists_and_right, exists_and_right,
    R.entries_iff rounds done, entry_iff, and_assoc, and_assoc]

/-- At the same parse, all admissible local choices remain open. -/
theorem local_chart_iff (rounds : Nat) {es : List (Parse × Entry)}
    (done : R.entries rounds input policy = some es)
    (declared : List LogicRelationDecl) (reading : Reading E.language)
    (ids : List reading.sites.Site) :
    (∃ p, (p,E) ∈ es ∧ TypedOccurrenceReader.read E.language declared = .ok reading ∧
        E.retains reading ids ∧ TypedFirings.Fires (TypedFirings.compile env reading.sites)
          (TypedFirings.typing E.language free) Γ u v s w t ids) ↔
      R.Selects input policy E ∧ reading.standalone declared ∧
      E.Respects reading ids ∧ ∃ tr : TypedOccurrences.Trace env E.language reading.sites free Γ u v s w t,
        visits tr = ids := by
  rw [← local_iff]
  exact exists_congr fun p => and_congr_left fun _ => R.entry_mem rounds done p E

end Reader

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
