module

public import Mettapedia.GSLT.Compilation.Correctness.EntryPresentation
public import Mettapedia.GSLT.Compilation.Correctness.NamedRuleExecution

/-!
# Compiling the presentation supplied by the source reader

Each successful parse supplies the named grammar, including the written
binding groups. Nominal resolution determines the core and its ordered
declarations. Observing the author's rule applications and observing
the compiled firings give the same witness classes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Control
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationScopedValues (scope)
open ModuleGrammar ModuleGrammar.Notation
open ContextualReduction

abbrev Translation := Image Resolution.language

variable (env : Engine.RelationEnv) (specification : String)
  (input : Files String) (pick : ApplicationPolicy)

def emit (choice : Reader.Parse × Resolution) : Translation :=
  present env Resolution.language choice.1 choice.2

/-- Invalid grammar fails before search. An empty batch means that no
parse at this height has yet yielded a checked presentation. -/
def compileAt (height : Nat) : Option (List Translation) :=
  interpretAt env specification input pick Resolution.language Resolution.choices height

def Issued (t : Translation) : Prop :=
  Produced env specification input pick Resolution.language Resolution.choices t

theorem issued_iff (t : Translation) :
    Issued env specification input pick t ↔
      (∃ fmt, readFormat specification = some fmt ∧ fmt.parser.entry input pick t.parse = some t.entry.source) ∧
        t.program = ScopedContexts.compile env t.entry.language := by
  rw [Issued,produced_iff]
  simp [Resolution.choices_iff]

/-- No assumption about a supplied elaboration is needed. The grammar
and the selected file produce the indicated core exactly when it occurs
in a compilation batch. -/
theorem issued_from_presentation (p : Reader.Parse) (e : Entry) (c : CoreLanguageDef) :
    (∃ t, Issued env specification input pick t ∧ t.parse = p ∧
        t.entry.source = e ∧ t.entry.core = c) ↔
      (∃ fmt, readFormat specification = some fmt ∧ fmt.parser.entry input pick p = some e) ∧
        e.readWith LanguageDef.toCore = .ok c := by
  rw [← Resolution.read_core]
  constructor
  · rintro ⟨t,h,rfl,rfl,rfl⟩
    exact ⟨((issued_iff _ _ _ _ _).mp h).1,by
      rw [(Resolution.read_iff _ t.entry).mpr rfl]
      rfl⟩
  · rintro ⟨parsed,found⟩
    cases checked : Resolution.read e with
    | error => rw [checked] at found; contradiction
    | ok a =>
      rw [checked] at found
      obtain rfl := (Resolution.read_iff _ _).mp checked
      exact ⟨emit env (p,a), (issued_iff ..).mpr ⟨parsed,rfl⟩,rfl,rfl,Except.ok.inj found⟩

theorem persists {t : Translation} (issued : Issued env specification input pick t) :
    ∃ k, ∀ n ≥ k, ∃ batch, compileAt env specification input pick n = some batch ∧ t ∈ batch :=
  produced_eventually env specification input pick Resolution.language Resolution.choices issued

theorem sites {t : Translation} (issued : Issued env specification input pick t) :
    (∀ i, t.program.image.rules.get i =
      ScopedPremiseCorrespondence.RequestInputs.encode .schematic (t.entry.language.rewrites.get i)) ∧
    t.program.laws.length = t.entry.language.equations.length :=
  produced_sites env specification input pick Resolution.language Resolution.choices issued

/-- The order is that of the source declarations, including two distinct
occurrences of the same rule. A resolved site does not expand into a
family of rules for different choices of a match. -/
theorem source_sites {t : Translation} (issued : Issued env specification input pick t) :
    t.entry.language.rewrites.length = t.entry.source.language.rewrites.length ∧
    t.program.laws.length = t.entry.source.language.equations.length :=
  ⟨t.entry.counts.1, (sites _ _ _ _ issued).2.trans t.entry.counts.2⟩

theorem issued_entry (e : Resolution) :
    (∃ t, Issued env specification input pick t ∧ t.entry = e) ↔
      Admits specification input pick e.source := by
  simpa only [Issued,Resolution.choices_iff,exists_eq_right'] using
    at_choice env specification input pick Resolution.language Resolution.choices e

/-- A fixed parse is checked and compiled with all its binding sites.
The fresh names, occurrence choices and ordered child proofs of each
firing are observable up to binder display, in both directions. -/
theorem firings (service : BinderProjection.Independent env)
    (e : Resolution) (select : Nat → Bool) (s : Pattern)
    (out : ReferenceStep.Witness × Pattern) :
    (∃ t, Issued env specification input pick t ∧ t.entry = e ∧
      out ∈ BinderProjection.observations
        (ScopedContexts.fires .presentation select t.program s.eraseBinderMetadata)) ↔
      Admits specification input pick e.source ∧
        out ∈ BinderProjection.observations
          (fun w z => ReferenceStep.StepValid env e.named.language s w z) := by
  rw [BinderProjection.compiled service e.named select s]
  constructor
  · rintro ⟨t,h,rfl,observed⟩
    rw [((issued_iff _ _ _ _ _).mp h).2] at observed
    exact ⟨(issued_entry _ _ _ _ _).mp ⟨t,h,rfl⟩,observed⟩
  · rintro ⟨admitted,observed⟩
    obtain ⟨t,h,rfl⟩ := (issued_entry env _ _ _ _).mpr admitted
    refine ⟨t,h,rfl,?_⟩
    rw [((issued_iff _ _ _ _ _).mp h).2]
    exact observed

/-- File-level firing criterion. Neither the parser, the resolver nor
the rule matcher is supplied with a successful choice as a hypothesis. -/
theorem authored_firing (service : BinderProjection.Independent env)
    (e : Entry) (select : Nat → Bool) (s : Pattern) (out : ReferenceStep.Witness × Pattern) :
    (∃ t, Issued env specification input pick t ∧ t.entry.source = e ∧
      out ∈ BinderProjection.observations
        (ScopedContexts.fires .presentation select t.program s.eraseBinderMetadata)) ↔
      Admits specification input pick e ∧
      ∃ named, e.readWith Mettapedia.GSLT.LanguageDef.NamedPresentation.read = .ok named ∧
        out ∈ BinderProjection.observations
          (fun w z => ReferenceStep.StepValid env named.language s w z) := by
  constructor
  · rintro ⟨t,h,rfl,run⟩
    obtain ⟨parsed,step⟩ := (firings _ _ _ _ service t.entry select s out).mp ⟨t,h,rfl,run⟩
    exact ⟨parsed,t.entry.named,t.entry.accepted,step⟩
  · rintro ⟨parsed,named,read,step⟩
    obtain ⟨t,h,chosen,run⟩ :=
      (firings _ _ _ _ service ⟨e,named,read⟩ select s out).mpr ⟨parsed,step⟩
    exact ⟨t,h,congrArg Resolution.source chosen,run⟩

/-- Every context and ordered event history is retained, modulo the
least declared conversion. The output tree can be arbitrary. -/
theorem history (e : Resolution) (m : ScopedContexts.Reading) (select : Nat → Bool)
    (frames : FrameSet) (events : List Observation) (s : Pattern) (z : Tree) :
    (∃ t, Issued env specification input pick t ∧ t.entry = e ∧
      ContextualReduction.Trace (ContextualReduction.segment m select frames t.program) events (scope s) z) ↔
      Admits specification input pick e.source ∧
        ∃ v, ContextualReduction.Trace (modulo env e.language m frames) events s v ∧ scope v = z := by
  simpa only [Issued,Resolution.choices_iff,exists_eq_right'] using
    produced_history env specification input pick Resolution.language Resolution.choices e m select frames events s z

theorem recorded_eq (t : Translation) (issued : Issued env specification input pick t)
    (select : Nat → Bool) (e : Resolution) (eq : t.entry = e)
    (r : TypedOccurrenceReader.Reading e.language) (keep : Record r) :
    recorded env t.program select e.source r keep = sourceDerivation env r e.source keep := by
  subst e
  rw [((issued_iff _ _ _ _ _).mp issued).2]
  exact recorded_at env select t.entry.source r keep

/-- Raw and typed executions share the same grammar, applications,
rule occurrences and output program. The typed observation additionally
fixes the two endpoint sorts and the ambient telescope at every focus. -/
theorem judgments (e : Resolution) (select : Nat → Bool) (declared : List LogicRelationDecl)
    (r : TypedOccurrenceReader.Reading e.language)
    (F : SortedFrameSet Judgment) (keep : Record r) (j : Judgment) (s u : Pattern) :
    (∃ t, Issued env specification input pick t ∧ t.entry = e ∧
      TypedOccurrenceReader.read e.language declared = .ok r ∧
      SortedFramed F (recorded env t.program select e.source r keep) j s u) ↔
      Admits specification input pick e.source ∧ r.standalone declared ∧
        SortedFramed F (sourceDerivation env r e.source keep) j s u := by
  have read := Entry.reading_iff ⟨e.language,declared⟩ r
  constructor
  · rintro ⟨t,h,same,typed',run⟩
    rw [recorded_eq _ _ _ _ _ h _ _ same] at run
    exact ⟨(issued_entry _ _ _ _ _).mp ⟨t,h,same⟩,read.mp typed',run⟩
  · rintro ⟨valid,rel,run⟩
    obtain ⟨t,h,same⟩ := (issued_entry env _ _ _ _).mpr valid
    refine ⟨t,h,same,read.mpr rel,?_⟩
    rw [recorded_eq _ _ _ _ _ h _ _ same]
    exact run

#print axioms issued_from_presentation
#print axioms authored_firing
#print axioms firings
#print axioms source_sites
#print axioms history
#print axioms judgments
#print axioms sites
#print axioms persists

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation
