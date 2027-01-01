module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredDeclarations

/-!
# Compiling the declared binding and sort choices of a parsed language

A reader supplies finite candidate annotations for each parsed module.
Only an installation checked at every original position is a source
for the compiler. Each such source carries both its parsed entry and
the inferred declarations that are in force when executing it.

The typed comparison below follows the original positions of the
steps, their ambient contexts, and their repeated premise citations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open ModuleGrammar (Entry)
open TypedOccurrenceReader (Reading)

/-- All proposals use the same presentation and its typing environment.
No rule or equation choice is copied out of a proof. -/
structure Signature (e : Entry) where
  input : LanguageDef.Source
  origin : Input e input
  proposals : Reading input

variable {e : Entry}

def Submission.signature (s : Submission e) : Signature e :=
  ⟨s.input,s.origin,s.proposals⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.OSLF.MeTTaIL
open Syntax ReferenceStep
open Mettapedia.GSLT.Control
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationScopedValues (scope)
open ModuleGrammar ModuleGrammar.Notation
open ContextualReduction
open AuthoredFormation (Installation Submission Observed)

structure Declaration where
  source : Entry
  submitted : Submission source
  installation : Installation source
  received : submitted.issue = .ok installation

abbrev Declaration.language (d : Declaration) := d.installation.chosen.language

theorem Declaration.authored (d : Declaration) : d.source.Annotates d.installation.chosen.presentation :=
  d.installation.chosen.authored

def admit {e : Entry} (s : Submission e) : Option Declaration :=
  match checked : s.issue with
  | .error _ => none
  | .ok c => some ⟨e,s,c,checked⟩

theorem Declaration.read (d : Declaration) : admit d.submitted = some d := by
  obtain ⟨e,s,c,h⟩ := d
  change admit s = _
  unfold admit
  split
  · rename_i err
    rw [h] at err
    contradiction
  · rename_i received
    obtain rfl := Except.ok.inj (received.symm.trans h)
    rfl

abbrev Proposals := (e : Entry) → List (Submission e)

def declarations (offers : Proposals) (e : Entry) : List Declaration :=
  (offers e).filterMap admit

theorem declarations_iff (offers : Proposals) (e : Entry) (d : Declaration) :
    d ∈ declarations offers e ↔ d.source = e ∧ d.submitted ∈ offers d.source := by
  constructor
  · intro hit
    obtain ⟨s,mem,accepted⟩ := List.mem_filterMap.mp hit
    unfold admit at accepted
    split at accepted
    · contradiction
    · cases accepted
      exact ⟨rfl,mem⟩
  · rintro ⟨rfl,mem⟩
    exact List.mem_filterMap.mpr ⟨d.submitted,mem,d.read⟩

/-- A direct reading of a signature or the annotations of an actual
theory application. The same declaration checker interprets both. -/
inductive Selection where
  | source (relations : List LogicRelationDecl)
  | application (choice : Entry.Choice)

def Selection.signature (e : Entry) : Selection → Except String (AuthoredFormation.Signature e)
  | .source relations => do
    let r ← TypedOccurrenceReader.read e.language relations
    return ⟨e.language,.source,r⟩
  | .application choice => do
    match found : e.annotate choice with
    | none => throw "the application did not supply the requested sort annotations"
    | some a =>
      let r ← TypedOccurrenceReader.read a.language a.relations
      return ⟨a.language,.annotation choice a found,r⟩

def Selection.tryAt (e : Entry) (level : Option Nat) (choice : Selection) : Except String (Submission e) := do
  let s ← choice.signature e
  AuthoredFormation.submit e s.proposals s.origin level

def selections (kinds : List Selection) (level : Option Nat := none) : Proposals :=
  fun e => kinds.filterMap (fun x => (x.tryAt e level).toOption)

abbrev DeclaredImage := Image Declaration.language

variable (env : Engine.RelationEnv) (specification : String)
  (input : Files String) (pick : ApplicationPolicy) (offers : Proposals)

def Compiled (t : DeclaredImage) : Prop :=
  Produced env specification input pick Declaration.language (declarations offers) t

theorem compiled_iff (t : DeclaredImage) :
    Compiled env specification input pick offers t ↔
      (∃ fmt, readFormat specification = some fmt ∧
        fmt.parser.entry input pick t.parse = some t.entry.source) ∧
      t.entry.submitted ∈ offers t.entry.source ∧
      t.program = ScopedContexts.compile env t.entry.language := by
  rw [Compiled,produced_iff]
  constructor
  · rintro ⟨⟨fmt,e,read,parsed,included⟩,same⟩
    obtain ⟨rfl,submitted⟩ := (declarations_iff _ _ _).mp included
    exact ⟨⟨fmt,read,parsed⟩,submitted,same⟩
  · rintro ⟨⟨fmt,read,parsed⟩,submitted,same⟩
    exact ⟨⟨fmt,_,read,parsed,(declarations_iff ..).mpr ⟨rfl,submitted⟩⟩,same⟩

theorem declared_entry (d : Declaration) :
    (∃ t, Compiled env specification input pick offers t ∧ t.entry = d) ↔
      Admits specification input pick d.source ∧ d.submitted ∈ offers d.source := by
  simp only [Compiled,at_choice,declarations_iff]
  constructor
  · rintro ⟨e,valid,rfl,sent⟩
    exact ⟨valid,sent⟩
  · rintro ⟨valid,sent⟩
    exact ⟨_,valid,rfl,sent⟩

theorem declared_sites {t : DeclaredImage}
    (issued : Compiled env specification input pick offers t) :
    (∀ i, t.program.image.rules.get i =
      ScopedPremiseCorrespondence.RequestInputs.encode .schematic
        (t.entry.language.rewrites.get i)) ∧
    t.entry.language.rewrites.length = t.entry.source.language.rewrites.length ∧
    t.program.laws.length = t.entry.source.language.equations.length := by
  obtain ⟨rs,qs⟩ := produced_sites env specification input pick Declaration.language
    (declarations offers) issued
  exact ⟨rs,t.entry.installation.chosen.counts.1,qs.trans t.entry.installation.chosen.counts.2⟩

/-- Issuing the typed templates of the same resolved declarations
returns the identical executable library, down to the query table. -/
theorem direct {t : DeclaredImage}
    (issued : Compiled env specification input pick offers t)
    (a : Resolution) (origin : a.source = t.entry.source)
    (same : t.entry.language = a.language) :
    let plain := emit env (t.parse,a)
    Issued env specification input pick plain ∧
      (⟨t.entry.language,ResidualQueries.Scoped.issue (OrderedQueries.width t.entry.language)
        t.program⟩ : Σ l : LanguageDef.Source, PathsModulo.Library l.rewrites.length) =
        ⟨plain.entry.language,plain.program⟩ := by
  obtain ⟨valid,_,eq⟩ := (compiled_iff _ _ _ _ _ _).mp issued
  rw [← origin] at valid
  refine ⟨(issued_iff ..).mpr ⟨valid,rfl⟩,?_⟩
  rw [eq,ResidualQueries.Scoped.issue_eq]
  dsimp only [emit]
  rw [Mettapedia.GSLT.LanguageDef.NamedPresentation.compile_eq]
  exact congrArg (fun l : LanguageDef.Source =>
    (⟨l,ResidualQueries.Scoped.program env l⟩ : Σ l : LanguageDef.Source, PathsModulo.Library l.rewrites.length)) same

theorem declared_history (d : Declaration) (m : ScopedContexts.Reading) (select : Nat → Bool)
    (frames : FrameSet) (events : List Observation) (s : Pattern) (z : Tree) :
    (∃ t, Compiled env specification input pick offers t ∧ t.entry = d ∧
      ContextualReduction.Trace (ContextualReduction.segment m select frames t.program) events (scope s) z) ↔
      (Admits specification input pick d.source ∧ d.submitted ∈ offers d.source) ∧
      ∃ v, ContextualReduction.Trace (modulo env d.language m frames) events s v ∧ scope v = z := by
  have sources := declared_entry env specification input pick offers d
  unfold Compiled at sources ⊢
  rw [at_choice] at sources
  rw [produced_history,sources]

theorem declared_judgments (d : Declaration) (select : Nat → Bool)
    (F : SortedFrameSet Judgment) (keep : Record d.installation.receiver) (j : Judgment) (s u : Pattern) :
    (∃ t, Compiled env specification input pick offers t ∧ t.entry = d ∧
      SortedFramed F (recorded env t.program select d.source d.installation.receiver keep) j s u) ↔
      (Admits specification input pick d.source ∧ d.submitted ∈ offers d.source) ∧
      SortedFramed F (sourceDerivation env d.installation.receiver d.source keep) j s u := by
  constructor
  · rintro ⟨t,issued,rfl,observed⟩
    rw [((compiled_iff _ _ _ _ _ _).mp issued).2.2,recorded_at] at observed
    exact ⟨(declared_entry _ _ _ _ _ _).mp ⟨t,issued,rfl⟩,observed⟩
  · rintro ⟨ready,observed⟩
    obtain ⟨t,issued,rfl⟩ := (declared_entry env _ _ _ _ _).mpr ready
    refine ⟨t,issued,rfl,?_⟩
    rw [((compiled_iff _ _ _ _ _ _).mp issued).2.2,recorded_at]
    exact observed

variable (j : Judgment) (s : Pattern) (w : Witness) (u : Pattern)

/-- A finite verification stage reads the occurrence certificates
under this installation, in order, preserving their multiplicities. -/
def replayAt (d : Declaration)
    (data : List (ModuleReplay.Offer d.installation.receiver)) (level : Nat) : Bool :=
  ModuleReplay.verifySource d.installation.receiver env j.free j.ambient j.input j.output
    s w u d.source data level

/-- All parses and all finite derivations contribute at a common stage.
The sites and evidence are fixed before the stage is chosen. -/
theorem step_iff (d : Declaration) (data : List (ModuleReplay.Offer d.installation.receiver)) :
    (∃ n batch t,
      interpretAt env specification input pick Declaration.language (declarations offers) n = some batch ∧
      t ∈ batch ∧ t.entry = d ∧ replayAt env j s w u d data n) ↔
      (Admits specification input pick d.source ∧ d.submitted ∈ offers d.source) ∧
        Observed env j.free j.ambient j.input j.output s w u d.installation data := by
  constructor
  · rintro ⟨n,batch,t,compiledAt,hit,rfl,yes⟩
    exact ⟨(declared_entry _ _ _ _ _ _).mp ⟨t,⟨n,batch,compiledAt,hit⟩,rfl⟩,
      ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ yes⟩
  · rintro ⟨valid,tr,held,seen⟩
    obtain ⟨t,issued,eq⟩ := (declared_entry env _ _ _ _ _).mpr valid
    obtain ⟨i,formed⟩ := produced_eventually env specification input pick Declaration.language
      (declarations offers) issued
    obtain ⟨k,verified⟩ := ModuleReplay.verifySource_complete d.installation.receiver env
      j.free j.ambient j.input j.output s w u d.source tr held
    rw [seen] at verified
    obtain ⟨batch,legal,member⟩ := formed (max i k) (le_max_left ..)
    exact ⟨max i k,batch,t,legal,member,eq,verified _ (le_max_right ..)⟩

/-- A successful replay justifies the firing in the actual emitted
program, the public step, and the two open typing judgments. -/
theorem checked_step (t : DeclaredImage) (issued : Compiled env specification input pick offers t)
    (select : Nat → Bool) {data : List (ModuleReplay.Offer t.entry.installation.receiver)}
    {k : Nat} (accepted : replayAt env j s w u t.entry data k) :
    ScopedContexts.fires .presentation select t.program s w u ∧
      StepValid env t.entry.language s w u ∧
      ReferenceStep.checkStep env t.entry.language s w = some u ∧
      HasType t.entry.language j.free j.ambient s j.input ∧
      HasType t.entry.language j.free j.ambient u j.output := by
  rw [((compiled_iff _ _ _ _ _ _).mp issued).2.2]
  have observed : Observed env j.free j.ambient j.input j.output s w u t.entry.installation data :=
    ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ accepted
  exact ⟨(ModuleReplay.replay_raw t.entry.installation.receiver env j.free j.ambient
    j.input j.output s w u select (Bool.and_eq_true_iff.mp accepted).2).1,
    AuthoredFormation.forget _ _ _ _ _ _ _ _ observed⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.direct
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.declared_history
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.declared_judgments
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.step_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.checked_step
