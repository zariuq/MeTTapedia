module

public import Mettapedia.GSLT.Compilation.Correctness.Authoring

/-!
# An inferred module application and its typed declaration

A module's grammar, scopes and inferred sorts are a projection. The
checked reading uses this projection to type every occurrence of every
law and rule, then checks the declaration at the receiving signature.
In particular, reading a substitution's body does not by itself establish
the type of the argument substituted into it.

The theorem below identifies exactly what reaches the same compiler
when the declaration comes from the public module elaborator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar ModuleGrammar.Notation
open AuthoredFormation (Signature Submission Plan)

variable {e : Entry}

/-- The public module interpreter supplies the application signature.
Every argument of a formal retains its independently recorded site. -/
theorem application_signature (s : Signature e) :
    (Selection.application .inferred).signature e = .ok s ↔
      ∃ output, elaborateValue e.name e.value = .ok output ∧
        s.input = e.infer output.1 ∧ s.proposals.standalone output.2.1.relationDeclarations := by
  obtain ⟨language,origin,proposals⟩ := s
  change _ ↔ ∃ output, elaborateValue e.name e.value = .ok output ∧
    language = e.infer output.1 ∧ proposals.standalone output.2.1.relationDeclarations
  simp only [Selection.signature]
  split
  · rename_i missing
    cases h : elaborateValue e.name e.value with
    | error err => simp
    | ok output => simp [Entry.annotate,h,Except.toOption] at missing
  · rename_i a read
    cases h : elaborateValue e.name e.value with
    | error err => simp [Entry.annotate,h,Except.toOption] at read
    | ok output =>
      simp [Entry.annotate,h,Except.toOption] at read
      subst a
      simp only [Except.ok.injEq,exists_eq_left']
      constructor
      · intro same
        cases ready : TypedOccurrenceReader.read (e.infer output.1) output.2.1.relationDeclarations with
        | error msg => simp [ready,bind,Except.bind] at same
        | ok r =>
          simp only [ready,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at same
          cases same
          exact ⟨rfl,(Entry.reading_iff ⟨_,_⟩ _).mp ready⟩
      · rintro ⟨rfl,relations⟩
        have ready : TypedOccurrenceReader.read (e.infer output.1) output.2.1.relationDeclarations = .ok proposals :=
          (Entry.reading_iff ⟨_,_⟩ proposals).mpr relations
        simp [ready,bind,Except.bind,pure,Except.pure]

/-- Using the projected signature requires an actual formation choice at
each position. Among other data, these choices contain the checked sort
of every occurrence operand. -/
theorem application_offers (s : Submission e) (level : Option Nat) :
    s ∈ selections [.application .inferred] level e ↔
      (∃ output, elaborateValue e.name e.value = .ok output ∧
        s.input = e.infer output.1 ∧ s.proposals.standalone output.2.1.relationDeclarations) ∧
      ∃ p : Plan e s.proposals, AuthoredFormation.propose e s.proposals level = .ok p ∧
        s.choices = p.offers e s.proposals := by
  change _ ↔ (∃ output, elaborateValue e.name e.value = .ok output ∧
      s.signature.input = e.infer output.1 ∧
      s.signature.proposals.standalone output.2.1.relationDeclarations) ∧ _
  rw [← application_signature s.signature]
  simp only [selections,List.mem_filterMap,List.mem_singleton,exists_eq_left]
  unfold Selection.tryAt
  obtain ⟨input,origin,proposal,choices⟩ := s
  cases h : (Selection.application .inferred).signature e with
  | error msg => simp [bind,Except.bind,Except.toOption]
  | ok record =>
    obtain ⟨l,fromEntry,R⟩ := record
    simp only [AuthoredFormation.Submission.signature,Except.ok.injEq,bind,Except.bind]
    constructor
    · intro same
      cases h' : AuthoredFormation.propose e R level with
      | error msg => simp [AuthoredFormation.submit,h',bind,Except.bind,Except.toOption] at same
      | ok plan =>
        simp only [AuthoredFormation.submit,h',bind,Except.bind,pure,Except.pure,Except.toOption,
          Option.some.injEq] at same
        cases same
        exact ⟨rfl,plan,h',rfl⟩
    · rintro ⟨same,p,provided,chosen⟩
      cases same
      cases chosen
      simp [AuthoredFormation.submit,provided,bind,Except.bind,pure,Except.pure,Except.toOption]

variable (env : Engine.RelationEnv) (specification : String)
  (input : Files String) (pick : ApplicationPolicy) (level : Option Nat)

/-- The grammar and the imports select an actual module application. Its
variables and relation signature are the inputs to occurrence formation.
A program is obtained exactly for the offers constructed from this plan
and independently certified by the receiver of the declaration. -/
theorem application_compiled_iff (t : DeclaredImage) :
    Compiled env specification input pick (selections [.application .inferred] level) t ↔
      (∃ fmt, readFormat specification = some fmt ∧
        fmt.parser.entry input pick t.parse = some t.entry.source) ∧
      (∃ output, elaborateWithLogic (presentations t.entry.source.files.library)
        t.entry.source.files.main.presentation pick = .ok output ∧
        t.entry.submitted.input = t.entry.source.infer output.1 ∧
        t.entry.submitted.proposals.standalone output.2.1.relationDeclarations) ∧
      (∃ p : Plan t.entry.source t.entry.submitted.proposals,
        AuthoredFormation.propose t.entry.source t.entry.submitted.proposals level = .ok p ∧
        t.entry.submitted.choices = p.offers t.entry.source t.entry.submitted.proposals) ∧
      t.program = ScopedContexts.compile env t.entry.language := by
  rw [compiled_iff,application_offers,and_assoc]
  apply and_congr_right
  rintro ⟨fmt,_,found⟩
  have selected := ((fmt.parser.entry_iff input pick t.entry.source).mp ⟨_,found⟩).2
  rw [t.entry.source.selection_sort selected]

private theorem installed {s : Submission e} {c : AuthoredFormation.Installation e}
    (received : s.issue = .ok c) :
    c.input = s.input ∧ c.receiver.relations = s.proposals.relations := by
  rw [c.signature]
  unfold AuthoredFormation.Submission.issue AuthoredFormation.certify at received
  simp only [bind,Except.bind] at received
  split at received <;> try contradiction
  unfold AuthoredFormation.install at received
  split at received <;> try contradiction
  cases received
  exact ⟨rfl,rfl⟩

/-- Reception checks the actual relation signature and every rule and
equation ordinal. Repeated declarations occupy distinct positions. -/
theorem application_sites {t : DeclaredImage}
    (issued : Compiled env specification input pick (selections [.application .inferred] level) t) :
    ∃ output, elaborateWithLogic (presentations t.entry.source.files.library)
        t.entry.source.files.main.presentation pick = .ok output ∧
      t.entry.installation.input = t.entry.source.infer output.1 ∧
      t.entry.installation.receiver.relations = output.2.1.relationDeclarations ∧
      t.entry.submitted.choices.rules.map (·.position) = List.range t.entry.source.language.rewrites.length ∧
      t.entry.submitted.choices.laws.map (·.position) = List.range t.entry.source.language.equations.length ∧
      (∀ i, t.program.image.rules.get i =
        ScopedPremiseCorrespondence.RequestInputs.encode .schematic
          (t.entry.language.rewrites.get i)) ∧
      t.program.laws.length = t.entry.source.language.equations.length := by
  obtain ⟨_,⟨output,read,body,types⟩,⟨p,_,written⟩,_⟩ :=
    (application_compiled_iff env specification input pick level t).mp issued
  obtain ⟨used,seen⟩ := installed t.entry.received
  have sites := declared_sites _ _ _ _ _ issued
  refine ⟨output,read,used.trans body,seen.trans types.1,?_,?_,sites.1,sites.2.2⟩
  · rw [written]
    exact (p.positions ..).1
  · rw [written]
    exact (p.positions ..).2

#print axioms application_compiled_iff
#print axioms application_sites

#print axioms application_signature
#print axioms application_offers

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation
