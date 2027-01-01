module

public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementModules
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementSpelling
public import Mettapedia.GSLT.Compilation.Correctness.MovementSelections

/-!
# Reading judgments after a change of position

A selected theory supplies both an object language and a family of
statements. Publish the visible grammar, then use the same search over
the possible typed readings as for ordinary theory applications.
The result preserves statement order and multiplicity. Occurrences
are not identified merely because they have equal conclusions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed.Modules

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open LanguageDef.ModuleSource LanguageDef.Parametric
open ParametricDecode (Context)
open ModuleGrammar (Files Reader)
open ModuleGrammar.Movements (Selection Statement contents vocabulary)
open ModuleGrammar.Reader (Parse)

/-- The checker obtains the language and the sort vocabulary from
the same theory occurrence as the statements. -/
structure Presentation (name : String) (p : Page) where
  written : Value
  language : LanguageDef.Source
  signature : Context
  printed : p.scope.written = some written
  checked : ContextualApplications.language (represent name written) = .ok language
  declared : vocabulary language p.family.contents = .ok signature

def present (name : String) (p : Page) : Option (Presentation name p) :=
  match printed : p.scope.written with
  | none => none
  | some written =>
    match checked : ContextualApplications.language (represent name written) with
    | .error _ => none
    | .ok l =>
      match declared : vocabulary l p.family.contents with
      | .error _ => none
      | .ok c => some ⟨written,l,c,printed,checked,declared⟩

theorem present_recovers {s : String} {p : Page} (d : Presentation s p) :
    present s p = some d := by
  obtain ⟨w,l,c,printed,checked,declared⟩ := d
  unfold present
  split
  · rename_i failed
    rw [printed] at failed
    contradiction
  · rename_i found
    obtain rfl := Option.some.inj (printed.symm.trans found)
    split
    · rename_i failed
      rw [checked] at failed
      contradiction
    · rename_i formed
      obtain rfl := Except.ok.inj (checked.symm.trans formed)
      split
      · rename_i failed
        rw [declared] at failed
        contradiction
      · rename_i ready
        obtain rfl := Except.ok.inj (declared.symm.trans ready)
        rfl

structure Interpretation where
  page : Page
  context : Context
  formed : FamilyFormation.Admissible context.signature

variable {name : String} {page : Page}

def Presentation.choices (d : Presentation name page) : Selection Interpretation :=
  ⟨d.language,page.family,d.signature,fun c valid => ⟨page,c,valid⟩⟩

def issue (name : String) (n : Nat) (indices : List Nat) (docs : Files Atom) :
    Option Interpretation := do
  let page ← receive docs
  let view ← present name page
  view.choices.issue n indices

def Declares (docs : Files Atom) (name : String) (result : Interpretation) :=
  ∃ (page : Page) (view : Presentation name page),
    receive docs = some page ∧ view.choices.Presents result

theorem issue_iff (docs : Files Atom) (name : String) (result : Interpretation) :
    (∃ n indices, issue name n indices docs = some result) ↔ Declares docs name result := by
  constructor
  · rintro ⟨n,ids,seen⟩
    obtain ⟨p,found,rest⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨d,_,ok⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨p,d,found,d.choices.sound ok⟩
  · rintro ⟨p,d,found,ok⟩
    obtain ⟨n,indices,admitted⟩ := (d.choices.issued_iff result).mpr ok
    exact ⟨n,indices,Option.bind_eq_some_iff.mpr ⟨p,found,
      Option.bind_eq_some_iff.mpr ⟨d,present_recovers d,admitted⟩⟩⟩

theorem Declares.labels {docs : Files Atom} {result : Interpretation}
    (valid : Declares docs name result) :
    result.context.signature.rules.map (·.body.label) =
      (result.page.family.contents.flatMap contents).map Statement.name := by
  obtain ⟨p,d,_,_,_,read,rfl⟩ := valid
  exact d.choices.statement_names read

/-- All syntactic alternatives and all selections of the statement
readings. Syntax height and sort enumeration level are independent. -/
theorem text_iff (r : Reader) (input : Files String) (name : String) (result : Interpretation) :
    (∃ n indices height p,
      (p,result) ∈ r.enumerate input (issue name n indices) height) ↔
      ∃ docs, r.Parses input docs ∧ Declares docs name result := by
  simp only [r.enumerate_iff]
  constructor
  · rintro ⟨n,i,docs,parsed,ok⟩
    exact ⟨docs,parsed,(issue_iff ..).mp ⟨n,i,ok⟩⟩
  · rintro ⟨docs,parsed,ok⟩
    obtain ⟨n,i,issued⟩ := (issue_iff ..).mpr ok
    exact ⟨n,i,docs,parsed,issued⟩

#print axioms issue_iff
#print axioms Declares.labels
#print axioms text_iff

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed.Modules
