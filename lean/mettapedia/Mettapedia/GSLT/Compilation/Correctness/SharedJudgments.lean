module

public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardSource

/-!
# Collection judgments and indexed families in one dependent signature

Resolve each application once. Collection-bearing predicates and
dependent-indexed predicates compile together into a single
`DependentJudgments.Language` using the reserved collection profiles
(`HashBag`, `HashSet`, `Vec` and their `collNil`/`collCons` constructors)
inside `ParameterizedPiSigmaId`'s `Tower.rules`.

Every authored inference stays at its original source position in that
single language, without splitting into separate collection and indexed
components.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open JudgmentTelescopes (Rule inferences)
open ParametricAssembly (Source)
open LbnfDecode (Decode)
open DependentJudgments (Language Inference)
open DependentJudgments.Guards (known known_at selected selected_at)

abbrev clauses (x : JointDeclarations.Result) := inferences x.sections

/-- The selected applications and their ordinary operations are shared
by static judgments and by inferences with computed premises. -/
structure Selection (files : Files Atom) where
  source : Source Atom
  parsed : ParametricAssembly.decompose files.main = .ok source
  layout : ParametricAssembly.Entry Atom
  plan : ParametricAssembly.plan source = .ok layout
  resolved : JointDeclarations.Result
  sharedNames : JointDeclarations.prepare files.library source layout = .ok resolved
  docs : Files Document
  projected : DependentJudgments.Guards.documents files.library source resolved.actions = .ok docs
  entry : ModuleGrammar.Entry
  host : ModuleGrammar.Entry.choose docs .nominal = some entry

structure Reading (files : Files Atom) extends Selection files where
  language : Language
  typed : DependentJudgments.Shared.compile layout.target resolved = .ok language

def select (files : Files Atom) : Decode (Selection files) := do
  let ⟨src,parsed⟩ ← known (ParametricAssembly.decompose files.main)
  let ⟨e,plan⟩ ← known (ParametricAssembly.plan src)
  let ⟨linked,shared⟩ ← known (JointDeclarations.prepare files.library src e)
  let ⟨docs,projected⟩ ← known (DependentJudgments.Guards.documents files.library src linked.actions)
  let ⟨entry,host⟩ ← selected (ModuleGrammar.Entry.choose docs .nominal)
    "invalid joint application of object declarations"
  return ⟨src,parsed,e,plan,linked,shared,docs,projected,entry,host⟩

theorem Selection.found {files : Files Atom} (s : Selection files) : select files = .ok s := by
  simp only [select,known_at s.parsed,known_at s.plan,known_at s.sharedNames,known_at s.projected,
    selected_at s.host,bind,Except.bind]
  rfl

def read (files : Files Atom) : Decode (Reading files) := do
  let s ← select files
  let ⟨language,typed⟩ ← known (DependentJudgments.Shared.compile s.layout.target s.resolved)
  return ⟨s,language,typed⟩

namespace Reading

variable {files : Files Atom} (r : Reading files)

abbrev rules := clauses r.resolved

theorem found : read files = .ok r := by
  simp only [read,r.toSelection.found,bind,Except.bind,known_at r.typed]
  rfl

theorem names : r.language.instructions.map Inference.label = r.rules.map Rule.name :=
  DependentJudgments.Shared.order r.typed

theorem count : r.language.instructions.length = r.rules.length := by
  have eq := congrArg List.length r.names
  simpa only [List.length_map] using eq

theorem site {k : Nat} {t : Rule} (seen : r.rules[k]? = some t) :
    ∃ rule, r.language.instructions[k]? = some rule ∧ rule.label = t.name := by
  have eq := congrArg (fun xs => xs[k]?) r.names
  rw [List.getElem?_map,List.getElem?_map,seen,Option.map_some] at eq
  exact Option.map_eq_some_iff.mp eq

end Reading

#print axioms Selection.found
#print axioms Reading.found
#print axioms Reading.names
#print axioms Reading.count
#print axioms Reading.site

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments
