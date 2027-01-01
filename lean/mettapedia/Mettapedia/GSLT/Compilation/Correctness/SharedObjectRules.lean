module

public import Mettapedia.GSLT.Compilation.Correctness.DependentGrammar
public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgmentSupply
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormationSites

/-!
# Reading the object rules of a dependent signature

The selected entry supplies the notation, occurrence addresses and
equations. Its resolved dependent registry supplies the grammatical
categories used in parsing each application. The same telescope that
names the fields also checks the actual values in a judgment.

A formation is chosen independently at each visit of a rule. The choice
resolves all collection heads before the binding declaration is read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open DependentJudgments

variable {files : Files Atom} (r : Reading files)

def guardFields (name : String) : Decode LogicRelationDecl := do
  if name = "eq" then throw "eq is an intrinsic relation"
  let some j := r.language.judgments.find? (·.header.name == name)
    | throw s!"unknown judgment {name}"
  let some ts := Objects.parameters r.language.entry j.telescope
    | throw s!"{name} has no uniform argument categories"
  return ⟨name,ts⟩

def guards : Decode (List LogicRelationDecl) :=
  let written := r.entry.spelling
  let ns := written.rewrites.flatMap (fun x => x.premises.flatMap Guards.asked) ++
    written.equations.flatMap (fun x => x.premises.flatMap Guards.asked)
  ns.eraseDups.mapM r.guardFields

def objectGrammar : Decode LanguageDef.Source := do
  let syntaxRows ← r.entry.presentation
  Objects.complete r.language.entry syntaxRows

/-- All of the declarations are read from this particular application.
The grammar supplies addresses and the category of each operand. -/
structure ObjectProgram where
  grammar : LanguageDef.Source
  fromFile : r.objectGrammar = .ok grammar
  reading : TypedOccurrenceReader.Reading (CoreReduction.canonicalGrammar grammar)
  linked : r.guards = .ok reading.relations
  scope_eq : reading.scopes = some r.entry.literalScopes

def objects : Decode r.ObjectProgram := do
  let ⟨g,found⟩ ← Guards.known r.objectGrammar
  let ⟨rel,declared⟩ ← Guards.known r.guards
  let ⟨p,h⟩ ← Guards.known (TypedOccurrenceReader.readAt (CoreReduction.canonicalGrammar g) rel (some r.entry.literalScopes))
  have same := (TypedOccurrenceReader.readAt_iff ..).mp h
  return ⟨g,found,p,by rw [same.1]; exact declared,same.2⟩

theorem objects_issued (p : r.ObjectProgram) : r.objects = .ok p := by
  have given := (TypedOccurrenceReader.readAt_iff p.reading p.reading.relations
    (some r.entry.literalScopes)).mpr ⟨rfl,p.scope_eq⟩
  simp only [objects,Guards.known_at p.fromFile,bind,Except.bind,
    Guards.known_at p.linked,Guards.known_at given]
  rfl

variable {r}

namespace ObjectProgram

variable (p : r.ObjectProgram)

abbrev signature := CoreReduction.canonicalGrammar p.grammar
abbrev sites := ResolvedCollections.sites r.entry.literals p.reading
abbrev Offer := ResolvedCollections.Offer r.entry.literals p.reading
abbrev Visit := ResolvedCollections.Visit r.entry.literals p.reading

theorem written :
    ∃ src, r.entry.presentation = .ok src ∧
      Objects.complete r.language.entry src = .ok p.grammar := by
  have found := p.fromFile
  unfold objectGrammar at found
  cases h : r.entry.presentation with
  | error msg => simp [h,bind,Except.bind] at found
  | ok src => exact ⟨src,rfl,by simpa only [h,bind,Except.bind] using found⟩

theorem declarations :
    List.Forall₂ ContextualApplications.Represents r.entry.spelling.rewrites p.signature.rewrites ∧
    List.Forall₂ ContextualApplications.RepresentsLaw r.entry.spelling.equations p.signature.equations := by
  obtain ⟨src,h,k⟩ := p.written
  obtain ⟨_,_,laws,rows⟩ := Objects.included _ _ k
  change _ ∧ List.Forall₂ _ _ p.grammar.equations
  simpa only [signature,CoreReduction.canonicalGrammar,laws,rows] using r.entry.readback h

theorem origins :
    p.signature.rewrites.length = r.entry.language.rewrites.length ∧
    p.signature.equations.length = r.entry.language.equations.length := by
  obtain ⟨src,h,k⟩ := p.written
  obtain ⟨_,_,laws,rows⟩ := Objects.included _ _ k
  simpa only [signature,CoreReduction.canonicalGrammar,laws,rows] using r.entry.lengths h

theorem occurrence (v : p.Visit) :
    ∃ original, r.entry.spelling.rewrites[v.offer.position.val]? = some original ∧
      ContextualApplications.Represents original (p.signature.rewrites.get v.offer.position) ∧
      ResolvedCollections.Reading r.entry.literals p.reading
        (p.signature.rewrites.get v.offer.position) v.result v.offer.annotations.collections ∧
      ContextualApplications.validOperands v.result.source := by
  obtain ⟨same,each⟩ := List.forall₂_iff_get.mp p.declarations.1
  have inside := v.offer.position.isLt.trans_eq same.symm
  exact ⟨_,List.getElem?_eq_getElem inside,each _ inside v.offer.position.isLt,v.reading,v.reading.checked⟩

#print axioms occurrence

end ObjectProgram

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading
