module

public import Mettapedia.OSLF.NativeTypes.Generation.BindingNativeSearch
public meta import Mettapedia.OSLF.NativeTypes.Generation.BindingNativeSearch
public import Mettapedia.OSLF.NativeTypes.Generation.BindingControls
public meta import Mettapedia.OSLF.NativeTypes.Generation.BindingControls

/-!
# Runnable selected native proof-search controls

Generated headers are discovered by searching the computed finite priority
prefix. The same interface handles all three original presentations. A
logical formation judgment is distinct from an inhabitance claim; formation
of falsehood never certifies falsehood itself.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Generation.BindingPipeline.Controls

open Mettapedia.TypeTheory.Calculi.NativeDependent.Refinement
open Mettapedia.OSLF.NativeTypes.Certificates

def headersAt {installed : Installed} (prepared : installed.PreparedNativeSearch)
    (budget : Nat) : Bool :=
  (List.finRange installed.declarations.headers.length).all fun constructor =>
    (prepared.search
      (.type (installed.signature.termParameters (.inl constructor))
        (installed.signature.termResult (.inl constructor))) budget).found.isSome

def searchedHeaders (language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) : Bool :=
  match installLanguage language with
  | .error _ => false
  | .ok installed => headersAt installed.prepareNativeSearch installed.rawSeeds.length

def nativeAnswers (language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) :
    Option (Installed.NativeAnswer × Installed.NativeAnswer × Installed.NativeAnswer) :=
  match installLanguage language with
  | .error _ => none
  | .ok installed => some
      (installed.queryNative (.context .nil) 0,
       installed.queryNative (.context .nil) 1,
       installed.queryNative (.entails .nil .truth) installed.rawSeeds.length)

def withoutFalsehood (language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) :
    Except GenerationIssue Installed :=
  BindingPipeline.generate (snapshot language) fragment
    {fullLogic with native := ⟨NativeLogic.full.enabled.filter (· != .falsehood)⟩}
    (fun _ => .star, fun _ => .star)

def logicControl (language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) :
    Option (Installed.NativeAnswer × Installed.NativeAnswer) := do
  let full ← (installLanguage language).toOption
  let selected ← (withoutFalsehood language).toOption
  return (full.queryNative (.predicate .nil .falsehood) full.rawSeeds.length,
    selected.queryNative (.predicate .nil .falsehood) selected.rawSeeds.length)

def rejectsFalsehoodAt (installed : Installed) : NativeLogic.CheckResult :=
  let empty := NativeModalSignature.emptyFormed (plan installed.generated) installed.declarations installed.modal
  let truthCertificate := Certificates.Refinement.erase
    (deriveList (.truthIntroduction .nil) (.cons empty .nil))
  installed.check truthCertificate (.entails .nil .falsehood)

def wrongCertificate (language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) :
    Option NativeLogic.CheckResult := do
  let installed ← (installLanguage language).toOption
  return rejectsFalsehoodAt installed

def resumedNative (language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) : Bool :=
  match installLanguage language with
  | .error _ => false
  | .ok installed =>
      let judgment : Judgment installed.symbols := .entails .nil .truth
      let direct := installed.searchNative judgment installed.rawSeeds.length
      let split := installed.resumeNative judgment (installed.rawSeeds.length - 1)
        (installed.searchNative judgment 1)
      direct.cursor == split.cursor && direct.found.isSome == split.found.isSome

abbrev Language := Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source
abbrev Answer := Installed.NativeAnswer

def render (language : Language) (headers : Bool) (answers : Option (Answer × Answer × Answer))
    (logic : Option (Answer × Answer)) (invalid : Option NativeLogic.CheckResult) : String :=
  language.name ++ ": every generated result header discovered=" ++ toString headers ++
    "; native results=" ++ reprStr answers ++ "; logic selection=" ++ reprStr logic ++
    "; rejected false certificate=" ++ reprStr invalid

def nativeMain : IO Unit := do
  for language in [originalLambda, originalMachine, originalLetCase] do
    IO.println (render language (searchedHeaders language) (nativeAnswers language)
      (logicControl language) (wrongCertificate language))

private structure ControlResult where
  headers : Bool
  answers : Option (Answer × Answer × Answer)
  logic : Option (Answer × Answer)
  invalid : Option NativeLogic.CheckResult
  resumes : Bool
  deriving DecidableEq

private def answerAt {installed : Installed} (judgment : Judgment installed.symbols)
    (state : installed.NativeSearchState) : Answer :=
  if installed.logic.accepts judgment then
    if state.found.isSome then .proved else .unknown
  else .vocabularyRefused

/-- All controls observe one installed presentation and one prepared seed list.
The successful uninterrupted truth search is also the comparison for resumption. -/
private def checkPrepared (language : Language) : ControlResult :=
  match installLanguage language with
  | .error _ => ⟨false, none, none, none, false⟩
  | .ok installed =>
      let prepared := installed.prepareNativeSearch
      let budget := installed.derivationSeedFactories.length
      let truth : Judgment installed.symbols := .entails .nil .truth
      let truthResult := prepared.search truth budget
      let split := prepared.resume truth (budget - 1) (prepared.search truth 1)
      let ask := fun judgment steps => answerAt judgment (prepared.search judgment steps)
      ⟨headersAt prepared budget,
       some (ask (.context .nil) 0, ask (.context .nil) 1, answerAt truth truthResult),
       (withoutFalsehood language).toOption.map fun selected =>
         (ask (.predicate .nil .falsehood) budget,
           selected.queryNative (.predicate .nil .falsehood) selected.rawSeeds.length),
       some (rejectsFalsehoodAt installed),
       truthResult.cursor == split.cursor && truthResult.found.isSome == split.found.isSome⟩

private theorem checkPrepared_eq (language : Language) :
    checkPrepared language = ⟨searchedHeaders language, nativeAnswers language, logicControl language,
      wrongCertificate language, resumedNative language⟩ := by
  cases installed : installLanguage language with
  | error =>
    simp [checkPrepared, searchedHeaders, nativeAnswers, logicControl, wrongCertificate,
      resumedNative, installed, Except.toOption]
  | ok full =>
    simp only [checkPrepared, searchedHeaders, nativeAnswers, logicControl, wrongCertificate,
      resumedNative, installed, Installed.derivationSeedFactories_length,
      Installed.rawSeeds, List.length_map, Installed.PreparedNativeSearch.search_exact,
      Installed.PreparedNativeSearch.resume_exact, answerAt, Installed.queryNative,
      Except.toOption]
    cases withoutFalsehood language <;> rfl

#print axioms checkPrepared_eq

private def expected : ControlResult :=
  ⟨true, some (.unknown, .proved, .proved), some (.proved, .vocabularyRefused),
    some .certificateRejected, true⟩

#eval do
  for language in [originalLambda, originalMachine, originalLetCase] do
    let report := checkPrepared language
    unless report = expected do
      throw (IO.userError ("native search controls failed for " ++ language.name))
    IO.println (render language report.headers report.answers report.logic report.invalid)

end Mettapedia.OSLF.NativeTypes.Generation.BindingPipeline.Controls
