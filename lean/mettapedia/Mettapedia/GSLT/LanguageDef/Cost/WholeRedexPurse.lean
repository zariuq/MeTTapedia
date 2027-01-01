module

public import Mettapedia.GSLT.LanguageDef.CostInteractionClosure
public import Mettapedia.GSLT.LanguageDef.LayeredDefinition

/-!
# The funded redex is a rewrite with a purse

The Cost construction takes the one rewrite of an interaction and builds a rewrite on a signed redex beside a funding:
the signature of the redex has to be the top of the funding, and what is below it is left. This is `withPurse` of the
rewrite that lets the signed redex go on without a funding (`wholeRedex_withPurse`). So the steps of the Cost language
are exactly the steps of the signed redex, each of which takes one signature, its own, off the funding
(`costWhole_step_iff`).

The Cost construction makes no use of the rewrites that let a part of a term go on. `LayeredDefinition` treats these as
well, with the purse beside the whole term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ContinuationDecorationProfile

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.RewriteFirings
open Mettapedia.GSLT.LanguageDef.LayeredDefinition

variable {theory : IGSLT} {cut : InteractionCutPresentation theory}

/-- The name of the signature in the rewrite. -/
abbrev signatureName : String := costAdministrativeSchemaName "signature"

/-- The words of the funding: a term stands beside it in a contact, and what is left of it is the tail of the stack. -/
def fundingPurse : Purse where
  pair := costContactConstructorName
  held := costAdministrativeSchemaName "stack-tail"
  purseSort := .base costTokenStackSortName
  pairSort := .base costWrappedSortName

/-- The signature of the redex is taken off the top of the funding. -/
def signatureToll : Toll where
  takes := .apply costFundingConstructorName []
    (.apply costTokenStackConsConstructorName [.fvar signatureName] .hole []) []
  leaves := .apply costFundingConstructorName [] .hole []

/-- A signed redex goes to its contractum, without a funding. -/
def signedRewrite (profile : ContinuationDecorationProfile cut) : RewriteRule where
  name := costWholeRedexRewriteName
  typeContext := profile.costRetypedSourceContext ++ [(signatureName, .base costSignatureSortName)]
  premises := []
  left := .apply costSignedConstructorName [profile.costMappedRedex, .fvar signatureName]
  right := profile.costMappedContractum

/-- **The funded rewrite is the signed one with a purse.** -/
theorem wholeRedex_withPurse (profile : ContinuationDecorationProfile cut) :
    profile.costWholeRedexRewrite = withPurse fundingPurse signatureToll profile.signedRewrite := by
  simp [costWholeRedexRewrite, withPurse, signedRewrite, costWholeRedexTypeContext, costWholeRedexSource,
    costWholeRedexTarget, threaded, stepCount, Purse.beside, Purse.var, fundingPurse, signatureToll, OneHoleContext.fill,
    List.range_succ]

/-- The names of purses are none of the source, and none is the name of the signature. -/
theorem own_apart {name : String} (own : fundingPurse.Own name) :
    (∀ source, costSourceSchemaName source ≠ name) ∧ signatureName ≠ name := by
  obtain ⟨i, rfl⟩ := own
  have shape : fundingPurse.var i =
      costAdministrativeSchemaName ("stack-tail" ++ String.ofList (List.replicate i '\'')) := by
    simp only [Purse.var, fundingPurse, costAdministrativeSchemaName, String.append_assoc]
  rw [shape]
  refine ⟨fun source => costSourceSchemaName_ne_administrative source _, fun same => ?_⟩
  have lengths := congrArg String.length (costAdministrativeSchemaName_injective same)
  rw [String.length_append, show "signature".length = 9 by decide, show "stack-tail".length = 10 by decide] at lengths
  omega

/-- A purse can be written into the signed rewrite of every interaction. -/
theorem signed_fits (profile : ContinuationDecorationProfile cut) :
    Fits fundingPurse signatureToll profile.signedRewrite where
  left := by
    intro name inside own
    simp only [signedRewrite, costMappedRedex, Pattern.freeFvarNames, Pattern.freeFvarNamesList,
      mapPatternSchemaNames_freeFvarNames, List.append_nil, List.mem_append, List.mem_map, List.mem_singleton] at inside
    rcases inside with ⟨source, _, same⟩ | same
    · exact (own_apart own).1 source same
    · exact (own_apart own).2 same.symm
  right := by
    intro name inside own
    simp only [signedRewrite, costMappedContractum, mapPatternSchemaNames_freeFvarNames, List.mem_map] at inside
    obtain ⟨source, _, same⟩ := inside
    exact (own_apart own).1 source same
  conditions := by simp [signedRewrite]
  takes := rfl
  known := by
    intro name inside
    have same : name = signatureName := by
      simpa [around, signatureToll, OneHoleContext.fill, Pattern.freeFvarNames] using inside
    simp [same, signedRewrite, Pattern.freeFvarNames]
  leaves := rfl
  returned := by simp [around, signatureToll, OneHoleContext.fill, Pattern.freeFvarNames]
  asks := by simp [signatureToll]

/-- The Cost language in which a signed redex goes on without a funding. -/
def signedLanguage (profile : ContinuationDecorationProfile cut) : LanguageDef.Source :=
  { profile.costWholeLanguage with rewrites := [profile.signedRewrite] }

/-- What fires without a funding is a signed redex, and with a funding it takes its signature off the top. -/
theorem signed_fires (profile : ContinuationDecorationProfile cut) {base : BasePremiseEvaluator} {depth : ℕ}
    {term next : Pattern} {firing : Firing} (fires : StepFires base profile.signedLanguage depth term next firing) :
    ∃ redex signature, term = .apply costSignedConstructorName [redex, signature] ∧ ∀ {funding after : Pattern},
      Pays base fundingPurse (fun _ => signatureToll) firing funding after ↔ ∃ tail,
        funding = .apply costFundingConstructorName [.apply costTokenStackConsConstructorName [signature, tail]] ∧
          after = .apply costFundingConstructorName [tail] := by
  cases fires with
  | rewrite listed matched conditions _ =>
    rename_i rewrite bindings others within _
    obtain rfl : rewrite = profile.signedRewrite := List.mem_singleton.mp listed
    cases conditions
    rw [Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule_eq_syntactic] at matched
    obtain ⟨redex, signature, first, second, rfl, _, two, merged⟩ :=
      (match_beside (w := { fundingPurse with pair := costSignedConstructorName })).mp matched
    obtain rfl : second = [(signatureName, signature)] := by simpa [matchPattern] using two
    have value : applyBindings bindings (.fvar signatureName) = signature := by
      simp [applyBindings, Mettapedia.OSLF.MeTTaIL.MatchSpec.mergeBindings_subsumed_right merged
        (show [(signatureName, signature)].find? (·.1 == signatureName) = some (signatureName, signature) by simp)]
    refine ⟨redex, signature, rfl, fun {funding after} => ?_⟩
    simp only [Pays, PayInTurn, signatureToll, OneHoleContext.instantiate, OneHoleContext.fill, List.map_cons,
      List.map_nil, value, List.nil_append, List.cons_append]
    constructor
    · rintro ⟨tail, _, rfl, _, rfl, rfl⟩
      exact ⟨tail, rfl, rfl⟩
    · rintro ⟨tail, rfl, rfl⟩
      exact ⟨tail, tail, rfl, granted_of_nil rfl _ _, rfl, rfl⟩

/-- **The steps of the Cost language are the steps of the signed redex, and each takes its own signature off the
funding.** Beside a funding, a signed redex goes on exactly when it does so without and its signature is the top of the
funding, and what is below it is left. -/
theorem costWhole_step_iff (profile : ContinuationDecorationProfile cut) {base : BasePremiseEvaluator}
    (answers : Local base) {depth : ℕ} {term funding target : Pattern} :
    StepAt base profile.costWholeLanguage depth (.apply costContactConstructorName [term, funding]) target ↔
      ∃ redex signature next tail, term = .apply costSignedConstructorName [redex, signature] ∧
        funding = .apply costFundingConstructorName [.apply costTokenStackConsConstructorName [signature, tail]] ∧
          target = .apply costContactConstructorName [next, .apply costFundingConstructorName [tail]] ∧
            StepAt base profile.signedLanguage depth term next := by
  have written : profile.costWholeLanguage.rewrites =
      profile.signedLanguage.rewrites.map fun rewrite => withPurse fundingPurse signatureToll rewrite := by
    simp only [costWholeLanguage, signedLanguage, List.map_cons, List.map_nil, wholeRedex_withPurse]
  have fit : FitsAll fundingPurse (fun _ => signatureToll) profile.signedLanguage := by
    intro rewrite listed
    obtain rfl := List.mem_singleton.mp listed
    exact profile.signed_fits
  rw [show Pattern.apply costContactConstructorName [term, funding] = fundingPurse.beside term funding from rfl,
    step_iff answers fit written]
  constructor
  · rintro ⟨next, after, firing, rfl, fires, pays⟩
    obtain ⟨redex, signature, rfl, takes⟩ := profile.signed_fires fires
    obtain ⟨tail, rfl, rfl⟩ := takes.mp pays
    exact ⟨redex, signature, next, tail, rfl, rfl, rfl, fires.holds⟩
  · rintro ⟨redex, signature, next, tail, rfl, rfl, rfl, step⟩
    obtain ⟨firing, fires⟩ := exists_stepFires step
    obtain ⟨_, _, same, takes⟩ := profile.signed_fires fires
    simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨next, _, firing, rfl, fires, takes.mpr ⟨tail, rfl, rfl⟩⟩

end Mettapedia.GSLT.LanguageDef.ContinuationDecorationProfile
