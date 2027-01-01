module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagTransfer
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Hints

/-!
# Reading a scoped parallel algebra from a language

Search the declarations for a bare parallel bag and a binding slot.
Selection checks the rule and premise conditions, independent of the
constructor names, rule order and the names of bound variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.BagNormalForm

structure Configuration (language : LanguageDef.Source) where
  carrier : GrammarRule
  unit : String
  restrict : String
  name : String
  verified : Profile language carrier unit restrict name

def certify (language : LanguageDef.Source) (carrier : GrammarRule) (unit restrict name : String) :
    Option (Configuration language) := do
  if laws : bagTheoryCheck language carrier (some unit) then
    if bare : carrier.collectionRepresentation = .bare then
      if unique : uniqueSorts language then
        if data : dataClosed language carrier.category then
          if slot : binding language carrier.category name restrict then
            if rows : language.rewrites.all (fun r =>
                action language carrier unit restrict r || under r restrict) then
              return ⟨carrier,unit,restrict,name,grammar_of_check laws bare unique,data,slot,
                fun r member => Bool.or_eq_true_iff.mp (List.all_eq_true.mp rows r member)⟩
            else none
          else none
        else none
      else none
    else none
  else none

def discover (language : LanguageDef.Source) : Option (Configuration language) := do
  guard (language.equations.isEmpty && language.hasAlgebraDeclarations)
  language.terms.findSome? fun carrier => do
    let laws ← carrier.algebra?
    let unit ← laws.unit
    language.terms.findSome? fun r => do
      let [.abstractionNamed _ _ (.arrow (.base name) (.base out))] := r.params | none
      guard (r.category == carrier.category && out == carrier.category)
      certify language carrier unit r.label name

variable {language : LanguageDef.Source}

def answer (conf : Configuration language) (env : RelationEnv) (fuel : ℕ) (f : Formula 0)
    (source : Pattern) (budget : ℕ) : Answer :=
  askWith env (signatureOf language) language fuel f source (conf.verified.decider env fuel budget) none budget

theorem answer_proved {conf : Configuration language} {env : RelationEnv} {fuel budget : ℕ}
    {f : Formula 0} {source : Pattern} {e : Evidence}
    (answered : answer conf env fuel f source budget = .proved e) :
    (referenceStructure env language reading).sat Env.closed f source :=
  askWith_proved (formsFor_none (reading := reading)) answered

theorem answer_refuted {conf : Configuration language} {env : RelationEnv} {fuel budget : ℕ}
    {f : Formula 0} {source : Pattern} {e : Evidence}
    (answered : answer conf env fuel f source budget = .refuted e) :
    ¬ (referenceStructure env language reading).sat Env.closed f source :=
  askWith_refuted (formsFor_none (reading := reading)) answered

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags
