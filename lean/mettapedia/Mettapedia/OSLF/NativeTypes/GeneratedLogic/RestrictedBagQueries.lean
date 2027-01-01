module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagSuccessors
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Hints
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Deciding modal observations of reactions modulo restriction laws

The comparison with the resolved core includes all the laws and all
the rules. The constructor names and sorts come from the language.
The selected presentation gives the variable-free restriction law in
its raw form. Resolution equips it with the empty binding specification.
No law is assumed on the basis of an operator name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open ReferenceStep.RigidArguments (rigid)

def presentation (language : LanguageDef.Source) (b : Block) : LanguageDef.Source :=
  { language with «equations» := blockLaws b }

/-- A certified restriction reading of one resolved core. -/
structure Configuration (language : LanguageDef.Source) where
  carrier : GrammarRule
  block : Block
  same : CoreReduction.reduce (presentation language block) = .ok language
  profile : Profile (presentation language block) block carrier

def certify (language : LanguageDef.Source) (carrier : GrammarRule) (unit binder name : String) :
    Option (Configuration language) := do
  let b := signature carrier unit binder name
  let l := presentation language b
  if same : (CoreReduction.reduce l).toOption = some language then
    if ok : detect l carrier unit binder name then
      if closed : ScopedBags.dataClosed l b.proc then
        if names : rigid l [b.name] then
          if driver : l.rewrites.any (fun r => ScopedBags.under r b.restrict) then
            if rows : l.rewrites.all (fun r => action l b carrier r || ScopedBags.under r b.restrict) then
              have resolved : CoreReduction.reduce l = .ok language := by
                revert same
                cases CoreReduction.reduce l <;> simp [Except.toOption]
              return ⟨carrier,b,resolved,detected ok,rfl,rfl,closed,names,
                List.any_eq_true.mp driver,fun _ m => Bool.or_eq_true_iff.mp (List.all_eq_true.mp rows _ m)⟩
            else none
          else none
        else none
      else none
    else none
  else none

def discover (language : LanguageDef.Source) : Option (Configuration language) := do
  guard (language.equations.length == 3 && language.hasAlgebraDeclarations)
  language.terms.findSome? fun carrier => do
    let laws ← carrier.algebra?
    let unit ← laws.unit
    language.terms.findSome? fun r => do
      let [.abstraction _ (.arrow (.base name) (.base out))] := r.params | none
      guard (r.category == carrier.category && out == carrier.category)
      certify language carrier unit r.label name

variable {language : LanguageDef.Source} {b : Block} {carrier : GrammarRule}

def Profile.decider (profile : Profile language b carrier) (env : RelationEnv) (fuel rounds : ℕ) :
    Decider env language (reading b) := by
  letI := profile.toBlockLanguage
  exact LocalModalSearch.bounded (LocalModalSearch.compact canonical (profile.labelled env fuel))
    (namedDecider _ _ canonical) rounds

def answer (conf : Configuration language) (env : RelationEnv) (fuel : ℕ) (f : Formula 0)
    (source : Pattern) (budget : ℕ) : Answer :=
  let l := presentation language conf.block
  askWith env (signatureOf l) l fuel f source (conf.profile.decider env fuel budget) none budget

theorem answer_proved {conf : Configuration language} {env : RelationEnv} {fuel budget : ℕ}
    {f : Formula 0} {source : Pattern} {e : Evidence}
    (answered : answer conf env fuel f source budget = .proved e) :
    (referenceStructure env (presentation language conf.block) (reading conf.block)).sat Env.closed f source :=
  askWith_proved (formsFor_none (reading := reading conf.block)) answered

theorem answer_refuted {conf : Configuration language} {env : RelationEnv} {fuel budget : ℕ}
    {f : Formula 0} {source : Pattern} {e : Evidence}
    (answered : answer conf env fuel f source budget = .refuted e) :
    ¬ (referenceStructure env (presentation language conf.block) (reading conf.block)).sat Env.closed f source :=
  askWith_refuted (formsFor_none (reading := reading conf.block)) answered

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
