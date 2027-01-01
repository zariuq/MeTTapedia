module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiCanonicalForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPrenexForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPartnerAdequacy
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.SortWitnesses
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientNuForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientCommForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CCSCanonicalForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CCSRepForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RhoDriverReadingControls
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegionControls
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalUnwrapControls
public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientContextLabels

/-!
# Certified canonical forms, by language

Canonical forms whose coherence is proved for one language (the π-calculus with its restriction laws and its parallel
fragment, CCS with its sums and restriction laws and with replication, mobile ambients with their restriction,
replication and boundary laws, and with communication and paths too, the ρ-calculus, the grids modulo `A = B` and
`Wrap x = x`) are kept with that language. A
language read from a file gets them when it is that language: languages have decidable equality, and the forms are
carried along the equality (`certifiedProfileOf`). Each profile pairs canonical forms with a decider for exactly
their reading. The premise fuel chooses the profile. The query's region-growth budget is passed separately at
each resumption. π and CCS decide their step modalities, including their partners' labels. Mobile ambients with
communication include two-level context labels. The ρ-calculus decides presented formulas, including spatial
observations, over closed regions of its reflective semantics.
-/


@[expose] public section

namespace Mettapedia.OSLF.NativeTypes.Product

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic

/-- The neutral element for the portfolio of certified decision procedures. -/
def noDecider {env : RelationEnv} {language : LanguageDef.Source} {reading : LanguageReading} : Decider env language reading where
  decide _ _ := none
  exact decided := by cases decided

/-- Pair the canonical forms with a decider at their actual reading. In particular
an interpreted rule action such as ρ's does not require comparing functions for equality. -/
structure CertifiedProfile (language : LanguageDef.Source) (fuel : ℕ) (env : RelationEnv := RelationEnv.empty) where
  forms : CanonicalForms env language fuel
  decider : ℕ → Decider env language forms.reading := fun _ => noDecider

/-- A language with a profile at every premise fuel where coverage has been proved. -/
structure Certified where
  name : String
  language : LanguageDef.Source
  profile : (fuel : ℕ) → Option (CertifiedProfile language fuel)

def atFuel {language : LanguageDef.Source} (certifiedFuel : ℕ) (forms : CanonicalForms RelationEnv.empty language certifiedFuel)
    (fuel : ℕ) : Option (CertifiedProfile language fuel) :=
  if same : certifiedFuel = fuel then some { forms := same ▸ forms } else none

/-- The presentation decider and the ordinary search use the same positive premise fuel.
Zero is outside the coherence theorem. -/
def rhoProfileIn (env : RelationEnv) : (fuel : ℕ) → Option (CertifiedProfile rhoCalc fuel env)
  | 0 => none
  | extra + 1 => some ⟨Rho.formsAt env extra, Rho.deciderAt env extra⟩

def rhoProfile := rhoProfileIn RelationEnv.empty

/-- In a supplied environment install only profiles proved for that environment. -/
def certifiedProfileIn (env : RelationEnv) (language : LanguageDef.Source) (fuel : ℕ) :
    Option (CertifiedProfile language fuel env) :=
  if same : rhoCalc = language then same ▸ rhoProfileIn env fuel else none

/-- **The languages with certified canonical forms.** -/
def certified : List Certified :=
  [⟨"pi", Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance.piCalc,
     fun fuel => some ⟨PiPrenexForms.forms fuel, fun _ => PiPartners.decider⟩⟩,
   ⟨"pi-parallel", Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance.piParallelFragment,
     fun fuel => some { forms := PiForms.forms fuel }⟩,
   ⟨"ambient-nu", Mettapedia.Languages.ProcessCalculi.Ambient.Full.ambientNuCalc,
     fun fuel => some { forms := AmbientNuForms.forms fuel }⟩,
   ⟨"ambient-comm", Mettapedia.Languages.ProcessCalculi.Ambient.Comm.ambientCommCalc,
     fun fuel => some ⟨AmbientCommForms.forms fuel, fun _ => AmbientContextLabels.decider⟩⟩,
   ⟨"ccs", Mettapedia.Languages.ProcessCalculi.CCS.ccsCalc,
     fun fuel => some ⟨CCSForms.forms fuel, fun _ => CCSPartners.decider⟩⟩,
   ⟨"ccs-rep", Mettapedia.Languages.ProcessCalculi.CCS.Replicated.ccsRepCalc,
     fun fuel => some { forms := CCSRepForms.forms fuel }⟩,
   ⟨"rho", rhoCalc, rhoProfile⟩,
   ⟨"aliased", CanonicalRegionControls.aliased, atFuel 2 CanonicalRegionControls.aliasForms⟩,
   ⟨"wrapped", CanonicalUnwrapControls.wrapped, atFuel 2 CanonicalUnwrapControls.wrapForms⟩]

/-- Selection by equality of the whole authored presentation, including its rules and binding declarations. -/
def certifiedProfileOf (language : LanguageDef.Source) (fuel : ℕ) : Option (CertifiedProfile language fuel) :=
  go certified
where
  go : List Certified → Option (CertifiedProfile language fuel)
    | [] => none
    | entry :: rest => if same : entry.language = language then same ▸ entry.profile fuel else go rest

end Mettapedia.OSLF.NativeTypes.Product
