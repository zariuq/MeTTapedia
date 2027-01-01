module

public import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public meta import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.OSLF.MeTTaIL.ScopedRoot

/-!
# Scope coverage of the shipped presentations

This audit is about the agreement of the raw and fixed-input primitive
rule evaluators. It does not assert agreement with schematic guard
requests or with a profile's separate interpretation of the rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Product.ScopeCoverage

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax

#module_file "../../../../artifacts/oslf-languages/Aliased.module"
#module_file "../../../../artifacts/oslf-languages/AmbientComm.module"
#module_file "../../../../artifacts/oslf-languages/AmbientNu.module"
#module_file "../../../../artifacts/oslf-languages/CCS.module"
#module_file "../../../../artifacts/oslf-languages/CCSRec.module"
#module_file "../../../../artifacts/oslf-languages/CCSRep.module"
#module_file "../../../../artifacts/oslf-languages/Coins.module"
#module_file "../../../../artifacts/oslf-languages/Counting.module"
#module_file "../../../../artifacts/oslf-languages/Courier.module"
#module_file "../../../../artifacts/oslf-languages/Crashing.module"
#module_file "../../../../artifacts/oslf-languages/FullLambda.module"
#module_file "../../../../artifacts/oslf-languages/Halting.module"
#module_file "../../../../artifacts/oslf-languages/Lambda.module"
#module_file "../../../../artifacts/oslf-languages/Levels.module"
#module_file "../../../../artifacts/oslf-languages/Peano.module"
#module_file "../../../../artifacts/oslf-languages/Petri.module"
#module_file "../../../../artifacts/oslf-languages/Pi.module"
#module_file "../../../../artifacts/oslf-languages/PiParallel.module"
#module_file "../../../../artifacts/oslf-languages/RegexCore.module"
#module_file "../../../../artifacts/oslf-languages/Rho.module"
namespace Allocation
#module_tree "../../../../artifacts/oslf-languages/RhoWithNew.module" as Input
end Allocation
#module_file "../../../../artifacts/oslf-languages/ScopedOutput.module"
#module_file "../../../../artifacts/oslf-languages/Spinner.module"
#module_file "../../../../artifacts/oslf-languages/TinyML.module"
#module_file "../../../../artifacts/oslf-languages/Wrapped.module"

def presentations : List (String × Except String FileInput) :=
  [("Aliased", moduleInput AliasedAsWritten.library AliasedAsWritten.module none),
   ("AmbientComm", moduleInput MobileAmbientsComm.library MobileAmbientsComm.module none),
   ("AmbientNu", moduleInput MobileAmbientsNu.library MobileAmbientsNu.module none),
   ("CCS", moduleInput CCS.library CCS.module none),
   ("CCSRec", moduleInput CCSRec.library CCSRec.module none),
   ("CCSRep", moduleInput CCSRep.library CCSRep.module none),
   ("Coins", moduleInput Coins.library Coins.module none),
   ("Counting", moduleInput Counting.library Counting.module none),
   ("Courier", moduleInput Courier.library Courier.module none),
   ("Crashing", moduleInput Crashing.library Crashing.module none),
   ("FullLambda", moduleInput FullLambda.library FullLambda.module none),
   ("Halting", moduleInput Halting.library Halting.module none),
   ("Lambda", moduleInput LambdaCalc.library LambdaCalc.module none),
   ("Levels", moduleInput Levels.library Levels.module none),
   ("Peano", moduleInput LambdaPiModulo.library LambdaPiModulo.module none),
   ("Petri", moduleInput Petri.library Petri.module none),
   ("Pi", moduleInput PiCalc.library PiCalc.module none),
   ("PiParallel", moduleInput PiParallelFragment.library PiParallelFragment.module none),
   ("RegexCore", moduleInput RegexCore.library RegexCore.module (some ["RegexDerivatives"])),
   ("Rho", moduleInput RhoCalc.library RhoCalc.module none),
   ("RhoWithNew", moduleInput Allocation.Input.library Allocation.Input.module none),
   ("ScopedOutput", moduleInput ScopedOutput.library ScopedOutput.module none),
   ("Spinner", moduleInput Spinner.library Spinner.module none),
   ("TinyML", moduleInput TinyML.library TinyML.module none),
   ("Wrapped", moduleInput WrappedAsWritten.library WrappedAsWritten.module none)]

def languageOf (input : FileInput) : LanguageDef.Source :=
  match input with
  | .ordinary reading => reading.presentation
  | .observation lang => lang

/-- Rule name and the capture, premise, output-depth and matching tests. -/
abbrev Failure := String × Bool × Bool × Bool × Bool

def failures (lang : LanguageDef.Source) : List Failure :=
  (lang.rewrites.filter (fun r => !ReferenceStep.ruleAligned r)).map fun r =>
    (r.name, ReferenceStep.readsByCapture r,
      r.premises.all (ReferenceStep.premiseAligned (ReferenceStep.captureSites r)),
      ReferenceStep.extraNotDeeper r.left (ReferenceStep.extraSites r) 0 r.right,
      ReferenceStep.leftByCapture r)

theorem ordered_agreement (lang : LanguageDef.Source) (empty : failures lang = [])
    (base : ContextualStep.BasePremiseEvaluator) (fuel : ℕ) (subject : Pattern) :
    ScopedReduction.rewriteAt base lang fuel subject = ContextualStep.rewriteAt base lang fuel subject := by
  apply ScopedReduction.rewriteAt_eq_of_aligned
  intro r member
  cases h : ReferenceStep.ruleAligned r
  · have listed : r ∈ lang.rewrites.filter (fun r => !ReferenceStep.ruleAligned r) :=
      List.mem_filter.mpr ⟨member,by simp [h]⟩
    rw [failures,List.map_eq_nil_iff] at empty
    rw [empty] at listed
    cases listed
  · rfl

def coverage (read : LanguageDef.Source → LanguageDef.Source) :
    Except String (ℕ × ℕ × List (String × List Failure)) := do
  let files : List (String × ℕ × List Failure) ← presentations.mapM fun (file,loaded) => do
    let lang := read (languageOf (← loaded))
    pure (file,lang.rewrites.length,failures lang)
  pure (files.length, (files.map (·.2.1)).sum,
    files.filterMap fun (file,_,missing) => if missing.isEmpty then none else some (file,missing))

def expected :=
  (25,110,[("Peano",[("PiBody",true,false,true,true),("LamBody",true,false,true,true)]),
           ("ScopedOutput",[("Copy",true,true,false,true),("LamCong",true,false,true,true)])])

#guard (coverage id).toOption == some expected
#guard (coverage GeneratedLogic.flattenScoped).toOption == some expected

end Mettapedia.OSLF.NativeTypes.Product.ScopeCoverage
