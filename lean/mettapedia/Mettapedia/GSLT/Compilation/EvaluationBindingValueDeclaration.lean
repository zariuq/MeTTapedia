module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadQualification

/-! # The declaration read for an administrative binding value

The body register lies below one anonymous binder on both sides. The
continuation lies at the outer scope. Their occurrence addresses therefore
carry distinct dependency spines, preserved when a value returns.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueDeclaration
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction RuleBinding CaptureBindingSpec
open LanguageDef.ModuleSource

def side (op head x k : String) : Pattern := .apply op [.apply head [.lambda none (.fvar x)],.fvar k]

def context (x k : String) (cod kont : TypeExpr) := [(k,kont),(x,cod)]

def row (label source target head x k : String) (cod kont : TypeExpr) :=
  controlRule label (context x k cod kont) (side source head x k) (side target head x k)

def spec (x k : String) (dom : TypeExpr) : RuleBindingSpec where
  dependencies := [(k,[]),(x,[dom])]
  occurrences := [⟨x,.left,[0,0,0],[.bvar 0]⟩,⟨k,.left,[1],[]⟩,⟨x,.right,[0,0,0],[.bvar 0]⟩,⟨k,.right,[1],[]⟩]

theorem admitted {x k : String} (apart : x ≠ k) (label source target head : String) (dom cod kont : TypeExpr) :
    admittedFor (row label source target head x k cod kont) (spec x k dom) = true := by
  have reverse := Ne.symm apart
  simp [admittedFor,row,side,context,spec,controlRule,apart,reverse,occurrenceDeclared,
    sitePattern?,RuleBinding.occurrenceAt?,RuleBinding.occurrenceDepthAtSite?,siteBinderDepth?,
    RuleBinding.occurrenceDepthAt?,dependencies?,Pattern.isGroundAt,bind,Option.bind]

theorem capture {x k : String} (apart : x ≠ k) (label source target head : String) (dom cod kont : TypeExpr) :
    isCaptureConvention (row label source target head x k cod kont) (spec x k dom) = true := by
  have reverse := Ne.symm apart
  simp [isCaptureConvention,endpointsOnly,row,side,context,spec,controlRule,apart,reverse,spineOccurrences,
    spineOccurrencesList,dependencies?,arguments?,occurrenceDeclared,sitePattern?,RuleBinding.occurrenceAt?,
    captureSpine,bind,Option.bind,guard]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueDeclaration
