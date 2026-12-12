module

public import Mettapedia.GSLT.LanguageDef.GradedLanguageDef
public import Mettapedia.GSLT.Core.GradedSelectionIrreducibility
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionFibration
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionEffectAnalysis
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredCost
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredScheduleObservation
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionObservation
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionPolicies
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionSeam
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredInteractionExample
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.GradualExecutionPlan
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.GradualDemandCost
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionSyntax
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeTypedProtocolExample
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeQuotationAdequacy
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeGradualQuotation

public meta import Mettapedia.GSLT.LanguageDef.GradedLanguageDef
import all Mettapedia.GSLT.LanguageDef.GradedLanguageDef
public meta import Mettapedia.GSLT.Core.GradedSelectionIrreducibility
import all Mettapedia.GSLT.Core.GradedSelectionIrreducibility
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionFibration
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionFibration
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionEffectAnalysis
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionEffectAnalysis
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredCost
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredCost
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredScheduleObservation
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredScheduleObservation
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionObservation
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionObservation
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionPolicies
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionPolicies
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionSeam
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionSeam
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredInteractionExample
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeFibredInteractionExample
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.GradualExecutionPlan
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.GradualExecutionPlan
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.GradualDemandCost
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.GradualDemandCost
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionSyntax
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionSyntax
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeTypedProtocolExample
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeTypedProtocolExample
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeQuotationAdequacy
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeQuotationAdequacy
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeGradualQuotation
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeGradualQuotation
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# candidate-native interaction theory

Intentional import gate for the candidate-native interaction stack:

* graded language construction and resolver semantics;
* crisp/graded selection separation at fixed observation granularity;
* structural non-collapse of MeTTa Native into rho syntax;
* exact occurrence-preserving interaction computations;
* capability-indexed observation of inhabited interaction fibres, with
  chronological provenance and explicitly lossy scheduler views;
* work/span accounting over chronological paths and concurrent schedules;
* proof-relevant product fibres and occurrence/resource separation licenses;
* dependent compilation of exact separation licenses into indexed concurrent
  schedules, with failed analysis producing no parallel authority;
* distinct work, span, evidence, propensity, and coalition policy readouts;
* deterministic partial endpoint interpretations;
* compile-time MeTTa expression quotations into native runtime endpoints;
* proof-producing typed quotations for a dependent native protocol fragment;
* source-preserving raw, exact, and demand-checked quotation plans with
  suspended unknown evidence and structured cached rejection;
* structural native renderer/parser inversion and checked PeTTa rendering;
* one source-to-kernel protocol joining typed endpoints, exact interaction,
  revision authority, provenance, and work/span;
* raw, typed, and demand-checked plans over one non-gating raw execution path;
* demand-sensitive work/span where undemanded and cached checks add no
  evaluation work, while the first explicit demand adds one serial unit;
* dependent, revisioned, and fibred worked examples.

Importing this module does not ratify authored syntax or claim a CeTTa runtime
implementation.  It gates the Lean semantic theory and its executable
examples as one build target.
-/

end
