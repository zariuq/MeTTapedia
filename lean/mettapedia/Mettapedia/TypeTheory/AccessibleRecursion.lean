module

public import Mettapedia.Order.AccessibilityCode
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Codes
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Proofs
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Package
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Formation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Model
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Strong
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Unguarded
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Curry
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Inert
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Transport
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Confluence
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Divergence
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.AccessibleRecursionProp
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.AccessibleRecursionControls
public import Mettapedia.Algorithms.WellFoundedServices.InertRecursor
public import Mettapedia.Algorithms.WellFoundedServices.MeasuredLoop
public import Mettapedia.Algorithms.WellFoundedServices.DependencyAnalysis
public import Mettapedia.Algorithms.WellFoundedServices.DependencyExamples
public import Mettapedia.Algorithms.WellFoundedServices.ConstraintPlanning
public import Mettapedia.Algorithms.WellFoundedServices.ConstraintExamples
public import Mettapedia.Algorithms.WellFoundedServices.Capabilities

import all Mettapedia.Order.AccessibilityCode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Codes
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Proofs
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Package
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Formation
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Model
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Strong
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Unguarded
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Curry
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Inert
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Transport
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Confluence
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Divergence
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.AccessibleRecursionProp
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.AccessibleRecursionControls
import all Mettapedia.Algorithms.WellFoundedServices.InertRecursor
import all Mettapedia.Algorithms.WellFoundedServices.MeasuredLoop
import all Mettapedia.Algorithms.WellFoundedServices.DependencyAnalysis
import all Mettapedia.Algorithms.WellFoundedServices.DependencyExamples
import all Mettapedia.Algorithms.WellFoundedServices.ConstraintPlanning
import all Mettapedia.Algorithms.WellFoundedServices.ConstraintExamples
import all Mettapedia.Algorithms.WellFoundedServices.Capabilities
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
# Accessible recursion

Well-founded recursion as an extension package of the parameterized Π/Σ/Id
calculus, and programs written through it.

* The package (`Calculi.ParameterizedPiSigmaId.AccessibleRecursion`): an
  accessibility code with introduction and inversion, an inert recursor, and
  its propositional unfolding under the accessibility premise. Conversion and
  the kernel's conversion algorithm are unchanged on problems without the new
  constants (`Signature.conv_iff`, `Signature.algorithm_iff`); a model that computes the
  recursor proves consistency (`consistent`), also for the variant with the
  definitional unfolding (`strong_consistent`); without the premise, the
  unfolding derives a closed proof of falsity (`CurryData.curry_falsum`). A concrete
  instance over the tower with an identity eliminator discharges every
  hypothesis (`Instances.AccessibleRecursionProp`).
* Controls (`Transport`, `Confluence`, `Divergence`, and the instance's
  `Instances.AccessibleRecursionControls`): transport along the propositional
  unfolding proves a goal about the unfolded call (`Signature.transport_goal`);
  the package's conversion is Church–Rosser (`Confluence.churchRosser`) and does
  not identify the recursor with its unfolding (`Signature.separation`); the
  strong variant has a typed term with no normal form
  (`Signature.loop_no_normal_form`), on which a budgeted weak-head checker is
  incomplete at every budget (`Signature.loop_whCheck_incomplete`).
* The code read in the model is `Mettapedia.Order.AccCode`, equivalent to
  `Acc`.
* Programs (`Algorithms.WellFoundedServices`): dependency analysis (affected
  items, rebuild waves, cycle detection, folds over dependencies, incremental
  rebuild soundness) and finite constraint planning (backtracking with
  witnesses and checked refutations), each measure-based and through an inert
  recursor, with agreement theorems; and the three capabilities kept apart:
  total computation, productive watchers, budgeted search.
-/

end
