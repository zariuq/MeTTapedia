module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ComputationControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ComputationProgramAnswers

import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ComputationControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ComputationProgramAnswers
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
# The shared fixed descriptor program for the vectors package

The value depends on the package's fourteen-row presentation, not on a call.
Consumers add their own examples without making the basic program depend on
the source-definition compiler or its example corpus.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ComputationProgram.Controls

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open NativeTypesOnTheStep.Computing

abbrev setting := ComputationProfile.Controls.setting
abbrev qualified := ComputationProfile.Controls.qualified

def program : Program setting.R :=
  ⟨Vectors.vectorEquations, ComputationProfile.Controls.presentation, fun _ _ => Iff.rfl⟩

theorem fixed_table : program.table.length = 14 := rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ComputationProgram.Controls

end
