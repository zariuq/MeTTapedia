-- SPDX-License-Identifier: Apache-2.0

module

public import Mettapedia.Languages.MeTTa.PLeaTTa.Compile
public meta import Mettapedia.Languages.MeTTa.PLeaTTa.Compile
public import Mettapedia.Languages.MeTTa.PLeaTTa.Machine
public meta import Mettapedia.Languages.MeTTa.PLeaTTa.Machine
public import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Atom
public meta import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Atom
public import Mettapedia.Languages.MeTTa.PLeaTTa.Types
public meta import Mettapedia.Languages.MeTTa.PLeaTTa.Types

/-!
# Syntactic-superpose branch-order regression

Pinned `build_branch/4` treats its three priority cases differently: an empty
conjunction is only a value equality, a variable-valued nonempty conjunction
aliases that value to the enclosing output during translation, and a
nonvariable-valued conjunction runs its equality before its effects.  These
guards pin the executable representation and the corresponding `amb` schedule.
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.PLeaTTa.CompilerSuperposeRegression

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)

def output : Atom := .var "_q9"
def sourceVariable : Atom := .var "source"
def value : Atom := .sym "value"

#guard compileSuperposeBranch output (sourceVariable, []) ==
  ([], (sourceVariable, []))

#guard compileSuperposeBranch output (sourceVariable, [.cut]) ==
  ([.compileAlias sourceVariable output], (output, [.cut]))

#guard compileSuperposeBranch output (value, [.cut]) ==
  ([], (output, [.eq value output, .cut]))

#guard compileSuperposeBranches output
    [(sourceVariable, []), (sourceVariable, [.cut]), (value, [.cut])] ==
  ([.compileAlias sourceVariable output],
    [(sourceVariable, []), (output, [.cut]),
      (output, [.eq value output, .cut])])

#guard ambBranchGoals output (sourceVariable, []) ==
  [.eq output sourceVariable]

#guard ambBranchGoals output (output, [.cut]) == [.cut]

#guard ambBranchGoals output (output, [.eq value output, .cut]) ==
  [.eq value output, .cut]

end Mettapedia.Languages.MeTTa.PLeaTTa.CompilerSuperposeRegression
