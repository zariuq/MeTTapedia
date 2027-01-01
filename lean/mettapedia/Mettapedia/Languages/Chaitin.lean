module

public import Mettapedia.Computability.StreamingComposition
public import Mettapedia.Languages.Chaitin.Frontend
public import Mettapedia.Languages.Chaitin.RuntimeControls
public import Mettapedia.Languages.Chaitin.EnvironmentLaws
public import Mettapedia.Languages.Chaitin.ExpressionLaws
public import Mettapedia.Languages.Chaitin.ProgramInput
public import Mettapedia.Languages.Chaitin.ProgramMass
public import Mettapedia.Languages.Chaitin.RowSearch
public import Mettapedia.Languages.Chaitin.TransitionEvaluation
public import Mettapedia.Languages.Chaitin.GSLT.Controls
public import Mettapedia.Languages.Chaitin.GSLT.CodePreparation

/-!
# Historical Chaitin Lisp

The 1997 values, readers, and streaming evaluator share compositional pure
semantics. The ordinary recursive table interpreter preserves and reflects
termination and final configurations. A validated evaluator LanguageDef.Source
generates its pure control steps, with explicit dynamic environments and
continuations. The existing finite universal table runs through those steps;
input preparation is primitive recursive and successful return is undecidable
under the framework's structural term numbering.
-/

@[expose] public section
