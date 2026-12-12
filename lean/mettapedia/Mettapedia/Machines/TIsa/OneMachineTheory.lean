module

public import Mettapedia.Languages.MeTTa.SpaceTheory
public import Mettapedia.Machines.TIsa.Derivation.Conditions.RecipeCatalogue
public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeGuardExamples
public import Mettapedia.Machines.TIsa.Derivation.Conditions.ClosedSelectionExamples
public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionCursorExamples
public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrameExamples
public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterProgramExamples
public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceNativeExamples

/-!
# Theory of the shared MeTTa machine

The dialects present their own rules and observations. The shared machine
has recipes for specializing a reached region, and prepared native
instructions for conditions, register regions, and scoped choices.
-/

@[expose] public section
