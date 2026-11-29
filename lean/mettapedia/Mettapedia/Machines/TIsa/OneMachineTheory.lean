import Mettapedia.Languages.MeTTa.SpaceTheory
import Mettapedia.Machines.TIsa.Derivation.Conditions.RecipeCatalogue
import Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeGuardExamples
import Mettapedia.Machines.TIsa.Derivation.Conditions.ClosedSelectionExamples
import Mettapedia.Machines.TIsa.StoreInstructions.ConditionCursorExamples
import Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrameExamples
import Mettapedia.Machines.TIsa.StoreInstructions.RegisterProgramExamples
import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceNativeExamples

/-!
# Theory of the shared MeTTa machine

The dialects present their own rules and observations. The shared machine
has recipes for specializing a reached region, and prepared native
instructions for conditions, register regions, and scoped choices.
-/
