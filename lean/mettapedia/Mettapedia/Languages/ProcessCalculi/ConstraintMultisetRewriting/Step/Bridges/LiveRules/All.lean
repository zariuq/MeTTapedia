module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.LiveRules.Controls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.LiveRules.OpeningControl
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.LiveRules.CodeReading
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.LiveRules.WritebackControls

/-!
# Verified bridges for the released rule-occurrence candidate

The persistent profile has exact actual run correspondence, final readouts,
origin-word preservation and finite canonical run fibres. Consumed rules
that write themselves back have a strong correspondence with one spare rule
identity. Optional code-reading certificates are instantiated by the actual
relay and publisher. None of these laws identifies arbitrary live-rule
updates with a fixed program, or changes the candidate's commitment grain.
-/

@[expose] public section
