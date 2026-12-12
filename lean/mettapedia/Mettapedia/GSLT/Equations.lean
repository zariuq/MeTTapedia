module

public import Mettapedia.GSLT.Equations.AtomicMatcher
public import Mettapedia.GSLT.Equations.CandidateSelection
public import Mettapedia.GSLT.Equations.RecipeMatching
public import Mettapedia.GSLT.Equations.RelationalPlan
public import Mettapedia.GSLT.Equations.ClassChange
public import Mettapedia.GSLT.Equations.LinearRead
public import Mettapedia.GSLT.Equations.SelectiveCursor
public import Mettapedia.GSLT.Equations.Preference
public import Mettapedia.GSLT.Equations.PreferredSection
public import Mettapedia.GSLT.Equations.PostingInformation
public import Mettapedia.GSLT.Equations.MixedRadix

/-! # Scoped equality: matching, presentations, and occurrence data

These are theories of distinct operations. A presentation chooses spelling;
a class key tests equality; a recipe query asks how a class can be built;
an occurrence cursor observes stored positions. A dense class number does
not authorize confusing any of these. Concrete controls and worked
instances are in `Mettapedia.GSLT.Equations.Examples`.
-/

@[expose] public section
