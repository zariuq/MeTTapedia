module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Earlier
public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Resolution
public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Controls
public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.References

/-!
# Declaration admission and use

* `LeanDeclarations.module` presents the admission obligations. Its premises
  are interpreted by the earlier and revised specifications. The resulting
  extensions are exactly the steps of the respective judgments. This is a
  contract for a checker. The page alone does not compute those premises.
* `Revised.Builds` accumulates a finite library. Each approved declaration
  publishes its records and just the enabled equations. Looking up a
  previously issued name recovers the same visible record after extension.
* `LeanConstants.module` gives direct inferences for ordinary safe declarations
  in an article, with a choice between sealed and open assumptions and
  structural level equality. Its generated proof checker can only read an
  issued judgment from the hypotheses of its request. The entry point is
  `checked` on a closed article with the requested policy. A derivation of
  `admitted` by itself gives no authority to refer to a name.

The two pages have different scopes. The theorem about the origin of
issued judgments does not establish full correspondence between article
checking and declaration admission.
-/
