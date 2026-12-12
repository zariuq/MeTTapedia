module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexTyped
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Substitution

/-!
# π's static theory is closed under substitution

The closure is the restriction-block theory's at π's blocks (`RestrictionBlocks.sortedEquiv_substitute`). A received
datum is a name, so a reception keeps equivalent continuations equivalent (`RestrictionBlocks.sortedEquiv_instantiate`).
-/

@[expose] public section
