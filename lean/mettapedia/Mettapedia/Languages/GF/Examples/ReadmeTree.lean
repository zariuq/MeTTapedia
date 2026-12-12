/-
Compatibility shim.
Canonical location: `Mettapedia/DocText/ReadmeTree.lean`.
-/
module

public import Mettapedia.DocText.ReadmeTree

@[expose] public section

namespace Mettapedia.Languages.GF.Examples.ReadmeTree

export Mettapedia.DocText.ReadmeTree (ReadmeBlock renderDoc)

end Mettapedia.Languages.GF.Examples.ReadmeTree
