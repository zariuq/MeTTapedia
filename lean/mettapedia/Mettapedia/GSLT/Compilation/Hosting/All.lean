import Mettapedia.GSLT.Compilation.Hosting.Measures
import Mettapedia.GSLT.Compilation.Hosting.FlatRoot
import Mettapedia.GSLT.Compilation.Hosting.Bag
import Mettapedia.GSLT.Compilation.Hosting.BagInterchange
import Mettapedia.GSLT.Compilation.Hosting.SourceSemantics
import Mettapedia.GSLT.Compilation.Hosting.Queries
import Mettapedia.GSLT.Compilation.Hosting.Binders
import Mettapedia.GSLT.Compilation.Hosting.DemandRunCollapse
import Mettapedia.GSLT.Compilation.Hosting.DemandRunCollapseRho
import Mettapedia.GSLT.Compilation.Hosting.DemandRoute
import Mettapedia.GSLT.Compilation.Hosting.NativePlacementControl
import Mettapedia.GSLT.Compilation.Hosting.Index
import Mettapedia.GSLT.Compilation.Hosting.SortedControls
import Mettapedia.GSLT.Compilation.Hosting.DemandSaturation
import Mettapedia.GSLT.Compilation.Hosting.ReadOnly
import Mettapedia.GSLT.Compilation.Hosting.Restriction.Placement
import Mettapedia.GSLT.Compilation.Hosting.Restriction.Blocks
import Mettapedia.GSLT.Compilation.Hosting.Restriction.Correspondence
import Mettapedia.GSLT.Compilation.Hosting.Restriction.Measures
import Mettapedia.GSLT.Compilation.Hosting.Nested.Correspondence
import Mettapedia.GSLT.Compilation.Hosting.Nested.Measures
import Mettapedia.GSLT.Compilation.Hosting.Nested.Readiness
import Mettapedia.GSLT.Compilation.Hosting.Nested.Boundaries
import Mettapedia.GSLT.Compilation.Hosting.Nested.Replacing
import Mettapedia.GSLT.Compilation.Hosting.Premises.NestedPerRule
import Mettapedia.GSLT.Compilation.Hosting.Premises.ComputedTables
import Mettapedia.GSLT.Compilation.Hosting.Soup.Recognizer
import Mettapedia.GSLT.Compilation.Hosting.Soup.NonPrincipal
import Mettapedia.GSLT.Compilation.Hosting.Soup.Compiler
import Mettapedia.GSLT.Compilation.Hosting.Soup.Derivation
import Mettapedia.GSLT.Compilation.Hosting.Soup.Renaming
import Mettapedia.GSLT.Compilation.Hosting.Soup.Correspondence
import Mettapedia.GSLT.Compilation.Hosting.Soup.DerivedRho
import Mettapedia.GSLT.Compilation.Hosting.Soup.CriteriaDecidable

/-!
# The hostings of source classes on steps

Read `Hosting.Index` first. It has one entry type per source class (`Index.SourceClass.Entry`), a structure whose
fields are theorems about the class's hosting (the hosting, the measures of `Hosting.Measures` it meets, the state
structure of the class and, on the step of a program at one frame, the point of that step on the axes of the family of
steps). The value of each entry (`Index.entry`) is built from the theorems of the module that proves it.

To host a language, find its class in the index and use that entry. To host a class the index does not cover, add an
entry for the class to the index, in the form the index describes; do not add a placement beside it. A hosting on
another step is an entry of its own, related to the existing entries by theorems.

`Restriction/` (the pi-calculus with restriction, without replication, on the step that issues names from a ledger),
`Nested/` (mobile ambients with restriction, without replication, on the store of nested worlds, where an ambient is a
world that moves with everything inside it), `ReadOnly` (positive range-restricted rules on the set store), `Premises/`
(rules with step premises on the set store, and on nested worlds where a move replaces the world of its run) and `Soup/`
(soup presentations, by the program computed from the presentation) have index entries. `Soup/` refuses presentations
whose reactions do not match principally, with a witness for each refusal, and proves the hosting once for every
presentation in its class (`Soup.soupHosting`), with prefix CCS and the reflective calculus as instances. The limits of
structural hosting are in `Limits/`, cited by the index.
-/
