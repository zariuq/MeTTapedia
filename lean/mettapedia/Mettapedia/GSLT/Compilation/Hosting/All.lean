module

public import Mettapedia.GSLT.Compilation.Hosting.Measures
public import Mettapedia.GSLT.Compilation.Hosting.FlatRoot
public import Mettapedia.GSLT.Compilation.Hosting.Bag
public import Mettapedia.GSLT.Compilation.Hosting.BagInterchange
public import Mettapedia.GSLT.Compilation.Hosting.SourceSemantics
public import Mettapedia.GSLT.Compilation.Hosting.Queries
public import Mettapedia.GSLT.Compilation.Hosting.Binders
public import Mettapedia.GSLT.Compilation.Hosting.DemandRunCollapse
public import Mettapedia.GSLT.Compilation.Hosting.DemandRunCollapseRho
public import Mettapedia.GSLT.Compilation.Hosting.DemandRoute
public import Mettapedia.GSLT.Compilation.Hosting.NativePlacementControl
public import Mettapedia.GSLT.Compilation.Hosting.Index
public import Mettapedia.GSLT.Compilation.Hosting.SortedControls
public import Mettapedia.GSLT.Compilation.Hosting.DemandSaturation
public import Mettapedia.GSLT.Compilation.Hosting.ReadOnly
public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Placement
public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Blocks
public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Correspondence
public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Measures
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Correspondence
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Measures
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Readiness
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Boundaries
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Replacing
public import Mettapedia.GSLT.Compilation.Hosting.Premises.NestedPerRule
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ComputedTables
public import Mettapedia.GSLT.Compilation.Hosting.Premises.FormedInferences
public import Mettapedia.GSLT.Compilation.Hosting.Premises.KeptAnswers
public import Mettapedia.GSLT.Compilation.Hosting.Premises.AbsentAnswers
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Recognizer
public import Mettapedia.GSLT.Compilation.Hosting.Soup.NonPrincipal
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Compiler
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Derivation
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Renaming
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correspondence
public import Mettapedia.GSLT.Compilation.Hosting.Soup.DerivedRho
public import Mettapedia.GSLT.Compilation.Hosting.Soup.CriteriaDecidable
public import Mettapedia.GSLT.Compilation.Hosting.Soup.OwnControls
public import Mettapedia.GSLT.Compilation.Hosting.Soup.CanonicalInstances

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

The parallel composition of a definition that `Soup/` accepts is itself a space (`Soup.own_of_accepted`): its terms and
the spaces of their atoms have the same steps and runs, up to the equations (`Soup.OwnSteps.classes`), so no transform
has to open a composition. If each equation says that one constructor cancels another, atoms in their canonical form are
compared as they are written (`Soup.OwnSteps.canonicalSpaces`). `Soup/OwnControls` shows for each condition what goes
wrong without it.

`Premises/WellModedInferences` and `Premises/FormedInferences` are about inferences whose judgments have an input and an
output. They have no index entry. If every premise asks only with what is known before it, then matching alone finds
every answer (`Premises.ModedInferences.evaluation_iff`), and sorts need to be checked only once, where the
inferences are read (`Premises.ModedInferences.evaluation_iff_checked`). `Premises/KeptAnswers` says how long an answer,
a refusal and what rests on an absence stay right while inferences and atoms come and go
(`Premises.ModedInferences.Keeps`).
-/

@[expose] public section
