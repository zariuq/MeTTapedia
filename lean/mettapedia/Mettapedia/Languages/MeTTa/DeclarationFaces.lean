module

public import Mettapedia.Languages.MeTTa.DeclarationFaces.Syntax
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Termination
public import Mettapedia.Languages.MeTTa.DeclarationFaces.LexicographicDescent
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Sorting
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Admission
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Confluence
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Faces
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Agreement
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Controls
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Intensional
public import Mettapedia.Languages.MeTTa.DeclarationFaces.IntensionalOrthogonal
public import Mettapedia.Languages.MeTTa.DeclarationFaces.DataInVOmega
public import Mettapedia.Languages.MeTTa.DeclarationFaces.CollectionTypes
public import Mettapedia.Languages.MeTTa.DeclarationFaces.Comprehension
public import Mettapedia.Languages.MeTTa.DeclarationFaces.TypedTransforms
public import Mettapedia.Languages.MeTTa.DeclarationFaces.GSLTPresentation
public import Mettapedia.Languages.MeTTa.DeclarationFaces.WeakOrthogonality
public import Mettapedia.Languages.MeTTa.DeclarationFaces.DeterministicLane

/-!
# One declaration, three faces

A MeTTa declaration of first-order data and functions (type declarations and equations) has an
operational face (MeTTa evaluation: every matching equation, results as a multiset, unmatched calls
inert), an intensional face (sorting, and the theory of the λΠ-calculus modulo rewriting that
receives the equations as rewrite rules), and an extensional face (each sort denotes its data, a set
of hereditarily finite trees; each function the unique solution of its equations).

`Admission.admit` decides when a declaration carries all three; `Agreement.Admitted.faces_agree`,
`Intensional`, `IntensionalOrthogonal` and `Faces` prove that they agree for every admitted
declaration, under every evaluation strategy, relative to the declaration's scope. Collections,
comprehensions, typed transforms and the reading as a GSLT presentation extend the same
declarations.
-/

@[expose] public section
