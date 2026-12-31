module

public import Mettapedia.OSLF.NativeTypes.Product.Query
public import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public import Mettapedia.OSLF.NativeTypes.Product.Export
public import Mettapedia.OSLF.NativeTypes.Product.AcceptanceRows
public import Mettapedia.OSLF.NativeTypes.Product.CertifiedForms
public import Mettapedia.OSLF.NativeTypes.Product.RhoQueries
public import Mettapedia.OSLF.NativeTypes.Product.RhoDepth
public import Mettapedia.OSLF.NativeTypes.Product.LabelledQueries
public import Mettapedia.OSLF.NativeTypes.Product.LanguageRows
public import Mettapedia.OSLF.NativeTypes.Product.FormerRows
public import Mettapedia.OSLF.NativeTypes.Product.ReaderParityControls
public import Mettapedia.OSLF.NativeTypes.Product.ScopeCoverage
public import Mettapedia.OSLF.NativeTypes.Product.OwnershipControls
public import Mettapedia.OSLF.NativeTypes.Product.WorldQuestions
public import Mettapedia.OSLF.NativeTypes.Product.FileRoundTrip

/-!
# Executable OSLF as a product

- `Query`: the command-line front door: terms, types, labels and formulas as S-expressions, read and printed; settings
  (premise fuel, the bound of the finder's hint search); canonical forms for languages with bags; answers resumed across
  budgets; matrix rows checked against expected answers. Answers are asked of the language with its fitting scoped
  steps as congruences, and hold of the language read from the file (`answerWith_proved`, `answerWith_refuted`).
- `ModuleInput` reads ordinary rewrites and typed root observations, checks subjects and runs single questions and matrices.
- `Export`: languages as `.module` files, each row as it is: anonymous binders and substitutions as such, and rows
  that declare their binding with the binder names whose reduction is the declaration.
- `AcceptanceRows`: the acceptance matrix's rows as the executable's matrix, each reading back from its text.
- `CertifiedForms`: canonical forms proved for one language (π, ambients, ρ, the grids modulo `A = B` and
  `Wrap x = x`), used for that language, along decidable language equality.
- `FileRoundTrip`: each language with certified forms, written as a file and read as the executable reads it, is
  that language.
- `RhoQueries` pins the reflective reading of ρ at all positive premise fuels and proves the truth
  and falsity corresponding to its two kinds of conclusive answer.
- `RhoDepth` computes a sufficient budget for finite spatial and plain modal observations
  and proves they are decided at every such budget on admitted ρ terms.
- `LabelledQueries` recognizes the forward fragment in which the paths of ρ rule witnesses
  can be eliminated, with the original plain queries reused at each budget.
- `ScopeCoverage` checks the rule alignment inventory of the shipped presentations before and after
  their congruence elaboration.
- `OwnershipControls` exercises fresh allocation in an explicit world and lexical scope in a
  parallel bag with and without a step under a restriction.
- `LanguageRows`: the tree's instance languages (λ, TinyML, a Petri net, Peano arithmetic in λΠ modulo, π, CCS,
  ambients, ρ) asked as the executable asks them, every one written to the executable's matrix and run from its file.
- `WorldQuestions` asks about revision, conflicting observations and zero evidence
  using the same five core rules as the WM calculus.
- `FormerRows`: the matrix grown to formers × languages: every former a language's signature supports, at its sample
  terms, with the library's answers, and the coverage of each former by proved and refuted rows.

The executable itself is `lake exe oslf` (`Product.Main`).
-/

@[expose] public section
