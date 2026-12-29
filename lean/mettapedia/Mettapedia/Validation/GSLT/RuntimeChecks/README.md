# Retired GSLT implementation checks

The programs here once read concrete results of compiler and runtime runs.
They are outside the mathematical development, the source reader build and
the CeTTa suites. The archived formats and commands are unmaintained.

## Candidates for retirement review

* `gslt_replay_corpus.lean` and `replay_gslt_coverage.py` connected captured
  answers to a batch driver.
* `CheckAuthoredMotion.lean`, `CheckDiagramSeparation.lean`,
  `CheckFamilyAnswers.lean`, `CheckInputPositions.lean` and
  `CheckModalReceipts.lean` were specialized drivers.
* In the parent directory, `SharedProofTable`, `SharedFirings` and
  `SharedFields` handled the encoding of shared proof terms.
  `FamilyAnswers`, `ReceiptGraph`, `MovementAnswers` and `JudgmentAnswers`
  interpreted concrete execution output. Review their direct clients and
  any reusable declarations before pruning.

The `retired_clients` column of `scripts/gslt_module_index.py` records
dependencies of these Lean drivers. It includes shared mathematics and
examples. A dependency can have other clients or independent mathematical
value. Preservation decisions require review of its declarations.

## Active source and mathematical interfaces

The [compiler guide](../../../GSLT/Compilation/Correctness/README.md)
follows an authored example through the source and semantic layers.
The active readers use `GSLT.LanguageDef.ModuleSource` and
`GSLT.Compilation.Correctness`. File and format adapters live in
`Tools.Formats.GSLT`. The source of a question, its providers and its
written interpretation are inputs to the mathematics.
