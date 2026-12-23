# Lean's declarative core in MeTTapedia

The package `lean4lean_model` presents the core of
[lean4lean](https://github.com/digama0/lean4lean) to Lean's module system.
It supplies the `Lean4Lean` namespace used by MeTTapedia. Use one provider
of these module names in a Lake workspace.

## Sources

* **Lean4LeanSources** reads the Git commit in `REVISION`. The upstream
  sources use the legacy import system. Lean 4.36 requires dependencies
  of a `module` to be modules themselves. `prepare.py` writes generated
  modules under `upstream/`. It adds visibility declarations, separates
  quotation helpers from elaborators, and imports just the definition
  of weak-head reduction and its notion of a major premise for the
  conditional reduction comparison. It omits the standardization proof,
  the unfinished injectivity and unique-typing developments, and the
  implementation verification layer.
* **Lean4LeanModel** contains the mathematical extensions as ordinary
  sources under `Lean4Lean/`. Upstream leaves inductive admission open.
  The local `Theory/VDecl.lean` describes block data, `Theory/Inductive.lean`
  defines admission and `Theory/Typing/InductiveLemmas.lean` proves that
  admission preserves ordering. `Theory/Typing/RuleParameters.lean`
  records the hypotheses of the conditional reduction comparison.

The theorem `Spec.Block.wf_ofV_iff` in the main project relates two
representations of this extension. Its scope is the model. Relating a
particular executable implementation to the model requires separate evidence.

## Preparation and updates

The main bootstrap invokes the first command. To refresh just this package,
run these commands in this directory.

```sh
python3 prepare.py --fetch
python3 prepare.py --check
lake build
lake env lean Audit.lean
python3 test_prepare.py
```

Use Python 3.11 or later and Git. Preparation reads the pinned commit
directly from Git objects, even when an existing checkout has local edits.
If the commit is missing, `--fetch` fetches it into a bare cache in
`.lake/`. No upstream working files or branches are changed.

To try a new upstream commit, update the full hash in `REVISION`, check
the toolchain and review changes to the imported definitions and the
inductive interfaces. Regenerate, rebuild and rerun the dependent proofs.
The source lists in `lakefile.toml` separate the two libraries. Edit local
proofs in `Lean4Lean/` and update import adaptations in `prepare.py`.
