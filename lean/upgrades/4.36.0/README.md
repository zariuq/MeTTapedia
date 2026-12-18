# Lean 4.36.0 dependency sources

`externals.json` records source fingerprints and migration patches for the
`leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`, commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) upgrade profile.

The ordinary Lake manifest uses thirteen external repositories. Five use
the pinned sources directly.

- `externals/TauCeti` (`v4.36.0`)
- `externals/cslib` (`v4.36.0`)
- `externals/PolyFun`
- `externals/certifyingDatalog`
- `externals/provenance`

Two are already on Lean 4.36 at their pinned revisions and need additional
sources for Mettapedia's module imports.

- `externals/lean4lean` provides the typing judgment and environment.
  At `23fd034`, upstream leaves `VInductDecl.WF` and `VEnv.addInduct`
  unspecified. The first overlay,
  `patches/externals--lean4lean-mettapedia-inductive-blocks.patch`,
  is MeTTapedia's inductive extension. It applies directly to the pinned
  revision and includes the proof of `VEnv.addInduct_WF`. The remaining
  overlays adapt the modules and add further theory. Apply them in the
  manifest's order to reproduce the library dependency.

  The extension uses the `Lean4Lean` namespace to fit the environment
  interface. The block specification over MeTTapedia expressions and
  the embedding theorem `Spec.Block.wf_ofV_iff` live in
  `Mettapedia.Languages.Lean.Spec`. The theorem relates two representations
  of the extension. Checking block acceptance against Lean's kernel
  requires separate evidence.
- `externals/spectral-books` supplies the modular OAI import closure used
  by the asymptotic spectrum development.

Six use a migration patch, followed by any recorded module overlays.

- `externals/Foundation`
- `externals/exchangeability`
- `externals/Metatheory`
- `externals/ordered_semigroups`
- `standalone/ks-foundations-of-inference`
- `standalone/mm-lean4`

`../../bootstrap_local_repos.sh` preserves existing checkouts. For each
fresh checkout it fetches the pinned base revision, applies any migration
patch and overlays in order, and checks the resulting fingerprints.
`--with-leatta` also prepares the optional LeaTTa integration.

Run these checks from the directory containing `replay.py`.

```sh
python3 replay.py --verify-required
python3 test_replay.py
# Only for checkouts prepared with --with-leatta
python3 replay.py externals/LeaTTa --verify
```

`--verify` checks the effective source fingerprints read-only.
`--verify-required` checks every external path dependency in the ordinary
manifest. For an existing editable checkout, inspect any differences before
replaying patches.

`--apply` starts at the migration base. `--prepare` starts at the published
overlay base and applies just the compatibility overlays. Both require a
clean checkout before applying patches. With no mode flag, replay tests the
patches in a private Git index and object store.

## Verification records

`verification.json` and `verified-modules.txt` describe the original
2026-11-30 migration run. `supplemental-targets.txt` lists additional
targets identified during the cutover. To check the current checkout,
run `replay.py --verify-required` and use `lake --no-build build` with the
desired targets from `../../mettapedia`.

## Migration tools (`tools/`)

- `tools/lean436_migrate.py` — build-log error clustering (`diagnose`),
  dry-runnable regex codemods (`codemod`), and `git diff` soundness auditing
  (`audit`).
- `tools/fix_deprecations.py` (with `tools/test_fix_deprecations.py`) — exact
  position-anchored Lean 4.36 deprecation rewriter driven by compiler diff
  hints (`--apply` writes changes; default is dry-run).
- `tools/verify_statements.py` and `tools/dump_decls.lean` — DAG-memoized
  kernel declaration type-hash comparator between two Lean builds, normalized
  modulo recorded Lean/Mathlib `4.33 → 4.36` constant renames.
