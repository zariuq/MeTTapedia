# Lean 4.36.0 dependency sources

`externals.json` records source fingerprints and migration patches for the
`leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`, commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) upgrade profile.

The ordinary Lake manifest uses twelve external path dependencies. Five use
the pinned sources directly.

- `externals/TauCeti` (`v4.36.0`)
- `externals/cslib` (`v4.36.0`)
- `externals/PolyFun`
- `externals/certifyingDatalog`
- `externals/provenance`

One needs additional sources for MeTTapedia's module imports.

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
manifest and checks the [local Lean model](../../lean4lean-model/README.md)
against its own pin. The `externals/lean4lean` entry and its patches record
the earlier migration at `23fd034`. Bootstrap no longer applies them.
For an existing editable checkout, inspect any differences before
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
