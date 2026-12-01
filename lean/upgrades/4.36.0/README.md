# Lean 4.36.0 dependency sources

`externals.json` records source fingerprints and migration patches for the
`leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`, commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) upgrade profile.

Six required repositories are pinned directly to clean upstream `v4.36.0`
commits with zero-byte patches:

- `externals/TauCeti` (`v4.36.0`)
- `externals/cslib` (`v4.36.0`)
- `externals/PolyFun`
- `externals/certifyingDatalog`
- `externals/lean4lean`
- `externals/provenance`

Six required repositories carry recorded forward-port migration patches over
their pinned bases:

- `externals/Foundation`
- `externals/exchangeability`
- `externals/Metatheory`
- `externals/ordered_semigroups`
- `standalone/ks-foundations-of-inference`
- `standalone/mm-lean4`

`../../bootstrap_local_repos.sh` preserves existing checkouts. For a fresh
checkout it fetches and pins each recorded base revision (falling back to
`upstream` and upstream tags where needed), then runs `replay.py --verify` on
the clean upstream repositories and `replay.py --apply` on the forward-ported
repositories to apply the recorded patch and verify every tracked source
fingerprint.

From this directory:

```sh
python3 replay.py --verify-required
python3 replay.py externals/Foundation --verify
python3 replay.py externals/Foundation --apply
python3 test_replay.py
```

`--verify` is read-only and checks the effective source fingerprints. `--apply`
requires a clean checkout at the recorded base revision, replays the migration
patch, and verifies all resulting source fingerprints without modifying dirty
working trees. With no mode flag, patches are dry-run tested in a private index
and object store leaving the working tree, index, and object store unchanged.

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
