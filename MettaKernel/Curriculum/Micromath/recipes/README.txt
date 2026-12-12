Dedukti recipes for Micromath
============================

A recipe is a typed proof of one or more pointwise equalities. Its arguments
are binary operations and already checked equations. A call publishes the
live conclusions of its block. The ordered primitive witness remains
available for replay, including repeated uses of a premise.

Start with a registered challenge snapshot, its captured declaration
manifest, and a stock proof replayed through the CeTTa receipt reader in the
parent directory. The prototype learns blocks of two through nine primitive
inferences. The Dedukti source fragment admits named compositions and
explicit proof bindings. The initial theory comes from the registered
challenge. Proof-time opaque declarations are outside this source fragment.

From the Micromath curriculum directory, pass a fresh output directory.

  python3 recipes/check_exchange.py \
    --challenge "$challenge" --declarations "$manifest" \
    --wire "$wire" --journal "$receipts" --layout "$native_proof" \
    --stock "$micromath" --dedukti "$dk" --output "$out" \
    --rulec "$rulec" --cetta-source "$cetta_source"

The final two options enable the paper-rule differential route. The stock
source directory must contain the built check-solution executable. The
layout can be the source proof or a raw slot reallocation of that proof.

The runner checks the source in Dedukti and checks each expansion in stock
Micromath against the same snapshot. It compares all primitive instructions,
their ordered premise occurrences, and their symbolic leaves. The generated
RecipeCertificates.lean states each expansion over Micromath's existing
primitive inference evaluator. Run it from the Mettapedia Lean project.

  lake env lean "$out/RecipeCertificates.lean"

The specialized checker reads the package with its embedded recipe dictionary.
Supply an additional output argument to emit the primitive proof.

  "$out/recipe-check" "$challenge" "$out/proof.mir"
  "$out/recipe-check" "$challenge" "$out/proof.mir" "$out/replay.ump"
  "$micromath/check-solution" "$challenge" "$out/replay.ump"

The source adapter is an untrusted proof producer. Its output has to pass
the independent checker. The generated paper rules and specialized checker
are experimental implementations. The Lean equations certify the recipe
expansions. Testing compares the executable paths on the submitted proof.
