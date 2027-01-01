# From Lean to Micromath

For the Lean theorem `identity (p : Prop) (h : p) : p := h`, the compiler
asks two questions. Does the statement denote a proposition? Does the
proof belong to the set interpreting that proposition?

For each question, the compiler produces a Micromath challenge (`.umd`)
and an answer (`.ump`). The challenge comes from the declaration.
[Micromath](https://git.olsak.net/mirek/Micromath) checks the answer
against it. [CeTTa](https://github.com/zariuq/CeTTa/tree/lean-arena) independently
replays the proof instructions.

## Try the identity theorem

From the MeTTapedia root, set `CETTA_ROOT` and `MICROMATH` to the absolute
paths of the two source checkouts. Use a CeTTa revision with
`tools/lean_evidence.py`. You will need the project's Lean toolchain,
Python 3.11 or newer, a C compiler, the GMP development headers, GNU Make
and the [MM0 tools](https://github.com/digama0/mm0)
`mm0-rs` and `mm0-c` on your path.

```sh
(cd lean/mettapedia && lake build leanEvidence leanMicromath)
make -C "$CETTA_ROOT" proof-checkers
tools=MettaKernel/Curriculum/Micromath
python3 "$tools/check_lean_compiler.py" --micromath "$MICROMATH" \
  --cetta "$CETTA_ROOT/cetta" --output identity-run --mutations \
  "$CETTA_ROOT/examples/lean/identity.ndjson" \
  --no-proof "$CETTA_ROOT/examples/lean/wrong-witness.ndjson"
```

Choose a fresh output directory for each run. In `identity-run/counts.jsonl`
look for four records with `instructions` and `"cetta": true`. They cover
formation and typing under the default and finitary axiom profiles.
Renaming a bound variable preserves both files. Changing the proof in
the declaration changes the typing question, and the old answer fails.

The compiler supports a fragment of Lean. Inspect each record. A
`declined` record supplies no proof, even if the command succeeded. A
missing input, a failed tool or a failed mutation control makes the
command fail. Checking a particular answer establishes that Micromath
judgment under the challenge's assumptions. General correctness of the
translation is a separate question.

## Try a smaller answer

The optional [Four Colour proof tools](https://github.com/godelclaw/MeTTapedia/tree/fbcf6950d2e758aa2900e5f170033f138daf8cfd/tools/fourcolor/micromath/full)
reorder independent inferences and reuse proved equations. Set
`FOUR_COLOUR` to the directory containing `schedule.cpp` and `compose.cpp`
at the linked revision.

```sh
mkdir proof-tools
c++ -std=c++17 -O1 "$FOUR_COLOUR/schedule.cpp" -o proof-tools/schedule
c++ -std=c++17 -O1 "$FOUR_COLOUR/compose.cpp" -o proof-tools/compose
python3 "$tools/check_lean_compiler.py" --micromath "$MICROMATH" \
  --cetta "$CETTA_ROOT/cetta" --output smaller-run --mutations \
  --compact-with proof-tools/schedule proof-tools/compose \
  "$CETTA_ROOT/examples/lean/identity.ndjson"
```

The original answer stays in place. The driver writes a `.compact.ump`
only when both checkers accept a shorter proof against the original
challenge and the final equation is unchanged. The `compact` field
records `checked`, `unchanged` or `unsupported`. The external tools use
32-bit operands.

## Read the proof in Dedukti

With [Dedukti](https://github.com/Deducteam/Dedukti) installed as `dk`,
turn the original typing answer into a Dedukti proof and check it.

```sh
pair=identity-run/identity/default-identity-typing
python3 "$tools/check_micromath_dedukti.py" --upstream "$MICROMATH" \
  --cetta "$CETTA_ROOT/cetta" --output identity-dk "$pair.umd" "$pair.ump"
"$CETTA_ROOT/cetta" --no-results --lang petta \
  "$CETTA_ROOT/tools/check_dedukti.metta" --reader parser \
  "$CETTA_ROOT/runtime/checkers/dedukti.tcalc" identity-dk/Solution.dk
```

`Challenge.dk` contains the imported equations. The last theorem in
`Solution.dk` states the equation delivered by the proof. To compare the
shorter proof, repeat the commands with the same `$pair.umd`, the
`smaller-run/identity/default-identity-typing.compact.ump` answer and a
fresh Dedukti output directory.
