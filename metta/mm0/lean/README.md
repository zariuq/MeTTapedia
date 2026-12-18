# Typed Lean equality in MM0

Start with [the independent statements](examples.mm0), then read
[the rule signature](core.mm0) and [the proof applications](examples.mm1).
[dependencies.tsv](dependencies.tsv) lists the primitive proof rules and
hypotheses reached from each result in the compiler's MMU proof DAG.

The key judgment is `eq E n G a b A`. It asserts typed definitional equality
of `a` and `b` at `A`, in world `E`, with `n` universe parameters and local
context `G`. Typing is the diagonal. From a proof of `a ≡ b : A` we get
`b ≡ a : A` by symmetry, then `a ≡ a : A` by transitivity.
The first two exported theorems perform this argument in each direction.
The third transports the type of the right endpoint along a type equality.
[Derived.lean](../../../lean/mettapedia/Mettapedia/Languages/MM0/LeanLogic/Derived.lean)
proves that their actual MM0 witnesses check for every signature containing
the specified declarations.

There are 25 public results. Eighteen concern typed equality and seven
are structural tests. Every primitive is exercised. Each source witness is
checked again with only the rules it cites. The proof compiler's MMU
output must have the same dependencies as that witness. For example, the
empty selection case checks the default of level substitution without
claiming that an out-of-scope parameter is well formed.

## Primitive rules

Each `axiom` in the [MM0 specification](https://github.com/digama0/mm0/blob/0d414c0bfdaaeb7fea571895127abc1fa5a3d956/mm0.md)
is a rule of this object theory. Acceptance of an MM0 proof establishes
derivability from those rules. The correspondence with Lean has separate
proof obligations.

| Family | Count | Evidence required |
| --- | ---: | --- |
| Typed equality | 13 | Lookup, symmetry, transitivity, sort and constant equality, application, abstraction, product formation, conversion, beta, eta, proof irrelevance and an environment equation |
| Splitting and comparing levels | 29 | Parameter case, sign, evaluation under a mask, polynomial inequalities and coverage of both branches |
| Structural levels and lists | 9 | Index bounds, congruence, list lengths and elementwise equivalence |
| Universe instantiation | 16 | Selection, structural substitution on levels, lists and expressions |
| Opening a term binder | 5 | The variable, freshness, application and two binder cases |
| Context lookup | 2 | The declaration at the head or a reference to an earlier declaration |

`has` and `equation` are explicit assumptions about the world. The examples
with these premises are conditional. [World.lean](../../../lean/mettapedia/Mettapedia/Languages/MM0/LeanLogic/World.lean)
proves that any MM0 derivation of either kind of environment fact requires
that exact fact among the hypotheses. The test checks the fixed heads of
all declarations and the absence of definitions, and rejects an injected
lookup axiom. For a closed source environment and a licensed set of
hypotheses, the two reflection theorems recover the actual constant record
or equation from arbitrary MM0 proofs. An export of a closed environment
would also have to justify each of those facts from admission history.
On the shared fragment the intended interpretation requires closed
constant types and equations, well-scoped syntax and the stated universe
arity. An unrestricted axiom of falsehood breaks semantic consistency.

The binder argument of `lam` or `pi` is a native MM0 bound variable.
A formal of type `expr x` may depend on `x`. A formal of type `expr` in
that scope must be independent of it. Context lookup retains the names
of older variables. `subst` witnesses opening, and `instExpr` witnesses
universe instantiation. A fresh name is required when substituting
through a binder. Substitution cannot be justified by an external solver's
Boolean result.

For a non-reflexive comparison of levels, the producer enumerates masks.
Each parameter is zero or the successor of an unrestricted residual
parameter. This resolves every `imax`. Each leaf supplies inequalities in
both directions. The positive example `positiveImax` uses two independent
parameters. The reflexive path checks scope without enumerating masks.
`successor` distributes a shift through a join before the next shift.
`nestedSuccessor` exercises two shifts over the maximum of two variables.

## Reproduce the checks

Use `mm0-rs` and stock `mm0-c` on PATH. The tested upstream revision is
[0d414c0](https://github.com/digama0/mm0/tree/0d414c0bfdaaeb7fea571895127abc1fa5a3d956).
Compile `mm0-c/main.c` with its specification parser enabled. The following
minimal check runs from this directory. The final input is the separately
authored specification.

```sh
mm0-rs compile -W examples.mm1 examples.mmb
mm0-rs join examples.mm0 | mm0-c examples.mmb
```

For the full check, run the following from the Lean package directory.
`TCALC` names the directory with the two built Transform programs.
Omitting the final option skips only those two comparisons.

```sh
lake build Mettapedia.Languages.MM0.LeanLogic.Examples \
  Mettapedia.Languages.MM0.LeanLogic.World \
  Mettapedia.Languages.MM0.LeanLogic.Binding \
  Mettapedia.Languages.MM0.LeanLogic.UniverseCompleteness \
  Mettapedia.Tools.Formats.MM0.LeanLogic \
  Mettapedia.Languages.MM0.Kernel.ProofTheoryRestriction \
  Mettapedia.Languages.MM0.Formats.MMB.Decode \
  Mettapedia.Languages.MM0.SpecParserSoundness.Composition
lake env python3 ../../metta/mm0/lean/check.py --transform "$TCALC"
```

The check regenerates proofs in a temporary directory, verifies MMB commands,
compares each public declaration with its encoding and checks the raw
specification bytes against the binary unification streams and the original
source witnesses. The specification reader has a
[soundness theorem](../../../lean/mettapedia/Mettapedia/Languages/MM0/SpecParserSoundness/Composition.lean).
The gate also checks premise order, a shared beta proof, missing assumptions,
changed conclusions, a false level comparison and attempted capture.
`--update` refreshes the generated proofs and dependency inventory only
after these checks. Neither specification is generated.

### Direct binary production for Arena exports

In the Lean package directory, build the native producer and the replay
theorems. The example uses a fresh output directory and the two theorems
from tutorial 013.

```sh
lake build arenaMM0 Mettapedia.Languages.MM0.LeanLogic.ArenaReplay
theory=../../metta/mm0/lean
work=$(mktemp -d)
cp "$theory/core.mm0" "$work/core.mm0"
cp "$theory/alpha.mm0" "$work/base.mm1"
mm0-rs compile -W "$work/base.mm1" "$work/base.mmb"
source_file="$theory/arena/013_thmProof.ndjson"
producer=.lake/build/bin/arenaMM0
"$producer" --verify-mmb "$work/base.mmb" "$source_file" "$work/verified"
"$producer" --replay-claims "$work/verified/out.mmb" "$source_file"
mm0-c "$work/verified/out.mmb" < "$work/verified/out_joined.mm0"
```

Only the fixed library goes through MM1. The producer reconstructs each
derivation, transports it through the Lean-to-MM0 theory map, emits its
MMB instructions and releases the proof heap before the next theorem.
It buffers the decoded input, public table and proof bytes. The table
offsets are fixed at the end. `--bench-mmb BASE INPUT OUTPUT N` measures
in-memory production after a warmup. Its timings exclude startup,
library loading, writing and final verification.

`--verify-mmb` checks the result with the formal MMB machine, the
declaration licenses and stock `mm0-c`. `--replay-claims` checks supplied
bytes against the export without repeating proof reconstruction.
[The replay theorem](../../../lean/mettapedia/Mettapedia/Languages/MM0/LeanLogic/ArenaReplay.lean)
gives an MM0 derivation of each expected equality over the fixed theory.
Only earlier constants may license its world hypotheses. A proof that
directly cites a previous public theorem can be valid MM0 and still fail
this stronger check.

Replay covers the typed equality of a value with itself at the declared
type. Lean also requires a theorem type to be a proposition. The producer
checks this separately. For instance, `Prop : Type` is a valid typing
judgment, while Lean refuses `theorem t : Type := Prop`. The current
reader handles theorem declarations in its core expression fragment.
Unsupported declarations and exhausted search produce a decline.

## Scope of the results

The [compiler](../../../lean/mettapedia/Mettapedia/Languages/MM0/LeanLogic/Compiler.lean)
consumes proof-relevant Lean hypothetical derivations or search trees from
the authored Lean logic. [Implicit.lean](../../../lean/mettapedia/Mettapedia/Languages/MM0/LeanLogic/Implicit.lean)
also accepts an ordered Lean core proof graph with its exact context citations.
The same polymorphic identity is exported by both routes. The check compares
their proof texts. `Implicit.visit_order` proves that translation records
one entry per input node and resolves each ordered occurrence in the
original prefix. Repeating an index selects the same value. The MMU
check separately follows both uses of the same beta subproof in
`byTrans`. This example does not imply proof identity in general.

The [binding proofs](../../../lean/mettapedia/Mettapedia/Languages/MM0/LeanLogic/Binding.lean)
establish injectivity on well-scoped expressions and agreement of opening and
universe substitution up to alpha equivalence. The
[level proof](../../../lean/mettapedia/Mettapedia/Languages/MM0/LeanLogic/UniverseSoundness.lean)
establishes that successful synthesis implies well-formedness and equality
at every valuation. [Completeness](../../../lean/mettapedia/Mettapedia/Languages/MM0/LeanLogic/UniverseCompleteness.lean)
proves the converse for witness production. A proof that every such witness
passes the target checker is a further obligation. Successful checked translations carry both a source
judgment and a proof of the encoded conclusion in the supplied target theory.

General totality and reflection remain open. A different choice of bound
names may require an explicit renaming before an MM0 application succeeds.
In particular, semantic alpha equivalence by itself cannot change a literal
MM0 conclusion. General preservation of sharing by the external serializer
also remains open. The extended declaration language has separate obligations.
