Learning the curriculum

Start at curriculum/README.txt. The numbered lessons follow the existing
ITP appendix, beginning with equality and induction. Run one from the
curriculum directory with python3 run.py 01. coverage.tsv identifies the
source theorem, the checked exercise and the open boundaries of each rung.

Proofs in Transform

The two example files are directly readable by CeTTa's .tcalc backend. The
author writes local names and proof operations. A separate set of Transform
rules elaborates requests and produces evidence. A caller can replay that
evidence in independent receivers.

Binary operations

    (binary f)
    (define (opposite x y) (f y x))
    (define (twice a b) (opposite b a))
    (prove involution (x y) (= (twice x y) (f x y)) refl)

Binary symbols stand for arbitrary operations on a carrier. Equality means
equality at every pair of arguments. Definitions use earlier symbols and may
contain nested applications. The two distinct formal names scope over the
body. Transparent definitions can be unfolded by the proof producer.

Use refl for equality by computation, (symm NAME) for symmetry and
(trans LEFT RIGHT) for transitivity. The latter two cite earlier theorems.
Transform retains ordered citations (including repetitions). It supplies
conversion evidence for endpoints that match after unfolding. Application
evidence is shared by operation and ordered argument pair.

The Micromath receiver reads the Transform evidence, calls its stock kernel
for definitions, projections, reflexivity and substitutions, and compares
the resulting theorem slot with the author's pointwise claim. The author
supplies no slots, symbol numbers or axioms. The same source can be printed
as Agda, Lean or Rocq definitions and checked by those provers.

Dependent transport

    (given B (family A))
    ...
    (given p (= x y))
    (given q (= y z))
    (given u (B x))
    (prove moved (B z) (transport q (transport p u)))

Here B is a type family. Transport derives the family and both endpoints at
each application. A result can be cited by name in a later proof. The full
parameter telescope is in transport.tcalc. Agda (safe, without K), Lean
and Rocq check the resulting terms via their native equality eliminators.
This presentation covers variables, the specified families, equality between
parameters and transport. The binary Micromath interpretation has a different
domain.

The reverse test in reflection/ starts from each source prover's elaborated
definition. It recognizes its transport primitive and bound-variable ports
on the same eight-parameter interface. It recovers the carrier, motive,
endpoints and both operands. Transform rechecks these fields and the expected
goal before a proof is printed back and checked again by the originating
system. Changing an intermediate index is a refusal.

Running the examples

    python3 check.py exchange.tcalc
    python3 check.py transport.tcalc
    python3 check.py --emit lean exchange.tcalc
    python3 check.py --emit micromath exchange.tcalc
    python3 check.py --ledger exchange.tcalc
    python3 readback.py
    python3 controls.py
    python3 scoped-conversion/recheck.py

Set CETTA, LEAN, ROCQ or AGDA to select an executable. Set MICROMATH_ROOT to
a checkout containing the stock kernel.c. The example uses cc to build that
kernel in a temporary directory. The emitted Micromath text is the existing
OPAQUE/DEF/PROJ1/PROJ2/REFL/SUB1/SUB2 driver format. The report at its end
gives the root slot for each claim. The native scoped-conversion example takes
TCALC_ROOT and uses the standalone Transform core with protected evidence.

To use the ordinary Transform frontend without the comparison harness:

    cat binary-proofs.tcalc exchange.tcalc > exchange-run.tcalc
    cetta --lang tcalc --profile 'observe=outcomes' exchange-run.tcalc

Use dependent-proofs.tcalc with transport.tcalc in the same way. The final set
contains a proved atom for each successful claim. check.py accepts only the
declared authoring forms and scopes. A raw program runs in an ordinary set
space; a claim read from an arbitrary input space needs independent checking
before it can be trusted as an exported theorem.

The ledger counts actual single-firing state changes and distinct new atoms.
For binary operations it also tries preparing just the named scopes and
definition bodies before execution. Both routes must produce the same set of
checked applications, conversions and proof citations. The measurement covers
these examples; full proof assistants have additional conversion rules,
declaration policies, universes and induction principles.

Source proofs, theory licences and recursive computation

    python3 theory-computation/run.py --export evidence
    python3 theory-computation/run.py --scale

This reads installed Lean and Rocq library proofs and the Agda standard
library's J directly from the source environments. The same Transform rules
replay them with the recipient's theory declarations. A second test extracts
three source proofs of a literal computation, publishes each equality in a
protected space, and independently checks the exported elementary proof.
See theory-computation/README.txt for the two theory toggles and ledger.
