Checked Transform calls

Run from the workspace root with a built tcalc, Lean, Megalodon and HOL4.

    python3 Mettapedia/examples/transform-proofs/evidence-calls/run.py \
      --out scratch/evidence-call-check --exponent 8 --calls 256 --repeats 24

The runner uses the repository's Lean memory wrapper and existing prover
builds. Set HOLDIR if your HOL4 build is outside CakeML/HOL4. Its output
directory holds the native fixture, receipts, controls and prover inputs.

The caller supplies two ordered proofs of equality, a return ticket and the
context in which to use transitivity. For a unary operation F the composed
contexts are D0 = F and D(i+1)(x) = Di(Di(x)). A compiled proof block proves
the corresponding congruence by citing the smaller block twice. The native
checker checks each use and each fold into a declared context.

The return firing consumes the waiting ticket and reads the current grant,
the exact sealed premise references and the derived equality. Only the two
premise producers can write those references. Each produces a fresh stamp.
Clients can submit the same input again and get a new occurrence. Copying an
earlier premise or rewriting its sealed reference cannot reproduce its stamp.
An unrelated input leaves a completed call eligible. A different grant leaves
the old derivation valid for replay against its captured view.

The independent Lean checker expands the receipt against a pinned view, checks
the two leaves and replays the primitive proof. The generic EvidenceCalls
theorems explain relocation of a checked block, ordered and repeated premise
uses, and expansion of a returned receipt. Lean, Megalodon and HOL4 also check
the resulting equality in their own theories. The fixture uses a single
registered equality proof scheme. Its replay theorem is about the proof graph
and its qualification, and the native firings are exercised by controls.

The timing table compares inline firings, a linear promoted proof, composed
promoted proofs with fully expanded terms, and composed proofs with defined
contexts. It rotates run order. install_checks and call_firings are native
step counters. median_ms includes checking the prepared proof and making the
calls. with_setup_ms also includes a fresh world's construction. Receipt
export and independent readback run separately from timed execution. Use
exponent 0 and one call for the shallow, cold case.
