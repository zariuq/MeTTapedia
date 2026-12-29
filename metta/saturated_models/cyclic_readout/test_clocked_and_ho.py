"""Clocked-gate, higher-order binders, guarded recursion, and live revision tests in Relay.

Exercises:
  - clocked-gate-v1.json UNCHANGED, bound by SHA-256 via `--relay-input gate` + `document:info`,
  - all 27 observations (3 resets x 9 initial trees) including broken reset t=1 & cycle t=3,
  - revision sequence 2 -> 1 -> 3 -> 2 across budgets 0..4,
  - "more fuel is not more data" (SilentStuck & SilentCycle unchanged at budgets 5, 50, 500),
  - stuttering totalization vs deadlock in cyclic-mu,
  - guarded recursion over function-valued arguments (cyclic-consumer:guarded-hof / guarded-reach-fn),
  - native HO binder renaming (alpha-eq, nested shadowing, negative/captured ref, forged cross-branch back-link),
  - live revision (add/retract/restore base clause with dependency-local reuse; revoking proof != negating theorem;
    swapping observer & binder on the exact same raw proof graph; resumable partial graph with typed holes;
    witness-refinement feedback loop).

Run with:
  python3 -O -I -B test_clocked_and_ho.py --cetta PATH_TO_CETTA --fixture PATH_TO_CLOCKED_GATE_JSON [--receipt OUT.txt]
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FAILS = []
LOG = []


def expect(name, ok, detail=""):
    line = ("ok   " if ok else "FAIL ") + name + ("" if ok else f" :: {detail[:300]}")
    print(line)
    LOG.append(line)
    if not ok:
        FAILS.append((name, detail))


def encode_init_metta(item):
    if isinstance(item, int):
        return f"(cyclic-consumer:bnum {item})"
    if isinstance(item, list) and len(item) == 3 and item[0] == "B":
        return f"(cyclic-consumer:box (cyclic-consumer:bnum {item[1]}) (cyclic-consumer:bnum {item[2]}))"
    raise ValueError(item)


def run_relay(cetta, fixture_path, body, timeout=120):
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
        tf.write(body)
        tmp = Path(tf.name)
    try:
        cmd = [
            str(cetta), "--quiet", "--lang", "relay",
            "--relay-input", "gate", str(fixture_path.resolve()),
            str(tmp),
        ]
        p = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True, timeout=timeout)
        if p.returncode != 0 or "[(Error " in p.stdout:
            raise RuntimeError(f"rc={p.returncode} stderr={p.stderr[-400:]} stdout={p.stdout[-400:]}")
        return p.stdout
    finally:
        tmp.unlink(missing_ok=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--fixture", type=Path, required=True)
    ap.add_argument("--receipt", type=Path)
    args = ap.parse_args()

    raw = args.fixture.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    fsize = len(raw)
    fixture = json.loads(raw.decode("utf-8"))

    inits_metta = [encode_init_metta(x) for x in fixture["initial"]]

    # Build Relay observations for all 27 instances, revision sequence, budgets, HO tests, and live revisions
    obs_lines = []
    for inst in fixture["instances"]:
        t = inst["t"]
        for i, expr in enumerate(inits_metta):
            obs_lines.append(f"!(Obs_{t}_{i} (cyclic-consumer:run-clocked-gate {t} {expr} 100))")

    rev = fixture["revision"]
    rev_init = encode_init_metta(rev["initial"])
    rev_lines = []
    for t in rev["reset_values"]:
        for b in rev["budgets"]:
            rev_lines.append(f"!(Rev_{t}_{b} (cyclic-consumer:run-clocked-gate {t} {rev_init} {b}))")

    body = f"""
!(import! &self cyclic-mu)
!(import! &self cyclic-horn)
!(import! &self cyclic-transfer)
!(import! &self cyclic-consumer)
!(import! &self cyclic-producer)

; 1. Granted fixture binding via Relay document:info
!(DocCheck (let (Document $dig $sz) (document:info &gate) (Bound (== $dig "{sha256}") (== $sz {fsize}))))

; 2. All 27 observations of clocked-gate-v1.json (3 resets x 9 initial trees)
{chr(10).join(obs_lines)}

; 3. Revision sequence 2 -> 1 -> 3 -> 2 across budgets 0..4 on B(2,6)
{chr(10).join(rev_lines)}

; 4. More fuel is not more data: once Stuck (t=1) or Cycle (t=3), fuel 5 == fuel 50 == fuel 500!
!(FuelStuck5   (cyclic-consumer:run-clocked-gate 1 {rev_init} 5))
!(FuelStuck50  (cyclic-consumer:run-clocked-gate 1 {rev_init} 50))
!(FuelStuck500 (cyclic-consumer:run-clocked-gate 1 {rev_init} 500))
!(FuelCycle5   (cyclic-consumer:run-clocked-gate 3 {rev_init} 5))
!(FuelCycle50  (cyclic-consumer:run-clocked-gate 3 {rev_init} 50))
!(FuelCycle500 (cyclic-consumer:run-clocked-gate 3 {rev_init} 500))

; 5. Stuttering totalization vs deadlock in cyclic-mu
(= (lts-dead) (LTS (d0) (step) ()))
(= (lts-stut) (cyclic-mu:stutter-totalize (lts-dead)))
(= (obs-none) (fn lab (fn s False)))
(= (phi-boxff) (quote (box step ff)))
(= (phi-nu)    (quote (nu (fn x (dia step x)))))
!(DeadBoxFF (cyclic-mu:tarski-eval (lts-dead) (obs-none) (phi-boxff)))
!(DeadNu    (cyclic-mu:tarski-eval (lts-dead) (obs-none) (phi-nu)))
!(StutBoxFF (cyclic-mu:tarski-eval (lts-stut) (obs-none) (phi-boxff)))
!(StutNu    (cyclic-mu:tarski-eval (lts-stut) (obs-none) (phi-nu)))

; 6. Guarded recursion over function-valued arguments (first-class closures!)
(= (lts-chain3) (LTS (s0 s1 s2 s3) (step) ((Edge s0 step s1) (Edge s1 step s2) (Edge s2 step s3))))
(= (obs-s3) (fn s (== s s3)))
!(GuardedFn0 (App (cyclic-consumer:guarded-reach-fn (lts-chain3) step (obs-s3) 0) s0))
!(GuardedFn2 (App (cyclic-consumer:guarded-reach-fn (lts-chain3) step (obs-s3) 2) s0))
!(GuardedFn3 (App (cyclic-consumer:guarded-reach-fn (lts-chain3) step (obs-s3) 3) s0))

; 7. Native HO binder renaming, shadowing, negative occurrence, and forged cross-branch back-link
(= (phi-ren-1) (quote (mu (fn x (or (obs ok) (dia step x))))))
(= (phi-ren-2) (quote (mu (fn y (or (obs ok) (dia step y))))))
!(AlphaEq (cyclic-mu:alpha-eq (phi-ren-1) (phi-ren-2)))

(= (phi-shad-1) (quote (mu (fn x (or (obs ok) (nu (fn x (dia step x))))))))
(= (phi-shad-2) (quote (mu (fn x (or (obs ok) (nu (fn y (dia step y))))))))
!(ShadowAlphaEq (cyclic-mu:alpha-eq (phi-shad-1) (phi-shad-2)))
!(ShadowEvalEq
   (== (cyclic-mu:tarski-eval (lts-chain3) (obs-none) (phi-shad-1))
       (cyclic-mu:tarski-eval (lts-chain3) (obs-none) (phi-shad-2))))

; Negative (captured under neg) binder rejected by positivity checker
(= (phi-neg-bind) (quote (mu (fn x (neg x)))))
!(NegBindReject (cyclic-mu:compile (phi-neg-bind)))

; Unbound atomic variable rejected
(= (phi-unbound) (quote (mu (fn x (dia step z)))))
!(UnboundReject (cyclic-mu:compile (phi-unbound)))

; Forged cross-branch back-link: two sibling fixed points (or (nu (fn x (dia step x))) (nu (fn y (dia step y))))
; Node 0: or, Node 1: nu0 (child 2), Node 2: dia(3), Node 3: NVar 1; Node 4: nu1 (child 5), Node 5: dia(6), Node 6: NVar 4.
; Forge BackLink from node 6 (in right branch, bound by 4) jumping illegally to binder 1 (in left branch)!
(= (lts-loop) (LTS (s0) (step) ((Edge s0 step s0))))
(= (phi-two-branch) (quote (or (nu (fn x (dia step x))) (nu (fn y (dia step y))))))
(= (forged-cross-pg)
   (ProofGraph MaxEven (Pos s0 0 True)
     ((Pos s0 0 True) (Pos s0 4 True) (Pos s0 5 True) (Pos s0 6 True))
     (((Pos s0 0 True) (Pos s0 4 True))
      ((Pos s0 4 True) (Pos s0 5 True))
      ((Pos s0 5 True) (Pos s0 6 True))
      ((Pos s0 6 True) (Pos s0 4 True)))
     ((BackLink (Pos s0 6 True) (Pos s0 1 True)))
     ()))
!(ForgedCrossBranch (cyclic-mu:verify-proof-graph (lts-loop) (obs-none) (phi-two-branch) s0 (forged-cross-pg)))

; 8. Live revision: add, retract, restore base clause (dependency-local reuse; revoking proof != negating theorem)
!(HornLiveRev
   (let* (($p0 (cyclic-horn:osc-prog 1))
          ($d  (cyclic-horn:osc-dta 1))
          ($c  (cyclic-horn:osc-cert 1))
          ($base (Clause (Atom p0 ((Const z))) ()))
          ($extra (Clause (Atom p0 ((App s ((Const z))))) ()))
          ($p-retracted (cyclic-consumer:retract-clause $p0 $base))
          ($p-restored  (cyclic-consumer:restore-clause $p-retracted $base))
          ($p-added-bad (cyclic-consumer:add-clause $p0 $extra)))
     (RevTriple
       (cyclic-consumer:revalidate-horn-local $d $p0 $p-retracted $c)
       (cyclic-consumer:revalidate-horn-local $d $p0 $p-restored $c)
       (cyclic-consumer:revalidate-horn-local $d $p0 $p-added-bad $c))))

; 9. Same-size edit changing verdict: swap binder nu -> mu AND swap observer on the EXACT same raw proof graph!
(= (raw-loop-pg)
   (ProofGraph MaxEven (Pos s0 0 True)
     ((Pos s0 2 True) (Pos s0 1 True) (Pos s0 0 True))
     (((Pos s0 2 True) (Pos s0 0 True))
      ((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 2 True)))
     ((BackLink (Pos s0 2 True) (Pos s0 0 True)))
     ()))
(= (phi-mu-loop) (quote (mu (fn x (dia step x)))))
!(SameGraphNu (cyclic-consumer:consume-default (lts-loop) (obs-none) (phi-nu) s0 (raw-loop-pg)))
!(SameGraphMu (cyclic-consumer:swap-formula (lts-loop) (obs-none) (phi-mu-loop) s0 (raw-loop-pg)))

; Swap observer on a goal-reaching formula: obs-false fails, obs-s0 succeeds on the SAME raw proof graph!
(= (phi-obs-goal) (quote (or (obs ok) (obs ok))))
(= (raw-obs-pg)
   (ProofGraph MaxEven (Pos s0 0 True)
     ((Pos s0 0 True) (Pos s0 1 True))
     (((Pos s0 0 True) (Pos s0 1 True)) ((Pos s0 1 True) (Pos s0 1 True)))
     () ()))
(= (obs-s0) (fn lab (fn s (and (== lab ok) (== s s0)))))
!(SwapObsFalse (cyclic-consumer:consume-default (lts-loop) (obs-none) (phi-obs-goal) s0 (raw-obs-pg)))
!(SwapObsTrue  (cyclic-consumer:swap-observer (lts-loop) (obs-s0) (phi-obs-goal) s0 (raw-obs-pg)))

; 10. Resumable partial proof graph with typed holes (never accepted with unchecked leaves!)
(= (partial-loop-pg)
   (ProofGraph MaxEven (Pos s0 0 True)
     ((Pos s0 0 True) (Pos s0 1 True))
     (((Pos s0 0 True) (Pos s0 1 True)))
     ()
     ((Hole (Pos s0 2 True) (ObligationStep (Pos s0 1 True))))))
!(PartialBefore (cyclic-consumer:consume-default (lts-loop) (obs-none) (phi-nu) s0 (partial-loop-pg)))
!(PartialAfter
   (cyclic-consumer:resume-partial (lts-loop) (obs-none) (phi-nu) s0 (partial-loop-pg)
     (Pos s0 2 True)
     ((Pos s0 2 True))
     (((Pos s0 1 True) (Pos s0 2 True)) ((Pos s0 2 True) (Pos s0 0 True)))
     ((BackLink (Pos s0 2 True) (Pos s0 0 True)))
     ()))

; 11. Witness-refinement feedback loop: coarse partition fails bounded morphism -> split -> passes!
; LTS: a -> b, b -> c (c is dead end).
; Coarse partition merges {{a, c}} into C0 and {{b}} into C1: quotient has C0 -> C1 -> C0,
; so BackFailure at c (C0 has step to C1, but c has no step)!
; Feeding (SepWitness C0 step C1) splits C0 into (SplitHit C0)={{a}} and (SplitMiss C0)={{c}}!
(= (lts-ref) (LTS (a b c) (step) ((Edge a step b) (Edge b step c))))
(= (pmap-coarse) ((a C0) (b C1) (c C0)))
(= (q-coarse) (cyclic-transfer:quotient-lts (lts-ref) (pmap-coarse)))
(= (obs-ref) (fn lab (fn s False)))
!(RefineBefore
   (cyclic-transfer:verify-bounded-morphism (lts-ref) (q-coarse)
     (fn s (cyclic-transfer:class-of (pmap-coarse) s)) (obs-ref) (obs-ref) ()))
!(RefineAfter
   (let* (($pmap2 (cyclic-transfer:refine-partition (lts-ref) (pmap-coarse) (SepWitness C0 step C1)))
          ($q2 (cyclic-transfer:quotient-lts (lts-ref) $pmap2)))
     (RefinedCheck
       (cyclic-transfer:verify-bounded-morphism (lts-ref) $q2
         (fn s (cyclic-transfer:class-of $pmap2 s)) (obs-ref) (obs-ref) ())
       (cyclic-mu:tarski-eval (lts-ref) (obs-ref) (quote (dia step (dia step (box step ff)))))
       (cyclic-mu:tarski-eval $q2 (obs-ref) (quote (dia step (dia step (box step ff))))))))
"""

    out = run_relay(args.cetta, args.fixture, body)
    lines = {}
    for l in out.splitlines():
        m = re.match(r"^\[\((\S+)\s+(.*)\)\]$", l.strip())
        if m:
            lines[m.group(1)] = m.group(2)

    expect("clocked-gate-v1.json SHA-256 & byte-size bound via document:info",
           lines.get("DocCheck") == "(Bound True True)", lines.get("DocCheck", ""))

    # Verify all 27 observations against fixture's expected labels + silent-stuck vs silent-cycle reasons.
    obs_ok = 0
    for inst in fixture["instances"]:
        t = inst["t"]
        for i, exp_lab in enumerate(inst["expected"]):
            got = lines.get(f"Obs_{t}_{i}", "")
            m = re.match(r"\(GateVerdict (\S+) (\S+) (\d+)\)", got)
            ok = bool(m and m.group(2) == exp_lab)
            if ok:
                obs_ok += 1
            else:
                expect(f"obs t={t} i={i} expected {exp_lab}", False, got)
    expect("all 27 clocked-gate observations match fixture expected labels", obs_ok == 27, f"{obs_ok}/27")

    # Explicitly distinguish silent-stuck (t=1, B(2,6)) from silent-cycle (t=3, B(2,6)).
    expect("t=1 B(2,6) is SilentStuck (broken reset)",
           lines.get("Obs_1_0", "").startswith("(GateVerdict SilentStuck silent"), lines.get("Obs_1_0", ""))
    expect("t=3 B(2,6) is SilentCycle (looping gate 3 <-> 10)",
           lines.get("Obs_3_0", "").startswith("(GateVerdict SilentCycle silent"), lines.get("Obs_3_0", ""))

    # Revision sequence 2 -> 1 -> 3 -> 2 across budgets 0..4
    for b in [0, 1, 2, 3]:
        expect(f"revision t=2 budget {b} -> ExhaustedBudget",
               lines.get(f"Rev_2_{b}", "").startswith("(GateVerdict ExhaustedBudget budget"), lines.get(f"Rev_2_{b}", ""))
    expect("revision t=2 budget 4 -> ReachedZero",
           lines.get("Rev_2_4") == "(GateVerdict ReachedZero zero 4)", lines.get("Rev_2_4", ""))
    expect("revision t=1 budget 4 -> SilentStuck",
           lines.get("Rev_1_4", "").startswith("(GateVerdict SilentStuck silent"), lines.get("Rev_1_4", ""))
    expect("revision t=3 budget 4 -> SilentCycle",
           lines.get("Rev_3_4", "").startswith("(GateVerdict SilentCycle silent"), lines.get("Rev_3_4", ""))

    # More fuel is not more data
    expect("more fuel is not more data (SilentStuck identical at fuel 5, 50, 500)",
           lines.get("FuelStuck5") == lines.get("FuelStuck50") == lines.get("FuelStuck500")
           and lines.get("FuelStuck5", "").startswith("(GateVerdict SilentStuck silent"),
           f"{lines.get('FuelStuck5')} vs {lines.get('FuelStuck500')}")
    expect("more fuel is not more data (SilentCycle identical at fuel 5, 50, 500)",
           lines.get("FuelCycle5") == lines.get("FuelCycle50") == lines.get("FuelCycle500")
           and lines.get("FuelCycle5", "").startswith("(GateVerdict SilentCycle silent"),
           f"{lines.get('FuelCycle5')} vs {lines.get('FuelCycle500')}")

    # Stuttering totalization vs deadlock
    expect("deadlock: box ff holds, nu dia fails",
           lines.get("DeadBoxFF") == "(TarskiOk (d0))" and lines.get("DeadNu") == "(TarskiOk ())",
           f"{lines.get('DeadBoxFF')} / {lines.get('DeadNu')}")
    expect("stutter-totalized: box ff fails, nu dia holds",
           lines.get("StutBoxFF") == "(TarskiOk ())" and lines.get("StutNu") == "(TarskiOk (d0))",
           f"{lines.get('StutBoxFF')} / {lines.get('StutNu')}")

    # Guarded recursion over function-valued arguments
    expect("guarded recursion over function-valued arguments (0->F, 2->F, 3->T)",
           lines.get("GuardedFn0") == "False" and lines.get("GuardedFn2") == "False" and lines.get("GuardedFn3") == "True",
           f"{lines.get('GuardedFn0')}, {lines.get('GuardedFn2')}, {lines.get('GuardedFn3')}")

    # Native HO binders
    expect("alpha-equivalence under binder renaming", lines.get("AlphaEq") == "True", lines.get("AlphaEq", ""))
    expect("nested shadowing alpha-equivalence and semantic equality",
           lines.get("ShadowAlphaEq") == "True" and lines.get("ShadowEvalEq") == "True",
           f"{lines.get('ShadowAlphaEq')} / {lines.get('ShadowEvalEq')}")
    expect("negative occurrence rejected by compiler",
           lines.get("NegBindReject", "").startswith("(CompileError NonPositiveBinder"), lines.get("NegBindReject", ""))
    expect("unbound variable rejected by compiler",
           lines.get("UnboundReject", "").startswith("(CompileError UnboundOrAtomicVar"), lines.get("UnboundReject", ""))
    expect("forged cross-branch back-link rejected",
           lines.get("ForgedCrossBranch", "").startswith("(Refused ForgedCrossBranchBackLink"), lines.get("ForgedCrossBranch", ""))

    # Live revision on Horn + same-size edit + observer swap + partial graph + witness refinement
    hr = lines.get("HornLiveRev", "")
    expect("Horn live revision: retract revokes all 7 transitively (6 clauses survive, 0 proofs reusable), restore reuses 7/7, bad add breaks closure",
           "(ProofRevokedNotNegated (DirectInvalid (p0Zero))" in hr
           and "(SurvivingClauseInstances 6" in hr
           and "(ReusableProofVertices 0 ())" in hr
           and "(VerifiedSuccess LocalRevalidationReused 7 7)" in hr
           and "(ClosureBrokenByAddedClause (Refused ClosureViolation" in hr,
           hr)
    expect("same-size binder edit nu -> mu flips verdict on exact same raw proof graph",
           "(VerifiedSuccess StrategyChecked" in lines.get("SameGraphNu", "")
           and "(Refused OddPriorityCycle" in lines.get("SameGraphMu", ""),
           f"{lines.get('SameGraphNu')} / {lines.get('SameGraphMu')}")
    expect("swapping observer on exact same raw proof graph flips verdict without recompiling checker",
           "(Refused OddPriorityCycle" in lines.get("SwapObsFalse", "")
           and "(VerifiedSuccess StrategyChecked" in lines.get("SwapObsTrue", ""),
           f"{lines.get('SwapObsFalse')} / {lines.get('SwapObsTrue')}")
    expect("partial proof graph returns PartialGraph (AskMoreSearch), resuming fills hole -> VerifiedSuccess",
           "(PartialGraph (Holes ((Hole (Pos s0 2 True)" in lines.get("PartialBefore", "")
           and "(AskMoreSearch FillTypedHoles" in lines.get("PartialBefore", "")
           and "(VerifiedSuccess StrategyChecked (Pos s0 0 True) 3)" in lines.get("PartialAfter", ""),
           f"{lines.get('PartialBefore')} / {lines.get('PartialAfter')}")
    expect("coarse partition fails bounded morphism with BackConditionFailed",
           lines.get("RefineBefore", "").startswith("(Refused BackConditionFailed c step C0 C1)"), lines.get("RefineBefore", ""))
    expect("witness-refinement feedback loop repairs partition to BoundedMorphismExact & preserves query",
           "(VerifiedSuccess BoundedMorphismExact 3 3 (ObsFragment ()))" in lines.get("RefineAfter", "")
           and "(TarskiOk (a))" in lines.get("RefineAfter", "")
           and "(TarskiOk ((SplitHit C0)))" in lines.get("RefineAfter", ""),
           lines.get("RefineAfter", ""))

    summary = f"clocked-and-ho: {len(LOG) - len(FAILS)}/{len(LOG)} passed, {len(FAILS)} failed"
    print(summary)
    LOG.append(summary)
    if args.receipt:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_text("\n".join(LOG) + "\n")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
