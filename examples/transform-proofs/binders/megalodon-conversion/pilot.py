"""Megalodon's conversion questions on the binder step: the 69 rules of native.tcalc (port.py makes them from
the 175 clause rules of derived.tcalc), run by ../build/lessons_ref, each verdict compared with Megalodon's.

    make -C .. build/lessons_ref TCALC=<the tcalc repository>   (../run.sh does it)
    python3 pilot.py [N]                                         the first N questions, or all
"""
import sys, re, subprocess, resource
sys.dont_write_bytecode = True
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
H = Path(__file__).resolve().parent
GSLT = H.parents[3] / "metta" / "gslt"          # Mettapedia/metta/gslt
RUNNER = H.parent / "build" / "lessons_ref"
WORK = H.parent / "build"
sys.path.insert(0, str(GSLT / "tools"))
import check_comparison as cc

def native_terms(nodes):
    memo = {}
    def go(i, ctx=()):
        if (i, ctx) not in memo:
            t, *a = nodes[i]
            def place(kind, k):
                same = [p for p, c in enumerate(ctx) if c == kind]
                return f"^{same[k]}" if k < len(same) else f"(fv (out {kind} {k - len(same)}))"
            kid = lambda j: go(int(a[j]), ctx)
            ap = lambda c, *xs: f'(ap "{c}" {cc.cells(xs)})'
            under = lambda j, kind: f"(lam {go(int(a[j]), (kind,) + ctx)})"
            memo[i, ctx] = {
                "v": lambda: place("t", int(a[0])), "o": lambda: ap("Prop"), "b": lambda: ap("Base", f"(fv i{a[0]})"),
                ">": lambda: ap("Arr", kid(0), kid(1)), "P": lambda: ap("Forall", under(0, "t")), "D": lambda: place("m", int(a[0])),
                "R": lambda: ap("Prim", f"(fv i{a[0]})"), "N": lambda: ap("Named", f"(fv c{a[0]})"), "A": lambda: ap("App", kid(0), kid(1)),
                "I": lambda: ap("Imp", kid(0), kid(1)), "L": lambda: ap("Lam", kid(0), under(1, "m")), "F": lambda: ap("All", kid(0), under(1, "m")),
                "a": lambda: ap("TypeApp", kid(0), kid(1)), "l": lambda: ap("TypeLam", under(0, "t")), "f": lambda: ap("TypeAll", under(0, "t"))}[t]()
        return memo[i, ctx]
    return go

def text_of(q):
    nodes, defs, left, right, want = q
    term, known = native_terms(nodes), {d[0] for d in defs}
    rows = [f'(holds "defined" {i} {cc.cells([f"(fv c{d[0]})", term(d[3])])})' for i, d in enumerate(sorted(defs, key=lambda d: d[1]))]
    rows += [f'(entry (ap "Named" (cell (fv c{n}) nil)) none)' for n in sorted({v[1] for v in nodes.values() if v[0] == "N"}) if int(n) not in known]
    pair = f'"Tm" {term(left)} {term(right)}'
    return "\n".join(["(native-binder lam)", *rows, f"(question {pair})", f"(compare {pair})", ""]), len(rows) + 2

def one(q, n=[0]):
    text, inputs = text_of(q)
    p = WORK / f"question-{abs(hash(text))}.tcalc"; p.write_text(text)
    r = subprocess.run([str(RUNNER), "--until", "verdict", "--by-rule", "--only", "verdict", str(H / "native.tcalc"), str(p)],
                       capture_output=True, text=True, timeout=100,
                       preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (8 << 30, 8 << 30)))
    p.unlink()
    out = r.stdout
    v = set(re.findall(r"\(verdict (yes|no)\)", out))
    m = re.search(r"firings (\d+)\) \(rows (\d+)\) \(milliseconds ([\d.]+)\) \(milliseconds-firing ([\d.]+)\)", out)
    fired = {a: int(b) for a, b in re.findall(r"\(rule-fired (\S+) (\d+)\)", out)}
    if not m: return "error " + r.stderr[-200:], 0, 0, 0, 0, fired, inputs, q[4]
    return (v.pop() if len(v) == 1 else "none"), int(m[1]), int(m[2]), float(m[3]), float(m[4]), fired, inputs, q[4]

if __name__ == "__main__":
    docs = cc.read(str(GSLT / "tests" / "comparison" / "megalodon_questions.txt"))
    qs = [q for v in docs.values() for q in v]
    if len(sys.argv) > 1: qs = qs[:int(sys.argv[1])]
    with ThreadPoolExecutor(4) as pool: res = list(pool.map(one, qs))
    bad = [(i, r[0], r[7]) for i, r in enumerate(res) if r[7] != "?" and r[0] != r[7]]
    print("questions", len(res), "| verdicts as Megalodon gave them:", len(res) - len(bad), "| wrong or none:", bad[:8])
    print("firings", sum(r[1] for r in res), "| rows", sum(r[2] for r in res), "| inputs", sum(r[6] for r in res), "| ms in the engine's decision", round(sum(r[4] for r in res), 1), "| ms total", round(sum(r[3] for r in res), 1))
    c = Counter()
    for r in res: c.update(r[5])
    print("beta firings", c["Beta"] + c["TypeBeta"], "| most:", c.most_common(12))
    print("largest by firings:", max(r[1] for r in res))
