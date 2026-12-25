"""The tables of the fresh corpus as LaTeX: a column per pool, each with its own denominator.

  python3 -I -B fresh_tex.py DIR SECOND.ndjson > fresh-table.tex

DIR holds the tables of fresh_check.py, revised.ndjson and manifest.json; SECOND.ndjson is written by
fresh_second_reader.py. All counts are problems. A number in parentheses is the count after Vampire's time-outs and
the cut-off clausifications were repeated under a load-independent limit (fresh_rerun.py); it is shown only where it
differs from the frozen count.
"""
import json, sys
from pathlib import Path

H, N = ("E negative selection, %s: finished / unit-only / mixed" % k for k in ("Horn", "not Horn"))


def lines(p):
    return [json.loads(l) for l in p.read_text().splitlines()]


def main():
    d, second = Path(sys.argv[1]), lines(Path(sys.argv[2]))
    a, b = (json.loads((d / f).read_text()) for f in ("tables.json", "tables-rerun.json"))
    pool = {i["name"]: i["pool"] for i in json.loads((d / "manifest.json").read_text())["items"]}
    rows, revised = lines(d / "readout.ndjson"), lines(d / "revised.ndjson")
    E = [r for r in rows if "mixed" in r]
    counted = {  # item sets that are the same in both tables
        "readable": {r["item"] for r in E if r["mixed"]["result"] not in ("outside", "error")},
        "second": {r["item"] for r in second if r["route"].startswith("E ")}
                  - {r["item"] for r in second if r["route"].startswith("E ") and r["second reader"] != "no counterexample"},
        "others": {r["item"] for r in revised if "withdrawn" in r},
        "refused": {r["item"] for r in revised if r.get("old model refused")},
        "independent": {r["item"] for r in revised if r["result"] == "independent"},
    }
    same = lambda k: lambda t, p: sum(pool[n] == p for n in counted[k])
    get = lambda k: lambda t, p: t[k]
    triple = lambda k: lambda t, p: " / ".join(map(str, t[k]))
    table = [
        ("problems in the frozen list", get("items")),
        ("clausified by E", get("clausified")),
        ("E with a negative selection: finished", get("E negative selection: items finished")),
        ("\\quad an order was found, so the units can be read", same("readable")),
        ("\\quad Horn: finished / model checked: older reader / this one", triple(H)),
        ("\\quad not Horn: finished / model checked: older reader / this one", triple(N)),
        ("\\quad model checked, and no counterexample from the second reader", same("second")),
        ("Vampire with AVATAR: finished", get("avatar: items finished")),
        ("\\quad positive units of the branch are a model", get("avatar: checked candidate")),
        ("Vampire's finite model builder: model printed", get("finite: models found")),
        ("\\quad verified by the evaluator", get("finite: verified")),
        ("some checked model", get("items with some checked model")),
        ("\\quad only by the readout, no verified finite model", get("a checked term model and no verified finite model")),
        ("problems with a conjecture", get("items with a conjecture")),
        ("\\quad not entailed, shown by a checked model",
         get("justified query: conjecture not entailed (a checked model of the axioms and its negation)")),
        ("\\quad of these, with clauses besides the conjecture", same("others")),
        ("\\quad after the revision: old model refused", same("refused")),
        ("\\quad after the revision: a new model checked", same("independent")),
    ]
    pools = [p for p in ("A1", "A2", "B") if p in a]
    print("\\begin{center}\\small\\begin{tabular}{l" + "r" * len(pools) + "}\\toprule")
    print(" & " + " & ".join({"A1": "TPTP, first-order", "A2": "TPTP, clauses", "B": "Mizar"}[p] for p in pools) + "\\\\\\midrule")
    for label, f in table:
        cells = [str(f(a[p], p)) + (f" ({f(b[p], p)})" if f(a[p], p) != f(b[p], p) else "") for p in pools]
        print(label + " & " + " & ".join(cells) + "\\\\")
    print("\\bottomrule\\end{tabular}\\end{center}")


if __name__ == "__main__":
    main()
