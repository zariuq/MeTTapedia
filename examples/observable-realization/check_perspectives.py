"""Independent expectations for live evidence, portable readings and the Transform race."""

import argparse
from collections import Counter
from itertools import permutations, product
from math import gcd, prod
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PROGRAM = HERE / "perspectives.metta"
RACE = HERE.parent / "metagraph-transform" / "reviewed-correspondence.tcalc"


def expect(got, wanted, label):
    if got != wanted:
        raise AssertionError(f"{label}: got {got!r}, expected {wanted!r}")


def run(binary, *args):
    out = subprocess.run([binary, *args], cwd=binary.parent, timeout=30, check=True,
                         capture_output=True, text=True)
    if out.stderr:
        raise RuntimeError(out.stderr[:1000])
    return out.stdout.splitlines()


def tmetta(binary, profile, source):
    rows = run(binary, "--lang", "tmetta", "--profile", profile, "-e", source)
    for row in rows:
        if not (row.startswith("[") and row.endswith("]")):
            raise ValueError(f"unrecognized result: {row}")
    return [Counter(r[1:-1].split(", ") if r != "[]" else []) for r in rows]


def predicted():
    """Expected full bags, including every successful Space update."""
    unit = "()"  # output of a successful edit in both profiles
    cold = "(Reading r1 Ada West blue)"
    why = "(Proof e0 w1 e2 w3 e4 w5)"
    published = f"(Published m2 (Record (Bits 1 0) {why}))"
    results = [unit] * 15 + [
        "(Reading r1 Ada West red)", cold,
        ("(Attribution r1 Ada West)", "(Attribution r2 Bao West)", "(Attribution r3 Cai East)"),
        "(Explained (Equal (Plus 1 1) 2) (Rule SuccAdd) (Axiom ZeroAdd))",
        "(= (interpret-code 7) amber)", "(interpret-code 7)", "(Uninterpreted r4 (Unknown payload9))",
        "(Pair citizen (tag citizen))", "0",
    ]
    results += [unit] * 13 + [
        "(Combinations 64 2 2)",
        tuple("(Early 2 3 (Proof " + " ".join(f"{s}{j}" for j in range(6)) + "))"
              for s in ("w", "e")),
        unit, "(Combinations 32 1 1)", unit, "(Combinations 16 0 0)",
        unit, "0", unit, f"(Conclusion m1 (Early 0 1 {why}))", unit, "0",
        unit, unit, "0", unit, "1", "10",
        unit, unit, unit, "0", unit, unit, "0", unit, "1", "0", published,
        "1", unit, "0", "1", published,
        "(Choices west 0)", "(Choices east 0)", "(Choices both 1)", "(Selection m2)",
        "0", unit, f"(Conclusion m2 (Early 0 1 {why}))",
        "(Installation (interpret-code 7) amber)",
        f"(AcrossEdit red red amber amber {cold})", "0", "amber", "1",
        "(Inquiry (Search available 7 3) (Search available 7 7) (Found 7))",
        "(Search available 11 5)", "(Found 11)",
        "(Three noon night dawn)", "0", unit, "(One noon)", "(Anomaly invalid-sample)",
    ]
    return [Counter((v,) if isinstance(v, str) else v) for v in results]


def availability(mask):
    return [[bool(mask & (1 << (i * 2 + site))) for site in range(2)] for i in range(6)]


def explicit(rows):
    paths = [path for path in product(range(2), repeat=6)
             if all(rows[i][site] for i, site in enumerate(path))]
    return len(paths), sum(len(set(path)) == 1 for path in paths)


def grouped(rows):
    return prod(map(sum, rows)), sum(prod(row[site] for row in rows) for site in range(2))


def finite_panels():
    answers = []
    for mask in range(4096):
        result = explicit(availability(mask))
        expect(grouped(availability(mask)), result, mask)
        answers.append(result)
    expect(sum(a > 0 and b == 0 for a, b in answers), 602, "unjustified joins")
    return answers


def run_panels(binary, profile, answers):
    """Walk the hypercube in Gray order. Every edit changes a single input."""
    source = PROGRAM.read_text()
    rows = re.findall(r"^!\(add-atom &samples (\(Field .*\))\)$", source, re.M)
    expect(len(rows), 12, "single-field occurrences")
    rows = sorted(rows, key=lambda x: (int(x.split()[1]), x.split()[2] == "East"))
    program = source[source.index("(= (record "):source.index("; Posterior")]
    for start in range(0, 4096, 128):
        statements = ["!(bind! &samples (new-space))", program]
        expected = [Counter(["()"])]
        previous = 0
        for index in range(start, start + 128):
            mask = index ^ (index >> 1)
            for bit, field in enumerate(rows):
                if (previous ^ mask) & (1 << bit):
                    op = "add" if mask & (1 << bit) else "remove"
                    statements.append(f"!({op}-atom &samples {field})")
                    expected.append(Counter(["()"]))
            previous = mask
            statements.append("!(compare-joins)")
            a, b = answers[mask]
            expected.append(Counter([f"(Combinations {a} {b} {b})"]))
        got = tmetta(binary, profile, "\n".join(statements))
        expect(len(got), len(expected), f"panel {start} length")
        for i, (actual, reference) in enumerate(zip(got, expected)):
            expect(actual, reference, (profile, start, i))


def check_population(binary, profile):
    """Challenge the resumable search and every pair of private observations."""
    source = PROGRAM.read_text().split("!(can-choose west)")[0]
    start = source.index("(= (bit)")
    definitions = source[start:]
    inquiry = PROGRAM.read_text()
    definitions += inquiry[inquiry.index("(= (available"):inquiry.index("!(let* (($cut")]
    tests, expected = [], []
    for x, y in product(range(2), repeat=2):
        for who in ("west", "east", "both"):
            tests.append(f"!(case (select {who} {x} {y}) ((Empty none) ($r $r)))")
            expected.append(Counter(["none" if who != "both" else
                                     ("m1" if x == y else "m2")]))
    for n in range(12):
        for budget in range(14):
            tests.append(f"!(explore (Search available {n} 0) {budget})")
            out = f"(Found {n})" if budget > n else f"(Search available {n} {budget})"
            expected.append(Counter([out]))
    got = tmetta(binary, profile, definitions + "\n".join(tests))
    expect(len(got), len(expected), profile)
    for case, actual, reference in zip(tests, got, expected):
        expect(actual, reference, case)
    return len(tests)


def expected_outcomes(link, approve, grant, withdraw, reverse):
    """Enumerate terminal stores independently of the order of the two rules."""
    call = "(Compared y x)" if reverse else "(Compared x y)"
    value = "(Compared blue red)" if reverse else "(Compared red blue)"
    request = f"(Request m1 (x. (y. {call})))"
    common = ["(Link m2 East West)", "(Reading East e0 red)", "(Reading West w1 blue)",
              f"(Request m2 (x. (y. {call})))"]
    if link:
        common.append("(Link m1 East West)")
    if grant:
        common.append("(Grant m1)")
    if approve:
        common.append("(Retired m1)" if withdraw else "(Review m1)")
    elif withdraw:
        common.append("(Withdraw m1)")
    last = []
    if not (link and approve and grant) or withdraw:
        last.append(request)
    if link and approve and grant:
        last.append(f"(Receipt m1 e0 w1 {value})")
    return Counter(tuple(sorted([*common, atom])) for atom in last)


def terms(line):
    if not (line.startswith("(outcome ") and line.endswith(")")):
        raise ValueError(f"unrecognized outcome: {line}")
    out, depth, start = [], 0, None
    for i, ch in enumerate(line[9:-1], 9):
        if ch == "(":
            if not depth:
                start = i
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                out.append(line[start:i+1])
        elif not depth and not ch.isspace():
            raise ValueError(f"unexpected atom in {line}")
    if depth or not out:
        raise ValueError(line)
    return tuple(sorted(out))


def race(binary):
    cases = 0
    source = RACE.read_text()
    with TemporaryDirectory() as work:
        path = Path(work) / RACE.name
        for knobs in product((False, True), repeat=5):
            text = source
            for present, row in zip(knobs, ("(Link m1 East West)", "(Review m1)",
                                            "(Grant m1)", "(Withdraw m1)")):
                if not present:
                    text = text.replace("\n" + row + "\n", "\n")
            if knobs[-1]:
                text = text.replace("(Compared x y)", "(Compared y x)")
            path.write_text(text)
            first, *terminal, end = run(binary, "--lang", "tcalc", str(path))
            if not first.startswith("(interpretation ") or "(solver scoped-pattern)" not in first:
                raise ValueError(first)
            if "(finished true)" not in end or "(cycle false)" not in end:
                raise ValueError(end)
            expect(Counter(map(terms, terminal)), expected_outcomes(*knobs), knobs)
            cases += 1
    _, *terminal, end = run(binary, "--lang", "tcalc", "--profile", "budget=1", str(RACE))
    expect(terminal, [], "no terminal outcome yet")
    expect("(finished false)" in end, True, "incomplete, not a closed negative")
    return cases


def route_cases(binary, profile):
    result = tmetta(binary, profile, (HERE / "route-counts.metta").read_text())
    rows = {kind: [set("abc"[j] for j, b in enumerate(mask) if b)
                   for mask in product((False, True), repeat=3) if sum(mask) % 2 == i]
            for i, kind in enumerate(("even", "odd"))}

    def panel(kind):
        counts = [sum(not row.isdisjoint(group) for row in rows[kind])
                  for group in ("ab", "bc", "ac", "abc")]
        return "(Panel " + kind + " " + " ".join(map(str, counts)) + ")"

    expected = ["()"] * 21 + [panel("even"), panel("odd")]
    for index in (3, 0):  # abc and c respectively in lexicographic bit order
        row = rows["odd"][index]
        row.remove("c")
        expected.extend(("()", panel("odd")))
        row.add("c")
        expected.extend(("()", panel("odd")))
    expect(result, [Counter([v]) for v in expected], "coverage")
    return len(expected)


def calibration(binary, profile):
    """Independent oracle: enumerate total bijections, never form signature buckets."""
    source = (HERE / "discover-trials.metta").read_text()
    expected = [
        "()", ["(Compared e10 e10)", "(Compared e11 e11)"],
        "(Spread 1 1)", "(Spread 1 0)", "(Spread 3 2)", "0", ["(Objection e10 e11)", "(Objection e11 e10)"],
        ["(Use 0 1 1)", "(Use 1 0 0)"], ["(Use 0 1 1)", "(Use 1 0 1)", "(Use 1 1 0)"],
        ["(Certain (Early 2 3) e10)", "(Certain (Early 2 3) e11)"], "Open", "1",
        "Open", "1", "(Certain (Early 2 3) e10)", "(Certain (Partner e10) e10)",
        "()", "Unknown", "(Certain (Partner e10) e10)", "()", "Anomaly", "1", "1",
        "e11", "Anomaly",
    ]
    expect(tmetta(binary, profile, source),
           [Counter([r] if isinstance(r, str) else r) for r in expected],
           "trial discovery and withdrawal")
    header = source.split("; A pair of competing readings", 1)[0]
    east = list(permutations(range(4)))
    fields = list(product(range(2), repeat=3))
    number = len(expected)

    def tags(name):
        return name // 2, name % 2, (name // 2) ^ (name % 2)

    # In the second log a coding fault changes one East calibration.
    for corrupt in (False, True):
        right = [i ^ 2 for i in range(4)]
        program = header
        if corrupt:
            right[2] = 2
            program = program.replace("(Log East e10 0 0 0)", "(Log East e10 1 0 1)")
        tests = []
        answers = [Counter(["()"])]
        for use in fields:
            keep = [i for i in range(3) if use[i]]
            worlds = [pi for pi in east if all(
                tags(x)[i] == tags(right[pi[x]])[i] for x in range(4) for i in keep)]
            mask = "(Use " + " ".join(map(str, use)) + ")"
            for x in range(4):
                partners = {pi[x] for pi in worlds}
                for how in ("partner", "posterior"):
                    tests.append(f"!(infer {how} w{x:02b} {mask})")
                    if not partners:
                        answers.append(Counter(["Anomaly"]))
                        continue
                    values = {}
                    for y in partners:
                        if how == "partner":
                            value = f"(Partner e{y:02b})"
                        else:
                            # Compare fair retained bits with all four independent pairs.
                            pair = (x % 2, int(y < 2))
                            retained = [(b, b) for b in range(2)]
                            fresh = list(product(range(2), repeat=2))
                            early = retained.count(pair) * len(fresh)
                            late = fresh.count(pair) * len(retained)
                            den = early + late
                            value = f"(Early {early // gcd(early, den)} {den // gcd(early, den)})"
                        values[y] = value
                    if len(set(values.values())) > 1:
                        answers.append(Counter(["Open"]))
                    else:
                        answers.append(Counter(f"(Certain {v} e{y:02b})" for y, v in values.items()))
        got = tmetta(binary, profile, program + "\n".join(tests))
        expect(len(got), len(answers), "trial cases")
        for label, obs, goal in zip(["initial", *tests], got, answers):
            expect(obs, goal, (profile, corrupt, label))
        number += len(tests)
    return number


def instrument(binary, profile):
    """Compare every pair of sources after changing the active reader family."""
    source = (HERE / "shared-instrument.metta").read_text()
    fixtures = [
        ["(Circuit 0 0)", "(Circuit 1 0)"], ["(EqualAt West 0)", "(DifferentAt East 1 0)"],
        "Distinct", "Distinct", "Shared", "Unknown", "()", "Shared", "Shared",
        "(Original 0 1)", "()", "Distinct", "()",
        ["(Indeterminate West 2 1)", "(Indeterminate East 2 1)"], "Unknown",
        "()", "()", "Unknown", "()", "()",
        ["(Indeterminate Echo 2 1)", "(Indeterminate Silent 0 1)"], "Unknown",
    ]
    expected = [Counter([row] if isinstance(row, str) else row) for row in fixtures]
    expect(tmetta(binary, profile, source), expected, "instrument observations")

    values = {f"(Sample r{x}{y})": (x, y) for x, y in product(range(2), repeat=2)}
    values.update({f"(Node {x})": (x, x) for x in range(2)})
    values["(Sample rx)"] = None
    header = source.split("!(match", 1)[0]
    for use in product((False, True), repeat=2):
        program = header
        for keep, reader in zip(use, ("West first-channel", "East second-channel")):
            if not keep:
                program = program.replace(f"(Reader {reader})", "")
        queries = []
        answers = []
        for a, b in product(values, repeat=2):
            queries.append(f"!(judgment {a} {b})")
            if not any(use) or values[a] is None or values[b] is None:
                result = "Unknown"
            else:
                agree = all(values[a][i] == values[b][i] for i in range(2) if use[i])
                result = "Shared" if agree else "Distinct"
            answers.append(Counter([result]))
        expect(tmetta(binary, profile, program + "\n".join(queries)), answers, ("views", use))
    return len(fixtures) + 4 * len(values) ** 2


def portable(binary, language, profile):
    """Same answers at the chosen observer; do not require common print conventions."""
    path = HERE / "reviewed-readings.metta"
    actual = run(binary, "--lang", language, "--profile", profile, str(path))
    reports = {"r1": ("Ada", "West"), "r2": ("Bao", "West"), "r3": ("Cai", "East")}
    meanings = {"v1": "red", "v2": "blue", "v3": "red"}
    stages = [
        ("initial", 0, "v1", {"v1"}), ("changed", 2, "v2", {"v1"}),
        ("restored", 2, "v3", {"v1"}), ("reapproved", 1, "v3", {"v1", "v3"}),
        ("offline", 1, "v3", {"v1", "v3"}),
    ]
    outputs = []
    for stage, edits, version, grants in stages:
        outputs.extend([["true" if language == "petta" else "()"]] * edits)
        outputs.append([f"(Stage {stage})"])
        color = meanings[version]
        live = {k: v for k, v in reports.items() if stage != "offline" or v[1] != "West"}
        outputs.append([f"(Reading {color} {k} {who} {site} {version})" for k, (who, site) in live.items()])
        outputs.append([f"(SameColor {color} r1 {old} {version})" for old in grants
                        if "r1" in live and color == meanings[old]])
        outputs.append([f"(MaySend {color} r1 {version})"] if "r1" in live and version in grants else [])
        outputs.append([f"(RecordedGrant r1 {meanings[v]} {v})" for v in grants])

    if language == "petta":  # one line per answer, no line for an empty bag
        offset = 0
        for i, bag in enumerate(outputs):
            expect(Counter(actual[offset:offset+len(bag)]), Counter(bag), (profile, i))
            offset += len(bag)
        expect(offset, len(actual), profile)
    else:
        expected = [Counter(bag) for bag in outputs if bag or profile == "he-dtt"]
        if any(not (s.startswith("[") and s.endswith("]")) for s in actual):
            raise ValueError(f"{profile}: result was not an answer bag")
        found = [Counter(s[1:-1].split(", ") if s != "[]" else []) for s in actual]
        expect(found, expected, profile)
    return len(outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, help="CeTTa executable with tmetta and tcalc")
    parser.add_argument("--portable", action="store_true", help="also check PeTTa, HE, HE-DTT and tMeTTa")
    args = parser.parse_args()
    if args.portable and not args.cetta:
        parser.error("--portable requires --cetta")
    panels = finite_panels()
    print(f"{len(panels)} panels; 602 nonempty unrestricted joins without a coherent record")
    if args.cetta is None:
        return
    binary = args.cetta.resolve()
    for profile in ("native", "eager"):
        got = tmetta(binary, profile, PROGRAM.read_text())
        spec = predicted()
        expect(len(got), len(spec), f"{profile} results")
        for i, (actual, required) in enumerate(zip(got, spec)):
            expect(actual, required, (profile, i))
        run_panels(binary, profile, panels)
        print(f"{profile}: {len(spec)} observations; {len(panels)} live panels; "
              f"{check_population(binary, profile)} policy and search tests; "
              f"{route_cases(binary, profile)} coverage observations; "
              f"{instrument(binary, profile)} instrument tests; "
              f"{calibration(binary, profile)} calibration tests")
    print(f"Transform: {race(binary)} races and one incomplete search")
    if args.portable:
        for language, profile in (("petta", "extended"), ("he", "he"), ("he", "he-dtt"),
                                  ("tmetta", "native"), ("tmetta", "eager")):
            print(f"{profile}: {portable(binary, language, profile)} portable observations")


if __name__ == "__main__":
    main()
