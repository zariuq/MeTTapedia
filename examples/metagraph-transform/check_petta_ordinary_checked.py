"""Verify ordinary PeTTa openings without turning on the compiled probe."""
import argparse
from collections import Counter
from itertools import product
import os
from pathlib import Path
import tempfile

from build_petta_application_observer import digest
from build_petta_ordinary_checked import ROUTE
from check_petta_compiled_origin_observer import read_manifest
from check_petta_open_origin_observer import EXPECTED_STOP, OPEN, cases, require, run
from check_equation_emission_vectors import alpha_word, offer, parse


POINTS = ("word", "source", "head", "image")
FAULTS = {
    "source-owner": "source",
    "equal-occurrence": "word",
    "head-result": "head",
    "caller-map": "image",
    "split-body": "image",
}
EXPECTED = ["(observed ((visible rigid yes bound rigid yes) (visible rigid yes bound rigid yes)))"]


def report(path, mode):
    head, *entries = path.read_text().splitlines()
    require(head == f"(check-run ({ROUTE} {mode}))", ("wrong checked mode", head))
    result = Counter()
    for line in entries:
        tag, route, point, grade, *tail = line.removeprefix("(").removesuffix(")").split()
        require(tag == "check" and route == ROUTE and (point in POINTS or
                point in ("retained", "linked", "linked-retained", "alias-word", "alias-origin",
                          "alias-admission", "alias-cache-word", "rigid-head", "rigid-image")), line)
        require(grade in ("agree", "disagree", "not-covered"), line)
        key = (point, grade, *tail[:-1])
        require(key not in result, ("duplicate verdict", line))
        result[key] = int(tail[-1])
    require(all((p, k) in result for p in POINTS for k in ("agree", "disagree")),
            ("missing native verdicts", result))
    return result


def checked_run(binary, profile, guest, env, file, *, mode="checked", fault=None, trace=False):
    opts = dict(env, CETTA_CHECK=f"{ROUTE}={mode}", CETTA_CHECK_REPORT=str(file))
    if fault:
        opts["CETTA_PETTA_ORDINARY_CHECK_FAULT"] = fault
    if trace:
        opts["CETTA_PETTA_ORDINARY_CHECK_EVENTS"] = "1"
    out, err = run(binary, profile, guest, opts)
    if not trace:
        require(not err, ("unexpected diagnostic", err))
    return out, err.splitlines(), report(file, mode)


def metta(t):
    return "(" + " ".join(map(metta, t)) + ")" if isinstance(t, tuple) else t


def alpha_term(t):
    return alpha_word([(0, t, {})], [])[0][1]


def symbolic_matrix(control, checked, work, env):
    """Cross every three-position alias partition with nested argument words."""
    partitions = ("000", "001", "010", "011", "012")
    head = "opening-matrix"
    count = 0
    hits = 0
    for lhs_groups, query_groups, labels in product(
            partitions, partitions, (("red", "red"), ("red", "blue"), ("red", "$a"))):
        names = [f"$local{g}" for g in lhs_groups] + ["$tail"]
        form = ("=", (head, *[("port", x) for x in names]),
                ("quote", ("from-body", *names, "$private")))
        forms = [form, form]
        fields = [f"$caller{g}" for g in query_groups]
        query = (head, *[("port", ("shell", label, name))
                         for label, name in zip((*labels, "red"), fields)],
                 ("port", "$last"))
        wanted = []
        public = ("$caller0", "$caller1", "$caller2", "$last", "$a")
        for rank, equation in enumerate(forms):
            step = offer(equation, query, rank)
            if step:
                body, bindings = step
                wanted.append(("opening-result", body[1], *(bindings.get(v[1:], v) for v in public)))
        guest = work / "alias-matrix.metta"
        guest.write_text("\n".join(map(metta, forms)) + "\n" +
                         "!(observed (collapse (let $result " + metta(query) + " (quote " +
                         metta(("opening-result", "$result", *public)) + "))))\n")
        profile = "default" if count % 2 == 0 else "extended"
        use = env if count % 4 < 2 else dict(env, CETTA_PETTA_EQUATION_SLOT_FRAME_REFERENCE="1")
        baseline, err = run(control, profile, guest, use)
        out, _, verdicts = checked_run(checked, profile, guest, use, work / f"matrix-{count}.sexp")
        require(out == baseline and not err and len(out) == 1, ("changed native observation", count, out, baseline))
        observed = parse(out[0])
        require(observed[0] == "observed" and len(observed) == 2 and
                [alpha_term(x) for x in observed[1]] == [alpha_term(x) for x in wanted],
                ("independent symbolic oracle differs", count, query, expected_word(wanted), observed))
        require(not any(verdicts[p, "disagree"] for p in POINTS) and
                verdicts["image", "agree"] == len(wanted),
                ("native opening did not check", count, verdicts))
        count += 1
        hits += len(wanted)
    require(hits > 0 and hits < count * 2, ("need both clashes and hits", hits, count))
    return count, hits


def expected_word(items):
    return tuple(map(alpha_term, items))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("native", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    a = parser.parse_args()
    frozen, native = a.frozen.resolve(strict=True), a.native.resolve(strict=True)
    pins = read_manifest(native / "inputs.sha256")
    control, checked, fault = frozen / "control", native / "checked", native / "fault"

    def unchanged():
        require(pins["frozen-manifest"] == digest(frozen / "inputs.sha256") and
                pins["stock-control"] == digest(control) and
                all(pins[b.name] == digest(b) for b in (checked, fault)),
                "changed comparison inputs")
        require(digest(native / "out-plain.text") == digest(native / "out-ordinary.text"),
                "compiled-out machine's text changed")

    unchanged()
    base = {k: v for k, v in os.environ.items()
            if not k.startswith("CETTA_CHECK") and not k.startswith("CETTA_PETTA_ORDINARY_CHECK") and
            k not in ("CETTA_OPEN_EQUATIONS_REFERENCE", "CETTA_PETTA_MATCH_DECISION",
                      "CETTA_PETTA_EQUATION_SLOT_FRAME_REFERENCE")}
    ordinary = dict(base, CETTA_OPEN_EQUATIONS_REFERENCE="1", CETTA_PETTA_MATCH_DECISION="off")
    source = Path(__file__).with_name("petta-ordinary-opening-check.metta").read_text()
    count = Counter()
    coverage = Counter()
    with tempfile.TemporaryDirectory(prefix="petta-ordinary-checked-", dir=a.work_dir) as work:
        work = Path(work)
        for profile in ("default", "extended"):
            for mode in ("slot", "isolated"):
                env = ordinary if mode == "slot" else dict(ordinary, CETTA_PETTA_EQUATION_SLOT_FRAME_REFERENCE="1")
                for padding in (0, 3):
                    tag = f"{profile}-{mode}-{padding}"
                    guest = work / f"{tag}.metta"
                    guest.write_text("(padding irrelevant)\n" * padding + source)
                    baseline, err = run(control, profile, guest, env)
                    out, trace, verdicts = checked_run(
                        checked, profile, guest, env, work / f"{tag}.sexp", trace=True)
                    require(out == baseline == EXPECTED and not err,
                            ("stock opening observation changed", tag, out, baseline))
                    require(not any(verdicts[p, "disagree"] for p in POINTS) and
                            not any(n for k, n in verdicts.items() if k[1] == "not-covered") and
                            [verdicts[p, "agree"] for p in POINTS] == [3, 5, 5, 4] and
                            trace == [f"[opening-check] {mode} agree"] * 4,
                            ("wrong openings, missed clash, or wrong binding tier", tag, verdicts, trace))
                    count["native"] += 1
                    coverage.update(verdicts)
                    if padding == 3:
                        continue
                    for mutation, point in FAULTS.items():
                        out, _, corrupted = checked_run(fault, profile, guest, env,
                            work / f"{tag}-{mutation}.sexp", fault=mutation)
                        require(out == EXPECTED and [p for p in POINTS if corrupted[p, "disagree"]] == [point],
                                ("mutant not detected at the original boundary", tag, mutation, corrupted))
                        count["mutants"] += 1
                    out, _, sampled = checked_run(checked, profile, guest, env, work / f"{tag}-sampled.sexp",
                                                   mode="sampled:2")
                    require(out == EXPECTED and 0 < sum(sampled[p, "agree"] for p in POINTS) < 17 and
                            not any(sampled[p, "disagree"] for p in POINTS),
                            ("sampling changed execution or grading", tag, sampled))
                    count["sampled"] += 1

            for moved in (0, 1, 4):
                for limited in (False, True):
                    guest, _, _, _ = cases(work, moved, limited, 4)
                    tag = f"{profile}-retry-{moved}-{limited}"
                    wanted = EXPECTED_STOP if limited else OPEN
                    baseline, err = run(control, profile, guest, ordinary)
                    out, _, verdicts = checked_run(checked, profile, guest, ordinary, work / f"{tag}.sexp")
                    require(out == baseline == wanted and not err and
                            not any(verdicts[p, "disagree"] for p in POINTS) and
                            verdicts["source", "not-covered", "retired-source"] == (0 if limited else 2) and
                            verdicts["image", "agree"] > 0,
                            ("old source or its closure misclassified", tag, verdicts, out))
                    coverage.update(verdicts)
                    count["live retries"] += 1
                    if moved == 1 and not limited:
                        out, _, bypass = checked_run(checked, profile, guest, base, work / f"{profile}-open-tier.sexp")
                        # The candidate lease can check negative alias admission
                        # before compiled execution bypasses ordinary opening.
                        # This fixture has no alias word and reaches no ordinary
                        # activation; only an agreeing admission is permitted.
                        require(out == wanted and not any(n for k,n in bypass.items()
                                if k != ("alias-admission", "agree")),
                                ("a bypass counted as an ordinary opening", profile, bypass))
                        count["configured bypass"] += 1

            for cause, text in (
                ("unsupported-shape", "(= (loop-alias (left $r) (right $r)) (quote cycle))\n"
                                      "!(observed (collapse (loop-alias (left $z) (right (s $z)))))\n"),
                ("resource", "(= (large (box $x)) (quote (" + " tag" * 410 + " $x)))\n"
                             "!(observed (collapse (large (box $z))))\n"),
            ):
                guest = work / f"{profile}-{cause}.metta"
                guest.write_text(text)
                out, _, got = checked_run(checked, profile, guest, ordinary, work / f"{profile}-{cause}.sexp")
                baseline, err = run(control, profile, guest, ordinary)
                require(out == baseline and not err and got["head", "not-covered", cause] and
                        not any(got[p, "disagree"] for p in POINTS),
                        ("a refused structural region got a native verdict", cause, got, out))
                count["refusals"] += 1
            for name, leaves, argument, wanted, symbolic in (
                ("signed-zero", (("0.0", "plus"), ("-0.0", "minus")), "-0.0", "(minus)", False),
                ("numeric-kind", (("1", "integer"), ("1.0", "floating")), "1", "(integer)", False),
                ("truth-spelling", (("True", "upper"), ("true", "lower")), "True", "(upper lower)", True),
            ):
                guest = work / f"{profile}-{name}.metta"
                guest.write_text("".join(
                    f"(= (scalar-view (box {leaf}) $x) (quote {answer}))\n" for leaf, answer in leaves
                ) + f"!(collapse (scalar-view (box {argument}) $free))\n")
                out, _, got = checked_run(checked, profile, guest, ordinary, work / f"{profile}-{name}.sexp")
                baseline, err = run(control, profile, guest, ordinary)
                scope_holds = got["head", "agree"] == 2 and got["image", "agree"] == 2 if symbolic else (
                    got["head", "not-covered", "unsupported-shape"] > 0 and got["image", "agree"] == 0)
                require(out == baseline == [wanted] and not err and scope_holds and
                        not any(got[p, "disagree"] for p in POINTS),
                        ("scalar or normalized symbol on wrong comparison route", name, got, out))
                count["scalar boundaries"] += 1
        matrix, hits = symbolic_matrix(control, checked, work, ordinary)
    unchanged()
    print("ordinary checked controls:", dict(count))
    print("healthy and live-edit verdicts:", sorted(coverage.items()))
    print(f"{matrix} additional nested alias programs against the symbolic oracle, {hits} openings")


if __name__ == "__main__":
    main()
