"""Check physical alias origins, including equal copies and an edited view."""
import argparse
from collections import Counter
from itertools import count
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from build_petta_application_observer import digest
from build_petta_ordinary_checked import ALIAS_PROVIDER_OBJECTS, ROUTE
from check_petta_compiled_origin_observer import read_manifest
from check_petta_open_origin_observer import require
from check_petta_ordinary_checked import report


COPY = "(= (alias-peer $x middle) (quote (same $x)))"
GUEST = """!(import! &self member-a)
!(import! &self member-b)
(ALIAS alias-entry alias-relay alias-peer)
(= (alias-entry $x first)
   (let $_ (import! &self member-late) (quote edited)))
!(old (collapse (let $result (alias-entry token $side)
  (quote (picked $side $result)))))
!(new (collapse (alias-entry token middle)))
"""
OBSERVED = ["true", "true",
            "(old ((picked first edited) (picked middle (same token)) (picked middle (same token))))",
            "(new ((same token) (same token) (same token)))"]
CACHE = """(=e alias-start alias-peer)
(a-pad data)
(= (alias-peer $x) (quote (same $x)))
(b-pad data)
(= (alias-peer $x) (quote (same $x)))
!(one (collapse (alias-start token)))
!(again (collapse (alias-start token)))
!(add-atom &self (other-pad data))
!(two (collapse (alias-start token)))
"""
REPAIRED_FRESH = [
    "(before (old))", "true", "(external-edit (old))", "true",
    "(growth-without-rule (old))", "true", "(visible-new-rule (old new))",
    "(written ((quote new)))", "(first-call-at-peer (new old))",
]


def run(binary, guest, env, linked):
    flags = ["--petta-linked-import"] if linked else []
    proc = subprocess.run([binary, "--lang", "petta", "--profile", "extended", *flags, guest],
                          text=True, capture_output=True, env=env, timeout=30)
    require(proc.returncode == 0, proc)
    evidence = []
    for line in proc.stderr.splitlines():
        event, phase, owner, slot, grade, member, revision, local, composed = line.split()
        require(event == "[alias-evidence]" and phase in ("current", "past") and
                owner in ("lease", "projection"), line)
        evidence.append((phase, owner, *map(int, (slot, grade, member, revision, local, composed))))
    return proc.stdout.splitlines(), evidence


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("frozen", type=Path)
    p.add_argument("native", type=Path)
    p.add_argument("--work-dir", type=Path, required=True)
    p.add_argument("--repaired", action="store_true",
                   help="the host includes the named alias-cache correction")
    a = p.parse_args()
    native, frozen = a.native.resolve(strict=True), a.frozen.resolve(strict=True)
    stock, checked, fault = frozen / "control", native / "checked", native / "fault"
    manifest = read_manifest(native / "inputs.sha256")
    modules = [name for name in ALIAS_PROVIDER_OBJECTS["dynamic"] if name in manifest]
    linked_objects = [name for name in ALIAS_PROVIDER_OBJECTS["linked"] if name in manifest]
    without_provider = "without-alias-provider"
    if linked_objects:
        require(not modules and len(linked_objects) == len(ALIAS_PROVIDER_OBJECTS["linked"]) and
                without_provider in manifest, "incomplete or ambiguous linked provider")
        linked_objects.append(without_provider)
    overlays = [name for name in ("alias-overlay-control", "fault-alias-overlay-control") if name in manifest]
    masks = [name for name in ("alias-mask-cache-control",) if name in manifest]

    def unchanged():
        require(manifest["frozen-manifest"] == digest(frozen / "inputs.sha256") and
                manifest["stock-control"] == digest(stock) and
                all(manifest[b.name] == digest(b) for b in (checked, fault)) and
                all(manifest[name] == digest(native / name)
                    for name in modules + linked_objects + overlays + masks), "inputs changed")

    unchanged()
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("CETTA_CHECK", "CETTA_PETTA_"))}
    env.update(CETTA_OPEN_EQUATIONS_REFERENCE="1", CETTA_PETTA_MATCH_DECISION="off")
    runs, grades = Counter(), Counter()
    with tempfile.TemporaryDirectory(prefix="petta-alias-origin-", dir=a.work_dir) as root:
        root = Path(root)
        serial = count()
        guest = root / "guest.metta"
        for side in ("a", "b", "late"):
            (root / f"member-{side}.metta").write_text(f"({side}-pad marker)\n{COPY}\n")

        def verify(binary, guest, linked, fault_name=None):
            output = root / f"report-{next(serial)}.data"
            opts = dict(env, CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(output),
                        CETTA_PETTA_ALIAS_CHECK_EVENTS="1")
            if fault_name:
                opts["CETTA_PETTA_ORDINARY_CHECK_FAULT"] = fault_name
            observed, trace = run(binary, guest, opts, linked)
            return observed, trace, report(output, "checked")

        for form in ("=e", "=e>", "=e<"):
            guest.write_text(GUEST.replace("ALIAS", form))
            for linked in (False, True):
                want, _ = run(stock, guest, env, linked)
                out, trace, reads = verify(checked, guest, linked)
                old = [t for t in trace if t[0] == "past"]
                require(out == want == OBSERVED and len(old) == 2 and
                        len(trace) == reads["alias-origin", "agree"] == 7 and
                        reads["alias-word", "agree"] == 2 and
                        all(t[3] == 1 for t in trace) and
                        not any(n for k,n in reads.items() if k[1] == "disagree"),
                        ("alias sources not read", form, linked, out, trace, reads))
                require(old[0][-1] != old[1][-1] and
                        ((old[0][4] != old[1][4] and old[0][-2] == old[1][-2] == 1)
                         if linked else old[0][4] == old[1][4] and old[0][-2] != old[1][-2]),
                        ("same printed clauses did not preserve their physical occurrences", linked, old))
                for before, after in zip(old, trace[-3:-1]):
                    require(before[4] == after[4] and before[-2:] == after[-2:],
                            ("current and retained member identity changed", old, trace))
                runs["linked" if linked else "copied"] += 1
                grades.update(reads)
                if form != "=e":
                    continue
                for mutation, point, n in (("alias-equal-visit", "alias-word", 2),
                                           ("alias-retained-rank", "alias-origin", 7)):
                    faulty, _, caught = verify(fault, guest, linked, mutation)
                    require(faulty == OBSERVED and caught[point, "disagree"] == n and
                            caught["alias-origin", "agree"] == 0 and
                            [k[0] for k,v in caught.items() if k[1] == "disagree" and v] == [point],
                            ("fault was concealed by equal equation text", mutation, faulty, caught))
                    runs[mutation] += 1

        for cause, prefix, output_prefix in (
            ("unsupported-shape", "!(let $world (new-space) (add-atom &self (=e opaque-head (a $world))))\n", ["true"]),
            ("resource", "(unused data)\n" * 1050, []),
        ):
            guest.write_text(prefix + GUEST.replace("ALIAS", "=e"))
            out, _, verdicts = verify(checked, guest, True)
            require(out == output_prefix + OBSERVED and verdicts["alias-word", "not-covered", cause] == 2 and
                    verdicts["alias-admission", "not-covered", cause] >= 2 and
                    verdicts["alias-origin", "agree"] == verdicts["alias-origin", "disagree"] == 0,
                    ("unobserved physical word certified", cause, verdicts))
            runs[cause] += 1

        if modules or linked_objects:
            guest.write_text(GUEST.replace("ALIAS", "=e"))
            if linked_objects:
                isolated = native / without_provider
            else:
                require(len(modules) == 2, "partially manifested alias sidecars")
                isolated = root / "without-sidecar"
                shutil.copy2(checked, isolated)
            out, _, verdicts = verify(isolated, guest, True)
            require(out == OBSERVED and verdicts["alias-word", "not-covered", "resource"] == 2 and
                    verdicts["alias-admission", "not-covered", "resource"] >= 2 and
                    all(verdicts[point, result] == 0
                        for point in ("alias-word", "alias-origin", "alias-admission", "alias-cache-word")
                        for result in ("agree", "disagree")),
                    ("unavailable provider changed execution or issued a verdict", out, verdicts))
            runs["missing linked provider" if linked_objects else "missing sidecar"] += 1

        guest.write_text(CACHE)
        original, _ = run(stock, guest, env, False)
        out, trace, reads = verify(checked, guest, False)
        require(out == original == ["(one ((same token) (same token)))", "(again ((same token) (same token)))", "true",
                                     "(two ((same token) (same token)))"] and
                reads["alias-word", "agree"] == 1 and reads["alias-origin", "agree"] == 6 and
                reads["alias-cache-word", "agree"] == 2 and
                [t[0] for t in trace] == ["current", "current", "current", "current", "past", "past"] and
                [t[4:] for t in trace[:2]] == [t[4:] for t in trace[2:4]] == [t[4:] for t in trace[4:]],
                ("cache reuse backdated or discarded source evidence", trace, reads))
        runs["cached historical alias"] += 1
        grades.update(reads)
        unfolding = Path(__file__).with_name("petta-aliased-call-retry.metta")
        original, _ = run(stock, unfolding, env, False)
        out, trace, reads = verify(checked, unfolding, False)
        require(out == original and original[0] == "(shrink-old ((picked first edited)))" and
                original[1] == "(shrink-fresh ())" and any(t[0] == "past" and t[3] == 1 for t in trace)
                and not any(v for k,v in reads.items() if k[1] == "disagree"),
                ("retracted alias rewrote history or froze the live match", out, trace, reads))
        runs["live retraction"] += 1
        grades.update(reads)
        for suffix, expected, admissions, words, reaches in (
            ("origin", ["(separate ((original token)))", "true", "(congruent ((original token) (peer token)))"], 2, 2, 3),
            ("admission", ["(child (from-child))", "(reflexive (from-literal))", "(open (from-open))"], 3, 1, 1),
            ("scalars", ["(signed ((left token)))", "true", "(bridged ((left token) (right token)))"], 2, 2, 3),
        ):
            fixture = Path(__file__).with_name(f"petta-compound-alias-{suffix}.metta")
            original, _ = run(stock, fixture, env, False)
            observed, trace, counts = verify(checked, fixture, False)
            require(observed == original == expected and counts["alias-admission", "agree"] == admissions and
                    counts["alias-word", "agree"] == words and counts["alias-origin", "agree"] == len(trace) == reaches and
                    not any(v for k,v in counts.items() if k[0].startswith("alias-") and k[1] != "agree"),
                    (suffix, observed, counts, trace))
            runs[f"compound {suffix}"] += 1
            grades.update(counts)

        for depth in (2, 3, 4, 6, 8, 12):
            left, right = "leaf-a", "leaf-b"
            for level in range(depth):
                left, right = f"(tag-{level} {left})", f"(tag-{level} {right})"
            guest.write_text(f"""(=e {left} lookup-a)
(=e> {right} lookup-b)
(= (lookup-a token) (quote A))
(= (lookup-b token) (quote B))
(= (lookup-b token) (quote B))
!(before (collapse (lookup-a token)))
!(add-atom &self (=e leaf-a leaf-b))
!(after (collapse (lookup-a token)))
""")
            original, _ = run(stock, guest, env, False)
            observed, trace, counts = verify(checked, guest, False)
            require(observed == original == ["(before (A))", "true", "(after (A B B))"] and
                    counts["alias-admission", "agree"] == 2 and counts["alias-word", "agree"] == 2 and
                    counts["alias-origin", "agree"] == len(trace) == 4 and
                    len({t[-2:] for t in trace[-2:]}) == 2 and
                    not any(v for k,v in counts.items() if k[0].startswith("alias-") and k[1] != "agree"),
                    (depth, observed, counts, trace))
            runs["nested compounds"] += 1
            grades.update(counts)

        # This source exposes a known bug in the pinned stock catalogue.
        # Checking must detect it, not fix it or change the achieved result.
        stale = Path(__file__).with_name("petta-alias-cache-fresh-equation.metta")
        original, _ = run(stock, stale, env, False)
        observed, _, counts = verify(checked, stale, False)
        disagreed = [k[0] for k, v in counts.items() if k[1] == "disagree" and v]
        require("(visible-new-rule (old))" in original, ("lost stale stock control", original))
        if a.repaired:
            require(observed == REPAIRED_FRESH and not disagreed and
                    counts["alias-word", "agree"] == 5 and counts["alias-origin", "agree"] == 7,
                    ("fresh repaired catalogue differs from reference", observed, counts))
            runs["fresh returned word"] += 1
            grades.update(counts)
        else:
            require(observed == original and counts["alias-cache-word", "disagree"] == 1 and
                    disagreed == ["alias-cache-word"],
                    ("stale catalogue was missed or changed", observed, counts))
            runs["stale returned word"] += 1

        for mask in masks:
            output = root / "mask-admission.data"
            normal = subprocess.run([native / mask], env=env, capture_output=True, text=True, timeout=30)
            witnessed = subprocess.run([native / mask], capture_output=True, text=True, timeout=30,
                env=dict(env, CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(output)))
            counts = report(output, "checked")
            require(normal.returncode == witnessed.returncode == 1 and normal.stdout == witnessed.stdout and
                    not normal.stderr and not witnessed.stderr and
                    "newly revealed: mask 0/1 (0 candidates), linked mask 0/1 (0 candidates)" in normal.stdout and
                    "newly hidden: mask 1/0 (1 candidates), linked mask 1/0 (1 candidates)" in normal.stdout and
                    counts["alias-admission", "agree"] == 8 and counts["alias-admission", "disagree"] == 4 and
                    [k[0] for k,v in counts.items() if k[1] == "disagree" and v] == ["alias-admission"],
                    ("missing-branch control", normal, witnessed, counts))
            runs["stale native admission"] = counts["alias-admission", "disagree"]
        if overlays:
            require(len(overlays) == 2, "partially manifested overlay controls")

            def overlay(binary, active, fault=False):
                out = root / f"overlay-{next(serial)}.data"
                opts = dict(env)
                if active:
                    opts.update(CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(out))
                if fault:
                    opts["CETTA_PETTA_ORDINARY_CHECK_FAULT"] = "alias-equal-landing"
                result = subprocess.run([native / binary], env=opts, capture_output=True, text=True, timeout=30)
                require(result.returncode == 0 and not result.stderr, result)
                return result.stdout, report(out, "checked") if active else Counter()

            normal, _ = overlay(overlays[0], False)
            witnessed, exact = overlay(overlays[0], True)
            corrupted, failed = overlay(overlays[1], True, True)
            require(normal == witnessed == corrupted and exact["alias-word", "agree"] == 8 and
                    exact["alias-word", "disagree"] == 0 and failed["alias-word", "agree"] == 4 and
                    failed["alias-word", "disagree"] == 4 and
                    not any(v for k,v in exact.items() if k[1] == "not-covered" and k[0] == "alias-word"),
                    (normal, witnessed, corrupted, exact, failed))
            runs["overlay exact"] = exact["alias-word", "agree"]
            runs["overlay wrong backing"] = failed["alias-word", "disagree"]
    unchanged()
    print("alias origins:", dict(runs), "; checked words:", grades["alias-word", "agree"],
          "; checked reaches:", grades["alias-origin", "agree"])


if __name__ == "__main__":
    main()
