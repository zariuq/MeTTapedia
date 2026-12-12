"""Verify original member receipts across a real import during native retry."""
import argparse
from collections import Counter
from itertools import count
import os
from pathlib import Path
import subprocess
import tempfile

from build_petta_application_observer import digest
from build_petta_ordinary_checked import ROUTE
from check_petta_compiled_origin_observer import read_manifest
from check_petta_open_origin_observer import require
from check_petta_ordinary_checked import report


MID = "(= (linked-retry $fn (box $x) middle) ($fn $x))"
CLASH = "(= (linked-retry bad-head (box $x) clash) impossible)\n"
CALL = "(let $result (linked-retry linked-dispatch (box token) $side) (quote (picked $side $result)))"
LATE = """(= (linked-dispatch $x) (quote (dispatched $x)))
(= (linked-retry $fn (box $x) late) (quote (later $x)))
"""


def fixture(directory, projected, retired, cut):
    imports = [("&self", "member-a"), ("&self", "member-b")]
    effect = "(let $_ (import! &self late-member) (quote edited))"
    if retired:
        imports += [("&left-member", "member-a"), ("&right-member", "member-b")]
        effect = """(let* (($_ (import! &self late-replacement))
                      ($_ (remove-atom &left-member (= (linked-retry $f (box $v) middle) ($f $v))))
                      ($_ (remove-atom &right-member (= (linked-retry $f (box $v) middle) ($f $v)))))
                    (quote edited))"""
    script = "".join(f"!(import! {destination} {module})\n" for destination, module in imports)
    if projected:
        script += CLASH
    script += f"""(= (linked-retry $fn (box $x) first) {effect})
!(old (collapse {f'(once {CALL})' if cut else CALL}))
!(new (collapse (linked-retry linked-dispatch (box token) late)))
!(new-middle (collapse (linked-retry linked-dispatch (box token) middle)))
"""
    guest = directory / "guest.metta"
    guest.write_text(script)
    old = ["(picked first edited)"]
    if not cut:
        old += ["(picked middle (dispatched token))"] * 2
    fresh = ["(dispatched token)"] * (1 if retired else 2)
    expected = ["true"] * len(imports) + [
        f"(old ({' '.join(old)}))", "(new ((later token)))", f"(new-middle ({' '.join(fresh)}))",
    ]
    return guest, expected


def run(binary, profile, source, linked, env):
    flags = [] if profile == "default" else ["--profile", profile]
    if linked:
        flags.append("--petta-linked-import")
    finished = subprocess.run([binary, "--lang", "petta", *flags, source],
                              text=True, capture_output=True, env=env, timeout=30)
    require(finished.returncode == 0, (profile, source.name, finished))
    for event in finished.stderr.splitlines():
        require(event.startswith("[retained-evidence] "), event)
    return finished.stdout.splitlines(), finished.stderr.splitlines()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("frozen", type=Path)
    p.add_argument("native", type=Path)
    p.add_argument("--work-dir", type=Path, required=True)
    a = p.parse_args()
    native, frozen = a.native.resolve(strict=True), a.frozen.resolve(strict=True)
    stock, checked, fault = frozen / "control", native / "checked", native / "fault"
    manifest = read_manifest(native / "inputs.sha256")

    def unchanged():
        require(manifest["frozen-manifest"] == digest(frozen / "inputs.sha256") and
                manifest["stock-control"] == digest(stock) and
                all(manifest[b.name] == digest(b) for b in (checked, fault)), "inputs changed")

    unchanged()
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("CETTA_CHECK", "CETTA_PETTA_"))}
    env.update(CETTA_OPEN_EQUATIONS_REFERENCE="1", CETTA_PETTA_MATCH_DECISION="off")
    with tempfile.TemporaryDirectory(prefix="petta-linked-retry-", dir=a.work_dir) as root:
        root = Path(root)
        serial = count()
        (root / "member-a.metta").write_text(f"(a-pad marker)\n{MID}\n")
        (root / "member-b.metta").write_text(f"(b-pad marker)\n{MID}\n")
        (root / "late-member.metta").write_text(LATE)
        (root / "late-replacement.metta").write_text(f"(replacement-pad marker)\n{MID}\n{LATE}")

        def verify(binary, profile, guest, mutation=None, linked=True):
            output = root / f"report-{next(serial)}.data"
            opts = dict(env, CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(output),
                        CETTA_PETTA_RETAINED_CHECK_EVENTS="1")
            if mutation:
                opts["CETTA_PETTA_ORDINARY_CHECK_FAULT"] = mutation
            observed, trace = run(binary, profile, guest, linked, opts)
            return observed, trace, report(output, "checked")

        runs, grades = Counter(), Counter()
        for profile in ("default", "extended"):
            for projected in (False, True):
                kind = "projection" if projected else "lease"
                for retired in (False, True):
                    for cut in (False, True):
                        guest, expected = fixture(root, projected, retired, cut)
                        baseline, no_trace = run(stock, profile, guest, True, env)
                        got, trace, verdicts = verify(checked, profile, guest)
                        n = 0 if cut else 2
                        sites = [line for line in trace if "linked-check" in line]
                        require(got == baseline == expected and not no_trace and
                                verdicts["linked-retained", "agree"] == n and len(sites) == n and
                                all(f"linked-check {kind}" in site and site.endswith(" 1") for site in sites)
                                and not any(v for k, v in verdicts.items() if k[1] == "disagree"),
                                ("no original linked receipt", profile, kind, retired, cut, got, trace, verdicts))
                        if projected and not cut:
                            require("[retained-evidence] promoted 3/3" in trace,
                                    ("the catalogue did not compact with receipts", trace))
                        runs[f"{kind} {'cut' if cut else 'retry'}"] += 1
                        grades.update(verdicts)
                        if cut or not retired:
                            continue
                        for mutation in ("same-slot-other-member", "wrong-revision",
                                         "no-linked-witness", "late-linked-issue"):
                            faulty, _, caught = verify(fault, profile, guest, mutation)
                            refused = mutation in ("no-linked-witness", "late-linked-issue")
                            require(faulty == expected and caught["linked-retained", "agree"] == 0 and
                                    caught["linked-retained", "disagree"] == (0 if refused else 2) and
                                    caught["linked-retained", "not-covered", "retired-source"] ==
                                        (2 if refused else 0) and
                                    all(n == verdicts[k] for k, n in caught.items() if k[0] != "linked-retained"),
                                    ("wrong handling of corrupted evidence", mutation, faulty, caught))
                            runs["refusals" if refused else "disagreements"] += 1
            guest, _ = fixture(root, True, False, False)
            original, no_trace = run(stock, profile, guest, False, env)
            copied, trace, verdicts = verify(checked, profile, guest, linked=False)
            require(copied == original and not no_trace and
                    not any(v for k,v in verdicts.items() if k[0].startswith("linked")) and
                    not any("linked-check" in line for line in trace),
                    ("a copied import borrowed linked authority", verdicts))
            runs["copied"] += 1
            (root / "late-open.metta").write_text("(= (settle-open fixed) (quote done))\n")
            guest.write_text("""!(import! &self member-a)
!(import! &self member-b)
(= (linked-retry bad (box $x) clash) impossible)
(= (linked-retry $fn (box $x) first)
   (let $_ (import! &self late-open) (quote edited)))
!(old (collapse (let $result (linked-retry settle-open (box $shared) $side)
  (if (== $side first) (quote (picked first $result))
      (quote (picked $side $shared $result))))))
""")
            original, no_trace = run(stock, profile, guest, True, env)
            got, _, verdicts = verify(checked, profile, guest)
            require(got == original == ["true", "true",
                    "(old ((picked first edited) (picked middle fixed done) (picked middle fixed done)))"]
                    and not no_trace and verdicts["linked-retained", "agree"] == 2 and
                    verdicts["image", "agree"] > 0 and
                    not any(v for k, v in verdicts.items() if k[1] == "disagree"),
                    ("the late module did not bind the old call's caller variable", original, got, verdicts))
            grades.update(verdicts)
            runs["open caller"] += 1
        print("linked retained:", dict(runs), "; historical agreements:", grades["linked-retained", "agree"])
    unchanged()


if __name__ == "__main__":
    main()
