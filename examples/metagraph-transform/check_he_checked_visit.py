"""Qualification of the private read-only checked HE visitor."""
import argparse
from collections import Counter
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile

from build_he_checked_visit import ROUTE
from build_petta_application_observer import digest
from check_equation_emission_vectors import offer, parse
from check_he_equation_check_pair import guest_inventory, raw_cases, require


def environment():
    env = os.environ.copy()
    for key in ("CETTA_CHECK", "CETTA_CHECK_REPORT", "HE_EQUATION_CHECK_FAULT",
                "CETTA_HE_MATCH_DECISION"):
        env.pop(key, None)
    return env


def run(cmd, env=None, ok=0):
    p = subprocess.run(cmd, env=environment() if env is None else env, text=True,
                       capture_output=True, timeout=60)
    require(p.returncode == ok, (Path(cmd[0]).name, p.returncode, p.stderr))
    return p


def check_run(args, report, mode=None, fault=None, planner=None, cli=False, extra_env=None):
    env = environment()
    if extra_env:
        env.update(extra_env)
    env["CETTA_CHECK_REPORT"] = str(report)
    if mode and not cli:
        env["CETTA_CHECK"] = f"{ROUTE}={mode}"
    if fault:
        env["HE_EQUATION_CHECK_FAULT"] = fault
    if planner is not None:
        env["CETTA_HE_MATCH_DECISION"] = planner
    if mode and cli:
        args = [args[0], "--check", f"{ROUTE}={mode}", *args[1:]]
    p = run(args, env)
    require(not p.stderr, (Path(args[0]).name, p.stderr))
    if mode in (None, "fast"):
        require(not report.exists(), "inactive check reported an observation")
        return p.stdout, {}
    lines = report.read_text().splitlines()
    require(bool(lines) and lines[0] == f"(check-run ({ROUTE} {mode}))", lines)
    counts, keys = Counter(), set()
    for line in lines[1:]:
        found = re.fullmatch(rf"\(check {re.escape(ROUTE)} (\S+) (.+) ([0-9]+)\)", line)
        require(found is not None, line)
        point, verdict, n = found.groups()
        require(point in ("complete", "stopped", "no-observation", "planned-offer",
                          "admitted-complete", "admitted-stopped",
                          "admitted-rigid-offer", "admitted-no-observation", "both-open-offer") and
                verdict in ("agree", "disagree", "not-covered unsupported-shape",
                            "not-covered plan-override", "not-covered changed-read",
                            "not-covered resource"), line)
        key = (point, verdict)
        require(key not in keys, line)
        keys.add(key)
        if int(n):
            counts[key] = int(n)
    return p.stdout, counts


def fixture(build, reports):
    control = run([build / "control"])
    raw_cases(control.stdout)
    require(not control.stderr, control.stderr)
    tested = [build / "checked-visit"]
    for mode in (None, "fast", "checked", "sampled:2"):
        tagged, verdicts = check_run(tested, reports / str(mode), mode)
        require(tagged == control.stdout, ("changed original visitor", mode))
        expected = {} if mode is None or mode == "fast" else {
            ("complete","agree"): 16 if mode == "checked" else 8,
            ("stopped","agree"): 24 if mode == "checked" else 16,
        }
        if mode == "checked":
            expected["complete", "disagree"] = 8
        require(verdicts == expected, (mode, verdicts, expected))
    for fault in ("omit-offer", "wrong-slot", "wrong-frame"):
        tagged, verdicts = check_run([build / "fault-visit"], reports / fault, "checked",
                                     fault=fault)
        require(tagged == control.stdout and verdicts == {
            ("complete", "disagree"): 24,
            ("stopped", "disagree"): 24,
        }, (fault, verdicts))


def machine_text(obj):
    # Read the object directly; no build tools from the provider are run.
    with tempfile.TemporaryFile(dir=obj.parent) as tmp:
        subprocess.run(["objcopy", "-O", "binary", "--only-section=.text",
                        obj, f"/proc/self/fd/{tmp.fileno()}"],
                       pass_fds=(tmp.fileno(),), check=True)
        tmp.seek(0)
        return tmp.read()


def switch_controls(build, space_object):
    env = environment()
    env["CETTA_CHECK"] = f"{ROUTE}=checked"
    p = run([build / "out-guest", "--help"], env, ok=2)
    require("checked execution is compiled out" in p.stderr, p.stderr)
    env["CETTA_CHECK"] = f"{ROUTE}=reference"
    p = run([build / "checked-guest", "--help"], env, ok=2)
    require("does not admit" in p.stderr, p.stderr)
    require(machine_text(build / "out-space.o") == machine_text(build / "plain-space.o"),
            "instrumentation did not compile out of the frozen space instructions")
    nm = subprocess.check_output(["nm", "-a", build / "out-space.o"], text=True)
    require(all(word not in nm for word in ("he_read_", "he_scan_member", "he_expected_at",
                                             "cetta_check_")), "check symbol survived compilation out")
    require("HE_EQUATION_CHECK_FAULT" not in
            (build / space_object).read_bytes().decode("latin-1"),
            "mutation controls leaked into the measured object")


def boundary(build, reports):
    want = ("boundary: empty; populated; unequal repeated part; edited stop; "
            "fresh; unsupported\n")
    for binary, mode in (("boundary-control",None), ("boundary-out",None),
                         ("boundary-checked",None), ("boundary-checked","checked")):
        seen, verdicts = check_run([build / binary], reports / (binary + str(mode)), mode)
        require(seen == want, (binary,mode,seen))
        require(verdicts == ({
            ("complete","agree"): 4,
            ("complete","not-covered unsupported-shape"): 1,
            ("stopped","not-covered changed-read"): 1,
        } if mode else {}), (binary,mode,verdicts))
    args = ["4096","1","stable"]
    control = run([build / "boundary-control", *args])
    seen, verdicts = check_run([build / "boundary-checked", *args],
                               reports / "bounded-scan", "checked")
    require(not control.stderr and seen == control.stdout and
            verdicts == {("complete","not-covered resource"): 1},
            ("bounded reference changed lookup",verdicts))
    args = ["plans"]
    control = run([build / "boundary-control", *args])
    seen, verdicts = check_run([build / "boundary-checked", *args],
                               reports / "planned-transport", "checked")
    require(not control.stderr and seen == control.stdout ==
            "plans: common permutation; stopped; split renaming; fused slots\n"
            and verdicts == {("complete","agree"): 1, ("stopped","agree"): 1,
                             ("complete","not-covered plan-override"): 2,
                             ("planned-offer","agree"): 2},
            ("not the same scope transport", verdicts))


def guest(build, frozen, reports):
    example = Path(__file__).with_name("he-native-equation-check.metta")
    for profile, opts in (("default", []), ("extended", ["--profile","extended"])):
        args = ["--lang", "he", *opts, example]
        stock = run([frozen / "control", *args])
        require(not stock.stderr, stock.stderr)
        guest_inventory(stock.stdout)
        for binary in ("out-guest", "checked-guest"):
            seen, verdicts = check_run([build / binary, *args], reports / (profile + binary))
            require(seen == stock.stdout and not verdicts, (profile,binary))
        for planner in (None, "off"):
            tag = profile + str(planner)
            seen, verdicts = check_run([build / "checked-guest", *args], reports / tag,
                                       "checked", planner=planner, cli=True)
            require(seen == stock.stdout and verdicts.get(("complete","agree"),0) >= 2
                    and not any(k[1] == "disagree" for k in verdicts),
                    (tag, verdicts))
            if profile == "extended" and planner is None:
                require(verdicts.get(("planned-offer","agree"),0) >= 5 and
                        not any(k[1] == "not-covered plan-override" for k in verdicts),
                        ("extended original planned offers were not checked",verdicts))


def term(x):
    return "(" + " ".join(map(term, x)) + ")" if isinstance(x, tuple) else x


def generated(build, frozen, reports, effectful):
    """The portable unifier and native visitor have different implementations."""
    rng = random.Random(217)

    def tree(depth):
        x = rng.choice(("red","yellow","blue"))
        return x if not depth or rng.randrange(3) == 0 else ("part", x, tree(depth - 1))

    declarations, commands, wanted = [], [], []
    for i in range(64):
        head = f"checked-h{i}"
        picked = tree(3)
        q = (head, ("pair", "$shared", "$shared")) if i % 2 else (
            head, ("pair", picked, picked))
        keep = (head, ("pair", picked, picked)) if i % 2 else (
            head, ("pair", "$rule", "$rule"))
        good_body = ("got", picked, picked) if i % 2 else ("got", "$rule", "$rule")
        same = ("=", keep, good_body)
        atoms = [same,same,("=", (head, ("pair", "left-only", "right-only")), "unreachable")]
        for j in range(6):
            l = picked if rng.randrange(2) else tree(3)
            r = l if rng.randrange(2) else ("different", l)
            atoms.append(("=", (head, ("pair", l, r)), ("witness", f"site{j}", l, r)))
        rng.shuffle(atoms)
        observed = [result[0] for k,raw in enumerate(atoms)
                    if (result := offer(raw, q, k)) is not None]
        require(len(observed) >= 2 and len(observed) < len(atoms),
                "insensitive generated match control")
        if effectful:
            atoms = [(eq,lhs,("let", "$ignored", ("println!", ("visit-effect",head)),body))
                     for eq,lhs,body in atoms]
        declarations.extend(term(a) for a in atoms)
        commands.append(f"!(collapse {term(q)})")
        wanted.append(Counter(observed))
    label = "effects" if effectful else "pure"
    source = reports / f"generated-{label}.metta"
    source.write_text("\n".join(declarations + commands) + "\n")
    profiles = [("default",[],"off"), ("extended",["--profile","extended"],"off")]
    if effectful:
        profiles += [("extended-conjunctive",["--profile","extended"],None),
                     ("extended-linear",["--profile","extended"],"linear")]
    for tag, profile, planner in profiles:
        args = ["--lang","he",*profile,source]
        original = environment()
        if planner is not None:
            original["CETTA_HE_MATCH_DECISION"] = planner
        stock = run([frozen / "control", *args], original)
        seen, verdicts = check_run([build / "checked-guest", *args],
                                   reports / (tag+"-generated-"+label), "checked", planner=planner)
        require(not stock.stderr and seen == stock.stdout, ("changed generated answers",tag))
        effects, words = [], []
        for line in seen.splitlines():
            if line.startswith("(visit-effect "):
                effects.append(line)
            else:
                words.append(line)
        require(all(w.startswith("[(") and w.endswith(")]") for w in words), (tag,words))
        require([Counter(parse(w[1:-1])) for w in words] == wanted,
                ("portable matcher disagrees with generated answers",tag))
        require(effects == ([
            f"(visit-effect checked-h{i})" for i, bag in enumerate(wanted)
            for _ in range(bag.total())
        ] if effectful else []), ("changed generated effects",tag))
        require(not any(k[1] == "disagree" for k in verdicts),
                ("disagreeing symbolic visitor",tag,label,verdicts))
        if not effectful:
            require(not verdicts, ("pure workload no longer bypasses the visitor",tag,verdicts))
        else:
            seen = verdicts.get(("complete","agree"),0)
            planned = verdicts.get(("planned-offer","agree"),0)
            require(seen >= len(wanted) and sum(verdicts.values()) == seen + planned
                    and planned == (sum(bag.total() for bag in wanted) if planner != "off" else 0),
                    ("effectful workload did not qualify enough visits",tag,verdicts))
            print(f"Generated {tag} HE effects: {seen} checked visits, {planned} verified planned offers.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("--space-object", default="checked-space.o",
                        choices=("checked-space.o", "space-landings.o"))
    a = parser.parse_args()
    build, frozen = (p.resolve(strict=True) for p in (a.build, a.frozen))
    pins = dict((line.split("  ",1)[1],line.split("  ",1)[0])
                for line in (build / "inputs.sha256").read_text().splitlines())
    binaries = ("control", "checked-visit", "fault-visit", "checked-guest", "out-guest",
                "boundary-control", "boundary-checked", "boundary-out", a.space_object,
                "out-space.o", "plain-space.o")
    require(pins["frozen-manifest"] == digest(frozen / "inputs.sha256") and
            pins["guest-control"] == digest(frozen / "control") and
            all(pins[n] == digest(build / n) for n in binaries), "changed build inputs")
    with tempfile.TemporaryDirectory(dir=build, prefix="observations.") as tmp:
        reports = Path(tmp)
        fixture(build, reports)
        switch_controls(build, a.space_object)
        boundary(build, reports)
        guest(build, frozen, reports)
        generated(build, frozen, reports, False)
        generated(build, frozen, reports, True)
    require(all(pins[n] == digest(build / n) for n in binaries), "changed tested binaries")
    print("Registry: off and fast silent, checked 16 complete + 24 stopped + 8 false-veto disagreements; "
          "sampled:2 checks the expected 24 visits.")
    print("Three receipt mutations refused; original output unchanged. Compiled-out space text identical.")
    print("Empty and populated reads agree. An edit, unsupported shape or scan limit is not agreement.")
    print("Planned common transport checked; split maps and fused slots uncovered.")
    print("Default and extended HE authored effects unchanged; actual extended planned offers checked.")
    print("Both HE profiles match the independent nested symbolic oracle on 64 pure and 64 effectful calls.")


if __name__ == "__main__":
    main()
