"""Compare original binder firings and distinguish their later permitted bindings.

Fresh matcher locals are not rigid fresh-name literals. The reference
programs promote a still-open local into the made atom. A deliberately
aliased variant instead reads the earlier occurrence. Probes use EQ on
six independently read components, never pattern repetition to force an
identity that was not there originally.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


def require(test, message):
    if not test:
        raise ValueError(message)


def reference(suite):
    require(suite["format"] == "scoped-activation-v1" and suite["fixture"] == "duplicated-argument-under-lambda-v1",
            "unknown format or fixture")
    for case in suite["runs"]:
        held = set(case["reserve"])
        seen = []
        complete = True
        require(len(case["word"]) == len(case["offers"]), "missing allocation proposal")
        for event, proposal in zip(case["word"], case["offers"]):
            if event in (2, 4):
                complete = False
                break
            forbidden = held | {7}  # Owner of caller 9 in this specimen.
            if event == 1:
                forbidden.add(6)
            chosen = proposal if proposal not in forbidden else max(forbidden | {0}) + 1
            seen.append(chosen)
            held.add(chosen)
        require((seen, complete) == (case["issued"], case["complete"]), case)
    for case in suite["exports"]:
        require(sorted(case["word"]) == [0, 1] and len(case["scopes"]) == 2, case)
        a, b = [dict(zip(case["word"], case["scopes"]))[i] for i in (0, 1)]
        values = {}
        for name, val in [(("caller", 9), "caller"), (("private", a), "left"), (("private", b), "right")]:
            if name in values and values[name] != val:
                break
            values[name] = val
        else:
            require(case["independent"], case)
            actual = [values[("private", x)] for x in (a, a)] + [values[("caller", 9)]] + [
                values[("private", x)] for x in (b, b)] + [values[("caller", 9)]]
            for p in suite["probes"]:
                require((actual == p["parts"]) == p["ok"], p)
            continue
        require(not case["independent"], case)


def program(suite):
    lines, wanted = [], []

    def step(local_count, commands, permitted=True):
        lines.extend([f"FIRE locals={local_count} fresh=0 cut=after budget=-1", *commands, "END"])
        wanted.append("ADMITTED" if permitted else "REFUSED")

    def read_port(occ, wing, x, y, c):
        return f"READ {occ} (w{wing} (lam (lam (pair (pair {x} {y}) {c}))))"

    for case in suite["exports"]:
        lines.append("RESET")
        step(1, ["MAKE 0 0 0 (src (lam (lam (pair (pair ^1 ^1) $0))))"])
        issued, occs = {}, {}
        for j, (wing, proposed) in enumerate(zip(case["word"], case["scopes"])):
            commands = ["READ 1 (src (lam (@apply $0 ^0)))"]
            if proposed in issued:
                old_wing = issued[proposed]
                commands.append(read_port(occs[old_wing], old_wing, "$1", "$2", "$3"))
            commands.append(f"MAKE 0 0 0 (w{wing} (lam (@apply $0 $1)))")
            step(4 if proposed in issued else 2, commands)
            issued[proposed] = wing
            occs[wing] = j + 2
        # These queries compare actual values and aliasing *before* later bindings.
        step(7, ["READ 1 (src (lam (lam (pair (pair ^1 ^1) $6))))",
                 read_port(occs[0], 0, "$0", "$1", "$2"), read_port(occs[1], 1, "$3", "$4", "$5"),
                 "EQ $0 | $1", "EQ $3 | $4", "EQ $2 | $6", "EQ $5 | $6"])
        step(6, [read_port(occs[0], 0, "$0", "$1", "$2"), read_port(occs[1], 1, "$3", "$4", "$5"),
                 "TELL $0 | left", "TELL $3 | right", "TELL $2 | caller"], case["independent"])
        if case["independent"]:
            for probe in suite["probes"]:
                step(6, [read_port(occs[0], 0, "$0", "$1", "$2"), read_port(occs[1], 1, "$3", "$4", "$5"),
                         *(f"EQ ${i} | {val}" for i, val in enumerate(probe["parts"]))], probe["ok"])
        else:
            # Failed tells do not partly bind the first occurrence.
            step(6, [read_port(occs[0], 0, "$0", "$1", "$2"), read_port(occs[1], 1, "$3", "$4", "$5"),
                     "TELL $3 | right", "EQ $0 | right", "EQ $1 | right", "EQ $4 | right"])
    return "\n".join(lines) + "\n", wanted


def compare(t, source, expected):
    runs = [
        ("ocaml", [t / "build/tcalc_spec", "--oracle"], None),
        *((be, [t / "build/tcalc_showcase", "--oracle"], dict(os.environ, TCALC_REF_BACKEND=be))
          for be in ("c", "x86", "checked")),
    ]
    for be, cmd, env in runs:
        result = subprocess.run(cmd, input=source, text=True, capture_output=True, env=env, check=True)
        got = [line.split()[0] for line in result.stdout.splitlines() if line.strip()]
        require(len(got) == len(expected), (be, len(got), len(expected), result.stderr))
        require(got == expected, (be, [(n, a, b) for n, (a, b) in enumerate(zip(got, expected)) if a != b]))
        print(f"{be}: {len(got)} original firing and future-binding verdicts")

    def strict(batch):
        out = subprocess.run([t / "build/tcalc_showcase", "--oracle"], input=batch,
                             text=True, capture_output=True, check=True,
                             env=dict(os.environ, TCALC_REF_BACKEND="vericore"))
        return [s for s in out.stdout.splitlines() if s.strip()]

    # Never compare events after a decline with a run that *published* there.
    # Replay just that entry prefix, with and without the declining command.
    cursor = certified = declined = 0
    for group in source.split("RESET\n")[1:]:
        fires = [s + "END\n" for s in group.split("END\n") if s.strip()]
        wanted = expected[cursor:cursor + len(fires)]
        cursor += len(fires)
        answers = strict("RESET\n" + group)
        require(len(answers) == len(wanted), ("vericore length", answers))
        for j, (answer, want) in enumerate(zip(answers, wanted)):
            if answer != "NO_VERDICT":
                require(answer.split()[0] == want, ("vericore", j, answer, want))
                certified += 1
                continue
            prefix = "RESET\n" + "".join(fires[:j])
            suffix = ("FIRE locals=0 fresh=0 cut=after budget=-1\nMAKE 0 0 0 (sentinel)\nEND\n"
                      "RESOLVE ?0\n")
            skipped = strict(prefix + suffix)[-2:]
            attempted = strict(prefix + fires[j] + suffix)[-2:]
            require(len(skipped) == 2 and skipped[0].startswith("ADMITTED") and
                    skipped[1].startswith("RESOLVED") and attempted == skipped,
                    ("decline changed allocation counters, next occurrence, or caller binding", attempted, skipped))
            declined += 1
            break
    require(cursor == len(expected), "unconsumed strict histories")
    print(f"vericore: {certified} prefix verdicts, {declined} declines checked against skipping the call")


def guest_fixture(args, name="equation-open-futures.metta", answers=("yes", "no", "no", "no")):
    """Test future bindings of original stored-equation calls, not native binder descent."""
    fixture = Path(__file__).with_name(name)
    ce = args.cetta.resolve(strict=True) if args.cetta else None
    with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
        petta = Path(work) / fixture.name
        petta.write_text("!(import! &self (library lib_he))\n" + fixture.read_text())
        runs = []
        if ce:
            for profile in ("default", "extended"):
                opts = [] if profile == "default" else ["--profile", profile]
                runs.append((f"CeTTa HE {profile}", [ce, "--lang", "he", *opts, fixture], [f"[{v}]" for v in answers]))
                with_import = profile == "default"
                runs.append((f"CeTTa PeTTa {profile}", [ce, "--lang", "petta", *opts, petta if with_import else fixture],
                             (["true"] if with_import else []) + list(answers)))
        if args.rust_he:
            runs.append(("Rust HE", [args.rust_he.resolve(strict=True), fixture], [f"[{v}]" for v in answers]))
        if args.swi_petta:
            runs.append(("SWI PeTTa", ["bash", args.swi_petta.resolve(strict=True), "--silent", petta], ["true", *answers]))
        for tag, cmd, expected in runs:
            result = subprocess.run(cmd, text=True, capture_output=True, check=True, timeout=30,
                                    env=dict(os.environ, RUST_LOG="error"))
            require(not result.stderr and result.stdout.splitlines() == expected, (tag, result.stdout, result.stderr))
            print(f"{tag}: {len(answers)} stored-equation future-binding controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("--tcalc-reference", type=Path)
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--rust-he", type=Path)
    parser.add_argument("--swi-petta", type=Path)
    parser.add_argument("--work-dir", type=Path)
    args = parser.parse_args()
    suite = json.loads(args.vectors.read_text())
    reference(suite)
    source, expected = program(suite)
    print(f'{len(suite["runs"])} allocation histories; {len(suite["exports"])} future-binding histories')
    if args.tcalc_reference:
        compare(args.tcalc_reference.resolve(strict=True), source, expected)
    if args.cetta or args.rust_he or args.swi_petta:
        guest_fixture(args)


if __name__ == "__main__":
    main()
