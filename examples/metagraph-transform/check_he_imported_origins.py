"""Check member-qualified HE equation emissions against the guest fixture."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess



def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def parse(trace):
    members = []
    for line in trace.splitlines():
        p = re.fullmatch(r"\[he-member\] (\d+) (\d+) (.*)", line)
        if p:
            members.append(dict(owner=int(p[1]), revision=int(p[2]), query=p[3],
                                declarations=[], events=[]))
            continue
        require(members, ("event without member", line))
        current = members[-1]
        p = re.fullmatch(r"\[he-declaration\] (\d+) (.*)", line)
        if p:
            require(not current["events"], ("late entry data", line))
            current["declarations"].append((int(p[1]), p[2]))
            continue
        p = re.fullmatch(r"\[he-original\] (\d+) (\d+) (\d+) \(println! ([^() ]+)\)", line)
        require(p and (int(p[1]), int(p[2])) == (current["owner"], current["revision"]),
                ("result not emitted by current member", line))
        current["events"].append((int(p[3]), p[4]))
    return members


def check(args, profile, here):
    fixture = here / "he-origin-imports"
    flags = [] if profile == "default" else ["--profile", profile]
    def run(binary):
        return subprocess.run([binary.resolve(), "--lang", "he", *flags, fixture/"main.metta"],
                              cwd=args.provider, text=True, capture_output=True, timeout=30, check=True)
    plain, observed = run(args.control), run(args.observer)
    require(not plain.stderr and plain.stdout == observed.stdout, "public output or effect mismatch")
    members = parse(observed.stderr)
    require(len(members) == 6 and all(m["query"] == "(port-he-origin selected)" for m in members),
            ("two lookups must each visit self and both imports once", members))
    ids = [m["owner"] for m in members]
    require(len(set(ids[:3])) == 3 and ids[:3] == ids[3:], ("invalid member itinerary", ids))
    require(members[1]["revision"] < members[4]["revision"] and
            members[2]["revision"] == members[5]["revision"], "edit not confined to the left child")
    lines = plain.stdout.splitlines()
    for i, member in enumerate(members):
        pos = i % 3
        defs = [schema for _, schema in member["declarations"]]
        if pos == 0:
            require(not defs, "importer acquired a matching declaration of its own")
            continue
        side = ["left", "right"][pos-1]
        source = (fixture/f"port_{side}.metta").read_text().splitlines()
        label = ("before" if i < 3 else "after") + "-" + side
        expected = source + (["(= (port-he-origin selected) (println! added))"] if i == 4 else [])
        require(defs == expected and f"[({label} ({' '.join(defs)}))]" in lines,
                ("entry scan disagrees with visible module data", label, defs))
    # Each pair is a declaration ordinal in that member's fixture and its
    # expected emitted body (HEEquationEmission.capture_exact).
    ref = json.loads((fixture/"expected.json").read_text())
    require(len(ref) == len(members), "incomplete reference")
    for m, replies in zip(members, ref):
        expected = [(m["declarations"][i][0], effect) for i, effect in replies]
        require(Counter(m["events"]) == Counter(expected), m)
    require([len(m["events"]) for m in members] == [0,1,1,0,2,1], "repeated import or missing edit")
    require("[(before (() ()))]" in lines and "[(after (() () ()))]" in lines and
            Counter(l for l in lines if not l.startswith("[")) == Counter({"identical":4,"added":1}),
            "wrong guest answers or effects")
    # Replace the right receipt with a second left receipt. Even (revision,
    # slot, effect) cannot tell the difference in this collision specimen.
    a,b = [(m["owner"],m["revision"],*m["events"][0]) for m in members[1:3]]
    require(a[1:] == b[1:] and a != b and Counter([a,a]) != Counter([a,b]),
            ("fixture did not distinguish owning space", a,b))
    def line(event):
        owner,revision,slot,symbol = event
        return f"[he-original] {owner} {revision} {slot} (println! {symbol})"
    require(line(b) in observed.stderr.splitlines(), "missing original event for mutation")
    corrupted = observed.stderr.replace(line(b), line(a), 1)
    try:
        parse(corrupted)
    except ValueError as exc:
        require(exc.args[0][0] == "result not emitted by current member", ("wrong mutant failure", exc))
    else:
        raise ValueError("checker accepted substituted owner of an identical declaration")
    print(f"{profile}: repeated import, six member entries, five original emissions; owner substitution rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("provider","control","observer"):
        parser.add_argument("--"+name, type=Path, required=True)
    args = parser.parse_args()
    for profile in ("default","extended"):
        check(args, profile, Path(__file__).resolve().parent)


if __name__ == "__main__":
    main()
