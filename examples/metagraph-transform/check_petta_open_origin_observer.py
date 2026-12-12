"""Check original PeTTa choices, suspensions and frames in a private observer."""
import argparse
from dataclasses import dataclass, field
from itertools import count
import os
from pathlib import Path
import subprocess
import tempfile

from build_petta_application_observer import digest
from check_equation_emission_vectors import alpha_word, offer, parse as term
from check_petta_retained_live_demand import OPEN
from check_petta_trace_origins import check_inventory


STOP = ("!(stopped (collapse (once (let $result (open-resume late-bound (box $shared) $side) "
        "(quote (picked $side $result))))))")
EXPECTED_STOP = ["(stopped ((picked left edited)))", *OPEN[1:]]
BINDING_DIGITS = (0, 1, 3, 4, 5)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


@dataclass
class Call:
    head: str
    count: int
    space: int
    revision: int
    attempts: list = field(default_factory=list)
    matches: dict = field(default_factory=dict)
    bindings: dict = field(default_factory=dict)
    boundary: list = field(default_factory=list)


def parse(text):
    """Distinguish inspection, successful structural merge, and a lifetime event."""
    calls = {}
    for line in text.splitlines():
        prefix, event, ticket, *tail = line.split("\t")
        require(prefix == "[open-origin]", line)
        ticket = int(ticket)
        if event == "begin":
            require(ticket > 0 and ticket not in calls and len(tail) == 4, line)
            calls[ticket] = Call(tail[0], *map(int, tail[1:]))
            require(calls[ticket].space > 0 and calls[ticket].revision > 0, line)
            continue
        require(ticket in calls, ("no original entry", line))
        call = calls[ticket]
        require(not call.boundary or call.boundary[-1][0] != "release", ("after release", line))
        if event == "inspect":
            require(not call.boundary and len(tail) == 7, line)
            idx, space, epoch, live, slot, has_id = map(int, tail[:6])
            require(idx == len(call.attempts) and idx < call.count and space > 0 and epoch > 0, line)
            call.attempts.append((space, epoch, live, slot, has_id, tail[6]))
        elif event == "match":
            require(not call.boundary and len(tail) == 4, line)
            idx, frame, activated = map(int, tail[:3])
            require(idx == len(call.attempts) - 1 and idx >= 0 and idx not in call.matches, line)
            call.matches[idx] = (frame, activated, tail[3])
        elif event == "binding":
            idx = int(tail[0])
            require(not call.boundary and idx in call.matches and len(tail) == 8, line)
            record = tail[1:]
            for pos in BINDING_DIGITS:
                record[pos] = int(record[pos])
            call.bindings.setdefault(idx, []).append(tuple(record))
        elif event in ("stop", "exhausted", "prefilter-empty", "release"):
            require(len(tail) == 2, line)
            at, count = map(int, tail)
            require((at, count) == (len(call.attempts), call.count), line)
            if event == "exhausted":
                require(at == count, ("claimed completeness on a prefix", line))
            if event == "prefilter-empty":
                require(at == count == 0, ("nonempty prefilter", line))
            call.boundary.append((event, at))
        else:
            raise ValueError(("unknown origin port", line))
    require(calls and all(c.boundary and c.boundary[-1][0] == "release" for c in calls.values()),
            "no complete observer lifetime")
    return calls

def cases(directory, moved, limited, pad_count):
    text = Path(__file__).with_name("petta-open-retained-equation.metta").read_text()
    prefix, first = text.split("\n!(observed ", 1)
    tail_line = "\n!(fresh "
    first, tail = first.split(tail_line, 1)
    pad = [f"(origin-pad p{i})" for i in range(pad_count)]
    core = "\n".join([*pad[:moved], prefix, *pad[moved:]]) + "\n"
    guest = directory / "guest.metta"
    initial = directory / "initial.metta"
    reached = directory / "reached.metta"
    selected = STOP if limited else "!(observed " + first
    program = core + selected + tail_line + tail
    guest.write_text(program)
    initial.write_text(core + "!(get-atoms &self)\n")
    reached.write_text(program.rstrip() + "\n!(get-atoms &self)\n")
    return guest, initial, reached, pad


def run(binary, profile, source, env):
    flags = [] if profile == "default" else ["--profile", profile]
    ran = subprocess.run([binary, "--lang", "petta", *flags, source],
                         capture_output=True, text=True, env=env, timeout=30)
    require(ran.returncode == 0, (profile, source.name, ran.returncode, ran.stderr))
    return ran.stdout.splitlines(), ran.stderr


def hits(call):
    return [call.attempts[i] for i in call.matches]


def origins(call):
    return [a[3] for a in hits(call)]


def alpha_shape(parsed):
    # The fixture's let* discard positions cannot be read later. The
    # inventory printer gives them distinct names; the raw printer says $_.
    # This is not a general equivalence of authored binder syntax.
    unused = count()

    def separate(a):
        if isinstance(a, tuple):
            return tuple(map(separate, a))
        return f"$:discard-{next(unused)}" if a == "$_" else a

    return alpha_word([(0, separate(parsed), {})], [])[0][1]


def alpha(src):
    return alpha_shape(term(src))


def matching_atoms(inventory, call):
    return [i for i, atom in enumerate(inventory) if offer(term(atom), term(call), i) is not None]


def record_at(call, attempt, name):
    records = [b for b in call.bindings.get(attempt, []) if b[2] == name]
    require(len(records) == 1, ("missing or ambiguous logical binding", call.head, attempt, name, records))
    return records[0]


def validate_word(call, inventory, expected):
    require(origins(call) == expected, ("wrong original branch", call.head, origins(call), expected))
    for space, rev, live, slot, known, raw in call.attempts:
        require((space,rev) == (call.space,call.revision) and live >= rev,
                ("attempt is not from its entry revision", call.head, space, rev, live))
        require(known == 1 and 0 <= slot < len(inventory) and alpha(raw) == alpha(inventory[slot]),
                ("equation not in original view", call.head, slot, raw))
    for i, (_, _, body) in call.matches.items():
        raw = call.attempts[i][5]
        require(alpha(body) == alpha_shape(term(raw)[2]),
                ("wrong offered body", call.head, i, body))


def validate(calls, inventory, reached, moved, limited):
    roots = [c for c in calls.values() if c.head == "open-resume"]
    dynamic = [c for c in calls.values() if c.head == "late-bound"]
    require(len(roots) == 3 and len(dynamic) == (0 if limited else 2),
            ("not all original choices observed", roots, dynamic))
    old, new, empty = roots
    wanted_old = matching_atoms(inventory, "(open-resume late-bound (box $caller) $side)")
    require(wanted_old == [moved+1,moved+2,moved+3], ("weak fixture", wanted_old))
    wanted_new = matching_atoms(reached, "(open-resume late-bound (box ignored) new)")
    wanted_empty = matching_atoms(reached, "(open-resume late-bound (box settled) right)")
    require(len(wanted_new) == 1 and not wanted_empty, ("incorrect post-edit control", reached))
    validate_word(old, inventory, wanted_old[:1] if limited else wanted_old)
    validate_word(new, reached, wanted_new)
    validate_word(empty, reached, [])
    require(all(c.space == old.space for c in calls.values()), "different subject space")
    require(new.revision == empty.revision and new.revision > old.revision, "fresh lookup did not change revision")
    require(("prefilter-empty", 0) in empty.boundary or ("exhausted", empty.count) in empty.boundary,
            ("empty without an observed boundary", empty))

    frames, sides, shared = [], [], []
    for i, expected in zip(old.matches, ["left", "right", "right"]):
        side = record_at(old, i, "side")
        fn = record_at(old, i, "fn")
        payload = record_at(old, i, "payload")
        frame, activation, _ = old.matches[i]
        require(side[-1] == expected and fn[-1] == "late-bound", ("wrong open frame", side,fn))
        require(fn[1] == payload[1] == side[3] and fn[1] > 0 and
                (frame == fn[1] if activation else frame == 0),
                ("split branch frame", frame, side,fn,payload))
        require(payload[4] > 0 and payload[5] == side[1] and payload[5] != fn[1],
                ("payload did not retain the caller variable", payload, side))
        frames.append(fn[1])
        sides.append(side[:2])
        shared.append(payload[4:6])
    require(len(set(frames)) == len(frames) and len(set(sides)) == len(set(shared)) == 1,
            ("lost caller alias or reused private frame", frames, sides, shared))
    if limited:
        require(any(kind == "stop" and k < old.count for kind,k in old.boundary)
                and all(kind != "exhausted" for kind,_ in old.boundary),
                ("stopped suffix was misclassified", old.boundary, old.count))
    else:
        require(hits(old)[0][2] == old.revision and
                all(a[2] == new.revision for a in hits(old)[1:]),
                ("retry not reached in the edited space", hits(old)))
        wanted_dynamic = matching_atoms(reached, "(late-bound (box $caller))")
        require(len(wanted_dynamic) == 1, ("weak dynamic fixture", reached))
        for sub, outer_frame in zip(dynamic, frames[1:]):
            validate_word(sub, reached, wanted_dynamic)
            f = next(iter(sub.matches))
            inner = record_at(sub, f, "shared")
            caller = record_at(sub, f, "side")
            require(sub.revision == new.revision and inner[:2] == shared[0] and inner[-1] == "settled"
                    and caller[:2] == sides[0] and caller[3] == outer_frame and caller[-1] == "right",
                    ("late call lost the retained branch", sub, outer_frame))


def must_reject(test, description):
    try:
        test()
    except ValueError:
        return
    raise AssertionError(f"accepted corrupted {description}")


def mutants(trace, before, after, moved, limited):
    calls = parse(trace)
    old = next(c for c in calls.values() if c.head == "open-resume")
    if limited:
        # Keep every selected branch unchanged and falsely close its suffix.
        must_reject(lambda: parse(trace.replace("\tstop\t", "\texhausted\t", 1)),
                    "exhaustion at a real stop")
    else:
        a, b = list(old.matches)[1:]
        earlier, later = old.attempts[a], old.attempts[b]
        require(earlier[3] != later[3] and earlier[5] == later[5], "not equal source copies")
        old.attempts[a], old.attempts[b] = later, earlier
        must_reject(lambda: validate(calls, before, after, moved, limited), "order of equal source copies")
        old.attempts[a], old.attempts[b] = earlier, later
        live = earlier[2]
        old.attempts[a] = (earlier[0], live, *earlier[2:])
        must_reject(lambda: validate(calls, before, after, moved, limited), "rebased old entry revision")
        old.attempts[a] = earlier
        i = next(i for i, binding in enumerate(old.bindings[b]) if binding[2] == "payload")
        old_binding = list(old.bindings[b][i])
        old_binding[4] += 1
        old.bindings[b][i] = tuple(old_binding)
        must_reject(lambda: validate(calls, before, after, moved, limited), "split caller identity")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--configured", action="store_true",
                        help="report original-event coverage under the provider's configured routes")
    args = parser.parse_args()
    build = args.build.resolve(strict=True)
    meta = dict((line.split("  ", 1)[1], line.split("  ", 1)[0])
                for line in (build / "inputs.sha256").read_text().splitlines())
    binaries = ("control", "observer")
    require(all(digest(build / key) == meta[key] for key in binaries),
            "not the same frozen comparison")
    env = os.environ.copy()
    for flag in tuple(env):
        if flag.startswith("CETTA_PETTA_") and flag.endswith("_TRACE"):
            del env[flag]
    env.pop("CETTA_OPEN_EQUATIONS_REFERENCE", None)
    env.pop("CETTA_PETTA_MATCH_DECISION", None)
    if not args.configured:
        env.update(CETTA_OPEN_EQUATIONS_REFERENCE="1", CETTA_PETTA_MATCH_DECISION="off")
    comparisons, uncovered, mutations = 0, 0, 0
    with tempfile.TemporaryDirectory(prefix="petta-original-", dir=args.work_dir) as work:
        for profile in ("default", "extended"):
            for moved in (0, 1, 4):
                for limited in (False, True):
                    guest, initial, reached_path, pad = cases(Path(work), moved, limited, 4)
                    before, diag = run(build/"control", profile, initial, env)
                    require(not diag, ("unexpected inventory diagnostic", diag))
                    check_inventory(before, pad, moved)
                    expected = EXPECTED_STOP if limited else OPEN
                    after, diag = run(build/"control", profile, reached_path, env)
                    require(not diag and after[:len(expected)] == expected,
                            ("control changed", profile, moved, limited, after))
                    stdout, trace = run(build/"observer", profile, guest, env)
                    require(stdout == expected, ("probe changed the result", profile, moved, limited, stdout))
                    got_after = after[len(expected):]
                    calls = parse(trace) if trace else {}
                    linked = sum(c.head == "open-resume" for c in calls.values())
                    dynamic = sum(c.head == "late-bound" for c in calls.values())
                    if args.configured and (linked < 3 or dynamic < (0 if limited else 2)):
                        uncovered += 1
                        continue
                    validate(calls, before, got_after, moved, limited)
                    mutants(trace, before, got_after, moved, limited)
                    mutations += 1 if limited else 3
                    comparisons += 1
    require(all(digest(build / key) == meta[key] for key in binaries),
            "comparison binaries changed during the run")
    if args.configured:
        print(f"Configured outputs matched in {comparisons+uncovered} runs; "
              f"{comparisons} complete original words at the ordinary port, {uncovered} uncovered.")
    else:
        print(f"{comparisons} frozen ordinary-search runs: old and fresh origins, open frames, "
              f"checked prefilter emptiness, explicit once with an unvisited suffix, and {mutations} refused mutations.")


if __name__ == "__main__":
    main()

