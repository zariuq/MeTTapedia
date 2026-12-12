"""Check branch attribution at PeTTa's compiled- and ordinary-search ports."""
import argparse
from copy import deepcopy
from dataclasses import dataclass, replace
import os
from pathlib import Path
import tempfile

from build_petta_application_observer import digest
from call_ancestry import BranchLinks
from check_petta_open_origin_observer import (
    EXPECTED_STOP, OPEN, alpha, cases, matching_atoms, must_reject, require, run,
)
from check_petta_trace_origins import check_inventory
from check_equation_emission_vectors import parse as term


@dataclass(frozen=True)
class Source:
    head: str
    space: int
    revision: int
    position: int
    known: int
    raw: str


@dataclass(frozen=True)
class Activation:
    cursor: int
    parent: int
    source: int
    live_space: int
    live_revision: int
    cell: tuple


@dataclass(frozen=True)
class Loan:
    cursor: int
    branch: int
    kind: str
    term: str


class Evidence:
    def __init__(self):
        self.sources = {}
        self.activations = {}
        self.branches = BranchLinks()
        self.loans = {}
        self.accepts = {}
        self.items = []
        self.stops = []
        self.ordinary = []

    def node(self, cursor, branch):
        self.branches.parent(cursor,branch)
        return self.activations[branch]

    def path(self, cursor, branch):
        return [self.activations[key] for key in self.branches.path(cursor,branch)]

    def parse(self, trace):
        for line in trace.splitlines():
            prefix, event, *fields = line.split("\t")
            if prefix == "[open-origin]":
                self.ordinary.append((event, fields))
                continue
            require(prefix == "[compiled-origin]", line)
            if event == "source":
                n, head, world, rev, k, known, raw = fields
                require(int(n) not in self.sources, ("duplicate source", line))
                self.sources[int(n)] = Source(head, int(world), int(rev), int(k), int(known), raw)
            elif event == "activate":
                cid, branch, parent, source, live_world, live_rev, base, epoch, generation = map(int, fields)
                require(source in self.sources, line)
                self.branches.add(cid,branch,parent)
                self.activations[branch] = Activation(cid, parent, source, live_world, live_rev,
                                                       (base,epoch,generation))
            elif event == "loan":
                cid, branch, serial, kind, value = fields
                cid, branch, serial = int(cid), int(branch), int(serial)
                self.node(cid, branch)
                require(serial not in self.loans and kind in ("answer", "host"), line)
                self.loans[serial] = Loan(cid, branch, kind, value)
            elif event == "accept":
                cid, branch, serial, mode = fields
                self.accept(int(cid), int(branch), int(serial), mode)
            elif event == "item":
                cid, branch, value = fields
                self.node(int(cid), int(branch))
                self.items.append((int(cid), int(branch), value))
            elif event == "stop":
                cid, branch, count = map(int, fields)
                self.node(cid, branch)
                self.stops.append((cid, branch, count))
            else:
                raise ValueError(("unknown compiled event", line))
        return self

    def accept(self, cursor, branch, serial, mode):
        loan = self.loans.get(serial)
        require(loan is not None and (loan.cursor,loan.branch) == (cursor,branch),
                ("lease does not belong to returned branch", cursor, branch, serial))
        require(mode in (("unify", "queued") if loan.kind == "answer" else ("transfer", "host")),
                ("wrong kind of acceptance", mode, loan))
        require(serial not in self.accepts, ("loan accepted twice", serial))
        self.accepts[serial] = mode

def selected(evidence):
    return [(evidence.loans[n], mode) for n, mode in evidence.accepts.items() if mode != "host"]


def value_of(loan, mode):
    value = term(loan.term)
    # The fixture has two terminal host shapes. The equality between
    # the literal labels is checked independently; it is not a guest
    # invocation or an observation of a completed cursor answer.
    if mode == "transfer":
        require(loan.kind == "host", ("transfer is not a host goal", loan))
        if isinstance(value, tuple) and len(value) == 4 and value[0] == "if":
            guard = value[1]
            require(isinstance(guard, tuple) and len(guard) == 3 and guard[0] == "=="
                    and all(o in ("left", "right") for o in guard[1:]),
                    ("unqualified terminal guard", loan))
            value = value[2] if guard[1] == guard[2] else value[3]
        require(isinstance(value, tuple) and len(value) == 2 and value[0] == "quote",
                ("unqualified terminal host body", loan))
        return value[1]
    require(loan.kind == "answer", ("not a cursor value", loan))
    return value


def bound_source(evidence, node, inventory):
    source = evidence.sources[node.source]
    require(source.known == 1 and 0 <= source.position < len(inventory)
            and alpha(source.raw) == alpha(inventory[source.position]),
            ("wrong occurrence in the entry view", source, inventory))
    require(source.space == node.live_space and source.revision <= node.live_revision,
            ("source and reached lifetimes differ", node, source))
    return source


def validate(evidence, inventory, reached, moved, limited):
    returned = selected(evidence)
    expected = ["edited", "replacement"] if limited else [
        ("left", "edited"), ("matched", "right", "settled", "done"),
        ("matched", "right", "settled", "done"), "replacement",
    ]
    require([value_of(loan, mode) for loan, mode in returned] == expected,
            ("incomplete compiled return coverage", returned, expected))
    require(returned[-1][1] == "transfer", "did not exercise a terminal host transfer")
    require(len({loan.branch for loan, _ in returned}) == len(returned),
            ("a branch loan was reused", returned))

    recent, _ = returned[-1]
    latest = evidence.path(recent.cursor, recent.branch)
    require(len(latest) == 1, ("fresh lookup includes old activation", latest))
    newer = bound_source(evidence, latest[0], reached)
    wanted_new = matching_atoms(reached, "(open-resume late-bound (box ignored) new)")
    require(newer.head == "open-resume" and [newer.position] == wanted_new
            and latest[0].live_revision == newer.revision,
            ("fresh call selected another declaration", newer))
    require(not matching_atoms(reached, "(open-resume late-bound (box settled) right)"),
            ("weak no-match control", reached))
    ordinary_calls = [(event, f) for event, f in evidence.ordinary if event == "begin"]
    require(len(ordinary_calls) == 1, ("unexpected ordinary fallback", ordinary_calls))
    ticket, head, count, space, revision = ordinary_calls[0][1]
    require(head == "open-resume" and int(count) == 0
            and (int(space),int(revision)) == (newer.space,newer.revision)
            and ("prefilter-empty", [ticket, "0", "0"]) in evidence.ordinary,
            ("unqualified fresh negative lookup", evidence.ordinary))

    original = matching_atoms(inventory, "(open-resume late-bound (box $caller) $side)")
    require(original == [moved+1,moved+2,moved+3], ("weak original fixture", original))
    def expected_path(i):
        return ["open-resume"] if i == 0 else ["open-resume","late-bound"]

    originals, cells, cursors = [], [], []
    for i, (loan, _) in enumerate(returned[:-1]):
        cursors.append(loan.cursor)
        path = evidence.path(loan.cursor, loan.branch)
        require([evidence.sources[node.source].head for node in path] == expected_path(i),
                ("return is not attached to its selected clause chain", path))
        root = bound_source(evidence, path[0], inventory)
        require(root.revision < newer.revision and root.space == newer.space,
                ("old activation did not retain the old catalogue", root, newer))
        originals.append((root.position,root.revision,root.space))
        require(path[0].cell[0] > 0 and path[0].cell[1] > 0,
                ("caller cell was not observed", path))
        cells.append(path[0].cell)
        if i == 0:
            require(path[0].live_revision == root.revision, ("editing branch was already stale", path))
        else:
            nested = bound_source(evidence, path[1], reached)
            dynamic = matching_atoms(reached, "(late-bound (box $caller))")
            require([nested.position] == dynamic and
                    path[0].live_revision == nested.revision == path[1].live_revision == newer.revision and
                    path[1].cell == path[0].cell,
                    ("nested call lost the original caller cell or current declaration", path,nested))
    require([p for p,_,_ in originals] == (original[:1] if limited else original) and
            len({(r,s) for _,r,s in originals}) == 1 and len(set(cursors)) == len(set(cells)) == 1,
            ("wrong original occurrence word or split caller cell", originals,cells))
    if limited:
        first, _ = returned[0]
        require(any((cid,branch) == (first.cursor,first.branch) and n >= len(original)-1
                    for cid,branch,n in evidence.stops),
                ("no observed cut of the retained compiled alternatives", evidence.stops))


def mutants(evidence, before, after, moved, limited):
    returned = selected(evidence)
    if limited:
        corrupted = deepcopy(evidence)
        corrupted.stops.clear()
        must_reject(lambda: validate(corrupted,before,after,moved,True), "missing compiled stop")
    else:
        a, b = [v for v,_ in returned[1:3]]
        require(value_of(*returned[1]) == value_of(*returned[2]), "weak equal-return control")
        serial = next(i for i, loan in evidence.loans.items() if loan == a)
        corrupted = deepcopy(evidence)
        mode = corrupted.accepts.pop(serial)
        must_reject(lambda: corrupted.accept(a.cursor,b.branch,serial,mode), "a different returned branch")
        corrupted = deepcopy(evidence)
        n1, n2 = [evidence.path(v.cursor,v.branch)[0].source for v in (a,b)]
        left,right = evidence.sources[n1],evidence.sources[n2]
        require(left.raw == right.raw and left.position != right.position, "weak occurrence control")
        corrupted.sources[n1] = replace(left, position=right.position)
        corrupted.sources[n2] = replace(right, position=left.position)
        must_reject(lambda: validate(corrupted,before,after,moved,False), "swapped compiled duplicates")
        corrupted = deepcopy(evidence)
        corrupted.activations[a.branch] = replace(corrupted.activations[a.branch], cell=(0,0,0))
        must_reject(lambda: validate(corrupted,before,after,moved,False), "wrong nested caller cell")


def read_manifest(path):
    return dict((line.split("  ", 1)[1], line.split("  ", 1)[0]) for line in path.read_text().splitlines())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("compiled", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    opt = parser.parse_args()
    control = opt.frozen.resolve(strict=True) / "control"
    observer = opt.compiled.resolve(strict=True) / "observer"
    pinned = read_manifest(observer.with_name("inputs.sha256"))
    require(pinned["frozen-manifest"] == digest(control.with_name("inputs.sha256")) and
            pinned["control"] == digest(control) and pinned["observer"] == digest(observer),
            "compiled comparison did not use the qualified frozen inputs")
    env = os.environ.copy()
    for flag in tuple(env):
        if (flag in ("CETTA_OPEN_EQUATIONS_REFERENCE", "CETTA_PETTA_MATCH_DECISION") or
                (flag.startswith("CETTA_PETTA_") and flag.endswith("_TRACE"))):
            del env[flag]
    comparisons, rejected = 0, 0
    with tempfile.TemporaryDirectory(prefix="petta-compiled-origin-", dir=opt.work_dir) as work:
        for profile in ("default", "extended"):
            for moved in (0, 1, 4):
                for limited in (False, True):
                    guest, initial, reached, pad = cases(Path(work),moved,limited,4)
                    before, diag = run(control,profile,initial,env)
                    require(not diag, ("unexpected inventory diagnostic", diag))
                    check_inventory(before,pad,moved)
                    after, diag = run(control,profile,reached,env)
                    expected = EXPECTED_STOP if limited else OPEN
                    got, trace = run(observer,profile,guest,env)
                    require(not diag and after[:len(expected)] == got == expected,
                            ("compiled comparison changed guest output", profile,moved,limited, after,got))
                    evidence = Evidence().parse(trace)
                    validate(evidence,before,after[len(expected):],moved,limited)
                    mutants(evidence,before,after[len(expected):],moved,limited)
                    comparisons += 1
                    rejected += 1 if limited else 3
    require(pinned["control"] == digest(control) and pinned["observer"] == digest(observer),
            "a comparison executable changed during the run")
    print(f"{comparisons} configured PeTTa runs: real compiled returns, terminal transfers, "
          f"retained origins and cells, and once stops. {rejected} corrupt records refused.")


if __name__ == "__main__":
    main()
