"""Check HE's original offer, caller image and stop against a frozen inventory."""
import argparse
from collections import Counter
from copy import deepcopy
from dataclasses import dataclass, field
from pathlib import Path
import subprocess

from build_petta_application_observer import digest
from check_equation_emission_vectors import alpha_word, offer, parse as term
from check_petta_open_origin_observer import must_reject, require


@dataclass
class Fixture:
    mode: int
    cut: int
    members: dict = field(default_factory=dict)
    raw: dict = field(default_factory=dict)
    terminal: tuple = ()


def raw_cases(text):
    cases = []
    for line in text.splitlines():
        event, *fs = line.split("\t")
        if event == "case":
            wide, indexed, edited, mode, cut = map(int, fs)
            require((wide,indexed,edited,mode) ==
                    (len(cases)//24, len(cases)//12%2, len(cases)//6%2, len(cases)%6), line)
            cases.append(Fixture(mode,cut))
        elif event == "view":
            owner, rev = map(int,fs)
            require(owner not in cases[-1].members, line)
            cases[-1].members[owner] = rev
            cases[-1].raw[owner] = []
        elif event == "raw":
            owner, k = map(int, fs[:2])
            require(k == len(cases[-1].raw[owner]),line)
            cases[-1].raw[owner].append(fs[2])
        elif event == "end":
            require(not cases[-1].terminal, line)
            cases[-1].terminal = tuple(map(int,fs))
        else:
            raise ValueError(("unexpected raw inventory", line))
    require(len(cases) == 48 and all(c.terminal and len(c.members)==3 for c in cases),
            "incomplete control inventory")
    return cases


@dataclass
class Read:
    caller: tuple
    query: str
    members: list = field(default_factory=list)
    attempts: dict = field(default_factory=dict)
    rejected: list = field(default_factory=list)
    emissions: list = field(default_factory=list)
    vars: dict = field(default_factory=dict)
    binds: dict = field(default_factory=dict)
    end: tuple = ()


def original_reads(text, expected_reads=48):
    seen = {}
    for line in text.splitlines():
        prefix, event, ticket, *fs = line.split("\t")
        require(prefix == "[he-check]", line)
        ticket = int(ticket)
        if event == "begin":
            require(ticket > 0 and ticket not in seen and len(fs)==3,line)
            seen[ticket] = Read(tuple(map(int,fs[:2])),fs[2])
            continue
        require(ticket in seen and not seen[ticket].end, ("no active lookup",line))
        read = seen[ticket]
        if event == "member":
            rank, owner, rev, imported, overlay = map(int,fs)
            require(overlay == 0 and rank == len(read.members)+1, ("uncovered member",line))
            read.members.append((owner,rev,imported))
        elif event in ("attempt","veto"):
            member, pos, frame = map(int,fs)
            require(member == len(read.members) and member > 0 and pos < 2**64-1,line)
            if event == "veto":
                require(frame == 0,line)
                read.rejected.append((member,pos))
            else:
                require(frame > 0 and frame not in read.attempts,line)
                read.attempts[frame] = (member,pos)
        elif event == "offer":
            ordinal, member, pos, frame = map(int,fs[:4])
            require(ordinal == len(read.emissions)+1 and member == len(read.members)
                    and read.attempts.get(frame) == (member,pos), ("offered without an attempt",line))
            read.emissions.append((member,pos,frame,fs[4]))
        elif event == "var":
            ordinal, port, base, epoch = map(int,fs)
            require(ordinal == len(read.emissions) and ordinal > 0, line)
            read.vars.setdefault(ordinal, []).append((port,base,epoch))
        elif event == "bind":
            ordinal, base, epoch = map(int,fs[:3])
            require(ordinal == len(read.emissions) and ordinal > 0, line)
            read.binds.setdefault(ordinal, []).append(((base,epoch),fs[3]))
        elif event == "end":
            count, reason = fs
            require(reason in ("producer-return","visitor-stop"),line)
            read.end = (int(count),reason)
        else:
            raise ValueError(("unexpected original event",line))
    require(len(seen)==expected_reads and all(r.end for r in seen.values()), "incomplete native read trace")
    return list(seen.values())

def alpha_t(a):
    return alpha_word([(0,a,{})], [])[0][1]


def assess(case, observed):
    owners = list(case.members.items())
    require(observed.members and observed.members == [(owner,rev,0) for owner,rev in owners[:len(observed.members)]],
            ("incorrect original member/order", observed.members, owners))
    query = term(observed.query)
    require(query == ("port-he-receipt", "tag", "$caller") and observed.caller[0] > 0,
            ("different caller",query,observed.caller))
    expected = {}
    for member,(owner,_) in enumerate(owners,1):
        for slot,raw in enumerate(case.raw[owner]):
            got = offer(term(raw), query, slot)
            if got is not None:
                expected[(member,slot)] = got

    used, locals_ = set(), set()
    for i,(member,slot,frame,body) in enumerate(observed.emissions,1):
        coordinate = (member,slot)
        require(coordinate in expected and coordinate not in used
                and observed.attempts.get(frame) == coordinate,
                ("unexpected or repeated qualified occurrence",coordinate,observed.attempts))
        used.add(coordinate)
        source_body, source_bindings = expected[coordinate]
        require(alpha_t(term(body)) == alpha_t(source_body), ("different opened body",body,source_body))
        variables = observed.vars.get(i, [])
        require(len(variables) == 2 and [v[0] for v in variables] == [1,2]
                and variables[0][1:] == variables[1][1:],
                ("wrong within-occurrence sharing",variables))
        private = variables[0][1:]
        require(private[0] > 0 and private[1] > 0 and private != observed.caller
                and private not in locals_, ("welded or captured occurrence variables",private))
        locals_.add(private)
        require(source_bindings == {"caller":"bound"} and
                observed.binds.get(i) == [(observed.caller, "bound")],
                ("wrong caller image",observed.binds.get(i)))
    require(all((m,p) in expected for m,p in observed.rejected),
            ("fixture did not veto a true match",observed.rejected))

    count, end = observed.end
    accepted, stopped, vetoed = case.terminal
    require(count == len(used) == accepted and (end == "visitor-stop") == bool(stopped)
            and bool(observed.rejected) == bool(vetoed),
            ("changed terminal observation", observed.end, case.terminal))
    if end == "visitor-stop":
        require(count == case.cut and count > 0 and not observed.rejected, "wrong demanded prefix")
        last = observed.emissions[-1][0]
        require(last == len(observed.members) and
                all(m >= last or (m,p) in used for m,p in expected),
                ("stopped before covering an earlier member", last, used))
        return "stopped"
    if len(observed.members) == len(owners) and used == expected.keys():
        return "complete"
    return "uncovered"


def mutations(case, read):
    if case.mode == 0:
        wrong = deepcopy(read)
        wrong.members[1] = (read.members[2][0], *read.members[1][1:])
        must_reject(lambda: assess(case, wrong), "another member with the same revision")
        wrong = deepcopy(read)
        wrong.vars[2] = read.vars[1]
        must_reject(lambda: assess(case, wrong), "private locals fused across offers")
        wrong = deepcopy(read)
        wrong.binds[1] = [(read.vars[1][0][1:], "bound")]
        must_reject(lambda: assess(case, wrong), "binding assigned to a private name")
        return 3
    if case.mode == 4:
        wrong = deepcopy(read)
        wrong.end = (read.end[0], "producer-return")
        must_reject(lambda: assess(case, wrong), "last-offer stop reported as exhaustive")
        return 1
    return 0


def guest_inventory(stdout):
    effects, results, inventories = [], [], []
    for line in stdout.splitlines():
        if line.startswith("(effect "):
            effects.append(line)
        elif line.startswith(("[(before-inventory ", "[(after-inventory ")):
            name, atoms = term(line[1:-1])
            require(name == ("before-inventory" if not inventories else "after-inventory"), line)
            inventories.append(atoms)
        else:
            results.append(line)
    require(effects == ["(effect old)"]*4 + ["(effect new)"], ("body effects ran again or disappeared", effects))
    require(results == ["[held]", "[(before True True False)]", "[()]",
                        "[(after True True True False False False)]"],
            ("changed demand or scope in guest run", results))
    require(len(inventories) == 2, "missing guest inventories")
    return inventories


def run_guest(control, observer):
    fixture = Path(__file__).with_name("he-native-equation-check.metta")
    for profile in ([],["--profile","extended"]):
        outputs = [subprocess.run([binary, "--lang", "he", *profile, fixture],
                                  capture_output=True,text=True,timeout=30,check=True)
                   for binary in (control,observer)]
        base, seen = outputs
        require(not base.stderr and seen.stdout == base.stdout, ("observer changed guest effects",profile))
        snapshots = guest_inventory(base.stdout)
        old,new = original_reads(seen.stderr,2)
        require(len(old.members) == len(new.members) == 1 and
                old.members[0][0] == new.members[0][0] and old.members[0][1] < new.members[0][1],
                ("guest append changed the wrong view",old.members,new.members))
        for r, atoms, count in zip((old,new),snapshots,(2,3),strict=True):
            require(r.end == (count,"producer-return"), ("unexpected guest terminal",r.end))
            q = term(r.query)
            require(isinstance(q,tuple) and q[:2] == ("port-he-receipt","tag") and
                    len(q)==3 and isinstance(q[2],str) and q[2].startswith("$") and r.caller[0]>0,
                    ("lookup reran a held operand or changed an argument",q))
            # get-atoms enumerates this member's own suffix. It does
            # not renumber the original equation lookup's positions.
            imported = r.members[0][2]
            expected = {i:x for i,a in enumerate(atoms,imported) if (x:=offer(a,q,i)) is not None}
            require(len(expected)==count, ("weak independent guest control",expected))
            slots = []
            for n,(member,slot,frame,body) in enumerate(r.emissions,1):
                require(member == 1 and slot in expected and r.attempts.get(frame)==(member,slot),
                        ("wrong guest occurrence",member,slot))
                slots.append(slot)
                value,env = expected[slot]
                require(alpha_t(value)==alpha_t(term(body)) and env == {q[2][1:]:"bound"} and
                        (r.caller,"bound") in r.binds.get(n,[]),
                        ("different guest opening or caller image",slot,body))
            require(Counter(slots)==Counter(list(expected)), ("incomplete guest offers",slots,expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("frozen", type=Path)
    args = parser.parse_args()
    build = args.build.resolve(strict=True)
    metadata = dict((line.split("  ",1)[1],line.split("  ",1)[0])
                    for line in (build/"inputs.sha256").read_text().splitlines())
    picked = ("control", "observer")
    require(all(metadata[name] == digest(build/name) for name in picked), "unqualified private pair")
    result = [subprocess.run([build/name],capture_output=True,text=True,timeout=60,check=True)
              for name in picked]
    control, native = result
    require(not control.stderr and control.stdout == native.stdout, "the native observer changed the read")
    cases, reads = raw_cases(control.stdout), original_reads(native.stderr)
    counts, rejected = Counter(), 0
    for case, read in zip(cases,reads, strict=True):
        verdict = assess(case,read)
        expected = "complete" if case.mode <= 1 else "uncovered" if case.mode == 5 else "stopped"
        require(verdict == expected, ("unexpected checked coverage",case.mode,verdict))
        counts[verdict] += 1
        rejected += mutations(case,read)
    require(all(metadata[name] == digest(build/name) for name in picked), "binary changed during check")
    guest = args.frozen.resolve(strict=True) / "control"
    require(metadata["frozen-manifest"] == digest(guest.with_name("inputs.sha256"))
            and metadata["guest-control"] == digest(guest)
            and metadata["guest-observer"] == digest(build/"guest-observer"),
            "unqualified guest pair")
    run_guest(guest,build/"guest-observer")
    print(f"HE original reads: {counts['complete']} complete, {counts['stopped']} genuinely stopped, "
          f"{counts['uncovered']} deliberately uncovered; {rejected} corrupt records refused.")
    print("Default and extended HE guest runs: original offers, held operand, live append, and exact body effects.")


if __name__ == "__main__":
    main()
