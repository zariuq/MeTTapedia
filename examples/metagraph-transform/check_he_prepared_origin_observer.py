"""Check the direct prepared HE cursor's original values across import edits."""
import argparse
from dataclasses import dataclass, field
from pathlib import Path
import subprocess

from build_petta_application_observer import digest
from check_equation_emission_vectors import offer, parse as term, require
from check_he_checked_visit import environment
from check_petta_open_origin_observer import must_reject


@dataclass
class Entry:
    offers: list = field(default_factory=list)
    end: str = ""


def events(text):
    origins, calls = {}, {}
    for line in text.splitlines():
        prefix, tag, raw, *tail = line.split("\t")
        require(prefix == "[pure-origin]", line)
        ticket = int(raw)
        if tag == "compile":
            require(ticket > 0 and ticket not in origins and len(tail) == 4, line)
            owner, revision, rank, prefix_count = map(int,tail)
            require(owner > 0 and revision > 0 and rank >= prefix_count, line)
            origins[ticket] = (owner,revision,rank,prefix_count)
        elif tag == "value":
            require(len(tail) == 3, line)
            source, index = map(int,tail[:2])
            c = calls.setdefault(ticket,Entry())
            require(ticket > 0 and not c.end and source in origins
                    and index == len(c.offers)+1, ("not an original value receipt",line))
            c.offers.append((source,origins[source],term(tail[2])))
        elif tag == "end":
            require(ticket in calls and len(tail) == 2, line)
            c = calls[ticket]
            require(not c.end and len(c.offers) == int(tail[0]) and
                    tail[1] in ("final-value","exhausted"), ("wrong cursor ending",line))
            c.end = tail[1]
        else:
            raise ValueError(("unknown prepared return event",line))
    require(len(calls) == 3 and all(c.end for c in calls.values()),
            "missing original cursor lifetime")
    return list(calls.values())


def assess(trace, old, updated):
    one,two,three = events(trace)
    require([len(c.offers) for c in (one,two,three)] == [2,2,3], "changed cursor word")
    _,(left,lv,_,left_prefix),_ = one.offers[0]
    _,(right,rv,_,right_prefix),_ = one.offers[1]
    require(left != right, "the two source members collided")
    require(left_prefix > 0 and left_prefix == right_prefix,
            "fixture did not exercise equal raw ranks beyond an imported prefix")
    new_lv = three.offers[1][1][1]
    require(new_lv > lv, "appended declaration did not use the edited member view")
    old_word = [(left,lv,left_prefix,left_prefix),(right,rv,right_prefix,right_prefix)]
    new_word = [(left,new_lv,left_prefix,left_prefix),
                (left,new_lv,left_prefix+1,left_prefix),(right,rv,right_prefix,right_prefix)]
    query = ("pure-origin","tag")
    for call, word, declarations in ((one,old_word,old),(two,old_word,old),
                                    (three,new_word,updated)):
        require([loc for _,loc,_ in call.offers] == word,
                ("wrong compiled source occurrence", call.offers, word))
        model = [offer(d,query,at) for (_,_,at,_),d in zip(word,declarations,strict=True)]
        require(all(m is not None and not m[1] for m in model) and
                [body for _,_,body in call.offers] == [m[0] for m in model],
                ("value not justified by original compile origin",call.offers,model))
    return one,two,three


def fixtures(directory):
    left,right = [term((directory/name).read_text().strip())
                  for name in ("pure_left.metta","pure_right.metta")]
    require(left == right, "weak same-value adversary")
    source = directory/"main.metta"
    added = [term(line[1:])[2] for line in source.read_text().splitlines()
             if line.startswith("!(add-atom &left ")]
    require(len(added)==1 and left not in added, "weak edit adversary")
    return source,[left,right],[left,*added,right]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", type=Path)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("build", type=Path)
    a = parser.parse_args()
    provider,frozen,build = (p.resolve(strict=True) for p in (a.provider,a.frozen,a.build))
    pins = dict((line.split("  ",1)[1],line.split("  ",1)[0])
                for line in (build/"inputs.sha256").read_text().splitlines())
    binaries = frozen/"control", build/"observer"
    require(pins["frozen-manifest"] == digest(frozen/"inputs.sha256") and
            [pins["guest-control"],pins["observer"]] == [digest(b) for b in binaries],
            "changed prepared HE link")
    source,old,updated = fixtures(Path(__file__).with_name("he-prepared-origin-imports"))
    for tag,opts in (("default",[]),("extended",["--profile","extended"])):
        plain,native = [subprocess.run([b,"--lang","he",*opts,source],cwd=provider,
                                       env=environment(),capture_output=True,text=True,
                                       timeout=60,check=True)
                        for b in binaries]
        require(not plain.stderr and plain.stdout == native.stdout, ("changed guest output",tag))
        lines = plain.stdout.splitlines()
        require(lines[:4] == ["[()]"]*4 and lines[4:] == [
            "[(= (pure-origin tag) (value same))]",
            "[(= (pure-origin tag) (value same))]",
            "[((value same) (value same))]",
            "[((value same) (value same))]",
            "[()]",
            "[(= (pure-origin tag) (value same)), (= (pure-origin tag) (value added))]",
            "[(= (pure-origin tag) (value same))]",
            "[((value same) (value added) (value same))]",
        ], ("independent member data read",tag,lines))
        one,_,three = assess(native.stderr,old,updated)
        rows = native.stderr.splitlines()
        indices = [i for i,line in enumerate(rows) if line.startswith("[pure-origin]\tvalue\t")]
        require(len(indices)==7, "lost original value event")
        mutated = rows.copy()
        cells = mutated[indices[1]].split("\t")
        cells[3] = str(one.offers[0][0])
        mutated[indices[1]] = "\t".join(cells)
        must_reject(lambda: assess("\n".join(mutated),old,updated),
                    "equal value from another compiled member")
        mutated = rows.copy()
        cells = mutated[indices[4]].split("\t")
        cells[3] = str(one.offers[0][0])
        mutated[indices[4]] = "\t".join(cells)
        require(three.offers[0][0] != one.offers[0][0], "no real fresh compilation")
        must_reject(lambda: assess("\n".join(mutated),old,updated),
                    "equal value logged with stale compilation")
        compiled = next(i for i,line in enumerate(rows)
                        if line.startswith(f"[pure-origin]\tcompile\t{one.offers[0][0]}\t"))
        mutated = rows.copy()
        cells = mutated[compiled].split("\t")
        cells[5] = "0"
        mutated[compiled] = "\t".join(cells)
        must_reject(lambda: assess("\n".join(mutated),old,updated),
                    "own rank substituted for original raw position")
        end = next(i for i,line in enumerate(rows) if line.startswith("[pure-origin]\tend\t"))
        must_reject(lambda: assess("\n".join(rows[:end]+rows[end+1:]),old,updated),
                    "absent original completion")
        print(f"{tag}: 7 direct original values in 3 completed cursors; "
              f"equal-member, stale-origin, wrong-rank and missing-ending mutations refused")


if __name__ == "__main__":
    main()
