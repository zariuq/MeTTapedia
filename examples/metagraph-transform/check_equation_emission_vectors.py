#!/usr/bin/env python3
"""Check portable emission data. No Lean installation is needed.

The structural oracle opens clauses and substitutes their heads. It never
runs a body. Guest stdout, original index visits and retained frame ports
are separate checks; passing one is not evidence that the others ran.
"""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def require(ok, label):
    if not ok:
        raise ValueError(label)


def parse(text):
    tokens = re.findall(r'\(|\)|[^\s()]+', text)

    def one(i):
        require(i < len(tokens) and tokens[i] != ')', ("term", text))
        if tokens[i] != '(':
            return tokens[i], i + 1
        out, i = [], i + 1
        while i < len(tokens) and tokens[i] != ')':
            term, i = one(i)
            out.append(term)
        require(i < len(tokens), ("unclosed", text))
        return tuple(out), i + 1

    value, end = one(0)
    require(end == len(tokens), ("trailing term", text))
    return value


def var(x):
    return isinstance(x, str) and x.startswith('$')


def fresh(x, rank):
    if isinstance(x, tuple):
        return tuple(fresh(a, rank) for a in x)
    return f"$private:{rank}:{x}" if var(x) else x


def image(x, env):
    if var(x) and x in env:
        return image(env[x], env)
    return tuple(image(a, env) for a in x) if isinstance(x, tuple) else x


def occurs(name, term):
    return any(occurs(name, v) for v in term) if isinstance(term, tuple) else name == term


def unify(a, b, env):
    a, b = image(a, env), image(b, env)
    if a == b:
        return True
    if var(a) or var(b):
        if not var(a):
            a, b = b, a
        if occurs(a, b):
            return False
        env[a] = b
        return True
    return (isinstance(a, tuple) and isinstance(b, tuple) and len(a) == len(b)
            and all(unify(x, y, env) for x, y in zip(a, b)))


def variables(x):
    if isinstance(x, tuple):
        return set().union(*(variables(a) for a in x))
    return {x} if var(x) else set()


def offer(raw, query, rank):
    if not (isinstance(raw, tuple) and len(raw) == 3 and raw[0] == '='):
        return None
    _, lhs, body = fresh(raw, rank)
    env = {}
    if not unify(lhs, query, env):
        return None
    return image(body, env), {v[1:]: image(v, env) for v in variables(query) if image(v, env) != v}


def alpha_word(words, public):
    names = {}

    def visit(x):
        if isinstance(x, tuple):
            return tuple(map(visit, x))
        if var(x) and x not in public:
            return ("private", names.setdefault(x, len(names)))
        return x
    return [(origin, visit(body), {k: visit(v) for k, v in sorted(env.items())}) for origin, body, env in words]


def program_words(p):
    live = []
    creation = {v["createdAtForm"]: k for k, v in p["origins"].items()}
    require(len(creation) == len(p["origins"]), ("ambiguous installation", p["id"]))
    forms = [parse(line.removeprefix('!')) for line in p["source"]]
    for i, t in enumerate(forms):
        if i in creation:
            raw = t[2] if t[0] == "add-atom" else t
            require(raw[0] == '=' and len(raw) == 3, ("not equation", i))
            live.append((creation[i], raw))
        elif t[0] == "remove-atom" and t[1] == "&self":
            positions = [n for n, (_, raw) in enumerate(live) if raw == t[2]]
            require(len(positions) == 1, ("ambiguous or missing source", i))
            live.pop(positions[0])
        for call in p["lookups"]:
            if call["atForm"] != i:
                continue
            q = parse(call["query"])
            actual = []
            for rank, (name, raw) in enumerate(live):
                result = offer(raw, q, rank)
                if result is not None:
                    actual.append((name, *result))
            claimed = [(o["origin"], parse(o["body"]), {k: parse(v) for k, v in o.get("callerBindings", {}).items()})
                       for o in call["expect"]]
            require([o["ordinal"] for o in call["expect"]] == list(range(len(claimed))), ("ordinals", call))
            require(alpha_word(actual, variables(q)) == alpha_word(claimed, variables(q)), ("offered word", call["ticket"]))
    require(all(0 <= c["atForm"] < len(forms) for c in p["lookups"]), ("missing lookup", p["id"]))


def visitor(v, reported):
    expected, op = v["expected"], v["operation"]
    require(op["stopAfter"] is None or op["stopAfter"] > 0, ("invalid visitor quota",v["id"]))
    atoms, q = [parse(t) for t in v["entryAtoms"]], parse(v["query"])
    table = [offer(t, q, i) is not None for i, t in enumerate(atoms)]
    source = [i for i, hit in enumerate(table) if hit]
    require(source == expected["canonicalOrder"], ("canonical", v["id"]))
    visits = expected["visits"] if reported is None else reported["visits"]
    require(visits == expected["visits"] and all(0 <= n < len(atoms) for n in visits), ("candidate order", v["id"]))
    found = [i for i in visits if i != op["denyCandidate"] and table[i]]
    require(expected["word"] == [dict(ordinal=n, sourceRank=i, body=str(i)) for n, i in enumerate(found)], ("indexed word", v["id"]))
    stop = op["stopAfter"] is not None and len(found) == op["stopAfter"]
    if stop:
        require(visits[-1] == found[-1], ("visits after cut", v["id"]))
    coverage = "prefix-only" if stop else "complete-bag" if sorted(found) == source else "not-covered"
    require(expected["coverage"] == coverage and expected["terminal"] == ("visitor-stop" if stop else "producer-exhausted"),
            ("terminal", v["id"]))
    receipt = expected["endReceipt"]
    checks = [i for i in visits if i != op["denyCandidate"]]
    require(receipt["lookup"] == v["lookup"] and receipt["reason"] == expected["terminal"] and
            receipt["emittedCount"] == len(found), ("end header",v["id"]))
    require(receipt["checkedRanks"] == (checks[:-1] if stop else checks) and
            receipt["lastBlock"] == (dict(rank=checks[-1],count=1) if stop else None), ("cut coordinates",v["id"]))
    scope = receipt["coverageScope"]
    require((scope["member"],scope["view"],scope["profile"]) == (v["owner"],"original-entry","passive-he-structural"),
            ("wrong coverage scope",v["id"]))
    omissions=receipt["omissions"]
    require([x["rank"] for x in omissions] == ([] if stop else [i for i in range(len(atoms)) if i not in checks]),
            ("skipped occurrences",v["id"]))
    justified=True
    for x in omissions:
        rank, licence=x["rank"],x["licence"]
        if licence is None:
            justified=False
        elif licence=="non-equation/v1":
            require(atoms[rank]=="metadata", ("not data",rank))
        elif licence=="he-flat-posting/v1":
            lhs=atoms[rank][1]
            require(isinstance(lhs,tuple) and len(lhs)==len(q) and all(isinstance(a,str) and not var(a) for a in lhs+q)
                    and lhs[1]!=q[1] and scope["matcherDepth"]>=len(q)+2, ("invalid exclusion",rank))
        else:
            raise ValueError(("unregistered exclusion",licence))
    require(receipt["verdict"] == coverage and (stop or justified == (coverage == "complete-bag")), ("closure evidence",v["id"]))
    if reported is not None:
        require(reported["visitorStopped"] == stop and reported["offeredRanks"] == found, ("actual port", v["id"]))


def compact_program(v):
    shapes = {("$h","wanted","end"): "W", ("visit-pick","$x","end"): "O",
              ("visit-pick","wanted","end"): "E", ("visit-pick","other","end"): "M"}
    require(parse(v["query"]) == ("visit-pick","wanted","end"), "unsupported native probe query")
    chars = []
    for i, t in enumerate(map(parse, v["entryAtoms"])):
        if t == "metadata":
            chars.append(".")
        else:
            require(t[0] == "=" and len(t) == 3 and t[2] == str(i), ("unlabelled native probe declaration",i))
            chars.append(shapes[t[1]])
    return "".join(chars)


def coverage_control(c, v):
    pattern, visits, ending = compact_program(v), c["checked"], c["end"]
    # Independent reference for this fixture language only. A complete
    # checked match needs its own matcher budget; these synthetic controls
    # use shallow fuel only for skipped flat misses, never to claim a hit.
    hits = [i for i, x in enumerate(pattern) if x in "EOW"]
    def skip(i):
        return pattern[i] == "." or (pattern[i] == "M" and c["matcherDepth"] >= 5)
    if any(i < 0 or i >= len(pattern) for i in visits):
        return "not-covered", []
    delivered = [i for i in visits if i in hits]
    if len(set(delivered)) != len(delivered):
        return "not-covered", []
    if ending == "producer-exhausted":
        if any(i not in visits and not skip(i) for i in range(len(pattern))):
            return "not-covered", []
        if c["observer"] == "declaration-word":
            return ("complete-declaration-order" if delivered == hits else "different-declaration-order", delivered)
        require(c["observer"] == "ranked-bag", ("unknown observer",c["observer"]))
        return "complete-bag", delivered
    if "last" in c:
        i, k = c["last"]["rank"], c["last"]["count"]
        if i not in hits or i in visits or k != 1:
            return "not-covered", []
        return "prefix-only", delivered+[i]
    return ("not-covered", []) if ending == "visitor-stop" else ("prefix-only", delivered)


def invoke(cmd, **kwargs):
    p = subprocess.run(cmd, capture_output=True, timeout=30, env=dict(os.environ, RUST_LOG="error"), **kwargs)
    require(p.returncode == 0 and not p.stderr, (cmd, p.returncode, p.stderr))
    return p.stdout.decode().splitlines()


def check_retained(case, data):
    word = case["originalWord"]
    require([(r["ordinal"], r["rank"]) for r in data] == [(r["ordinal"], r["rank"]) for r in word], "retained word ranks")
    require(all(r["fixedCaller"] and r["savedHead"] and len(r["locals"]) == 2 for r in data), "retained rigid fields")
    actual = [v for r in data for v in r["locals"]]
    expected = [v for r in word for v in parse(r["body"])[1:]]
    require(all((actual[i] == actual[j]) == (expected[i] == expected[j]) for i in range(len(actual)) for j in range(len(actual))), "retained sharing")


def retained_actions(case):
    """Keep immutable opening words beside an independently editable list."""
    data = list(zip(case["sourceLabels"], map(parse, case["entryAtoms"]), strict=True))
    q, opened, cursors = parse(case["query"]), {}, {}
    both, claimed = [], []
    for action in case["actions"]:
        op = action["op"]
        if op == "open-lookup":
            lookup, c = action["lookup"], action["cursor"]
            require(lookup not in opened and c not in cursors, "reused lookup or reader")
            word = []
            for i, (origin, atom) in enumerate(data):
                result = offer(atom, q, f"{lookup}:{origin}")
                if result is not None:
                    word.append((i, origin, *result))
            opened[lookup] = word; cursors[c] = (lookup, 0)
            exp = case["originalWord"] if lookup == "original" else case["expect"]["freshWord"]
            labels = [r["instance"] for r in exp] if lookup == "original" else case["freshOrigins"]
            require([(i, origin) for i, origin, _, _ in word] == list(zip([r["rank"] for r in exp], labels)),
                    "wrong snapshot coordinates")
            both.extend((origin, body, env) for _, origin, body, env in word)
            claimed.extend((origin, parse(r["body"]), {"caller":"fixed"}) for origin,r in zip(labels,exp))
        elif op == "advance-cursor":
            c = action["cursor"]; lookup, ordinal = cursors[c]
            require(ordinal == action["ordinal"] and opened[lookup][ordinal][1] == action["expectOrigin"], "retired origin")
            cursors[c] = lookup, ordinal+1
        elif op == "clone-cursor":
            require(action["clone"] not in cursors, "clone target live")
            cursors[action["clone"]] = cursors[action["cursor"]]
        elif op == "release-cursor":
            del cursors[action["cursor"]]
        elif op == "erase-at":
            require(data.pop(action["rank"])[0] == action["expectOrigin"], "wrong erase target")
        elif op == "append":
            data.append((action["origin"], parse(action["atom"])))
        else:
            raise ValueError(("unknown action", op))
    require(alpha_word(both, variables(q)) == alpha_word(claimed, variables(q)), "sharing across original and later lookup")


def member_word(case, lookup):
    actual = []
    for m in lookup["entryMembers"]:
        for i, raw in enumerate(case["members"][m]):
            found = offer(parse(raw), parse(case["query"]), (m,i))
            if found:
                body, _ = found
                actual.append(dict(ordinal=len(actual),member=m,rank=i,body=body))
    require(actual == lookup["word"] and lookup["reason"] == "producer-exhausted", "member-qualified word")


def interference(call):
    # Only the concrete operations in the supplied controls. The order of
    # two writes to one cell is not justified by both branches returning done.
    def accesses(t):
        if not isinstance(t, tuple) or not t:
            return set(), set()
        if t[0] == "let":
            ar, aw = accesses(t[2]); br, bw = accesses(t[3]); return ar|br, aw|bw
        if t[0] == "match":
            return {t[1]}, set()
        if t[0] in ("change-state!", "add-atom"):
            return set(), {t[1]}
        raise ValueError(("unknown effect in fixture",t))
    (ar,aw), (br,bw) = [accesses(parse(o["body"])) for o in call["expect"]]
    return bool(aw & (br|bw) or bw & (ar|aw))


def check_adversarial(d):
    for a in d["adversarial"]:
        m = a["mutation"]; key = m["target"]; ident = a["from"]
        if key in ("original-visit-word","original-terminal","coverage"):
            case = deepcopy(next(v for v in d["visitorLookups"] if v["id"] == ident))
            if key == "original-visit-word":
                case["expected"]["word"] = [dict(ordinal=n, sourceRank=i, body=str(i)) for n,i in enumerate(m["setRanks"])]
            elif key == "original-terminal":
                case["expected"]["terminal"] = m["setReason"]
            else:
                case["expected"]["coverage"] = m["setCoverage"]
            test = lambda: visitor(case, None)
            expected = "mismatch-original-word" if key == "original-visit-word" else "not-covered"
        elif key in ("proposed-offer","body-verdict"):
            pg = deepcopy(next(p for p in d["programs"] if p["id"] == ident))
            c = next(c for c in pg["lookups"] if c["ticket"] == m["lookup"])
            if key == "proposed-offer":
                c["expect"][m["ordinal"]]["body"] = m["setBody"]
                test = lambda: program_words(pg)
                expected = "mismatch-cetta-emission"
            else:
                test = lambda: require(not interference(c) or m["setStatus"] != "agree", "cross-branch effects")
                expected = "not-covered"
        elif key == "retained-cursor":
            case = deepcopy(next(x for x in d["retainedLookups"] if x["id"] == ident))
            event = next(x for x in case["actions"] if x["op"] == "advance-cursor" and x["cursor"] == m["cursor"] and x["ordinal"] == m["ordinal"])
            event["expectOrigin"] = m["setOrigin"]
            test = lambda: retained_actions(case)
            expected = "mismatch-origin"
        elif key == "member-word":
            case = d["memberLookup"]
            call = deepcopy(next(x for x in case["lookups"] if x["ticket"] == m["lookup"]))
            call["word"][m["ordinal"]]["member"] = m["setMember"]
            test = lambda: member_word(case, call)
            expected = "mismatch-origin"
        else:
            raise ValueError(("unknown mutation",key))
        require(expected == a["expected"], ("mutation verdict", a["change"]))
        try:
            test()
        except ValueError:
            continue
        raise ValueError(("mutation went undetected",a["change"]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("vectors", type=Path)
    p.add_argument("--cetta", type=Path)
    p.add_argument("--rust-he", type=Path)
    p.add_argument("--index-probe", type=Path)
    p.add_argument("--retained-probe", type=Path)
    p.add_argument("--work-dir", type=Path, help="existing parent for temporary guest files")
    args = p.parse_args()
    d = json.loads(args.vectors.read_text())
    require(d["format"] == "metta-equation-emission/1", "unknown format")
    cases = {v["id"]: v for v in d["visitorLookups"]}
    require(len(cases) == len(d["visitorLookups"]), "duplicate lookup")
    for v in cases.values():
        visitor(v, None)
    for c in d["coverageControls"]:
        require(coverage_control(c, cases[c["base"]]) == (c["want"], c["ranks"]), ("coverage control",c["id"]))
    for pg in d["programs"]:
        program_words(pg)
        if pg["id"] in ("sibling-effects","blind-writers"):
            for c in pg["lookups"]:
                require(c["bodyVerdict"]["status"] == ("not-covered" if interference(c) else "agree"), "effect boundary")
    for retained in d["retainedLookups"]:
        retained_actions(retained)
    for call in d["memberLookup"]["lookups"]:
        member_word(d["memberLookup"],call)
    check_adversarial(d)
    print(f'{len(d["programs"])} structural programs; {len(cases)} indexed traversal vectors')
    print(f'{len(d["coverageControls"])} coverage controls; {len(d["adversarial"])} rejected mutations')
    if args.cetta or args.rust_he:
        engines = []
        if args.cetta:
            engines += [(key, [args.cetta.resolve(strict=True), "--lang", "he", "--profile", profile])
                        for key, profile in [("cettaHE","he"), ("cettaHECompat","he-compat")]]
        if args.rust_he:
            engines.append(("localRustHE", [args.rust_he.resolve(strict=True)]))
        with tempfile.TemporaryDirectory(dir=args.work_dir) as td:
            path = Path(td)/"test.metta"
            for pg in d["programs"] + d["hygieneControls"]:
                path.write_text("\n".join(pg["source"])+"\n")
                for key, cmd in engines:
                    require(invoke([*cmd, path]) == pg["publicStdout"][key], ("guest output", pg["id"], key))
        print(f'{len(engines)*(len(d["programs"])+len(d["hygieneControls"]))} original guest output comparisons')
    configs = {(w, i) for w in [False, True] for i in [False, True]}
    if args.index_probe:
        seen = set()
        for case in cases.values():
            op = case["operation"]
            command = [args.index_probe.resolve(strict=True),"--lookup",case["id"],compact_program(case),
                       str(op["stopAfter"] or 0), str(-1 if op["denyCandidate"] is None else op["denyCandidate"])]
            for line in invoke(command):
                obs = json.loads(line); key = (obs["id"], obs["wide"], obs["indexed"])
                require(obs["id"] == case["id"] and key not in seen, ("wrong sample",key)); seen.add(key)
                visitor(case, obs)
        require(seen == {(case, w, i) for case in cases for w,i in configs}, "missing native visits")
        print(f'{len(seen)} original native visitor comparisons')
        seen_members = set()
        for line in invoke([args.index_probe.resolve(strict=True),"--members"]):
            obs=json.loads(line); key=(obs["pass"],obs["wide"],obs["indexed"])
            case=d["memberLookup"]; call=case["lookups"][obs["pass"]]
            require(obs["id"]==case["id"] and key not in seen_members,"wrong member sample")
            seen_members.add(key)
            require(obs["word"]==[[e["member"],e["rank"],int(e["body"])] for e in call["word"]], "native member word")
        require(seen_members == {(n,w,i) for n in range(len(d["memberLookup"]["lookups"])) for w,i in configs},"missing member pass")
        print(f'{len(seen_members)} imported member words, including equal replacement')
    if args.retained_probe:
        seen = set()
        for line in invoke([args.retained_probe.resolve(strict=True), "--json"]):
            obs = json.loads(line); key = (obs["wide"], obs["indexed"])
            require(key not in seen,"duplicate retained capture"); seen.add(key)
            check_retained(d["retainedLookups"][0], obs["offers"])
        require(seen == configs, "missing retained configuration")
        print(f'{len(seen)} native retained observation words')


if __name__ == "__main__":
    main()
