"""How often can the final clauses of a finished Horn run be evaluated directly?

  python3 -I -B survey.py OUT.ndjson --vampire V --tptp DIRECTORY [--seconds N] [--orders lpo kbo]
  python3 -I -B survey.py OUT.ndjson            print the counts for an existing file

Problems: satisfiable CNF problems of the TPTP in which every clause has at most one positive literal, not
all clauses are units, and there are function symbols.

In the least model of a saturated Horn set, a fact can come only from a clause whose positive literal is
among the selected ones. (With this selection either one negative literal is selected or all maximal ones.) Used as a conditional rule from its larger side, such a clause gives a
terminating evaluation if every variable of the clause occurs in that side: all conditions are then
smaller closed terms. If a variable is missing, the condition has to be searched for. For an equation
that the order does not orient, both sides are examined.

Each line of OUT gives problem, order, SZS status, time, number of final clauses and of rules, and the
rules with missing variables. Selected literals and precedences are read from the prover's trace.
"""
import argparse, json, re, subprocess, sys, time
from pathlib import Path

FLAGS = ["-sp", "frequency", "-s", "11", "-av", "off", "-updr", "off", "-fde", "none", "-bce", "off",
         "--show_active", "on", "--proof_extra", "full", "--show_ordering", "on"]
TOKEN = re.compile(r"\s*(X\d+|[a-zA-Z0-9_$]+|'(?:[^'\\]|\\.)*'|!=|[=(),|~])")


def problems(tptp):
    for p in sorted((tptp / "Problems").glob("*/*.p")):
        head = p.open(errors="replace").read(9000)
        spc = re.search(r"^% SPC\s*:\s*(\S+)", head, re.M)
        counts = re.search(r"Number of clauses\s*:\s*(\d+)\s*\(\s*(\d+)\s*unt;\s*(\d+)\s*nHn;", head)
        if spc and counts and spc[1].startswith("CNF_SAT_RFO"):
            n, unit, non_horn = map(int, counts.groups())
            if non_horn == 0 and unit < n:
                yield p


def read_clause(text):
    """[(sign, atom)]; an atom is a term, or ("=", s, t); a term is a variable name or a tuple."""
    tokens, i = [], 0
    text = text.strip()
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m:
            raise ValueError(text[i:i + 40])
        tokens.append(m[1])
        i = m.end()
    tokens.append(None)
    at = 0

    def term():
        nonlocal at
        name = tokens[at]
        at += 1
        if re.fullmatch(r"X\d+", name):
            return name
        args = []
        if tokens[at] == "(":
            while tokens[at] in ("(", ","):
                at += 1
                args.append(term())
            if tokens[at] != ")":
                raise ValueError(text)
            at += 1
        return (name, *args)

    out = []
    while True:
        sign = tokens[at] != "~"
        at += not sign
        s = term()
        if tokens[at] in ("=", "!="):
            sign = sign == (tokens[at] == "=")
            at += 1
            s = ("=", s, term())
        out.append((sign, s))
        if tokens[at] is None:
            return out
        if tokens[at] != "|":
            raise ValueError(text)
        at += 1


PIECE = re.compile(r"%[^\n]*|/\*.*?\*/|\s+|('(?:[^'\\]|\\.)*'|\"(?:[^\"\\]|\\.)*\"|[A-Za-z0-9_$]+|!=|.)", re.S)


def read_problem(path, tptp):
    """All clauses of a CNF problem in the TPTP language, included files in place."""
    tokens = [m[1] for m in PIECE.finditer(path.read_text(errors="replace")) if m[1]]
    out, i = [], 0
    while i < len(tokens):
        depth, j = 0, i + 1
        while depth or j == i + 1:
            depth += {"(": 1, ")": -1}.get(tokens[j], 0)
            j += 1
        if tokens[j] != ".":
            raise ValueError(f"{path.name}: {' '.join(tokens[i:j])[:200]}")
        parts, depth = [[]], 0
        for t in tokens[i + 2:j - 1]:
            depth += {"(": 1, ")": -1, "[": 1, "]": -1}.get(t, 0)
            if t == "," and depth == 0:
                parts.append([])
            else:
                parts[-1].append(t)
        if tokens[i] == "include" and len(parts) == 1:
            out += read_problem(tptp / parts[0][0].strip("'"), tptp)
        elif tokens[i] == "cnf":
            names, body = {}, parts[2]
            body = [names.setdefault(t, f"X{len(names)}") if re.fullmatch(r"[A-Z]\w*", t) else t for t in body]
            while body[0] == "(" and body[-1] == ")":
                body = body[1:-1]
            out.append(read_clause(" ".join(body)))
        else:
            raise ValueError(f"{path.name}: {tokens[i]}")
        i = j + 1
    return out


def variables(t):
    return {t} if isinstance(t, str) else set().union(*map(variables, t[1:]))


def lpo(s, t, rank):
    """s > t."""
    if isinstance(s, str):
        return False
    if isinstance(t, str):
        return t in variables(s)
    if any(a == t or lpo(a, t, rank) for a in s[1:]):
        return True
    if s[0] != t[0]:
        return rank[s[0]] > rank[t[0]] and all(lpo(s, b, rank) for b in t[1:])
    for a, b in zip(s[1:], t[1:]):
        if a != b:
            return lpo(a, b, rank) and all(lpo(s, c, rank) for c in t[1:])
    return False


def missing(rule, order, rank):
    """Variables that do not occur in the side from which the rule is used."""
    head = next(a for sign, a in rule if sign)
    everything = set().union(*(variables(a) for _, a in rule))
    if head[0] != "=":
        return sorted(everything - variables(head))
    s, t = head[1:]
    if order == "lpo":
        sides = [s] if lpo(s, t, rank) else [t] if lpo(t, s, rank) else [s, t]
    else:                       # any order: a side can be the larger one only if it has the other's variables
        sides = [a for a, b in ((s, t), (t, s)) if variables(b) <= variables(a)] or [s, t]
    return sorted(set().union(*(everything - variables(x) for x in sides)))


def trace(out):
    """The ranks of the function symbols, and the final clauses with their numbers of selected literals."""
    block = out.split("begin of function precedences =====")[1].split("% ===== end of function")[0]
    rank = {line.split()[1]: i for i, line in enumerate(l for l in block.splitlines() if l.startswith("% "))}
    active = {}
    for m in re.finditer(r"^\[SA\] active: (\d+)\. (?:!\[[^\]]*\]: )?(.*?) \[.*nSel:(\d+)[^}]*\}$", out, re.M):
        active[m[1]] = (m[2], read_clause(m[2]), int(m[3]))
    final = out.split("SZS output start Saturation.")[1].split("SZS output end")[0]
    return rank, [active[n] for n in re.findall(r"^cnf\(u(\d+),", final, re.M)]


def judge(out, order):
    rank, final = trace(out)
    rules, bad = 0, []
    for text, clause, selected in final:
        if sum(sign for sign, _ in clause) > 1:
            raise ValueError(f"not Horn: {text}")
        if any(sign for sign, _ in clause[:selected]):
            rules += 1
            gone = missing(clause, order, rank)
            if gone:
                bad.append({"clause": text, "missing": gone})
    return {"final": len(final), "rules": rules, "with missing variables": bad}


def summary(rows):
    lines = []
    for order in dict.fromkeys(r["order"] for r in rows):
        mine = [r for r in rows if r["order"] == order]
        done = [r for r in mine if r["status"] == "Satisfiable"]
        read = [r for r in done if "unread" not in r]
        gone = [r["problem"] for r in read if r["with missing variables"]]
        lines.append(f"{order}: {len(mine)} problems, {len(done)} finished, {len(done) - len(read)} not read, "
                     f"{len(gone)} with missing variables: {' '.join(gone) or '-'}")
    either = {r["problem"] for r in rows if r["status"] == "Satisfiable"}
    return "\n".join(lines + [f"finished with at least one order: {len(either)}"])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--vampire")
    ap.add_argument("--tptp", type=Path)
    ap.add_argument("--seconds", type=int, default=5)
    ap.add_argument("--orders", nargs="+", default=["lpo", "kbo"])
    a = ap.parse_args()
    if not a.vampire:
        print(summary([json.loads(line) for line in a.out.read_text().splitlines()]))
        return
    todo = list(problems(a.tptp))
    print(len(todo), "problems", flush=True)
    with open(a.out, "w") as log:
        for p in todo:
            for order in a.orders:
                cmd = [a.vampire, "--mode", "vampire", "-t", str(a.seconds), "-m", "3000", "-to", order, *FLAGS,
                       "--include", str(a.tptp), str(p)]
                t = time.monotonic()
                try:
                    r = subprocess.run(cmd, capture_output=True, text=True, timeout=a.seconds + 20)
                    out = r.stdout
                except subprocess.TimeoutExpired:
                    out = ""
                szs = re.search(r"SZS status (\w+)", out)
                why = re.search(r"Termination reason: (.*)", out)
                rec = {"problem": p.stem, "order": order, "status": szs[1] if szs else None,
                       "reason": why[1].strip() if why else None, "seconds": round(time.monotonic() - t, 2)}
                if rec["status"] == "Satisfiable":
                    try:
                        rec |= judge(out, order)
                    except (ValueError, KeyError, IndexError) as e:
                        rec["unread"] = f"{type(e).__name__}: {str(e)[:200]}"
                log.write(json.dumps(rec) + "\n")
                log.flush()


if __name__ == "__main__":
    main()
