import re

from lesson import HERE, source_forms, native, roots, display
from sources import COURSE, run


def read(t):
    if isinstance(t, str):
        if t == "skip":
            return "CSkip"
        return f"(ANum {t})" if t.isdecimal() else t
    op, *xs = t
    if op == "assign":
        return f"(CAsgn {xs[0]} {read(xs[1])})"
    if op == "get":
        return f"(AVar {xs[0]})"
    if op == "put":
        return f"(update {read(xs[0])} {xs[1]} {xs[2]})"
    return "(" + {"seq": "CSeq", "+": "APlus", "if":"CIf", "le":"BLe"}[op] + " " + " ".join(map(read, xs)) + ")"


def proof(witness, command, state, out):
    if witness == "Skip" and command == "skip":
        return f"(E_Skip {read(state)})"
    if witness == command and command[0] == "assign":
        return f"(E_Asgn {read(state)} {command[1]} {read(command[2])})"
    if witness[0] in ("if-true", "if-false") and command[0] == "if":
        _, guard, yes, no = command
        selected = witness[0] == "if-true"
        branch = yes if selected else no
        sub = proof(witness[1], branch, state, out)
        name = "E_IfTrue" if selected else "E_IfFalse"
        return f"({name} {read(guard)} {read(yes)} {read(no)} {read(state)} {read(out)} eq_refl {sub})"
    match witness, command:
        case ("then", left, mid, right), ("seq", a, b):
            first = proof(left, a, state, mid)
            second = proof(right, b, mid, out)
            return f"(E_Seq {read(a)} {read(b)} {read(state)} {read(mid)} {read(out)} {first} {second})"
        case _:
            raise ValueError(f"{witness!r} is not evidence for {command!r}")


def readback(work, name, command, goal, witness, wrong, *, original_statement=True):
    _, _, start, end = goal
    original = (COURSE / "ProgramVerification/CoqPLF/PV01_imp.v").read_text()
    base = original.split("Example prog_eval")[0]
    theorem = "prog_eval" if name == "evaluation" else name
    if original_statement:
        statement = re.search(r"^Example " + re.escape(theorem) + r"\s*:(.*?)\.\s*Proof\.", original, re.M | re.S)
        if not statement:
            raise ValueError(f"unknown source example {theorem}")
        conclusion = statement[1]
    else:
        conclusion = f"ceval {read(command)} {read(start)} {read(end)}"
    body = proof(witness, command, start, end)
    p = work / "Imp.v"
    p.write_text(
        base + f"\nDefinition returned : {conclusion} := {body}.\n"
        + f"Fail Definition wrong : ceval {read(command)} {read(start)} {read(wrong[-1])} := returned.\n"
    )
    run(["rocq", "c", p], work)
    return theorem


def check(path, work):
    from judgment_sorts import ground_formation
    sig = source_forms(HERE / "judgments/imp.tcalc")
    forms = source_forms(path)
    terms = [(("asgn", ("num","zero"), ("num","zero")), "Cmd"), (("plus", ("num","zero")), "Exp"),
             (("asgn", "zero", ("plus", ("num","zero"), ("num","zero"))), "Cmd")]
    if ground_formation(sig, terms, work) != [False, False, True]:
        raise ValueError("the PV01 assignment/expression formation controls changed")
    programs = {x[1]:x for x in forms if x[0] == "program"}
    results = []
    for claim in (f for f in forms if f[0] == "show"):
        results.append(exercise(programs[claim[2][1]], claim, work))
    names = {claim[1] for claim in forms if claim[0] == "show"}
    names = {"prog_eval" if n == "evaluation" else n for n in names}
    raw = (COURSE / "ProgramVerification/CoqPLF/PV01_imp.v").read_text()
    if names != set(re.findall(r"^(?:Example|Lemma|Theorem) ([\w']+)", raw, re.M)):
        raise ValueError("the source and native PV01 example inventory disagree")
    return results


def exercise(program, claim, work):
    _, name, goal, short = claim
    _, _, cmd = program

    def trial(g, witness):
        f, k = native(
            [program, ("show", name, g, witness)],
            work,
            [HERE / "structural.tcalc", HERE / "imp.tcalc"],
            True,
        )
        return roots(f), k

    good, k = trial(goal, short)
    g, cert = good[name]
    expanded, j = trial(goal, cert)
    assert good == expanded
    _, _, start, end = g
    bad = (goal[0], goal[1], start, (*end[:-1], "0" if end[-1] != "0" else "1"))
    assert name not in trial(bad, short)[0]

    theorem = readback(work, name, cmd, goal, cert, bad)
    if cmd[0] == "if":
        other = ("if", ("le", "5", ("get","0")), *cmd[2:])
        alternate = ("program", program[1], other)
        alt_end = (*end[:-1], "0")
        alt_goal = (*goal[:-1], alt_end)
        facts, _ = native([alternate, ("show", name, alt_goal, short)], work,
                          [HERE / "structural.tcalc", HERE / "imp.tcalc"])
        alt_proof = roots(facts)[name][1]
        if alt_proof[0] != "if-false":
            raise ValueError("the false guard did not select its own arm")
        readback(work, name, other, alt_goal, alt_proof, goal, original_statement=False)
    return f"{theorem}: {display(cert)}, {len(short)}/{len(display(cert))} chars, {k}/{j} firings"
