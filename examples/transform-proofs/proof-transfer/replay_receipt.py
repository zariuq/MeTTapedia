"""Reconstruct a saved HOL proof from its interface and compact receipt; check it in both kernels."""

import argparse, hashlib, json, re, shutil, tempfile
from pathlib import Path
from hol_compression import Forms, declarations, tree, dk
from hol_articles import observer
from dedukti import Parser
from lesson import parse
from sources import DK, run


def interface(text, root, body_names):
    table = declarations(text)
    needed = set()
    todo = [root]
    while todo:
        n = todo.pop()
        if n in needed:
            continue
        needed.add(n)
        _, typ, b = table[n]
        todo.extend(
            k
            for k in re.findall(r"(?<![\w.])[\w']+(?![\w.])", typ + " " + b)
            if k in table
        )
    result = []
    for n, (tag, t, b) in table.items():
        if n not in needed:
            continue
        if n.startswith("thm_") and b and n not in body_names:
            raise ValueError("unaccounted proof dependency")
        result.append((n, tag, t, None if n in body_names else b))
    return {"root": root, "declarations": result}


def readback(data, wire, work):
    defs = []
    roots = {}
    for line in wire.splitlines():
        if not line.strip():
            continue
        kind, k, t = parse(line)
        if kind == "share" and k == str(len(defs)):
            defs.append(t)
        elif kind == "body" and k not in roots:
            roots[k] = t
        else:
            raise ValueError("duplicate or malformed receipt instruction")
    types = {
        n: tree(Parser(t).exp()) for n, _, t, b in data["declarations"] if b is None
    }
    if set(roots) != set(types) or data["root"] not in roots:
        raise ValueError("missing or unexpected proof body")
    recovered = Forms().decode(roots, types, defs, work)
    result = []
    for n, role, typ, body in data["declarations"]:
        if body is None:
            body = dk(recovered[n])
        result.append(
            (role + " " if role else "")
            + n
            + " : "
            + typ
            + (" := " + body if body else "")
            + "."
        )
    return "\n".join(result) + "\n"


def same_article(data, rebuilt, candidate, root):
    """Check a proposed article readback against every reachable proof operand."""
    names = {n for n, _, _, b in data["declarations"] if b is None}
    observed = interface(candidate, root, names)
    if json.loads(json.dumps(observed)) != json.loads(json.dumps(data)):
        raise ValueError("the proposed article has a different interface")
    supplied = declarations(candidate)
    wanted = declarations(rebuilt)
    for name in names:
        if tree(Parser(supplied[name][2]).exp()) != tree(Parser(wanted[name][2]).exp()):
            raise ValueError("the proposed article has a different proof at " + name)


def check_standard_candidate(data, rebuilt, article, directory, checker):
    from common import WORKSPACE
    from hol_articles import holide
    from standard_articles import StandardArticles
    import os

    canonical = WORKSPACE / "repos/Holide/dedukti/hol.dk"
    if (directory / "hol.dk").read_bytes() != canonical.read_bytes():
        raise ValueError("the HOL receiver basis differs")
    proposed = directory / "candidate.art"
    proposed.write_bytes(article.read_bytes())
    output = run(
        [holide(directory), "--quiet", "-o", "Candidate.dk", proposed],
        directory,
        env={**os.environ, "COURSE_IMPORTS": str(directory / "imports.tsv")},
    )
    roots = re.findall(r"^COURSE-ROOT (\d+)$", output, re.M)
    if len(roots) != 1:
        raise ValueError("the proposed article must have exactly one theorem")
    native = directory / "CandidateNative.dk"
    run(
        [checker, "--chain", "hol.dk", "Candidate.dk"],
        directory,
        env={
            **os.environ,
            "COURSE_EXPORT_MODULE": "Candidate",
            "COURSE_EXPORT_FILE": str(native),
        },
    )
    same_article(data, rebuilt, native.read_text(), "thm_" + roots[0])
    imports = ["thm_" + k for k in re.findall(r"^COURSE-IMPORT (\d+)$", output, re.M)]
    receiver = StandardArticles(directory)
    try:
        return receiver.receive(proposed, imports)
    finally:
        receiver.close()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument(
        "--expect-interface",
        help="check the receiving theory and declared grant boundary against this SHA-256 digest",
    )
    p.add_argument(
        "--article",
        type=Path,
        help="verify this proposed OpenTheory readback and resolve its imports against the checked standard library",
    )
    a = p.parse_args()
    buf = (a.folder / "Interface.json").read_bytes()
    digest = hashlib.sha256(buf).hexdigest()
    if a.expect_interface and digest != a.expect_interface:
        raise ValueError("interface hash differs")
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        shutil.copyfile(a.folder / "hol.dk", d / "hol.dk")
        text = readback(json.loads(buf), (a.folder / "Receipt.tcalc").read_text(), d)
        (d / "Rebuilt.dk").write_text(text)
        checker = observer(d)
        run([checker, "--chain", "hol.dk", "Rebuilt.dk"], d)
        run([DK, "check", "-e", "hol.dk", "Rebuilt.dk"], d)
        if a.article:
            stock = check_standard_candidate(
                json.loads(buf), text, a.article, d, checker
            )
            print(json.dumps(stock, ensure_ascii=False))
    print(
        f"Native Transform and stock Dedukti checked the received body. Interface SHA-256 {digest}."
    )


if __name__ == "__main__":
    main()
