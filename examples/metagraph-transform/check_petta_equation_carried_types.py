"""Check that selected PeTTa equations return their own typed partial values."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


SIGNATURE = "(: ev-stage (-> $t $t Number Number))"
SETUP = f"""(: ev-new-a A)
(: ev-new-b B)
{SIGNATURE}
(= (ev-stage $x $y $n) $n)
(= (ev-which $p)
   (collapse (superpose (($p ev-new-b 1) ($p ev-new-a 2)))))
"""
CORRECTED_ARGUMENT_TYPE = """!(remove-atom &self (: ev-new-a A))
!(add-atom &self (: ev-new-a B))
"""

SHAPES = {
    "nullary": ("(ev-emit)", "$p", "(let $p (ev-emit) (ev-which $p))"),
    "open": ("(ev-emit $x)", "$p", "(let $p (ev-emit marker) (ev-which $p))"),
    "nested": ("(ev-emit $x)", "(quote (bundle $x $p))",
               "(let (bundle marker $p) (ev-emit marker) (ev-which $p))"),
    "call-in-body": ("(ev-emit $x)", "(ev-which $p)", "(ev-emit marker)"),
    "let-in-body": ("(ev-emit $x)", "(let $z (quote $x) (quote (bundle $z $p)))",
                    "(let (bundle marker $p) (ev-emit marker) (ev-which $p))"),
    "deeper": ("(ev-emit $x)", "(quote (packet (bundle ($x) $p)))",
               "(let (packet (bundle (marker) $p)) (ev-emit marker) (ev-which $p))"),
}
ROUTES = {
    "configured": {"CETTA_OPEN_EQUATIONS_REFERENCE": "0"},
    "ordinary": {"CETTA_OPEN_EQUATIONS_REFERENCE": "1"},
    "ordinary without prepared matching": {
        "CETTA_OPEN_EQUATIONS_REFERENCE": "1",
        "CETTA_PETTA_MATCH_DECISION": "off",
        "CETTA_PETTA_EQUATION_TEMPLATE_C0_REFERENCE": "1",
        "CETTA_PETTA_EQUATION_SLOT_FRAME_REFERENCE": "1",
    },
}
PROFILES = {"corrected": [], "extended": ["--profile", "extended"]}


def declaration(shape, held_type):
    head, body, _ = shape
    return f"""!(add-atom &self (: ev-input {held_type}))
!(let $p (ev-stage ev-input) (add-atom &self (= {head} {body})))
!(remove-atom &self (: ev-input {held_type}))
"""


def observe(shape):
    head, _, call = shape
    return (f"!(written (collapse (match &self (= {head} $body) held)))\n"
            f"!(answers (collapse {call}))\n!(cut (collapse (once {call})))\n")


def observation_word(copies, operand_changed):
    values = {"A": "()", "B": "(1 2)"} if operand_changed else {"A": "(2)", "B": "(1)"}
    expected = [values[ty] for ty in copies]
    return ("(written (held held))", f"(answers ({' '.join(expected)}))", f"(cut ({expected[0]}))")


def execute(binary, source, profile, route, linked=False):
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("CETTA_CHECK", "CETTA_PETTA_", "CETTA_OPEN_EQUATIONS_"))}
    env.update(ROUTES[route])
    cmd = [binary, "--lang", "petta", *PROFILES[profile]]
    if linked:
        cmd += ["--petta-linked-import"]
    run = subprocess.run([*cmd, source], cwd=source.parent, env=env,
                         timeout=30, check=True, capture_output=True, text=True)
    if run.stderr:
        raise AssertionError((route, profile, source.name, run.stderr))
    return tuple(line for line in run.stdout.splitlines()
                 if line.startswith(("(written ", "(answers ", "(cut ", "(type-table ",
                                     "(history ", "(published ")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--unrepaired", type=Path, help="check the two discriminating controls")
    parser.add_argument("--through-alias", action="store_true",
                        help="also check carried evidence through an extended alias lookup")
    args = parser.parse_args()
    candidate = args.binary.resolve(strict=True)
    stock = args.unrepaired.resolve(strict=True) if args.unrepaired else None
    counts = dict(local=0, transported=0, replacement=0, resumed=0, negative=0)
    if args.through_alias:
        counts["aliases"] = 0

    def assert_word(binary, source, label, expected, profile, route, linked=False):
        got = execute(binary, source, profile, route, linked)
        if got != expected:
            raise AssertionError((label, profile, route, expected, got))

    with tempfile.TemporaryDirectory(prefix="carried-equation-", dir=args.work_dir) as work:
        root = Path(work).resolve()
        build = root / "case.metta"
        for name, shape in SHAPES.items():
            for copies in ("AB", "BA", "AA", "BB"):
                for edit in (False, True):
                    source = SETUP + "".join(declaration(shape, ty) for ty in copies)
                    build.write_text(source + (CORRECTED_ARGUMENT_TYPE if edit else "") + observe(shape))
                    expected = observation_word(copies, edit)
                    for profile in PROFILES:
                        for route in ROUTES:
                            assert_word(candidate, build, (name, copies, edit), expected, profile, route)
                            counts["local"] += 1

        shape = SHAPES["nested"]
        installed = SETUP + "".join(declaration(shape, ty) for ty in "AB")
        (root / "held.metta").write_text(installed)
        build.write_text("!(import! &self held)\n" + observe(shape))
        for profile in PROFILES:
            for route in ROUTES:
                for linked in (False, True):
                    assert_word(candidate, build, ("import", linked), observation_word("AB", False),
                                profile, route, linked)
                    counts["transported"] += 1

        # A same-arity replacement does not replace the types within a
        # captured chain. Read the actual table before and after the edit.
        original = ["(-> A A Number Number)", "(-> B B Number Number)"]
        replacement = ["(-> A B Number Number)", "(-> B A Number Number)"]
        decl = lambda s: f"(: ev-stage {s})"
        emit_table = "!(type-table (collapse (match &self (: ev-stage $type) $type)))\n"
        build.write_text(installed.replace(SIGNATURE, "\n".join(map(decl, original))) +
                         emit_table + observe(shape) +
                         "".join(f"!(remove-atom &self {decl(t)})\n" for t in original) +
                         "".join(f"!(add-atom &self {decl(t)})\n" for t in replacement) +
                         emit_table + observe(shape))
        retained = observation_word("AB", False)
        table = lambda ts: f"(type-table ({' '.join(ts)}))"
        expected = (table(original), *retained, table(replacement), *retained)
        for profile in PROFILES:
            for route in ROUTES:
                assert_word(candidate, build, "same-arity replacement", expected, profile, route)
                counts["replacement"] += 1

        # The first branch publishes a type edit before the pending
        # branch uses its old captured partial with fresh arguments.
        build.write_text(installed + """!(history (collapse
   (let* (((bundle marker $p) (ev-emit marker))
           ($seen (ev-which $p))
           ($_ (remove-atom &self (: ev-new-a A)))
           ($_ (add-atom &self (: ev-new-a B)))
           ($_ (add-atom &self (branch-observed $seen))))
      $seen)))
!(published (collapse (match &self (branch-observed $result) $result)))
""")
        for profile in PROFILES:
            for route in ROUTES:
                assert_word(candidate, build, "edit between alternatives",
                            ("(history ((2) (1 2)))", "(published ((2) (1 2)))"), profile, route)
                counts["resumed"] += 1

        if args.through_alias:
            for name in ("nullary", "nested", "let-in-body"):
                shape = SHAPES[name]
                via_alias = (*shape[:2], shape[2].replace("ev-emit", "ev-proxy"))
                for copies in ("AB", "BA"):
                    setup = SETUP + "".join(declaration(shape, ty) for ty in copies)
                    for edit in (False, True):
                        build.write_text(setup + "!(add-atom &self (=e ev-proxy ev-emit))\n" +
                                         (CORRECTED_ARGUMENT_TYPE if edit else "") + observe(via_alias))
                        for route in ROUTES:
                            assert_word(candidate, build, ("alias", name, copies, edit),
                                        observation_word(copies, edit), "extended", route)
                            counts["aliases"] += 1

        if stock:
            for kind, route, broken in (("nullary", "ordinary", ("(answers (() ()))", "(cut (()))")),
                                        ("nested", "configured", ("(answers (() ()))", "(cut (()))"))):
                shape = SHAPES[kind]
                build.write_text(SETUP + "".join(declaration(shape, ty) for ty in "AB") + observe(shape))
                assert_word(stock, build, ("unrepaired", kind), (retained[0], *broken), "extended", route)
                counts["negative"] += 1

    print("carried type evidence:", counts)


if __name__ == "__main__":
    main()
