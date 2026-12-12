#!/usr/bin/env python3
"""Check the two native substitution decision slices using Micromath SAT certificates."""
import argparse
import ctypes
from dataclasses import dataclass
import hashlib
from itertools import product
import json
from pathlib import Path
import re
import subprocess


PROJECT = Path(__file__).resolve().parents[3]
FIELDS = ("out", "f", "x", "y")
ROLES = ("main", "left", "right", "result")


@dataclass(frozen=True)
class Slice:
    start: int
    end: int
    refusal: int
    last_branch: int
    pointers: dict
    preloads: tuple
    sha: str


SLICES = {
    1: Slice(0x60, 0xad, 0xe6, 0xab,
             dict(rdi="main", rsi="left", rcx="right", rax="result"),
             (0x4e, 0x58), "c751c836025b536c76a7e0bc7cbfd6ebd6bd88bbd227c2eb39e0151732042102"),
    2: Slice(0x69, 0xbb, 0xed, 0xb9,
             dict(rdi="main", rcx="left", rsi="right", rax="result"),
             (0x57, 0x61), "3b9e431642131e9d07679e10e7a1c80740843be66663f950cc9281954b4e37c7"),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def command(*args):
    return subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE).stdout


def pinned_bytes(n, compiled, path):
    symbol = f"mm_sub{n}_leaf"
    command("objcopy", "-O", "binary", "--only-section=.text", compiled / (symbol + ".o"), path)
    proof = (compiled / "proofs" / (symbol + ".ml")).read_text()
    literal = re.search(r'define_assert_from_elf "' + symbol + r'_mc"\s+' + symbol +
                        r'_object\s*\[(.*?)\];;', proof, re.S)
    require(literal, f"{symbol}: missing HOL byte literal")
    tokens = re.sub(r"\(\*.*?\*\)", "", literal[1], flags=re.S).split(";")
    reference = bytes(int(x.strip(), 16) for x in tokens if x.strip())
    data = path.read_bytes()
    require(data == reference and hashlib.sha256(data).hexdigest() == SLICES[n].sha,
            f"{symbol}: object or HOL proof image changed")
    return data


def source_guard(n, lean):
    src = lean.read_text()
    guard = re.search(r'def Substitute' + str(n) +
                      r'Guard \(main left right result : Claim\) : Prop :=\s*([^\n]*(?:\n +[^\n]+)*)', src)
    require(guard, "missing source rule")
    atom = r'((?:main|left|right|result)\.(?:out|f|x|y))'
    pairs = []
    for conjunct in guard[1].split("∧"):
        equality = re.fullmatch(atom + r"\s*=\s*" + atom, conjunct.strip())
        require(equality, "unrecognized source conjunct " + conjunct)
        pairs.append(equality.groups())
    require(len(pairs) == 7, "unexpected arity in source rule")
    return pairs


def check_hol_return_guards(n, compiled, pairs):
    # Both pre-existing full-return specifications use field i of argument j.
    # Compare their predicates with the author-facing source at this boundary.
    text = (compiled/"proofs"/f"mm_sub{n}_leaf.ml").read_text()
    guards = re.findall(r"C_RETURN s = \(if (.*?) then word ([12]) else word 0\)", text)
    require({k for _, k in guards} == {"1", "2"}, "missing inside or outside theorem")
    expected = {tuple(sorted(pair)) for pair in pairs}
    names = {"o":"out", "f":"f", "x":"x", "y":"y"}
    for condition, _ in guards:
        actual = []
        for term in condition.split("/\\"):
            m = re.fullmatch(r"([ofxy])([0-3]) = ([ofxy])([0-3])", term.strip())
            require(m, "unrecognized HOL return condition")
            a, i, b, j = m.groups()
            actual.append(tuple(sorted((ROLES[int(i)]+"."+names[a], ROLES[int(j)]+"."+names[b]))))
        require(len(actual) == 7 and set(actual) == expected, "HOL and source guards differ")


class CNF:
    def __init__(self):
        self.n = 0
        self.clauses = []
        self.inputs = {}

    def fresh(self):
        self.n += 1
        return self.n

    def equal(self, a, b):
        key = tuple(sorted((a, b)))
        if key not in self.inputs:
            self.inputs[key] = self.fresh()
        return self.inputs[key]

    def all(self, inputs):
        k = self.fresh()
        self.clauses.extend([[-k, i] for i in inputs])
        self.clauses.append([k] + [-i for i in inputs])
        return k

    def either(self, a, b):
        k = self.fresh()
        self.clauses.extend(([k, -a], [k, -b], [-k, a, b]))
        return k

    def dimacs(self):
        return (f"p cnf {self.n} {len(self.clauses)}\n" +
                "".join(" ".join(map(str, clause)) + " 0\n" for clause in self.clauses))


def decode(path):
    out = command("objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-Mintel",
                  "--no-show-raw-insn", path)
    result = {}
    for line in out.splitlines():
        inst = re.fullmatch(r"\s*([0-9a-f]+):\s+(\w+)\s*(.*?)\s*", line)
        if inst:
            result[int(inst[1], 16)] = (inst[2], inst[3])
    return result


def machine_guard(info, program, cnf):
    pointers = info.pointers.copy()
    words, low = {}, {}
    flags = None
    tests, branches = [], []
    low8 = {"dl":"rdx", "bpl":"rbp", "r8b":"r8", "cl":"rcx"}
    low32 = {"edx":"rdx", "ebp":"rbp"}

    def field(expr):
        addr = re.fullmatch(r"QWORD PTR \[(\w+)(?:\+(0x[0-9a-f]+))?\]", expr)
        require(addr and addr[1] in pointers, "unknown field address " + expr)
        off = int(addr[2] or "0", 0)
        require(off in (0, 8, 16, 24), "invalid field offset")
        return pointers[addr[1]] + "." + FIELDS[off // 8]

    pcs = [*info.preloads, *(p for p in program if info.start <= p < info.end)]
    for pc in pcs:
        op, args = program[pc]
        a, *rest = args.split(",")
        if op == "mov":
            words[a] = field(rest[0])
            pointers.pop(a, None)
            low.pop(a, None)
        elif op == "cmp":
            word = words[rest[0]]
            left = field(a)
            flags = cnf.equal(left, word)
            tests.append((pc, left, word))
        elif op == "setne":
            dest = low8[a]
            require(flags is not None, "SETNE reads unknown flags")
            low[dest] = -flags
            words.pop(dest, None)
            pointers.pop(dest, None)
        elif op == "or":
            # 32-bit writes preserve the disjunction in their low 8 bits.
            # Their full ZF also depends on the unmodelled high bits.
            widths = low8 if a in low8 else low32
            dest = widths[a]
            low[dest] = cnf.either(low[dest], low[widths[rest[0]]])
            words.pop(dest, None)
            pointers.pop(dest, None)
            flags = -low[dest] if widths is low8 else None
        elif op in ("jne", "je"):
            require(flags is not None and int(a, 16) == info.refusal, "unmodelled exit")
            branches.append((pc, op, flags if op == "jne" else -flags))
        else:
            raise ValueError(f"unmodelled instruction at {pc:x}: {op} {args}")
    require(len(tests) == 7 and len(branches) == 2, "wrong decision slice")
    require([program[p] for p in program if p >= info.refusal] == [
        ("xor", "edx,edx"), ("pop", "rbx"), ("pop", "rbp"), ("mov", "rax,rdx"), ("ret", "")],
        "refusal exit changed")
    tail = [program[p] for p in program if p >= info.end][:3]
    require(tail[0] == ("mov", "edx,0x2") and tail[1][0] == "cmp" and tail[2][0] == "jae",
            "expected destination capacity test on guard fallthrough")
    return cnf.all([b[2] for b in branches]), tests, branches


def propagate(clauses, assumptions):
    assignment = {abs(x): x > 0 for x in assumptions}
    hints = []
    while True:
        old_size = len(assignment)
        for nr, clause in enumerate(clauses, 1):
            if any(assignment.get(abs(x)) == (x > 0) for x in clause):
                continue
            unknown = [x for x in clause if abs(x) not in assignment]
            if len(unknown) <= 1:
                hints.append(nr)
                if not unknown:
                    return assignment, hints
                x, = unknown
                assignment[abs(x)] = x > 0
        if len(assignment) == old_size:
            return assignment, None


def prove_or_model(cnf):
    """Produce positive RUP hints, or a full assignment for the unchanged DIMACS."""
    clauses = list(cnf.clauses)
    lines = []

    def search(path):
        values, hints = propagate(clauses, path)
        if hints is None:
            unassigned = next((v for v in range(1, cnf.n+1) if v not in values), None)
            if unassigned is None:
                return values
            for sign in (1, -1):
                model = search([*path, sign*unassigned])
                if model is not None:
                    return model
            _, hints = propagate(clauses, path)
            require(hints is not None, "child clauses did not imply the parent conflict")
        clause = [-lit for lit in path]
        clauses.append(clause)
        row = [len(clauses), *clause, 0, *hints, 0]
        lines.append(" ".join(map(str, row)) + "\n")
        return None

    model = search([])
    return model, "".join(lines)


def word_model(cnf, model):
    # Some Boolean assignments to field equalities have no realization. Concrete
    # class numbers provide a checked simultaneous uint64 witness for this one.
    parent = {f"{r}.{f}": f"{r}.{f}" for r in ROLES for f in FIELDS}

    def rep(a):
        while parent[a] != a:
            a = parent[a]
        return a

    for (a, b), v in cnf.inputs.items():
        if model[v]:
            parent[rep(a)] = rep(b)
    classes = {r: i+1 for i, r in enumerate(sorted(set(rep(a) for a in parent)))}
    values = {a: classes[rep(a)] for a in parent}
    require(all((values[a] == values[b]) == model[v] for (a,b), v in cnf.inputs.items()),
            "Boolean countermodel has no word realization")
    return {r: [values[f"{r}.{f}"] for f in FIELDS] for r in ROLES}


class Body(ctypes.Structure):
    _fields_ = [(name, ctypes.c_uint64) for name in FIELDS]


class Table(ctypes.Structure):
    _fields_ = [("slot", ctypes.POINTER(Body)), ("nslot", ctypes.c_uint64), ("unset", Body)]


def native_controls(n, compiled, image, cnf, source_lit, machine_lit, directory):
    # Link the same ELF symbol and data section we decoded. Calls use ordinary
    # allocated table storage, including one destination beyond its last slot.
    name = f"mm_sub{n}_leaf"
    obj = directory / (name + ".o")
    command("objcopy", "--update-section", ".text=" + str(image), compiled/(name + ".o"), obj)
    shared = directory / (name + ".so")
    command("cc", "-shared", obj, "-o", shared)
    leaf = getattr(ctypes.CDLL(str(shared)), name)
    # Check that the loader presents exactly the decision bytes we certified.
    native = image.read_bytes()
    require(ctypes.string_at(leaf, len(native)) == native, "linked leaf bytes changed")
    leaf.argtypes = [ctypes.POINTER(Table)] + [ctypes.c_uint64] * 5
    leaf.restype = ctypes.c_uint64
    inputs = list(cnf.inputs.values())
    agree = 0
    for bits in product((False, True), repeat=len(inputs)):
        truth = dict(zip(inputs, bits))
        words = word_model(cnf, truth)
        values, conflict = propagate(cnf.clauses[:-2], [v if truth[v] else -v for v in inputs])
        require(conflict is None and len(values) == cnf.n, "incomplete circuit")
        agree += values[source_lit] == values[machine_lit]
        # Distinct high bits expose accidental truncation while a shared low byte
        # makes a comparison over only that byte fail these controls.
        bodies = (Body*5)(*(Body(*(0xab000000000000c1 + (w << 32) for w in words[r]))
                              for r in ROLES))
        table = Table(bodies, 5, Body())
        passed = values[machine_lit]
        before = bytes(bodies)
        require(leaf(ctypes.byref(table), 0, 1, 2, 3, 5) == (2 if passed else 0)
                and bytes(bodies) == before, "capacity or refusal disagrees on concrete inputs")
        require(leaf(ctypes.byref(table), 0, 1, 2, 3, 4) == int(passed)
                and (passed or bytes(bodies) == before), "native decision disagrees on concrete inputs")
    return {"field_truth_patterns": 2**len(inputs), "agree_with_source": agree,
            "destination_cases_per_pattern": 2}


def case(n, changed, original, folder, upstream, src, compiled):
    name = f"sub{n}-" + ("changed" if changed else "original")
    directory = folder / name
    directory.mkdir(exist_ok=True)
    data = bytearray(original)
    info = SLICES[n]
    if changed:
        require(data[info.last_branch] == 0x75, "expected short JNE in pinned image")
        data[info.last_branch] = 0x74
    image = directory / "leaf.text"
    image.write_bytes(data)
    cnf = CNF()
    source_tests = source_guard(n, src)
    check_hol_return_guards(n, compiled, source_tests)
    # Lexical field identity fixes the common input order for each guest rule.
    for a, b in sorted(tuple(sorted(pair)) for pair in source_tests):
        cnf.equal(a, b)
    source = cnf.all([cnf.equal(a, b) for a, b in source_tests])
    machine, tests, branches = machine_guard(info, decode(image), cnf)
    cnf.clauses.extend(([machine, source], [-machine, -source]))
    dimacs = directory / "decision.cnf"
    dimacs.write_text(cnf.dimacs())
    model, lrat = prove_or_model(cnf)
    require((model is not None) == changed, "unexpected satisfiability")
    challenge = directory / "decision.umd"
    certificate = directory / "decision.ump"
    command(upstream/"sat/build-challenge", folder/"boolean.umd", dimacs, challenge)
    receipt = {"text_sha256": hashlib.sha256(data).hexdigest(), "field_comparisons": tests,
               "slice_start": info.start, "capacity_check": info.end, "refusal": info.refusal,
               "branches": [(p, op) for p, op, _ in branches], "variables": cnf.n,
               "clauses": len(cnf.clauses), "cnf_sha256": hashlib.sha256(dimacs.read_bytes()).hexdigest()}
    if changed:
        receipt.update(counterexample=word_model(cnf, model), machine_passes=model[machine],
                       source_passes=model[source])
        model_file = directory / "decision.model"
        signed = [v if model[v] else -v for v in range(1, cnf.n+1)]
        model_file.write_text("s SATISFIABLE\nv " + " ".join(map(str, signed)) + " 0\n")
        command(upstream/"sat/disprove-model", challenge, model_file, certificate)
        expect = "challenge disproven"
    else:
        proof = directory / "decision.lrat"
        proof.write_text(lrat)
        receipt["rup_steps"] = len(lrat.splitlines())
        command(upstream/"sat/prove-lrat", challenge, proof, certificate)
        expect = "challenge proven"
    receipt["equality_inputs"] = {str(v): [a, b] for (a, b), v in cnf.inputs.items()}
    receipt["native_controls"] = native_controls(n, compiled, image, cnf, source, machine, directory)
    stock = command(upstream/"check-solution", challenge, certificate).strip()
    require(expect in stock.splitlines(), "stock checker did not issue expected result: " + stock)
    receipt.update(stock=expect, proof_bytes=certificate.stat().st_size,
                   ump_sha256=hashlib.sha256(certificate.read_bytes()).hexdigest())
    print(name, expect, f"({cnf.n} variables, {len(cnf.clauses)} clauses)", flush=True)
    return name, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="directory for generated challenges and proofs")
    parser.add_argument("--upstream", type=Path, default=PROJECT.parent/"repos/Micromath")
    args = parser.parse_args()
    folder = args.out.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    upstream = args.upstream.resolve()
    compiled = PROJECT/"MettaKernel/tcalc-compiled"
    src = PROJECT/"lean/mettapedia/Mettapedia/Languages/Micromath/Kernel.lean"
    command("make", "-C", upstream, "build-axioms", "check-solution", "sat/prove-lrat",
            "sat/disprove-model", "sat/build-challenge")
    command(upstream/"build-axioms", "--boolean", folder/"boolean.umd")
    receipts = {}
    for n in (1, 2):
        data = pinned_bytes(n, compiled, folder/f"sub{n}.text")
        for changed in (False, True):
            name, result = case(n, changed, data, folder, upstream, src, compiled)
            receipts[name] = result
    # All four snapshots allocate their challenge symbol at the same numeric
    # index. Replay each foreign proof against that receiving snapshot.
    for name, result in receipts.items():
        refused = []
        for other in receipts:
            if other == name:
                continue
            checked = subprocess.run([upstream/"check-solution", folder/name/"decision.umd",
                                      folder/other/"decision.ump"], text=True, capture_output=True)
            require(checked.returncode == 1 and "invalid solution" in (checked.stdout + checked.stderr),
                    f"{name} did not reject {other}'s certificate")
            refused.append(other)
        result["cross_snapshot_refusals"] = refused
    (folder/"receipt.json").write_text(json.dumps(receipts, indent=2) + "\n")


if __name__ == "__main__":
    main()
