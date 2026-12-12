#!/usr/bin/env python3
"""Replay stock machine theorems through Candle's protected output.

The pinned stock history fixes the allowed axiom occurrences. A checked slice
transports its retained grants and their statements to the new addresses.
The parameterized specialization uses an empty grant set. The protected
sequent is compared with the independently exported stock root.
"""

import argparse
import ast
import hashlib
import importlib.util
import json
import mmap
import os
import re
import subprocess
import sys
import tempfile
import zipfile
from collections import Counter
from dataclasses import dataclass, replace
from pathlib import Path

from candle_definition_scope import check_scope, checked_type_predicates
from candle_machine_bytes import bytes_from_event
from hol_sequent_identity import _term, _ty, matches_source, read_sexpr

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
WORKSPACE = PROJECT.parent
ARCHIVE = "b0d13cdf2791893c0b80d8ad04c3077ceed995d51c51f40caf5a7795cf064ac5"


@dataclass(frozen=True)
class Recorded:
    digest: str
    stock: str
    axioms: tuple[int, ...]
    records: int
    theorems: int
    filename: str
    grant_sequents: tuple[bytes, ...] | None = None


WRAP = Recorded(
    "d207469459aec3c04d665ad6f9ac8250a5b466ad2f14afe8ceb680397bd8c3a6",
    "97d55c1e4fcd04363d467b39f3243bedd6e55a0a8a3ca939bc8283c8fcd1a737",
    (11652, 11844, 45324),
    16466049,
    7391407,
    "ho_wrap_lams_correct.holr.zst",
)
SUPPORT = Recorded(
    "ddd59170343813e4b46506dbccaf25c95e31ae130f95d3297bf91ac69962744f",
    "16457bfcdfcbe11a8168f1af83f94eb10ab71e86ff64346d298978db8f534d74",
    (11652, 11844, 45318),
    12913026,
    5673019,
    "cetta_hol_standard_support_correct.holr.zst",
)


WRAP_V2 = Recorded(
    "5d89c80ab2c8388fa97affd476e8b9a36a150b960778aae25ec8547dea3cd972",
    "5e105bf0cc5a0a0d34912b3ffa36cc0b9c47a8c72c9d69b0fc1cd9f33e863b95",
    (11652, 11844, 45324),
    16462628,
    7394381,
    "ho_v2_wrap_lams_correct.holr.zst",
)

INTERN_V2 = Recorded(
    "12be0623a7fba8866fb11da74699f1ca688cadbddac05e1e09180ebdb40bffab",
    "3039201e451b438437e6143b33de1757ccd178178852a05952ebd151a9c10b30",
    (11652, 11844, 45519),
    98566517,
    48103268,
    "ho_v2_intern_stateful_correct.holr.zst",
)

STORE = Recorded(
    "ff2483985c5e4283409442aee56ab3a987424446317b792753700cbf949bf037",
    "e70a1e9d50c7339d32754b57fdc4cd48185af542423d6fb9ad0cf4dac5890859",
    (11652, 11844, 45338),
    15182149,
    6799178,
    "cetta_ordinary_read.holr.zst",
)

FULL_READ = Recorded(
    "84bdfdcb3f1a046e15960d77f965ae1d1859310d90a50201e1a0a305219da212",
    "0a74dcbadebdb02470529c2bb6309270df49f343cd70ce075911908d0a01e768",
    (11754, 11946, 45440),
    20104872,
    9223596,
    "cetta_full_read.holr.zst",
)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def native_type(t):
    tag, name, *args = t
    if tag == "Tyvar" and not args:
        return ["V", name]
    if tag == "Tyapp":
        return ["T", name, *map(native_type, args)]
    raise ValueError("unknown Candle type")


def native_term(t):
    tag, a, b = t
    if tag in ("Var", "Const"):
        return ["v" if tag == "Var" else "c", a, native_type(b)]
    if tag in ("Abs", "Comb"):
        return ["L" if tag == "Abs" else "A", native_term(a), native_term(b)]
    raise ValueError("unknown Candle term")


def check_event(event, root, history, chunks, prefix, signature=None):
    intro = "# The following is a theorem of higher-order logic"
    divider = "# which is proved in the following context"
    axioms = []
    kinds = Counter()
    types = {}
    constants = {}
    with event.open() as stream:
        if stream.readline().strip() != intro:
            raise ValueError("missing kernel_ffi theorem event")
        sequent = []
        for line in stream:
            if line.strip() == divider:
                break
            sequent.append(line)
        else:
            raise ValueError("missing protected declaration context")
        tag, hyps, conclusion = read_sexpr("".join(sequent).strip())
        if (
            tag != "Sequent"
            or _term(native_term(conclusion), True) != _term(root["conclusion"], False)
            or {_term(native_term(h), True) for h in hyps}
            != {_term(h, False) for h in root["hypotheses"]}
        ):
            raise ValueError("protected kernel_ffi sequent differs from the stock theorem")
        helper_names = set()

        def record(block):
            decl = read_sexpr("".join(block).strip())
            if decl[0] == "NewAxiom":
                axioms.append(_term(native_term(decl[1]), True))
            elif decl[0] == "NewType":
                types[decl[1]] = int(decl[2])
            else:
                constants[decl[1]] = _ty(native_type(decl[2]), True)

        pending = []
        for line in stream:
            if prefix in line:
                helper_names.update(re.findall(re.escape(prefix) + r"[0-9]+", line))
            if line.startswith("("):
                kind = re.match(r"^\((\w+)", line).group(1)
                kinds[kind] += 1
                if kind not in ("NewAxiom", "NewConst", "NewType", "TypeDefn", "ConstSpec"):
                    raise ValueError("unknown protected theory extension")
                pending = [line] if kind in ("NewAxiom", "NewConst", "NewType") else []
            elif pending:
                if line.strip():
                    pending.append(line)
                else:
                    record(pending)
                    pending = []
        if pending:
            record(pending)
    if signature:
        want_types = dict(signature["types"])
        want_constants = {n: _ty(t, False) for n, t in signature["constants"]}
        if (
            types != want_types
            or constants != want_constants
            or len(types) != kinds["NewType"]
            or len(constants) != kinds["NewConst"]
        ):
            raise ValueError("primitive signature differs from the independent source inventory")
    if helper_names != {prefix + str(i) for i in range(chunks)}:
        raise ValueError("kernel context differs from the issued list-tail names")
    expected = []
    if history:
        data = (
            WORKSPACE / "hyperon/cetta-megalodon-source-20261104/native/hol_light/hol_std_data.inc"
        ).read_text()
        block = data.split("hol_std_axioms[3] = {", 1)[1].split("};", 1)[0]
        expected = [
            _term(read_sexpr(ast.literal_eval(s)), True)
            for s in re.findall(r'"(?:\\.|[^"\\])*"', block)
        ]
        if len(expected) != 3:
            raise ValueError("missing standard axiom statements")
        if history.grant_sequents is not None:
            retained = []
            for sequent in history.grant_sequents:
                tag, hypotheses, formula = read_sexpr(sequent.decode())
                term = _term(formula, True)
                if tag != "thm" or hypotheses or term not in expected:
                    raise ValueError("retained grant is outside the standard stock theory")
                retained.append(term)
            expected = retained
    if Counter(axioms) != Counter(expected):
        raise ValueError("protected kernel_ffi context has different logical axioms")


def observer(build, tmp):
    # The CakeML machine image and basis are the ones built by Candle's
    # published build script. Link one observer for the kernel_ffi event.
    for file, digest in {
        "cake.S": "b55547fb4a7e4586a5503b7e7c2cb65fd850a82fe7ca2504d30fb31f7d350327",
        "basis_ffi.c": "fcf6d21c3dededac23ea3f905c45223265ed75c33001fda42a5d6b361dbe8bab",
        "config_enc_str.txt": "162ea59dac4c00177530ecbdb7a5ad72a03460825c5160a8c596dd4f53a5f3cb",
        "candle_boot.ml": "6a4cf654617d5709ab1e0c50beccb395c17b7ffb18d13a00e40d54ceb4acc144",
    }.items():
        if sha(build / file) != digest:
            raise ValueError("unexpected pinned Candle input: " + file)
    binary = tmp / "cake"
    subprocess.run(
        [
            os.environ.get("CC", "cc"),
            "-O2",
            "-DEVAL",
            build / "cake.S",
            build / "basis_ffi.c",
            HERE / "candle_kernel_output.c",
            "-Wl,--wrap=ffikernel_ffi",
            "-o",
            binary,
            "-lm",
        ],
        check=True,
    )
    return binary


def replay(
    cake,
    build,
    driver,
    path,
    output,
    root,
    history=None,
    expected_refusal=None,
    signature=None,
    expected_bytes=None,
    test_context=False,
):
    if history and sha(path) != history.digest:
        raise ValueError("standard grant belongs to a different proof history")
    # The grants are theorem addresses in that exact history, independently
    # checked by its final EXPECT_AXIOMS. All other streams get an empty list.
    policy = 1 if history else 0
    grants = "[" + ";".join(map(str, history.axioms if history else ())) + "]"
    prefix = "__holr_list_tail_"
    with (
        path.open("rb") as inp_file,
        mmap.mmap(inp_file.fileno(), 0, access=mmap.ACCESS_READ) as data,
    ):
        while data.find(prefix.encode()) >= 0:
            prefix += "_"
    inp = (
        f"let chunk_prefix = {json.dumps(prefix)};;\nlet holr_path = {json.dumps(str(path.resolve()))};;\n"
        f"let holr_expected_policy = {policy};;\nlet holr_axiom_outputs : int list = {grants};;\n"
        f"let holr_report = false;;\nlet holr_check_sum = true;;\n#use {json.dumps(str(HERE / 'CandleListDefinitions.ml'))};;\n#use {json.dumps(str(driver))};;\n"
    )
    event = output.with_suffix(".kernel")
    env = os.environ.copy()
    # CakeML reports heap and stack exhaustion separately. Retry only its
    # built-in default when the caller supplied no allocation for that area.
    while True:
        with output.open("w") as log, event.open("wb") as protected:
            fd = protected.fileno()
            proc = subprocess.run(
                [cake, "--candle"],
                check=False,
                cwd=build,
                input=inp,
                text=True,
                pass_fds=(fd,),
                env=dict(env, CANDLE_KERNEL_OUTPUT_FD=str(fd)),
                stdout=log,
                stderr=subprocess.STDOUT,
            )
        resource = {1: "CML_HEAP_SIZE", 2: "CML_STACK_SIZE"}.get(proc.returncode)
        if not resource or resource in os.environ:
            break
        env[resource] = str(2 * int(env.get(resource, "1024")))
        print(f"{path.name}: retrying after CakeML exhausted its default {resource}", flush=True)
    if proc.returncode:
        raise RuntimeError(f"{path.name}: Candle exited {proc.returncode}; see {output.name}")
    with output.open(errors="replace") as log:
        lines = [line.rstrip() for line in log if line.startswith("@@ ")]
    if expected_refusal:
        if (
            not any(
                s.startswith("@@ result REFUSED class=" + expected_refusal + " records=")
                for s in lines
            )
            or event.stat().st_size
            or any(s.startswith("@@ root ") for s in lines)
        ):
            raise ValueError("unexpected Candle verdict or theorem event for negative control")
        return
    results = [s for s in lines if s.startswith("@@ result ACCEPTED ")]
    roots = [s[8:] for s in lines if s.startswith("@@ root ")]
    if (
        len(results) != 1
        or " failed=0 " not in results[0]
        or len(roots) != 1
        or not matches_source(roots[0], root)
    ):
        raise ValueError(
            f"{path.name}: incomplete or mismatched Candle observation in {output.name}"
        )
    if history and f" records={history.records} thms={history.theorems} " not in results[0]:
        raise ValueError("incomplete stock proof history")
    counts = [s for s in lines if s.startswith("@@ list_tail_definitions ")]
    if len(counts) != 1:
        raise ValueError("missing declaration count")
    chunks = int(counts[0].split()[-1])
    check_event(event, root, history, chunks, prefix, signature)
    native = WORKSPACE / "tcalc"
    subprocess.run(["make", "-s", "hol_tcalc"], cwd=native, check=True)
    policy_name = "standard" if history else "sealed"
    inventory = subprocess.check_output(
        [native / "hol_tcalc", "--policy", policy_name, "--print-type-definitions", path.resolve()],
        cwd=native,
        text=True,
    )
    predicates = checked_type_predicates(inventory)
    total = check_scope(path, event, prefix, chunks, predicates, native_term)
    print(
        f"{path.name}: all {total} source definitions agree after expanding fresh list tails",
        flush=True,
    )
    if test_context:
        # Keep the protected root, logical grants, names, types and declaration
        # counts. Change only the body and defining equation of a fresh tail.
        blocks = event.read_text().split("\n\n")
        selected = [
            i
            for i, b in enumerate(blocks)
            if re.match(r"^\(ConstSpec\s+\(\(" + re.escape(prefix) + r"0\b", b)
        ]
        [i] = selected
        altered = blocks[i].replace("(Const list_end ", "(Const __holr_list_tail_0 ")
        if altered == blocks[i]:
            raise ValueError("list-tail mutation missed its operand")
        blocks[i] = altered
        with tempfile.TemporaryDirectory() as work:
            bad = Path(work) / "changed-definition.kernel"
            bad.write_text("\n\n".join(blocks))
            try:
                check_scope(path, bad, prefix, chunks, predicates, native_term)
            except ValueError as err:
                if "declaration history differs" not in str(err):
                    raise
            else:
                raise ValueError("a different defining theory passed the source comparison")
        name = "list_subset"
        abstraction, representation, _ = predicates[name]
        altered_types = dict(predicates)
        bty = ["T", "bool"]
        eq = ["c", "=", ["T", "fun", bty, ["T", "fun", bty, bty]]]
        different = ["A", eq, ["c", "__holr_list_tail_0", bty]]
        altered_types[name] = (abstraction, representation, _term(different, True))
        try:
            check_scope(path, event, prefix, chunks, altered_types, native_term)
        except ValueError as err:
            if "type-definition predicate differs for " + name not in str(err):
                raise
        else:
            raise ValueError(
                "wrong type-defining predicate passed with identical theorem and names"
            )
    if expected_bytes:
        actual = bytes_from_event(event, expected_bytes, prefix)
        if actual != expected_bytes:
            raise ValueError("protected HOL byte-list definitions differ from the executable code")
    # Keep the protected event losslessly. Large declaration contexts contain
    # repeated type syntax and pretty-printer indentation.
    packed = event.with_suffix(".kernel.zst")
    with tempfile.TemporaryDirectory(dir=event.parent) as work:
        staged = Path(work) / packed.name
        subprocess.run(["zstd", "-q", event, "-o", staged], check=True)
        subprocess.run(["zstd", "-q", "-t", staged], check=True)
        staged.replace(packed)
    event.unlink()
    print(
        f"{path.name}: {results[0][3:]} (kernel_ffi sequent and axiom inventory match, {chunks} tail definitions)",
        flush=True,
    )


def list_control(tmp, wrong):
    # This stream already uses the first natural helper name. The public
    # definition and every one of its original constructors must survive.
    spec = importlib.util.spec_from_file_location(
        "holr", WORKSPACE / "tcalc/native/checker/holr.py"
    )
    wire = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(wire)
    s = wire.Stream()
    b = s.tyapp(s.name("bool"), [])
    boolean = ["op", "bool", []]
    fun_name = s.name("fun")
    binary = s.tyapp(fun_name, [b, s.tyapp(fun_name, [b, b])])
    binary_type = ["op", "fun", [boolean, ["op", "fun", [boolean, boolean]]]]

    def constant(name, typ):
        n = s.name(name)
        s.raw(bytes([0x21]) + wire.uv(n) + wire.uv(typ))
        return s.const(n, typ)

    cons = constant("CONS", binary)
    val = constant("__holr_list_tail_0", b)
    nil = constant("list_end", b)
    prefix = s.comb(cons, val)
    rhs = nil
    expected = ["const", "list_end", boolean]
    cell = ["app", ["const", "CONS", binary_type], ["const", "__holr_list_tail_0", boolean]]
    for _ in range(65):
        rhs = s.comb(prefix, rhs)
        expected = ["app", cell, expected]
    name = s.name("list_control")
    var = s.var(name, b)
    eq = s.const(s.name("="), binary)
    equation = s.comb(s.comb(eq, var), rhs)
    s.raw(bytes([0x23]) + wire.uv(equation))
    claim = s.comb(s.comb(eq, s.const(name, b)), nil if wrong else rhs)
    s.expect_alpha(0, [], claim)
    # REFL supplies a closed existence witness for the subtyping predicate
    # (= list_end). The additional definition does not occur in the emitted theorem.
    s.raw(bytes([wire.REFL]) + wire.uv(nil))
    ids = [s.name("list_subset"), s.name("mk_subset"), s.name("dest_subset"), 1]
    s.raw(bytes([0x24]) + b"".join(wire.uv(i) for i in ids))
    s.raw(bytes([wire.EMIT]) + wire.uv(0))
    path = tmp / ("list-wrong.holr" if wrong else "list.holr")
    path.write_bytes(s.finish())
    return path, {
        "hypotheses": [],
        "conclusion": [
            "app",
            ["app", ["const", "=", binary_type], ["const", "list_control", boolean]],
            expected,
        ],
    }


def machine_images(case, work, cetta):
    sys.path.insert(0, str(WORKSPACE / "tcalc/reference/x86/proofs"))
    from check_space_guard import extract
    from check_wrap_v2 import linked_image

    if case in ("wrap-lams", "wrap-lams-v2", "intern-stateful-v2"):
        v2 = case != "wrap-lams"
        name = "tcalc_x86_ho_v2" if v2 else "tcalc_x86_ho"
        obj = WORKSPACE / "tcalc/reference/build" / (name + ".o")
        subprocess.run(
            ["make", "-s", "build/" + name + ".o"], cwd=WORKSPACE / "tcalc/reference", check=True
        )
        image = work / "ho-section"
        subprocess.run(["objcopy", "-O", "binary", "--only-section=.text", obj, image], check=True)
        text = image.read_bytes()
        if v2:
            linked_image(cetta, obj, text)
        if case == "intern-stateful-v2":
            # The stock transport derives the V2 entry theorem from the
            # original interner. Both object images appear in its history.
            legacy = WORKSPACE / "tcalc/reference/build/tcalc_x86_ho.o"
            subprocess.run(
                ["make", "-s", "build/tcalc_x86_ho.o"], cwd=legacy.parent.parent, check=True
            )
            original = work / "original-ho-section"
            subprocess.run(
                ["objcopy", "-O", "binary", "--only-section=.text", legacy, original], check=True
            )
            return {
                name + "_mc": text,
                "tcalc_x86_ho_mc": original.read_bytes(),
                "tcalc_x86_ho_intern_mc": text[0x257 : 0x257 + 839],
            }
        offset = 0x1511 if v2 else 0x14CA
        return {name + "_mc": text, name + "_wrap_lams_mc": text[offset : offset + 77]}
    if case == "standard-support":
        return {"hol_standard_mc": extract(cetta, "hk_thm_is_standard")}
    return {
        "space_guard_mc": extract(cetta, "space_read_token_is_current"),
        "space_guard_live_mc": extract(cetta, "space_read_token_matches_live_space"),
    }


def slice_stock_root(path, history, work, cetta):
    sys.path.insert(0, str(WORKSPACE / "tcalc/reference/holr"))
    from slice_holr import CETTA, TCALC, build_projector, project_with_grants

    dest = work / "selected-root.holr"
    projector = work / "project"
    build_projector(CETTA, projector)
    subprocess.run(["make", "-s", "hol_tcalc"], cwd=TCALC, check=True)
    info, granted = project_with_grants(
        path, 0, dest, "standard", 32768, TCALC / "hol_tcalc", cetta.resolve(), projector
    )
    # A grant can be needed only by a typedef. Each selected grant traces
    # to its stock occurrence even when the root's own support is smaller.
    old = tuple(src for src, _ in info["grants"])
    new = tuple(dst for _, dst in info["grants"])
    if info["source_sha256"] != history.digest or not set(old).issubset(history.axioms):
        raise ValueError("the slice does not transport the pinned stock axiom occurrences")
    return dest, replace(
        history,
        digest=info["slice_sha256"],
        axioms=new,
        grant_sequents=tuple(granted[slot] for slot in new),
        records=info["slice_records"],
        theorems=info["slice_theorems"],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "stock_run", type=Path, help="stock run directory or its source theorem JSON"
    )
    cases = {
        "wrap-lams": WRAP,
        "wrap-lams-v2": WRAP_V2,
        "intern-stateful-v2": INTERN_V2,
        "standard-support": SUPPORT,
        "ordinary-read": STORE,
        "full-read": FULL_READ,
    }
    parser.add_argument("--case", choices=cases, default="wrap-lams")
    parser.add_argument(
        "--cetta", type=Path, default=WORKSPACE / "hyperon/cetta-megalodon-source-20261104/cetta"
    )
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument(
        "--candle-build",
        type=Path,
        default=WORKSPACE / "repos/itp-curriculum-sources/candle/candle/build",
    )
    parser.add_argument(
        "--driver-archive",
        type=Path,
        default=WORKSPACE / "GPT-Pro_Responses/MeTTaKernel/hol-native-kernel-20261015.zip",
    )
    parser.add_argument(
        "--authority-observer",
        action="store_const",
        const="standard-support",
        dest="case",
        help="check the linked axiom-support observer",
    )
    parser.add_argument("--certificate", type=Path)
    parser.add_argument("--specializations-only", action="store_true")
    parser.add_argument(
        "--slice-root",
        action="store_true",
        help="project the pinned stock root and check its remapped theory in Candle",
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    history = cases[args.case]
    stock = args.stock_run if args.stock_run.is_file() else args.stock_run / "source-theorem.json"
    spec_dir = args.stock_run / "specialization" if args.case == "wrap-lams-v2" else args.stock_run
    specializations = (
        args.case in ("wrap-lams", "wrap-lams-v2") and (spec_dir / "root.json").is_file()
    )
    if args.specializations_only and not specializations:
        parser.error("the four specialization exports require a stock wrap-lams run directory")
    if args.specializations_only and args.slice_root:
        parser.error("--slice-root requires the full stock history")
    certificate = (
        args.certificate or WORKSPACE / "tcalc/reference/x86/proofs/certificates" / history.filename
    )
    if not args.certificate and not certificate.is_file():
        certificate = WORKSPACE / "tcalc/reference/build/certificates" / history.filename
        if not certificate.is_file() and not args.specializations_only:
            parser.error("supply --certificate from the named stock recording")
    if sha(args.driver_archive) != ARCHIVE or sha(stock) != history.stock:
        raise ValueError("driver archive or stock machine theorem identity mismatch")
    with tempfile.TemporaryDirectory(dir=args.output) as tmp:
        tmp = Path(tmp).resolve()
        driver = tmp / "holr_candle.ml"
        with zipfile.ZipFile(args.driver_archive) as z:
            driver.write_bytes(z.read("hol-native-kernel/candle/holr_candle.ml"))
        subprocess.run(
            ["patch", "--batch", "--fuzz=0", driver, HERE / "candle_holr_observation.patch"],
            check=True,
        )
        build = args.candle_build.resolve()
        cake = observer(build, tmp)
        for wrong in (False, True):
            path, root = list_control(tmp, wrong)
            replay(
                cake,
                build,
                driver,
                path,
                args.output / (path.stem + ".log"),
                root,
                expected_refusal="expect" if wrong else None,
                test_context=not wrong,
            )
        if specializations:
            root = json.loads((spec_dir / "root.json").read_text())["theorem"]
            signature = json.loads((spec_dir / "signature.json").read_text())
            for route in ["dag", "flat", "frames", "search"]:
                replay(
                    cake,
                    build,
                    driver,
                    spec_dir / (route + ".parameters.holr"),
                    args.output / (route + ".log"),
                    root,
                    signature=signature,
                )
        # Reuse the checked negative fixture from the same native kernel archive.
        with zipfile.ZipFile(args.driver_archive) as z:
            path = tmp / "extra-axiom.holr"
            path.write_bytes(z.read("hol-native-kernel/tests/fixtures/dag-new-axiom.hrs"))
        replay(
            cake,
            build,
            driver,
            path,
            args.output / "extra-axiom.log",
            None,
            expected_refusal="axiom outside pinned history",
        )
        if not args.specializations_only:
            path = certificate
            if certificate.suffix == ".zst":
                path = tmp / history.filename.removesuffix(".zst")
                with path.open("wb") as f:
                    subprocess.run(["zstd", "-dc", certificate], stdout=f, check=True)
            if args.slice_root:
                path, history = slice_stock_root(path, history, tmp, args.cetta)
            va = ["var", "A"]
            bo = ["op", "bool", []]

            def fn(a, b):
                return ["op", "fun", [a, b]]

            basic = {
                "types": [("bool", 0), ("fun", 2), ("ind", 0)],
                "constants": [("=", fn(va, fn(va, bo))), ("@", fn(fn(va, bo), va))],
            }
            words = machine_images(args.case, tmp, args.cetta)
            if args.slice_root:
                # The companion routines occur in the full recording's initial
                # declaration context; these selected roots concern the live entry.
                if args.case in ("ordinary-read", "full-read"):
                    words.pop("space_guard_mc")
                elif args.case == "intern-stateful-v2":
                    words.pop("tcalc_x86_ho_mc")
            replay(
                cake,
                build,
                driver,
                path,
                args.output / "full.log",
                json.loads(stock.read_text()),
                history=history,
                signature=basic,
                expected_bytes=words,
            )


if __name__ == "__main__":
    main()
