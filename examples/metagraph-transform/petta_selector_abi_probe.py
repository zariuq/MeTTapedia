"""Generate an independent ABI exercise for the typed selector, not an engine port.

Copy the scalar and by-value declarations from the provider header family.
Only pointees are made opaque: no probe dereferences them. The real and
projected headers have a host layout check, and the same selector source
can then be exercised without a target OS sysroot.
"""
import argparse
import re
import subprocess
from pathlib import Path

from build_petta_compact_checked import exports
from petta_selector_source import declarations, selector


OPAQUE = ("Arena", "Atom", "Space", "CettaCallOutcome", "CettaOpenEquationProgram",
          "CettaOpenEquationCursor", "CettaOpenEquationRuntime", "CettaOpenEquationHost",
          "CettaOpenEquationStats")
SCALARS = {"bool", "uint8_t", "uint32_t", "uint64_t", "SymbolId", "CettaCount"}
ROUTE = "CETTA_CHECK_EVALUATOR_PETTA_COMPILED_ORIGIN"
MISROUTED = "cetta_open_equation_cursor_decode_receive"


def clean(text):
    return re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.S)


def typedef(headers, name, kind):
    pattern = rf"\btypedef {kind}(?: +\w+)?\s*\{{([^{{}}]*)\}}\s*{name}\s*;"
    found = [m for h in headers for m in re.finditer(pattern, h)]
    if len(found) != 1:
        raise ValueError(f"missing or ambiguous {kind} {name}")
    return found[0].group(), found[0][1]


def fields(body):
    for spec in body.split(";"):
        parts = spec.strip().split(",")
        if not parts[0]:
            continue
        first = re.fullmatch(r"\s*([\w *]+?)\b(\w+)\s*", parts[0])
        if not first or not first[1].strip() or ("*" in first[1] and len(parts) != 1):
            raise ValueError(f"unexpected selector record field: {spec}")
        ty = first[1].strip()
        for field in [first[2], *(p.strip() for p in parts[1:])]:
            if not field.isidentifier():
                raise ValueError(f"non-scalar field in ABI exercise: {field}")
            yield ty, field


def projection(provider, surface, target):
    sources = [clean((provider / "src" / leaf).read_text()) for leaf in
               ("open_equation_machine.h", "symbol.h", "term_universe.h", "space.h", "space_theory.h")]
    names = ("TermUniverseDecodeMark", "SpaceReadToken", "SpaceTheoryToken", "SpaceHeadSetStamp",
             "CettaOpenEquationRead")
    enums = ("CettaOpenEquationStep", "CettaOpenEquationHandoff", "CettaOpenEquationHostDemand",
             "CettaOpenEquationHostMode", "CettaOpenTypeResult")
    records = {}
    lines = ["#pragma once", "#include <stdbool.h>", "#include <stdint.h>", "#include <stddef.h>", ""]
    lines += [f"typedef struct ProbeOpaque_{name} {name};" for name in OPAQUE]
    lines += ["struct PettaPlanNode;", "struct PettaProgram;"]
    for name in ("SymbolId", "CettaCount"):
        matches = [decl for src in sources for decl in re.findall(rf"\btypedef uint\d+_t {name};", src)]
        if len(matches) != 1:
            raise ValueError(f"expected one integral typedef for {name}")
        lines += matches
    lines += [typedef(sources, name, "enum")[0] for name in enums]
    for name in names:
        definition, body = typedef(sources, name, "struct")
        lines.append(definition)
        records[name] = list(fields(body))
    lines.extend(f"{result} {name}({params});" for name, (result, params, _) in surface.items())
    (target / "open_equation_machine.h").write_text("\n".join(lines) + "\n")

    layout = ['#include <open_equation_machine.h>', '#include <stddef.h>', '#include <stdio.h>', 'int main(void) {']
    for name in (*sorted(SCALARS), *enums, *names):
        layout.append(f'    printf("{name} %zu %zu\\n", sizeof({name}), _Alignof({name}));')
        for _, field in records.get(name, ()):
            layout.append(f'    printf("{name}.{field} %zu\\n", offsetof({name}, {field}));')
    layout += ["    return 0;", "}", ""]
    (target / "layouts.c").write_text("\n".join(layout))
    return records, set(enums)


def typed_values(surface, records, enums, target):
    helpers = ['#include "open_equation_machine.h"', '#include "checked.h"',
               'uint8_t cetta_check_state[CETTA_CHECK_ROUTE_COUNT];',
               'static volatile unsigned seed, consumed;',
               'static const char *event;',
               '_Noreturn void probe_fail(const char *event);',
               'void probe_ok(void);',
               '#define CHECK(p) do { if (!(p)) probe_fail(event); } while (0)',
               'static void left_callback(void) { consumed = 1; }',
               'static void right_callback(void) { consumed = 2; }']
    caller = ['int probe_run(void) {']

    def value(ty, tag):
        if ty in records:
            return f"({ty}){{" + ", ".join(
                f".{field} = {value(t, tag + i + 1)}" for i, (t, field) in enumerate(records[ty])) + "}"
        if ty == "bool" or ty in enums:
            return f"({ty})((seed + {tag}u) & 1u)"
        if ty in SCALARS:
            return f"({ty})(UINT64_C(0xa6c670537c195a80) + seed * 251u + {tag}u * 257u)"
        if "*" in ty:
            return f"({ty})(uintptr_t)(0x10000u + seed * 1024u + {tag}u * 32u)"
        raise ValueError(f"unknown by-value selector type: {ty}")

    def comparisons(ty, expr, tag):
        if ty in records:
            out = []
            for i, (t, field) in enumerate(records[ty]):
                out += comparisons(t, f"{expr}.{field}", tag + i + 1)
            return out
        return [f"    CHECK({expr} == {value(ty, tag)});"]

    for index, (name, (result, params, args)) in enumerate(sorted(surface.items()), 1):
        callback_types, types = {}, []
        # Parentheses inside a callback can contain commas of their own.
        level, start, pieces = 0, 0, []
        for i, ch in enumerate(params):
            if ch == "(":
                level += 1
            elif ch == ")":
                level -= 1
            elif ch == "," and level == 0:
                pieces.append(params[start:i])
                start = i + 1
        if args:
            pieces.append(params[start:])
        for local, param in zip(args, pieces, strict=True):
            pointer = re.search(rf"\(\*\s*{local}\)\s*\(", param)
            if pointer:
                alias = f"Callback_{index}_{len(types)}"
                helpers.append("typedef " + re.sub(rf"\(\*\s*{local}\)", f"(*{alias})", param.strip(), count=1) + ";")
                callback_types[local] = alias
                types.append(alias)
            else:
                types.append(re.sub(rf"\b{local}\s*$", "", param).strip())
        for lane, prefix in enumerate(("stock", "audited")):
            inputs = []
            sentinel = 2 * index + lane
            helpers.append(f"{result} {prefix}_{name}({params}) {{")
            for j, (arg, ty) in enumerate(zip(args, types, strict=True), 1):
                if arg in callback_types:
                    # Preserve a non-null function pointer without invoking it
                    # at a different signature in the probe.
                    expected = f"({ty}){'right_callback' if lane else 'left_callback'}"
                    helpers.append(f"    CHECK({arg} == {expected});")
                else:
                    expected = value(ty, j * 9)
                    helpers.extend(comparisons(ty, arg, j * 9))
                inputs.append(expected)
            helpers.append(f"    consumed = {sentinel}u;")
            ret = 901 + sentinel
            if result != "void":
                helpers.append(f"    return {value(result, ret)};")
            helpers.append("}")

            for trial in (1, 2):
                caller += ["    {", f'    event = "{prefix}:{name}";',
                           f"    cetta_check_state[CETTA_CHECK_EVALUATOR_PETTA_COMPILED_ORIGIN] = {lane}u;",
                           f"    seed = {trial}u; consumed = 0u;"]
                call = f"{name}({', '.join(inputs)})"
                if result == "void":
                    caller.append(f"    {call};")
                else:
                    caller.append(f"    {result} got = {call};")
                    caller.extend(comparisons(result, "got", ret))
                caller += [f"    CHECK(consumed == {sentinel}u);", "    }"]
    caller += ["    probe_ok();", "    return 0;", "}"]
    (target / "abi-cases.c").write_text("\n".join(helpers + caller) + "\n")


def registry_numbers(exercise):
    if exercise is None:
        return 6, 7
    header = (exercise / "src/generated/checked_routes.generated.h").read_text()

    def value(name):
        found = re.findall(rf"\b{name}\s*=\s*(\d+)\b", header)
        if len(found) != 1:
            raise ValueError(f"expected exactly one registry value for {name}")
        return int(found[0])

    route, size = value(ROUTE), value("CETTA_CHECK_ROUTE_COUNT")
    if route >= size:
        raise ValueError("the compiled-origin route is outside its registry")
    return route, size


def exercise_selector(args, provider, target, exercise):
    source = (target / "selector.c").read_bytes()
    if source != (exercise / "src/selector.c").read_bytes():
        raise ValueError("the exercise must use exactly the built selector source")
    support = Path(__file__).with_name("petta_selector_probe_support.c").resolve()

    def run(argv):
        subprocess.run(argv, cwd=target, check=True, timeout=120)

    def output(argv):
        return subprocess.check_output(argv, cwd=target, timeout=30)

    cc = [args.cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
    for label, inc in (("real", provider / "src"), ("projected", target)):
        run([*cc, "-I", inc, "layouts.c", "-o", f"layout-{label}"])
    if output(["./layout-real"]) != output(["./layout-projected"]):
        raise ValueError("the real and projected provider records differ at the host ABI")
    run([*cc, "abi-cases.c", support, exercise / "tail.o", "-o", "host"])
    run(["./host"])

    if not args.qemu_aarch64:
        return
    arm = [args.clang, "--target=aarch64-none-elf", "-std=c11", "-O2",
           "-ffreestanding", "-fno-builtin", "-fno-stack-protector",
           "-mstrict-align", "-mgeneral-regs-only", "-Wall", "-Wextra", "-Werror"]
    run([*arm, "-DSELECTOR_PROBE_AARCH64_BARE", "-c", support, "-o", "arm-support.o"])
    run([*arm, "-c", "abi-cases.c", "-o", "arm-cases.o"])
    start = support.with_name("petta_selector_probe_aarch64.S")
    for name, options, code, message in (
        ("arm", [], 0, "PASS 57 typed selectors, both modes, two trials\n"),
        ("arm-misroute", [f"-Daudited_{MISROUTED}=stock_{MISROUTED}"],
         1, f"FAIL audited:{MISROUTED}\n"),
    ):
        run([*arm, *options, "-c", "selector.c", "-o", f"{name}.o"])
        run([args.clang, "--target=aarch64-none-elf", "-fuse-ld=lld", "-nostdlib",
             "-Wl,-Ttext=0x40200000,--defsym,__probe_stack_top=0x41000000,-e,_start",
             start, f"{name}.o", "arm-cases.o", "arm-support.o", "-o", f"{name}.elf"])
        result = subprocess.run(
            [args.qemu_aarch64, "-machine", "virt", "-cpu", "cortex-a57", "-m", "128M",
             "-display", "none", "-serial", "none", "-monitor", "none",
             "-semihosting-config", "enable=on,target=native",
             "-device", f"loader,file={name}.elf,cpu-num=0"],
            cwd=target, capture_output=True, text=True, timeout=30)
        observed = result.stdout + result.stderr
        if result.returncode != code or observed != message:
            raise ValueError(f"{name}: expected exit {code} and {message!r}, "
                             f"got exit {result.returncode} and {observed!r}")
        print(f"{name}: {observed.strip()}" + (" (expected)" if code else ""))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("provider", type=Path)
    p.add_argument("stock_object", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--exercise", type=Path, help="host-check the actual typed build's selector object")
    p.add_argument("--cc", default="cc", help="host C compiler")
    p.add_argument("--qemu-aarch64", metavar="QEMU", help="also check a freestanding AArch64 call boundary")
    p.add_argument("--clang", default="clang", help="Clang for AArch64; requires LLD")
    a = p.parse_args()
    provider, target = a.provider.resolve(strict=True), a.output.resolve()
    if target.exists() or target.is_relative_to(provider) or provider.is_relative_to(target):
        p.error("the ABI output must be new and outside the provider")
    if a.qemu_aarch64 and not a.exercise:
        p.error("the AArch64 exercise must compare against an actual typed build")
    exercise = a.exercise.resolve(strict=True) if a.exercise else None
    route, size = registry_numbers(exercise)
    names = exports(a.stock_object.resolve(strict=True))
    if len(names) != 57:
        p.error("review changed selector ABI")
    header = (provider / "src/open_equation_machine.h").read_text()
    surface = declarations(header, names)
    target.mkdir()
    records, enums = projection(provider, surface, target)
    (target / "selector.c").write_text(selector(header, names))
    (target / "checked.h").write_text(
        "#pragma once\n#include <stdint.h>\n"
        f"enum {{ {ROUTE} = {route}, CETTA_CHECK_ROUTE_COUNT = {size} }};\n"
        "extern uint8_t cetta_check_state[CETTA_CHECK_ROUTE_COUNT];\n"
        "#define CETTA_CHECK_ACTIVE(entry) (cetta_check_state[(entry)] != 0u)\n")
    typed_values(surface, records, enums, target)
    print(f"{len(names)} actual declarations, {len(names) * 4} typed calls")
    if exercise:
        exercise_selector(a, provider, target, exercise)


if __name__ == "__main__":
    main()
