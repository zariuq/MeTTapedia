"""Compile a finite set of checked source equations and return a reduction trace."""

import os
import re
from time import perf_counter

from common import WORKSPACE
from lesson import CETTA, display, parse
from sources import run

CETTA_SOURCE = WORKSPACE / "hyperon/cetta-megalodon-source-20261104"


def spine(term):
    args = []
    while isinstance(term, tuple):
        op, term, arg = term
        if op != "ap":
            raise ValueError(f"not an application: {op}")
        args.append(arg)
    return term, args[::-1]


def proof_program(start, end, clauses):
    shapes = set()

    def collect(term):
        name, args = spine(term)
        if name.startswith("$"):
            if args:
                raise ValueError(
                    "a variable-headed application requires a scoped matcher"
                )
        else:
            shapes.add((name, len(args)))
        for arg in args:
            collect(arg)

    for expr in (start, end, *(term for _, lhs, rhs in clauses for term in (lhs, rhs))):
        collect(expr)
    symbols = {shape: f"K{i}" for i, shape in enumerate(sorted(shapes))}
    roots = {(name, len(xs)) for _, lhs, _ in clauses for name, xs in (spine(lhs),)}

    def term(expr):
        name, xs = spine(expr)
        if name.startswith("$"):
            return name
        head = symbols[name, len(xs)]
        return (head, *(term(x) for x in xs)) if xs else head

    items = [
        ("store", "set"),
        ("prefix", '"norm_"'),
        ("mode", "normalize", ("in", "$term"), ("out", "$value", "$proof"), "export"),
        ("mode", "rewrite", ("in", "$term"), ("out", "$value", "$equation")),
        ("mode", "validates", ("in", "$term", "$value", "$proof"), "export"),
        (
            "infer",
            "validate",
            ("normalize", "$term", "$value", "$proof"),
            "---",
            ("validates", "$term", "$value", "$proof"),
        ),
    ]
    for (name, arity), head in symbols.items():
        xs = tuple(f"$x{i}" for i in range(arity))
        vs = tuple(f"$v{i}" for i in range(arity))
        ps = tuple(f"$p{i}" for i in range(arity))
        premises = [("normalize", x, v, p) for x, v, p in zip(xs, vs, ps, strict=True)]
        subject = (head, *xs) if xs else head
        value = (head, *vs) if vs else head
        trace = (f"Args{arity}", *ps) if ps else "Args0"
        if (name, arity) in roots:
            premises.extend(
                [
                    ("rewrite", value, "$reduct", "$clause"),
                    ("normalize", "$reduct", "$normal", "$tail"),
                ]
            )
            trace = ("Reduce", trace, "$clause", "$tail")
            value = "$normal"
        items.append(
            (
                "infer",
                f"visit-{head}",
                *premises,
                "---",
                ("normalize", subject, value, trace),
            )
        )
    for label, lhs, rhs in clauses:
        items.append(
            ("infer", f"at-{label}", "---", ("rewrite", term(lhs), term(rhs), label))
        )
    return "\n".join(map(display, items)) + "\n", term(start), term(end)


def driver(header):
    macros = header.read_text()
    symbols = dict(
        re.findall(r"^#define norm_SYM_([a-zA-Z0-9]+)_([0-9]+) TB_SYM", macros, re.M)
    )
    tags = re.findall(r"^#define norm_TAG_([a-zA-Z0-9]+)_([0-9]+) ", macros, re.M)

    sym_cases = "\n".join(
        f'    if (t == norm_SYM_{k}_{v}) {{ fputs("{k}", stdout); return; }}'
        for k, v in symbols.items()
    )
    tag_cases = "\n".join(f'    case norm_TAG_{k}_{n}: return "{k}";' for k, n in tags)
    codes = {(k, 0): i for i, k in enumerate(symbols)}
    table = [f"    {{norm_SYM_{k}_{v}, 0u, 0u}}," for k, v in symbols.items()]
    for k, n in tags:
        codes[k, int(n)] = len(table)
        table.append(f"    {{TB_NONE, norm_TAG_{k}_{n}, {n}u}},")
    constructors = "\n".join(table)
    return (
        codes,
        f"""#include "normalizer.h"
#include <time.h>

static const struct {{ TbTerm atom; uint16_t tag; uint8_t arity; }} constructors[] = {{
{constructors}
}};

static TbTerm read_term(TbStore *s) {{
    size_t count;
    if (scanf("%zu", &count) != 1 || !count || count > SIZE_MAX / sizeof(TbTerm)) abort();
    TbTerm *terms = malloc(count * sizeof *terms);
    if (!terms) abort();
    for (size_t i = 0; i < count; ++i) {{
        size_t code;
        if (scanf("%zu", &code) != 1 || code >= sizeof constructors / sizeof constructors[0]) abort();
        uint8_t arity = constructors[code].arity;
        TbTerm args[UINT8_MAX];
        for (unsigned j = 0; j < arity; ++j) {{
            size_t child;
            if (scanf("%zu", &child) != 1 || child >= i) abort();
            args[j] = terms[child];
        }}
        terms[i] = arity ? tb_intern(s, constructors[code].tag, arity, 0, 0, args) : constructors[code].atom;
    }}
    TbTerm result = terms[count - 1];
    free(terms);
    return result;
}}

static const char *tag_name(uint16_t tag) {{
    switch (tag) {{
{tag_cases}
    default: abort();
    }}
}}

static void print_term(const TbStore *s, TbTerm t) {{
{sym_cases}
    if (!TB_IS_NODE(t)) abort();
    printf("(%s", tag_name(s->nodes[t].tag));
    for (unsigned i = 0; i < s->nodes[t].arity; ++i) {{
        putchar(' ');
        print_term(s, tb_kid(s, t, i));
    }}
    putchar(')');
}}

int main(void) {{
    norm_Ctx ctx;
    norm_init(&ctx, 64);
    TbTerm input = read_term(&ctx.S);
    TbTerm expected = read_term(&ctx.S);
    clock_t before = clock();
    TbTerm result = norm_fn_ask_normalize(&ctx, input);
    clock_t after = clock();
    if (!tb_has_results(&ctx.S, result, 2)) abort();
    TbTerm value = tb_result_field(&ctx.S, result, 2, 0);
    TbTerm proof = tb_result_field(&ctx.S, result, 2, 1);
    if (value != expected || !norm_fn_ask_validates(&ctx, input, value, proof) ||
        norm_fn_ask_validates(&ctx, input, TB_INT(0), proof) ||
        norm_fn_ask_validates(&ctx, input, value, TB_INT(0)) ||
        norm_fn_ask_validates(&ctx, input, proof, value)) abort();
    print_term(&ctx.S, value);
    putchar('\\n');
    print_term(&ctx.S, proof);
    printf("\\n%.9f\\n", (double)(after - before) / CLOCKS_PER_SEC);
    norm_free(&ctx);
}}
""",
    )


def input_wire(term, codes):
    records = []
    addresses = {}

    def emit(t):
        if t in addresses:
            return addresses[t]
        head, children = (t[0], t[1:]) if isinstance(t, tuple) else (t, ())
        children = [emit(child) for child in children]
        addresses[t] = len(records)
        records.append([codes[head, len(children)], *children])
        return addresses[t]

    emit(term)
    return (
        str(len(records))
        + "\n"
        + "\n".join(" ".join(map(str, r)) for r in records)
        + "\n"
    )


def trace_for_replay(trace):
    if trace == "Args0":
        return ("arguments",)
    head, *children = trace
    if head == "Reduce" and len(children) == 3:
        args, label, rest = children
        return ("reduce", trace_for_replay(args), label, trace_for_replay(rest))
    if head == f"Args{len(children)}":
        return ("arguments", *(trace_for_replay(x) for x in children))
    raise ValueError("malformed compiled rewrite evidence")


def prepare_program(program, work, rulec, runtime):
    file = work / "normalizer.paper.tcalc"
    flat = work / "normalizer.flat.tcalc"
    code = work / "normalizer.c"
    header = work / "normalizer.h"
    host = work / "run-normalizer.c"
    exe = work / "normalizer"
    file.write_text(program)
    run(
        [
            rulec,
            "--tcalc-paper",
            file,
            "--emit-flat-tcalc",
            flat,
            "--emit",
            code,
            "--emit-h",
            header,
        ],
        work,
    )
    codes, host_code = driver(header)
    host.write_text(host_code)
    run(
        [
            os.environ.get("CC", "cc"),
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            runtime,
            code,
            host,
            "-o",
            exe,
        ],
        work,
    )
    return flat.read_text(), exe, codes


def compile_trace(start, end, clauses, work, rulec, runtime=CETTA_SOURCE, cache=None):
    program, subject, expected = proof_program(start, end, clauses)
    key = (program, rulec, runtime)
    prepared = None if cache is None else cache.get(key)
    build = 0.0
    if prepared is None:
        before = perf_counter()
        prepared = prepare_program(program, work, rulec, runtime)
        build = perf_counter() - before
        if cache is not None:
            cache[key] = prepared
    flat, exe, codes = prepared
    data = input_wire(subject, codes) + input_wire(expected, codes)
    before = perf_counter()
    value, proof, elapsed = run([exe], work, data=data.encode()).splitlines()
    invoke_ms = (perf_counter() - before) * 1000
    value = parse(value)
    proof = parse(proof)

    wants = ("ask-validates", subject, expected, proof)
    mutations = [
        ("ask-validates", subject, expected, "NoEvidence"),
        ("ask-validates", subject, "NoValue", proof),
        ("ask-validates", subject, proof, expected),
    ]
    interpreted = work / "normalizer-queries.tcalc"
    interpreted.write_text(
        flat + "\n" + "\n".join(map(display, [wants, *mutations])) + "\n"
    )
    before = perf_counter()
    logs = run(
        [
            CETTA,
            "--lang",
            "tcalc",
            "--profile",
            "step=every;observe=outcomes",
            interpreted,
        ],
        work,
    ).splitlines()
    read_ms = (perf_counter() - before) * 1000
    (store,) = [parse(line) for line in logs if line.startswith("(outcome ")]
    outputs = [fact for fact in store if fact[:2] == ("val-normalize", subject)]
    verdicts = [fact for fact in store if fact[0] == "ok-validates"]
    if (
        value != expected
        or outputs != [("val-normalize", subject, value, proof)]
        or verdicts != [("ok-validates", *wants[1:])]
        or "(finished true)" not in logs[-1]
    ):
        raise ValueError("compiled normalization and interpreted Transform disagree")
    return trace_for_replay(proof), {
        "compile_ms": 1000 * build,
        "native_ms": 1000 * float(elapsed),
        "invoke_ms": invoke_ms,
        "interpreted_ms": read_ms,
    }
