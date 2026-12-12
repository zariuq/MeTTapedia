"""C11 selector surface generated from the frozen provider's declarations.

No generated wrapper promises a tail call. The compiler can take a tail
branch where its own ABI permits it, and use an ordinary call otherwise.
Stock and diagnosed bodies are compiled in disjoint source namespaces.
"""
import re


def bindings(names, prefix):
    return "".join(f"#define {name} {prefix}_{name}\n" for name in sorted(names))


def parameter_names(params):
    if not params.strip() or params.strip() == "void":
        return []
    depth, start, parts = 0, 0, []
    for i, char in enumerate(params):
        if char in "([":
            depth += 1
        elif char in ")]":
            depth -= 1
            if depth < 0:
                raise ValueError(f"unbalanced parameter: {params}")
        elif char == "," and not depth:
            parts.append(params[start:i])
            start = i + 1
    if depth:
        raise ValueError(f"unbalanced parameters: {params}")
    parts.append(params[start:])
    args = []
    for param in parts:
        pointer = re.search(r"\(\*\s*(\w+)\)\s*\(", param)
        name = pointer or re.search(r"\b(\w+)\s*(?:\[[^]]*\])?\s*$", param)
        if not name or "..." in param:
            raise ValueError(f"selector needs named, non-variadic parameters: {param}")
        args.append(name[1])
    if len(args) != len(set(args)):
        raise ValueError(f"duplicate parameter: {params}")
    return args


def declarations(header, names):
    """Accept only the declaration shapes in the existing public header.

    The emitted definitions also include the header, so C checks the
    types against the actual declarations independently of this scanner.
    """
    names = set(names)
    source = re.sub(r"/\*.*?\*/|//[^\n]*", "", header, flags=re.S)
    pattern = re.compile(r"^([^();{}\n]+?)(cetta_open_equation_\w+)\(([^;]*)\);", re.M)
    found = {}
    for result, name, params in pattern.findall(source):
        if name not in names:
            continue
        if name in found or result.lstrip().startswith(("typedef ", "static ")):
            raise ValueError(f"ambiguous declaration of {name}")
        found[name] = (result.strip(), params, parameter_names(params))
    if found.keys() != names:
        raise ValueError(f"missing selector declarations: {sorted(names - found.keys())}")
    return found


def selector(header, names):
    body = ['#include "open_equation_machine.h"', '#include "checked.h"', ""]
    for name, (result, params, args) in sorted(declarations(header, names).items()):
        applied = ", ".join(args)
        for prefix in ("stock", "audited"):
            body.append(f"extern {result} {prefix}_{name}({params});")
        body.append(f"{result} {name}({params}) {{")
        branch = "CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_PETTA_COMPILED_ORIGIN)"
        if result == "void":
            body += [f"    if ({branch}) {{", f"        audited_{name}({applied});", "        return;", "    }",
                     f"    stock_{name}({applied});"]
        else:
            body += [f"    if ({branch})", f"        return audited_{name}({applied});", f"    return stock_{name}({applied});"]
        body += ["}", ""]
    return "\n".join(body)
