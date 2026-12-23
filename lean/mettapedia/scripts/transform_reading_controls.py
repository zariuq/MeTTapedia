"""Generate one-change comparisons on issued higher-order declarations."""

from collections import Counter


def rename(expr, name, fresh):
    if isinstance(expr, str):
        return fresh if expr == name else expr
    if expr and expr[0] == name + ".":
        return expr
    return tuple(rename(v, name, fresh) for v in expr)


def variations(node, carriers, scope=()):
    if not isinstance(node, tuple) or not node:
        return
    head = node[0]
    if len(node) == 2 and isinstance(head, str) and head.endswith("."):
        fresh = "renamedLocal"
        while fresh in scope or fresh in repr(node):
            fresh += "_"
        body = rename(node[1], head[:-1], fresh)
        if body != node[1]:
            yield "alpha", True, (fresh + ".", body)
        scope = (head[:-1], *scope)
    if head == "@apply" and len(node) > 3 and node[-1] in scope and node[-2] in scope and node[-1] != node[-2]:
        yield "permuted binder operands", False, (*node[:-2], node[-1], node[-2])
    if head == "@bind" and len(node) == 3:
        width = int(node[1])
        yield "lost binder group", False, node[2]
        yield "changed binder group width", False, (head, str(width + 1), node[2])
        if width > 1:
            yield "partial binder group", False, (head, str(width - 1), node[2])
    if head == "when" and len(node) > 2 and node[1] != node[2]:
        yield "premise order", False, (head, node[2], node[1], *node[3:])
    if head == "with" and len(node) == 3:
        yield "dropped assumption", False, node[2]
    if head == "@rest" and len(node) == 2:
        yield "changed remainder", False, (head, "$otherRest")
    if head in carriers:
        yield "same-sort constructor", False, (carriers[head], *node[1:])
    for i, t in enumerate(node):
        for tag, ok, alt in variations(t, carriers, scope):
            yield tag, ok, (*node[:i], alt, *node[i + 1:])


def index_changes(node, scope=()):
    if not isinstance(node, tuple) or not node:
        return
    if node[0] == "result" and len(node) == 2:
        expr = node[1]
        if isinstance(expr, tuple):
            for i, index in enumerate(expr[1:], 1):
                if index in scope:
                    yield ("result", expr[:i] + expr[i + 1:])
        return
    if len(node) == 3 and node[0] == "Pi":
        name, body = node[2]
        for changed in index_changes(body, (*scope, name[:-1])):
            yield ("Pi", node[1], (name, changed))


def edits(rows):
    heads = {r[1]: r[2:] for r in rows if r[0] == "collection"}
    peers = {x: y for x in heads for y in heads if x != y and heads[x] == heads[y]}
    for i, r in enumerate(rows):
        if r[0] == "result-sort" and "\n" in r[1]:
            # One newline and the two literal characters backslash-n
            # must remain distinguishable in a quoted constructor.
            equivalent = r[1].replace("\n", r"\n")
            literal = r[1].replace("\n", r"\\n")
            yield "escaped newline", True, i, [(r[0], equivalent, *r[2:])]
            yield "literal backslash", False, i, [(r[0], literal, *r[2:])]
        if r[0] in ("infer", "equation", "rewrite", "context", "mode", "collection",
                    "telescope", "result-sort", "family", "native-binder", "congruence"):
            yield "missing " + r[0], False, i, []
        if r[0] in ("equation", "rewrite", "infer", "context", "congruence"):
            yield "duplicated " + r[0], False, i, [r, r]
        if r[0] == "object-signature":
            yield "missing object signature", False, i, []
            yield "duplicate object signature", False, i, [r, r]
            yield "invented carrier", False, i, [(*r, ("String", '"Extra"'))]
            for j, entry in enumerate(r[1:], 1):
                if entry[0] != "Token":
                    continue
                tag, name, (dfa, start, *states) = entry
                k = int(start)
                states[k] = ("0" if states[k][0] == "1" else "1", *states[k][1:])
                changed = (tag, name, (dfa, start, *states))
                yield "changed token acceptance", False, i, [(*r[:j], changed, *r[j + 1:])]
                break
            if len(r) > 1:
                kind, name, *_ = r[1]
                changed = "Integer" if kind == "String" else "String"
                yield "changed carrier", False, i, [(r[0], (changed, name), *r[2:])]
                yield "dropped carrier", False, i, [(r[0], *r[2:])]
        if r[0] == "telescope":
            for changed in index_changes(r[2]):
                yield "dropped result index", False, i, [(*r[:2], changed)]
        if r[0] == "congruence" and len(r) == 5:
            yield "dropped binding port", False, i, [r[:-1]]
        if r[0] in ("rewrite", "equation") and len(r) > 3 and r[2][0] == "at":
            yield "alternative order", True, i, [(*r[:2], *reversed(r[2:]))]
            yield "missing alternative", False, i, [r[:-1]]
            first, second = r[2:4]
            if (len(first) == len(second) == 5 and first[1] != second[1]
                    and first[4] != second[4] and second[0] == "at"):
                cross = ("at", ("sorts", first[1], second[1]), *first[2:4], second[4])
                yield "crossed alternatives", False, i, [(*r, cross)]
        if r[0] == "infer" and r[1].startswith('"') and len(r) >= 6:
            yield "missing conversion premise", False, i, [(*r[:-3], *r[-2:])]
        if r[0] in ("rewrite", "equation", "infer"):
            for tag, ok, row in variations(r, peers):
                yield tag, ok, i, [row]


def exercise(key, entries, rows, declarations, compare, totals):
    """Apply each kind of edit at the first possible site of this program."""
    seen = set()
    for tag, agree, i, replacements in edits(rows):
        if tag in seen:
            continue
        seen.add(tag)
        changed = [*rows[:i], *replacements, *rows[i + 1:]]
        try:
            discrepancy = next(compare(key, entries, changed, declarations), None)
        except (ValueError, KeyError) as err:
            discrepancy = str(err)
        if agree != (discrepancy is None):
            yield f"{tag} at row {i} gave {discrepancy or 'unexpected agreement'}"
        totals[tag] += 1


def report(totals: Counter):
    preserving = totals["alpha"] + totals["alternative order"] + totals["escaped newline"]
    print(f"Generated {preserving} equivalent readings and {totals.total() - preserving} alterations"
          f" across {len(totals)} kinds of edit")
