"""Read the scope of each field in a dependent Transform declaration."""

def label(s):
    """Transform text permits literal newlines and has its own escapes."""
    if not s.startswith('"'):
        return s
    if len(s) < 2 or not s.endswith('"'):
        raise ValueError("unterminated quoted name")
    chars = iter(s[1:-1])
    out = []
    for c in chars:
        if c == '\\':
            escaped = next(chars, None)
            if escaped is None:
                raise ValueError("trailing escape in quoted name")
            c = {'n': '\n', 't': '\t'}.get(escaped, escaped)
        elif c == '"':
            raise ValueError("unescaped quote in name")
        out.append(c)
    return ''.join(out)


def as_sort(term):
    match term:
        case ("op", name):
            return name
        case ("op", name, *args):
            return name, *args
        case ("var", x):
            return "$" + x
    return term


def uses(expr, name):
    if isinstance(expr, str):
        return expr == name
    if len(expr) == 2 and expr[0] == name + ".":
        return False
    return any(uses(p, name) for p in expr)


def weaken(term, by, depth=0):
    """Move an already read argument below local binders of a later field."""
    if not by or not isinstance(term, tuple):
        return term
    match term:
        case ("bound", i):
            return "bound", i + by if i >= depth else i
        case ("lam", body):
            return "lam", weaken(body, by, depth + 1)
        case (("pi" | "sigma") as op, a, body):
            return op, weaken(a, by, depth), weaken(body, by, depth + 1)
    return tuple(weaken(t, by, depth) for t in term)


def binder(node):
    x, body = node
    if not isinstance(x, str) or not x.endswith("."):
        raise ValueError(f"expected a scoped field, found {node}")
    return x[:-1], body


def expression(expr, fields, scope=()):
    def term(node):
        return expression(node, fields, scope)

    def ty(node):
        return as_sort(term(node))

    if isinstance(expr, str):
        if expr in scope:
            return "bound", scope.index(expr)
        if expr in fields:
            return weaken(fields[expr], len(scope))
        if expr.startswith("$"):
            return "var", expr[1:]
        if expr.startswith('"'):
            return "op", label(expr)
        raise ValueError(f"unbound index {expr}")
    head, *args = expr
    if head == "Pi":
        domain, abstraction = args
        x, body = binder(abstraction)
        if not uses(body, x):
            return "arrow", ty(domain), ty(body)
        return "pi", ty(domain), as_sort(expression(body, fields, (x, *scope)))
    if head == "Arrow":
        a, b = args
        if isinstance(a, tuple) and a and a[0] == "Multi":
            domain, = a[1:]
            return "arrow", ("multiple", ty(domain)), ty(b)
        return "arrow", ty(a), ty(b)
    if head == "@apply":
        return "apply", *map(term, args)
    if head in ("Vec", "HashSet", "HashBag"):
        a, = args
        return head, ty(a)
    if head.endswith("."):
        x, body = binder(expr)
        return "lam", expression(body, fields, (x, *scope))
    if head.startswith('"'):
        return "op", label(head), *map(term, args)
    raise ValueError(f"invalid index head {head}")


def dependent_sort(expr, bound=()):
    return as_sort(expression(expr, {}, bound))


def telescope(node, arguments=None):
    """Read each dependent domain after substituting just the preceding fields."""
    fields = {}
    ports = []
    locals_ = []
    while node[0] == "Pi":
        _, domain, abstraction = node
        name, node = binder(abstraction)
        ports.append((name, as_sort(expression(domain, fields))))
        names = []
        while isinstance(domain, tuple) and domain[0] == "Pi":
            local, domain = binder(domain[2])
            names.append(local)
        locals_.append(tuple(names))
        if name in fields:
            raise ValueError(f"repeated field {name}")
        fields[name] = ("var", name) if arguments is None else arguments[len(ports) - 1]
    if node[0] != "result" or len(node) != 2:
        raise ValueError(f"missing result after {ports}")
    if arguments is not None and len(arguments) != len(ports):
        raise ValueError(f"wrong argument count, expected {len(ports)}")
    return tuple(ports), as_sort(expression(node[1], fields)), tuple(locals_)


def positions(header, rows):
    """Name the sort below the binders of each position that a congruence grants."""
    bodies = {(label(r[1]), int(r[2])): r[4:] for r in rows if r[0] == "congruence"}
    for head, slot, width in header.get("positions", ()):
        yield (head, str(slot), *(bodies[head, slot] if width else ()))


def declarations(header, rows, clauses, codes=None):
    """Compare native profiles and the ordered ledger of checked source uses."""
    levels = set(header.get("levels", ())) | {"Type"}
    if codes:
        levels.add(codes.kind)
    profiles = []
    modes = []
    ordinary = {}
    ports = {}
    order = []
    for entry in rows:
        kind, *rest = entry
        if kind == "telescope":
            name, spine = rest
            fields, result, locals_ = telescope(spine)
            order.append(label(name))
            role = "family" if result in levels else "operation"
            profiles.append((role, label(name), fields, result, locals_))
        elif kind == "result-sort":
            name, result = rest
            order.append(label(name))
            ordinary[label(name)] = dependent_sort(result)
        elif kind == "congruence":
            name, n, ty, *flags = rest
            if not isinstance(name, str) or not n.isdigit():
                raise ValueError(f"invalid field at {name}.{n}")
            active = ports.setdefault(label(name), {})
            if int(n) in active:
                raise ValueError(f"duplicate field at {name}.{n}")
            body = None
            if flags:
                (marker, domain), = flags
                if marker != "body":
                    raise ValueError(f"unknown binding form {marker}")
                body = dependent_sort(domain)
            active[int(n)] = (dependent_sort(ty), body)
        elif kind == "collection":
            raise ValueError(f"collection {rest[0]} has no declared law in this signature")
        elif kind == "mode":
            name, inputs, outputs, types, *extra = rest
            name = label(name)
            n = len(inputs) - 1
            if inputs[0] != "in" or outputs[0] != "out":
                raise ValueError(f"invalid projection of {name}")
            observation = "ordinary"
            if extra:
                (marker, relation), = extra
                if marker != "observe":
                    raise ValueError(f"unknown observation {marker}")
                observation = {"=": "equation", "~>": "step"}[relation]
            if types[0] == "telescope":
                fields, result, locals_ = telescope(types[1])
                if result != name:
                    raise ValueError(f"{name} declares result {result}")
                indices = tuple(map(str, range(len(fields))))
            elif types[0] == "sorts":
                fields = tuple(("", dependent_sort(x)) for x in types[1:])
                locals_ = ((),) * len(fields)
                indices = tuple("$p" + str(i) for i in range(len(fields)))
            else:
                raise ValueError(f"unknown mode domain {types}")
            if inputs[1:] + outputs[1:] != indices:
                raise ValueError(f"{name} has reordered fields")
            modes.append((name, observation, n, fields, locals_))

    expected = []
    visible = []
    described = {name for _, name, *_ in profiles}
    results = set(ordinary.values())
    layout = codes.layout(rows) if codes else header["profiles"]
    for profile in layout:
        role, name, fields, result, locals_ = profile
        if role == "reserved":
            continue
        if name in ordinary:
            if ordinary.pop(name) != result:
                raise ValueError(f"different result sort at {name}")
            positions = ports.pop(name, {})
            given = {}
            for i, ((_, ty), bound) in enumerate(zip(fields, locals_, strict=True)):
                if bound and (not isinstance(ty, tuple) or ty[0] != "arrow"):
                    raise ValueError(f"missing binder type at {name}.{i}")
                given[i] = (ty, ty[1] if bound else None)
            if positions != given:
                raise ValueError(f"different arguments or binding at {name}")
        elif role == "family" and not fields and result == "Type" and (
                not profiles or name in results and name not in described and name not in header["inductives"]):
            # Ordinary data sorts are referenced at their uses.
            continue
        else:
            expected.append(profile)
        visible.append(name)
    if ports:
        raise ValueError(f"unclaimed fields {tuple(ports)}")
    if order != visible:
        raise ValueError(f"constructor order differs, expected {visible}, got {order}")
    if ordinary or expected != profiles:
        for i in range(max(len(expected), len(profiles))):
            a = expected[i] if i < len(expected) else None
            b = profiles[i] if i < len(profiles) else None
            if a != b:
                raise ValueError(f"constructor {i} Lean {a}, CeTTa {b}")
        raise ValueError(f"unaccounted result sorts {tuple(ordinary)}")
    judgments = tuple(codes.judgments(header["judgments"])) if codes else header["judgments"]
    if tuple(modes) != judgments:
        raise ValueError(f"judgment profiles differ: Lean {judgments}, CeTTa {modes}")
    start = len(header["profiles"]) + len(modes)
    if len(clauses) != len(header["sites"]):
        raise ValueError("the typed declarations and formation ledger have different lengths")
    for ordinal, (clause, site) in enumerate(zip(clauses, header["sites"], strict=True)):
        if "components" in header:
            name, _, position, first, count, role, _, slots = site
            if tuple(x for x, _ in clause.fields) != tuple(x for x, _ in slots):
                raise ValueError(f"changed parameter order at {name}")
        else:
            name, _, _, _, _, _, _, first, count, role = site
            position = ordinal
        if (name, role, position) != (clause.name, clause.kind, clause.index):
            raise ValueError(f"the formation record moved at {name}")
        if start != first:
            raise ValueError(f"nonconsecutive checks at {name}")
        start += count
    if start != len(header["checks"]):
        raise ValueError("the formation ledger has extra or missing checks")
