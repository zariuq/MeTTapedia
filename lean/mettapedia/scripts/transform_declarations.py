"""Compare issued operators, collection laws, judgment modes and sort parameters."""

from collections import Counter, defaultdict
import json

from transform_telescope import label, telescope


def key(name):
    return json.dumps(name, ensure_ascii=False)


def simple(ty):
    """Read an ordinary sort or a sort expression in a family telescope."""
    if isinstance(ty, str):
        return label(ty)
    head, *args = ty
    if head == "var":
        return "$" + args[0]
    if head == "op":
        head, *args = args
    name = {"Arrow": "arrow", "Multi": "multiple"}.get(head, label(head))
    return (name, *map(simple, args)) if args else name


def classes(rows):
    for r in rows:
        if r[0] == "family":
            _, family, head = r
            if label(family) != label(head):
                raise ValueError(f"{family} receives assumptions for {head}")
            yield label(head)


def modes(rows):
    for r in rows:
        if r[0] != "mode":
            continue
        _, name, ins, outs, sorts, *opts = r
        name = label(name)
        observation = "ordinary"
        if opts:
            (directive, symbol), = opts
            if directive != "observe":
                raise ValueError(f"unknown judgment option {opts}")
            observation = {"=": "equation", "~>": "step"}[symbol]
        if sorts[0] == "telescope":
            fields, result, _ = telescope(sorts[1])
            if result != name:
                raise ValueError(f"mode {name} has result {result}")
            ts = tuple(simple(t) for _, t in fields)
            positions = tuple(map(str, range(len(ts))))
        elif sorts[0] == "sorts":
            ts = tuple(map(simple, sorts[1:]))
            positions = tuple(f"$p{i}" for i in range(len(ts)))
        else:
            raise ValueError(f"unknown judgment telescope {sorts}")
        if ins[0] != "in" or outs[0] != "out" or ins[1:] + outs[1:] != positions:
            raise ValueError(f"fields moved in {name}")
        cut = len(ins) - 1
        yield name, observation, ts[:cut], ts[cut:]


def carrier(row):
    _, _, tag, (rest, ty), (sort, result), *options = row
    if rest != "rest" or sort != "sort":
        raise ValueError("malformed collection law")
    kind = {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}[tag]
    flatten = bool(options) and options[0] == "flatten"
    unit = None
    if options[int(flatten):]:
        (marker, (name,)), = options[int(flatten):]
        if marker != "unit":
            raise ValueError("unrecognized collection law")
        unit = label(name)
    return simple(result), (kind, simple(ty), flatten, unit)


def exact(role, source, native):
    if source != native:
        if isinstance(source, list) and isinstance(native, list):
            pivot = next((i for i, (x, y) in enumerate(zip(source, native)) if x != y),
                         min(len(source), len(native)))
            role += f" at {pivot} (lengths {len(source)} and {len(native)})"
            source, native = source[pivot:pivot + 1], native[pivot:pivot + 1]
        raise ValueError(f"{role} expected {str(source)[:320]}, got {str(native)[:320]}")


class Inventory:
    def __init__(self, rows):
        self.items = {}
        self.ports = defaultdict(dict)
        self.carriers = {}
        for r in rows:
            kind = r[0]
            if kind not in ("result-sort", "congruence", "telescope", "collection"):
                continue
            head = r[1]
            if kind == "congruence":
                _, _, index, ty, *option = r
                body = None
                if option:
                    (role, bound), = option
                    exact("binding marker", "body", role)
                    body = simple(bound)
                if int(index) in self.ports[head]:
                    raise ValueError(f"repeated field {head}.{index}")
                self.ports[head][int(index)] = (simple(ty), body)
            elif kind == "collection":
                if head in self.carriers:
                    raise ValueError(f"repeated collection declaration {head}")
                self.carriers[head] = carrier(r)
            else:
                if head in self.items:
                    raise ValueError(f"repeated operator declaration {head}")
                self.items[head] = r
        if not (set(self.ports) | set(self.carriers)) <= self.items.keys():
            raise ValueError("a port or collection has no declared result")

    def operator(self, head, result, fields, congruence, collection=None, *, use=None):
        row = self.items[head]
        kind, _, data = row
        if use is not None:
            exact(f"declaration of {head}", use, kind)
        if kind == "telescope":
            columns, out, _ = telescope(data)
            exact(f"fields at {head}", fields, tuple((x, simple(t)) for x, t in columns))
        else:
            out = data
            if collection is None and len(fields) != len(congruence):
                raise ValueError(f"missing field sorts at {head}")
        exact(f"result at {head}", result, simple(out))
        exact(f"congruence at {head}", congruence, self.ports.get(head, {}))
        actual = self.carriers.get(head)
        exact(f"collection at {head}", (result, collection) if collection else None, actual)


def ordinary(header, rows):
    inventory = Inventory(rows)
    constructors = header["constructors"]
    expected = [key(c[1]) for c in constructors]
    exact("operator order", expected, list(inventory.items))
    for j, (i, name, result, form, inputs, collection) in enumerate(constructors):
        exact(f"ordinal of {name}", j, i)
        fields = tuple((f[0], f[3]) for f in inputs)
        positions = {}
        for k, (_, role, _, ty, active) in enumerate(inputs):
            if not active:
                continue
            domain = None
            if role in ("binder", "multiple"):
                if not isinstance(ty, tuple) or ty[0] != "arrow":
                    raise ValueError(f"missing binder domain at {name}.{k}")
                domain = ty[1]
            else:
                exact("field role", "argument", role)
            positions[k] = (ty, domain)
        use = "result-sort" if form == "collection" else form
        inventory.operator(key(name), result, fields, positions, collection, use=use)


def judgments(header, rows):
    expected = []
    for i, (index, *mode) in enumerate(header["judgments"]):
        exact("judgment position", i, index)
        expected.append(tuple(mode))
    exact("judgment modes", expected, list(modes(rows)))
    exact("local hypotheses", header["families"], tuple(classes(rows)))


def argument(field):
    _, binders, ty = field
    for _, domain in binders:
        ty = "arrow", domain, ty
    return ty


def fresh(x, taken):
    while x in taken:
        x += "_"
    taken.add(x)
    return x


BUILTIN_SORTS = (("Arrow", 2), ("Multi", 1), ("HashBag", 1), ("HashSet", 1), ("Vec", 1))


class IndexedCodes:
    """Compare the two roles of a family independently.

    A type former such as F(i) has both a term declaration and a code
    for use in sort positions. The code has the same index telescope,
    and its name is fresh for all operations in the selected signature.
    """

    def __init__(self, header):
        self.params = dict(header["operationParameters"])
        self.indexed = set(header["indexedFamilies"])
        self.sorts = dict(header["sortParameters"])
        self.profiles = header["profiles"]
        self.operations = {name for role, name, *_ in self.profiles
                           if role == "operation" or name in self.indexed}
        taken = self.operations | self.sorts.keys()
        self.kind = fresh("Sort", taken)
        self.codes = {name: fresh(name, taken) if name in self.operations else name
                      for name in self.sorts}

    def sort(self, ty):
        if isinstance(ty, str):
            return self.codes.get(ty, ty)
        head, *args = ty
        if head in ("arrow", "pi"):
            return head, *map(self.sort, args)
        if head in self.indexed:
            # Arguments at these positions are terms, even if a constructor
            # happens to have the same spelling as a sort.
            return self.codes[head], *map(self.term, args)
        return self.codes.get(head, head), *map(self.sort_term, args)

    def sort_term(self, node):
        if not isinstance(node, tuple) or node[0] != "op":
            return node
        _, head, *args = node
        visit = self.term if head in self.indexed else self.sort_term
        return "op", self.codes.get(head, head), *map(visit, args)

    def term(self, node):
        if not isinstance(node, tuple):
            return node
        if node[0] == "op":
            _, name, *args = node
            n = len(self.params.get(name, ()))
            return "op", name, *map(self.sort_term, args[:n]), *map(self.term, args[n:])
        return tuple(map(self.term, node))

    def endpoints(self, row):
        left, right, x, y, tests = row
        return self.sort(left), self.sort(right), self.term(x), self.term(y), tuple(
            (kind, tuple(map(self.sort, scope)), self.sort(a), self.sort(b), self.term(u), self.term(v))
            for kind, scope, a, b, u, v in tests)

    def layout(self, rows):
        families = {p[1]: p for p in self.profiles if p[0] == "family"}
        actual = Inventory(rows)
        expected = []
        for name, params in self.sorts.items():
            code = self.codes[name]
            if name in self.indexed:
                _, _, fields, _, locals_ = families[name]
                fields = tuple((x, self.sort(t)) for x, t in fields)
                exact(f"indexed code {code}", "telescope", actual.items[key(code)][0])
            else:
                fields = tuple((x, self.kind) for x in params)
                locals_ = ((),) * len(fields)
                exact(f"sort code {code}", "result-sort", actual.items[key(code)][0])
                if name in families:
                    exact(f"parameters of {name}", tuple((x, "Type") for x in params), families[name][2])
            expected.append(("family", code, fields, self.kind, locals_))
        for name, count in BUILTIN_SORTS:
            exact(f"builtin code {name}", "result-sort", actual.items[name][0])
            expected.append(("family", name, (("", self.kind),) * count, self.kind, ((),) * count))
        for role, name, fields, result, locals_ in self.profiles:
            if name not in self.operations:
                continue
            params = self.params.get(name, ())
            taken = {x for x, _ in fields[len(params):]}
            formals = tuple((fresh(x, taken), "Type") for x in params)
            exact(f"sort parameters of {name}", formals, fields[:len(params)])
            columns = tuple((x, self.kind if i < len(params) else self.sort(t))
                            for i, (x, t) in enumerate(fields))
            expected.append((role, name, columns, self.sort(result), locals_))
        return expected


def parametric(header, rows, clauses):
    inventory = Inventory(rows)
    names = {x[0] for x in header["operators"]}
    taken = names | {x[0] for x in header["sorts"]}
    kind = fresh("Sort", taken)
    codes = {}
    reserved = []
    if any(params for _, params, _ in header["sorts"]) or any(r[1] for r in header["operators"]):
        for name, params, _ in header["sorts"]:
            code = fresh(name, taken) if name in names else name
            codes[name] = code
            reserved.append((key(code), len(params)))
        reserved.extend(BUILTIN_SORTS)
    expected = [x for x, _ in reserved] + [key(op[0]) for op in header["operators"]]
    exact("operator order", expected, list(inventory.items))
    for head, count in reserved:
        fields = (("", kind),) * count
        inventory.operator(head, kind, fields, {k: (kind, None) for k in range(count)}, use="result-sort")

    # The source of a rule can still license a collection constructor
    # after another operation of that sort has entered the signature.
    retained = set(header["retained"])
    carriers = {name: (t[0], result) for name, params, args, result in header["operators"]
                if not params and isinstance(result, str) and len(args) == 1
                for _, binders, t in args if not binders and isinstance(t, tuple)
                and t[0] in ("HashSet", "HashBag", "Vec")}
    counts = Counter(carriers.values())
    for name, params, operands, result in header["operators"]:
        head = key(name)
        seen = {x for x, _, _ in operands}
        names = {x: fresh(x, seen) for x in params}

        def code(ty):
            if isinstance(ty, tuple):
                op, *xs = ty
                return codes.get(op, op), *map(code, xs)
            if ty.startswith("$"):
                return "$" + names[ty[1:]]
            return codes.get(ty, ty)

        sorts = tuple((x, kind) for x in names.values())
        values = tuple((f[0], code(argument(f))) for f in operands)
        positions = {}
        collection = None
        use = "telescope" if params or isinstance(result, tuple) else "result-sort"
        if name in carriers and (counts[carriers[name]] == 1 or name in retained):
            (field,) = values
            collection = (carriers[name][0], field[1], False, None)
        elif use == "result-sort":
            for j, (field, (_, ty)) in enumerate(zip(operands, values, strict=True)):
                positions[j] = (ty, ty[1] if field[1] else None)
        inventory.operator(head, code(result), sorts + values, positions, collection, use=use)

    source_modes = []
    for name, params, obs, ins, outs, external in header["judgments"]:
        if external:
            continue
        inputs = (kind,) * len(params) + tuple(map(argument, ins))
        source_modes.append((name, obs, inputs, tuple(map(argument, outs))))
    exact("judgment modes", source_modes, list(modes(rows)))
    for c in clauses:
        if header["rules"][c.index][0] != c.name:
            raise ValueError(f"wrong declaration at {c.index}")
    exact("parametric rule positions", set(range(len(header["rules"]))), {c.index for c in clauses})
