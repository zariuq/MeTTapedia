"""Dedukti's files as questions to the kernel that DeduktiComputation.module gives.

Declaration by declaration, each question with what the file has said before it.  A constant is told once its type has a
sort, a definition once its value has the type, and a rewrite rule once the kernel has answered that it keeps types.  A
rule is told as an inference: its premises compute the arguments until they fit, and compare what has to be the same."""

import re
import sys
from pathlib import Path

from page_programs import ask, show

sys.setrecursionlimit(100000)


class Refused(Exception):
    pass


class NotRead(Exception):
    pass


LETTER = r"[A-Za-z0-9_!?'+*~&^@=$%/<>|\\-]"
SPACE = re.compile(r'[ \t\r\n]+')
SIGN = re.compile(r'-->|->|=>|:=|==|[.,:()\[\]{}]')
NAME = re.compile(rf'(?:[A-Za-z0-9_]+\.)?{LETTER}+')
QUOTED = re.compile(rf'(?:([A-Za-z0-9_]+)\.)?\{{\|(.*?)\|\}}(?:\.({LETTER}+|\{{\|.*?\|\}}))?')
COMMAND = re.compile(r'#(?:NAME|REQUIRE|EVAL|INFER|CHECKNOT|CHECK|ASSERTNOT|ASSERT|PRINT|GDT)')
PRAGMA = re.compile(r'#.*?\.(?=\s|\Z)', re.DOTALL)
STRING = re.compile(r'"(?:[^"\\]|\\.)*"', re.DOTALL)
DECLARES = ('private', 'injective', 'def', 'thm', 'defac', 'defacu')
KEYWORDS = ('Type', 'require', 'assert', *DECLARES)


def tokens(text):
    """Signs, commands and texts are strings, a name is ('n', name). The longest beginning of what is left is read, and
    a sign goes before a name of the same length."""
    out, i = [], 0
    while i < len(text):
        if found := SPACE.match(text, i):
            i = found.end()
        elif text.startswith('(;', i):
            depth, i = 1, i + 2
            while depth:
                end = re.compile(r'\(;|;\)').search(text, i)
                if end is None:
                    raise Refused('a comment without an end')
                depth, i = (depth + (1 if end[0] == '(;' else -1), end.end())
        elif found := QUOTED.match(text, i):
            module, name, inner = found.groups()
            if inner is None:
                out.append(('n', (module + '.' if module else '') + '{|' + name + '|}'))
            elif module is None:
                out.append(('n', f'{name}.{inner}'))
            else:
                raise Refused('a module inside a module')
            i = found.end()
        else:
            sign, name = SIGN.match(text, i), NAME.match(text, i)
            if name and not (sign and sign.end() >= name.end()):
                out.append(('n', name[0]))
                i = name.end()
                continue
            if text[i] == '#':
                found = COMMAND.match(text, i)
                if found is None:
                    found = PRAGMA.match(text, i)
                    if found is None:
                        raise Refused('a command without an end')
                    i = found.end()
                    continue
            else:
                found = sign or STRING.match(text, i)
            if found is None:
                raise Refused(f'unexpected {text[i]!r}')
            out.append(found[0])
            i = found.end()
    return out


class Reader:
    """Terms: ('v', name) ('app', f, a) ('lam', x, A or None, t) ('pi', x or None, A, B) ('type',)"""

    def __init__(self, text):
        self.t, self.i = tokens(text), 0

    def look(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def take(self, want=None):
        x = self.look()
        if x is None or (want is not None and x != want):
            raise Refused(f'expected {want}, found {x}')
        self.i += 1
        return x

    def name(self):
        x = self.take()
        if not isinstance(x, tuple):
            raise Refused(f'a name expected, found {x}')
        if x[1] in KEYWORDS:
            raise Refused(f'{x[1]} is not a name')
        return x[1]

    def simple(self):
        x = self.look()
        if x == '(':
            self.take()
            t = self.term()
            self.take(')')
            return t
        if isinstance(x, tuple):
            self.take()
            if x[1] in KEYWORDS and x[1] != 'Type':
                raise Refused(f'{x[1]} is not a term')
            return ('type',) if x[1] == 'Type' else ('v', x[1])
        return None

    def applied(self):
        f = self.simple()
        if f is None:
            raise Refused(f'a term expected, found {self.look()}')
        while True:
            a = self.simple()
            if a is None:
                return f
            f = ('app', f, a)

    def term(self):
        if isinstance(self.look(), tuple) and self.look(1) == '=>':
            x = self.name()
            self.take()
            return ('lam', x, None, self.term())
        if isinstance(self.look(), tuple) and self.look(1) == ':':
            x = self.name()
            self.take()
            A = self.applied()
            s = self.take()
            if s == '->':
                return ('pi', x, A, self.term())
            if s == '=>':
                return ('lam', x, A, self.term())
            raise Refused(f'-> or => expected, found {s}')
        if self.look() == '(' and isinstance(self.look(1), tuple) and (self.look(2) == ':'):
            save = self.i
            self.take()
            x = self.name()
            self.take()
            A = self.applied()
            if self.look() == ')' and self.look(1) == '->':
                self.take()
                self.take()
                return ('pi', x, A, self.term())
            if self.look() == ':=':
                self.take()
                v = self.applied()
                self.take(')')
                self.take('=>')
                return ('app', ('lam', x, A, self.term()), v)
            self.i = save
        t = self.applied()
        if self.look() == '->':
            self.take()
            return ('pi', None, t, self.term())
        return t

    def pattern(self):
        if isinstance(self.look(), tuple) and self.look(1) == '=>':
            x = self.name()
            self.take()
            return ('lam', x, None, self.pattern())
        f = self.part()
        while self.look() == '(' or self.look() == '{' or isinstance(self.look(), tuple):
            f = ('app', f, self.part())
        return f

    def part(self):
        x = self.look()
        if x == '(':
            self.take()
            p = self.pattern()
            self.take(')')
            return p
        if x == '{':
            self.take()
            t = self.term()
            self.take('}')
            return ('guard', t)
        return ('v', self.name())

    def options(self):
        """how a command computes: [SNF], [WHNF], [CBN], [CBV], [CBSV] and a number of steps, each kind once"""
        kinds, sign = [], self.take()
        while sign != ']':
            x = self.name()
            kinds.append('form' if x in ('SNF', 'WHNF') else 'order' if x in ('CBN', 'CBV', 'CBSV') else 'steps')
            sign = self.take()
            if kinds[-1] == 'steps' and not x.isdecimal() or len(set(kinds)) < len(kinds) or sign not in (',', ']'):
                raise Refused('the options of a command')

    def parameters(self):
        out = []
        while self.look() == '(':
            self.take()
            x = self.name()
            self.take(':')
            A = self.term()
            self.take(')')
            out.append((x, A))
        return out

    def file(self):
        """The declarations of the file: ('const', name, A), ('def', name, A or None, t), ('thm', name, A or None, t),
        ('rules', [(ctx, l, r)]) and ('command', ...)"""
        while self.look() is not None:
            x = self.look()
            if isinstance(x, tuple) and x[1] in DECLARES:
                words = []
                while isinstance(self.look(), tuple) and self.look()[1] in DECLARES:
                    words.append(self.take()[1])
                if words[-1] in ('defac', 'defacu'):
                    raise NotRead('associative and commutative symbols')
            elif isinstance(x, tuple):
                words = []
            elif x in ('[', '{'):
                rules = []
                while self.look() in ('[', '{'):
                    if self.look() == '{':
                        self.take()
                        self.name()
                        self.take('}')
                    self.take('[')
                    ctx = []
                    while self.look() != ']':
                        v = self.name()
                        A = None
                        if self.look() == ':':
                            self.take()
                            A = self.term()
                        ctx.append((v, A))
                        if self.look() == ',':
                            self.take()
                    self.take(']')
                    l = self.pattern()
                    self.take('-->')
                    rules.append((ctx, l, self.term()))
                self.take('.')
                yield ('rules', rules)
                continue
            elif isinstance(x, str) and x.startswith('#'):
                self.take()
                args = []
                if x in ('#REQUIRE', '#NAME'):
                    args = [self.name()]
                elif x in ('#CHECK', '#CHECKNOT', '#ASSERT', '#ASSERTNOT'):
                    save = self.i
                    a = self.applied()
                    s = self.take()
                    if s not in (':', '=='):
                        self.i = save
                        a = self.term()
                        s = self.take()
                    if s not in (':', '=='):
                        raise Refused(f': or == expected, found {s}')
                    args = [a, s, self.term()]
                elif x == '#INFER' or x == '#EVAL':
                    if self.look() == '[':
                        self.options()
                    args = [self.term()]
                else:
                    while self.look() != '.':
                        args.append(self.take())
                self.take('.')
                yield ('command', x, *args)
                continue
            else:
                raise Refused(f'a declaration expected, found {x}')
            name = self.name()
            ps = self.parameters()
            A = None
            if self.look() == ':':
                self.take()
                A = self.term()
            if self.look() == ':=':
                if not words or words[-1] not in ('def', 'thm'):
                    raise Refused(':= after a constant')
                self.take()
                t = self.term()
                for x, B in reversed(ps):
                    t = ('lam', x, B, t)
                    A = A and ('pi', x, B, A)
                self.take('.')
                yield ('thm' if words[-1] == 'thm' else 'def', name, A, t)
            else:
                if A is None:
                    raise Refused('a constant without a type')
                for x, B in reversed(ps):
                    A = ('pi', x, B, A)
                self.take('.')
                yield ('const', name, A, words)


class Limit(Exception):
    pass


def spine(t, head='"App"'):
    args = []
    while isinstance(t, list) and t[0] == head:
        args.append(t[2])
        t = t[1]
    return (t, args[::-1])


def apply(f, args):
    return ['@apply', f, *args] if args else f


def app(f, args):
    for a in args:
        f = ['"App"', f, a]
    return f


def lam(D, x, t):
    return ['"Lam"', D, [x + '.', t]]


def rename(t, names):
    return names.get(t, t) if isinstance(t, str) else [rename(x, names) for x in t]


class Writer:
    """Terms of a file in the form of the calculus. A function without the type of its argument is a `Fun`. The scope
    gives every constant its full name."""

    def __init__(self, scope):
        self.scope, self.n = scope, 0

    def new(self, letter):
        self.n += 1
        return f'{letter}{self.n}'

    def term(self, t, env):
        k = t[0]
        if k == 'type':
            return ['"Sort"', ['"Type"']]
        if k == 'v':
            if t[1] in env:
                return env[t[1]]
            if t[1] not in self.scope:
                raise Refused(f'unknown name {t[1]}')
            return [f'"{self.scope[t[1]]}"']
        if k == 'app':
            f, args = t, []
            while f[0] == 'app':
                args.append(f[2])
                f = f[1]
            out = self.term(f, env)
            for a in reversed(args):
                out = ['"App"', out, self.term(a, env)]
            return out
        x = self.new('x')
        body = [x + '.', self.term(t[3], {**env, t[1]: x} if t[1] else env)]
        if t[2] is None:
            return ['"Fun"', body]
        return ['"Lam"' if k == 'lam' else '"Pi"', self.term(t[2], env), body]

    def rule(self, ctx, l, r):
        """the rule as the question asks it"""
        used, jokers, guards = [], [], []
        variables = {x for x, _ in ctx}

        def pattern(p, env):
            if p[0] == 'guard':
                z = self.new('z')
                guards.append((z, p[1]))
                return z
            if p[0] == 'lam':
                x = self.new('x')
                return ['"Fun"', [x + '.', pattern(p[3], {**env, p[1]: x})]]
            args, f = [], p
            while f[0] == 'app':
                args.append(f[2])
                f = f[1]
            args.reverse()
            if f[0] != 'v':
                raise Refused('a pattern begins with something else than a name')
            if f[1] in env and f[1] != '_':
                out = env[f[1]]
            elif f[1] == '_':
                out = self.new('j')
                jokers.append(out)
            elif f[1] in variables:
                out = names[f[1]]
                used.append(f[1])
            else:
                out = self.term(f, {})
            for a in args:
                out = ['"App"', out, pattern(a, env)]
            return out
        names = {x: self.new('v') for x, _ in ctx}
        f = l
        while f[0] == 'app':
            f = f[1]
        if f[0] != 'v' or f[1] in variables or f[1] == '_':
            raise Refused('a rule for something else than a constant')
        left = pattern(l, {})
        kept = [(x, A) for x, A in ctx if x in used]
        if len(kept) != len(ctx) and guards:
            raise Refused('a variable of the rule does not stand on its left side')
        out = ['"Arrow"', left, self.term(r, {x: names[x] for x, _ in kept})]
        for z, t in reversed(guards):
            out = ['"Guarded"', self.term(t, {x: names[x] for x, _ in kept}), [z + '.', out]]
        for j in reversed(jokers):
            out = ['"Variable"', [j + '.', out]]
        for i in reversed(range(len(kept))):
            x, A = kept[i]
            if A is None:
                out = ['"Variable"', [names[x] + '.', out]]
            else:
                out = ['"Annotated"', self.term(A, {y: names[y] for y, _ in kept[:i]}), [names[x] + '.', out]]
        return out


def told(label, rule):
    """a rule that keeps types, with all its parts, as an inference of `fires`"""
    variables, guards, count = [], {}, [0]
    while rule[0] != '"Arrow"':
        if rule[0] == '"Guarded"':
            guards[rule[2][0][:-1]] = rule[1]
            rule = rule[2][1]
        else:
            variables.append(rule[1][0][:-1])
            rule = rule[1][1]
    left, right = rule[1], rule[2]
    sorts, premises, conditions, unknowns = [], [], [], {}

    def fresh(arity):
        count[0] += 1
        u = f'$u{count[0]}'
        sorts.append((u, arity))
        return u

    def closed(env, t):
        """t as a function of the names that are bound around it; env: (name, its type as a function of those before)"""
        for i in reversed(range(len(env))):
            t = lam(env[i][1]([x for x, _ in env[:i]]), env[i][0], t)
        return t

    def computed(e, form, env):
        depth = ['"Here"']
        for _ in env:
            depth = ['"Below"', depth]
        return ['inside', depth, closed(env, e), closed(env, form)] if env else ['head', e, form]

    def independent(u, args, names):
        """a place below names that is u applied to some of them; it is computed until the others are gone from it"""
        place = whole = fresh(len(names))
        around = names
        for y in [x for x in names if x not in args]:
            rest = [x for x in around if x != y]
            last = set(rest) == set(args)
            result, given = (u, args) if last else (fresh(len(rest)), rest)
            premise = ['without', [y + '.', apply(place, [x if x == y else '$' + x for x in around])],
                       apply(result, ['$' + x for x in given])]
            for x in reversed(rest):
                premise = ['fresh', ['$' + x, '"Expr"'], premise]
            premises.append(premise)
            place, around = result, rest
        return apply(whole, names)

    def hole(p, env):
        """what stands at the place of the pattern p in the form around it"""
        names = [x for x, _ in env]
        f, args = spine(p)
        if isinstance(f, str) and f in guards:
            u = fresh(0)
            conditions.append(['same', u, ('value', guards[f])])
            return u
        if isinstance(f, str) and f in variables:
            if any(not isinstance(a, str) or a not in names for a in args) or len(set(args)) < len(args):
                raise Refused('a variable of a pattern is applied to something else than different bound variables')
            u = fresh(len(args))
            types = [env[names.index(a)][1] for a in args]
            if f not in unknowns:
                unknowns[f] = (u, types, names, args)
            else:
                old, others, _, _ = unknowns[f]
                if len(others) != len(args):
                    raise Refused('a variable of a pattern with different numbers of arguments')
                those = [f'$x{i}' for i in range(len(args))]
                condition = ['same', apply(u, those), apply(old, those)]
                for x in reversed(those):
                    condition = ['fresh', [x, '"Expr"'], condition]
                conditions.append(condition)
            return independent(u, args, names) if len(args) < len(names) else apply(u, args)
        e = apply(fresh(len(env)), names)
        at = len(premises)
        premises.append(None)
        premises[at] = computed(e, form(p, env), env)
        return e

    def form(p, env):
        if p[0] == '"Lam"':
            x, q = p[2][0][:-1], p[2][1]
            D = fresh(len(env))
            D_ = lambda given, D=D, n=len(env): apply(D, given[:n])
            return lam(D_([y for y, _ in env]), x, hole(q, env + [(x, D_)]))
        f, args = spine(p)
        return app(f, [hole(a, env) for a in args])

    def value(t):
        """a term of the file, where the variables of the rule are what the pattern has found for them"""
        if isinstance(t, str):
            if t not in unknowns:
                if t in variables or t in guards:
                    raise Refused('a variable of the rule does not stand on its left side')
                return t
            return used(t, [])
        if t and t[0] == '"App"':
            f, args = spine(t)
            if isinstance(f, str) and f in unknowns:
                return used(f, [value(a) for a in args])
        if t and isinstance(t[0], str):
            return [t[0], *map(value, t[1:])]
        return [value(x) for x in t]

    def used(name, args):
        u, types, _, _ = unknowns[name]
        n = len(types)
        given, more = args[:n], args[n:]
        ys = []
        while len(given) + len(ys) < n:
            count[0] += 1
            ys.append(f'y{count[0]}')
        out = apply(u, given + ys)
        for i in reversed(range(len(ys))):
            out = lam(types[len(given) + i]((given + ys[:i])[:]), ys[i], out)
        return app(out, more)
    f, args = spine(left)
    lhs = app(f, [hole(a, []) for a in args])
    rhs = value(right)
    last = [[c[0], *(value(x[1]) if isinstance(x, tuple) else x for x in c[1:])] for c in conditions]
    sort = lambda n: '"Expr"' if n == 0 else f'(Arrow "Expr" {sort(n - 1)})'
    given = [f"({' '.join(f'({u} {sort(n)})' for u, n in sorts)})"] if sorts else []
    parts = [*given, *map(show, premises + last), '---', f'(fires {show(lhs)} {show(rhs)})']
    return f"""(infer "{label}" {' '.join(parts)})"""


class Session:
    """a file with what it requires: the constants, what is told, and the questions one after another"""

    def __init__(self):
        self.constants, self.facts, self.loaded = [], [], {}

    def ask(self, kind, label, query, want='answered', must=True):
        verdict, outputs = (yield (kind, label, query))
        if must and (verdict == 'answered') != (want == 'answered'):
            ended = verdict in ('answered', 'refused', 'undecided')
            raise (Refused if ended else Limit)(f'{kind} {label}: {verdict}')
        return outputs

    def tell(self, label, *atoms):
        for i, a in enumerate(atoms):
            self.facts.append(f'''(infer "{label}{('-' + str(i) if i else '')}" --- {show(a)})''')

    def read(self, path, module):
        scope = {}
        own = self.loaded.setdefault(module, set())
        for i, d in enumerate(Reader(Path(path).read_text(encoding='utf-8', errors='replace')).file()):
            for m, names in self.loaded.items():
                scope.update({f'{m}.{x}': f'{m}.{x}' for x in names})
            w = Writer({**scope, **{x: f'{module}.{x}' for x in own}})
            label = f'{module}-{i}'
            if d[0] == 'command':
                if d[1] == '#REQUIRE':
                    folder = Path(path).parent
                    places = (folder / f'{d[2]}.dk', folder.parent / 'LIB' / f'{d[2]}.dk')
                    f = next((p for p in places if p.exists()), None)
                    if f is None:
                        raise Refused(f'no file {d[2]}')
                    if d[2] not in self.loaded:
                        yield from self.read(f, d[2])
                elif d[1] in ('#CHECK', '#ASSERT', '#CHECKNOT', '#ASSERTNOT'):
                    a, b = w.term(d[2], {}), w.term(d[4], {})
                    must = d[1].startswith('#ASSERT')
                    want = 'refused' if d[1].endswith('NOT') else 'answered'
                    if d[3] == ':':
                        C = yield from self.ask('sort of', label, ['sorted', b])
                        yield from self.ask(d[1], label, ['checks', a, C[0]], want, must)
                    else:
                        a_ = yield from self.ask('type of left', label, ['type', a])
                        b_ = yield from self.ask('type of right', label, ['type', b])
                        yield from self.ask(d[1], label, ['same', a_[0], b_[0]], want, must)
                elif d[1] in ('#INFER', '#EVAL'):
                    yield from self.ask(d[1], label, ['type', w.term(d[2], {})])
                continue
            if d[0] == 'rules':
                checked = []
                for j, (ctx, l, r) in enumerate(d[1]):
                    question = ['keeps', w.rule(ctx, l, r), ['"Nothing"'], ['"Nothing"']]
                    out = yield from self.ask('rule', f'{label}-{j}', question)
                    checked.append(told(f'{label}-{j}', out[0]))
                self.facts.extend(checked)
                continue
            name = d[1]
            full = f'{module}.{name}'
            c = [f'"{full}"']
            if name in own:
                raise Refused(f'{name} is declared twice')
            if d[0] == 'const':
                C = yield from self.ask('constant', full, ['sorted', w.term(d[2], {})])
                words = d[3]
                self.tell(full + '-type', ['declared', c, C[0]])
                if 'def' not in words:
                    self.tell(full + '-injective', ['injective', c])
                if 'def' in words or 'injective' in words:
                    self.tell(full + '-definable', ['definable', c])
            else:
                t = w.term(d[3], {})
                if d[2] is None:
                    u, T = yield from self.ask('type of value', full, ['type', t])
                    T, _ = yield from self.ask('sort of type', full, ['sorted', T])
                else:
                    T, _ = yield from self.ask('sort of type', full, ['sorted', w.term(d[2], {})])
                    u, = yield from self.ask('value', full, ['checks', t, T])
                self.tell(full + '-type', ['declared', c, T])
                if d[0] == 'thm':
                    self.tell(full + '-injective', ['injective', c])
                else:
                    self.tell(full + '-definable', ['definable', c])
                    self.tell(full + '-value', ['fires', c, u])
            own.add(name)
            self.constants.append(full)

    def program(self, page, query, budget):
        sorts = ''.join(f'(result-sort "{c}" "Expr")\n' for c in self.constants)
        page = page.replace('(object-signature)\n', sorts + '(object-signature)\n', 1)
        question = ' '.join(map(show, query))
        return page + '\n'.join([*self.facts, f'(budget {budget})', f'(query {question})', ''])


def check(binary, page, path, directory, budget=1000000, seconds=30):
    """(verdict, reason, questions) for a file and what it requires"""
    s, out, k, module = Session(), [], 0, Path(path).stem
    questions, answer = s.read(path, module), None
    try:
        while True:
            try:
                kind, label, query = questions.send(answer)
            except StopIteration:
                return ('accepted', '', out)
            k += 1
            file = directory / f"{re.sub('[^A-Za-z0-9_]', '_', module)}-{k}.tcalc"
            verdict, outputs = ask(binary, s.program(page, query, budget), file, seconds)
            out.append((label, kind, verdict))
            answer = (verdict, outputs)
    except Refused as e:
        return ('refused', str(e), out)
    except Limit as e:
        return ('limit', str(e), out)
    except NotRead as e:
        return ('not read', str(e), out)
