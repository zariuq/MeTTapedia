"""Write proofs for the theories WithStructures of LeanInductive.module and Quotients of LeanQuotients.module.

`Library` reads declarations in the notation of these pages, with the expressions as Lean writes them:

  List.{u} nil cons : Inductive (u+1) Large Recursive.
    Parameter (Type u) ^A.  Former (Type u) ^List.  Where.
      Constructor List.  Constructor (A -> List -> List).  Complete.  Done

  single.{u} (A : Type u) (a : A) : List.{u} A := List.cons.{u} A a (List.nil.{u} A)

The names after a declaration of inductive types are those of its constructors; several types are separated by
commas.  List.rec.{m, u} is the recursor into Sort m, and List.rec.{u} the one into Prop; Tree.rec_1 is the
recursor of the first nested type.  Pair.1 is the first projection.  It also reads claims: the type of a constant,
and equations between functions.

  List.rec.{m, u} : (A : Type u) -> (C : List.{u} A -> Sort m) -> ...

  first.{u} (A : Type u) (a b : A) : Pair.1 (Pair.mk.{u, u} A A a b) = a : A

`article` gives the proof that declarations are admitted in turn, and the statement that it proves.

A term is a variable (a string) or a tuple of an operation of the page and its arguments.  ('^', x, body) binds x
in body.  A binder is opened at a new variable, so no substitution captures one.  Proofs are terms too.
"""

import re

import lean_level_proofs as levels
from lean_level_proofs import imax, larger, par, succ, zero


class Fails(Exception):
    """A condition of the inference `where` does not hold, or no inference applies there."""

    def __init__(self, where, why=''):
        super().__init__(f'{where}: {why}')
        self.where = where


def new(name):
    return f'{name.split("_")[0]}_{next(levels.fresh)}'


def bind(name, body):
    x = new(name)
    return ('^', x, body(x))


def each(name, parts):
    """Bind one new variable in every part."""
    x = new(name)
    return [('^', x, part) for part in parts(x)]


def subst(t, x, v):
    if isinstance(t, str):
        return v if t == x else t
    if t[0] == 'par':
        return v if t[1] == x else t
    if t[0] == 'text' or t[0] == '^' and t[1] == x:
        return t
    return (t[0], *(subst(part, x, v) for part in t[1:]))


def at(function, v):
    """The body of a binder at a value."""
    return subst(function[2], function[1], v)


def free(t):
    if isinstance(t, str):
        return {t}
    if t[0] == 'par':
        return {t[1]}
    if t[0] == '^':
        return free(t[2]) - {t[1]}
    return set().union(*map(free, t[1:]))


def same(s, t, names={}):
    """Are the terms equal up to the names of bound variables?"""
    if isinstance(s, str) or isinstance(t, str):
        return isinstance(s, str) and isinstance(t, str) and names.get(s, s) == t
    if s[0] != t[0] or len(s) != len(t):
        return False
    if s[0] == '^':
        return same(s[2], t[2], {**names, s[1]: t[1]})
    return all(same(p, q, names) for p, q in zip(s[1:], t[1:]))


def text(t):
    out = []

    def write(t):
        if isinstance(t, str):
            out.append(t)
        elif t[0] == 'text':
            out.append(t[1])
        elif t[0] in ('par', *levels.NAMES):
            out.append(levels.text(t))
        elif t[0] == '^':
            out.append(f'({t[1]}. ')
            write(t[2])
            out.append(')')
        else:
            out.append(f'("{t[0]}"')
            for part in t[1:]:
                out.append(' ')
                write(part)
            out.append(')')
    write(t)
    return ''.join(out)


def sort(l): return ('lean:sort', l)
def pi(A, B): return ('lean:pi', A, B)
def lam(A, b): return ('lean:lam', A, b)
def arrow(A, B): return pi(A, ('^', new('x'), B))


def app(f, *arguments):
    for a in arguments:
        f = ('lean:app', f, a)
    return f


def spine(t):
    """A function and all its arguments."""
    arguments = []
    while t[0] == 'lean:app':
        arguments.append(t[2])
        t = t[1]
    return t, arguments[::-1]


def place(n): return ('Next', place(n - 1)) if n else ('First',)
def following(k): return ('Next', k)


ONE, PROP, TYPE = succ(zero), sort(zero), sort(succ(zero))
FIRST, DONE, SEALED = ('First',), ('Done',), ('Sealed',)
LARGE, SMALL, UNBOUNDED = ('Large',), ('Small',), ('Unbounded',)
CONSTANT = ('^', 'd', ('Const', 'd'))


def then(f, a):
    """The function that applies the values of f to a."""
    return ('^', f[1], ('lean:app', f[2], a))


# Reading.

def paragraphs(source): return re.split(r'\n\s*\n', source.strip())


TOKEN = re.compile(r"""\s*(->|=>|:=|\.\{|\^\w+|[A-Za-z]\w*(?:\.\w+)*|\d+|[(){}:=+,]|\.|$)""")
WORDS = {'Parameter', 'Former', 'Nested', 'Where', 'Constructor', 'Complete', 'Structure', 'Repeats', 'Repeated',
         'Done'}


class Reader:
    def __init__(self, source, constants):
        self.tokens, end = [], 0
        while end < len(source):
            found = TOKEN.match(source, end)
            if not found:
                raise SyntaxError(source[end:end + 40])
            end = found.end()
            if found.group(1) not in ('', '.'):
                self.tokens.append(found.group(1))
        self.tokens.append('')
        self.place, self.constants, self.scope = 0, constants, {}

    def ahead(self, n=0): return self.tokens[min(self.place + n, len(self.tokens) - 1)]

    def take(self, *expected):
        token = self.ahead()
        if expected and token not in expected:
            raise SyntaxError(f'{token!r} where {" or ".join(expected)} should stand, before '
                              + ' '.join(self.tokens[self.place + 1:self.place + 9]))
        self.place += 1
        return token

    def under(self, name, value, read):
        """Read with a name for a variable or a level."""
        outer, self.scope = self.scope, {**self.scope, name: value}
        try:
            return read()
        finally:
            self.scope = outer

    # Levels.
    def level(self):
        if self.ahead() in ('max', 'imax'):
            kind = larger if self.take() == 'max' else imax
            return kind(self.level_atom(), self.level_atom())
        l = self.level_atom()
        while self.ahead() == '+':
            self.take()
            for _ in range(int(self.take())):
                l = succ(l)
        return l

    def level_atom(self):
        token = self.take()
        if token == '(':
            l = self.level()
            self.take(')')
            return l
        if not token.isdigit():
            return self.scope[token]
        l = zero
        for _ in range(int(token)):
            l = succ(l)
        return l

    def level_here(self):
        """Does a level stand here?"""
        token = self.ahead(self.ahead() == '(')
        return token.isdigit() or token in ('max', 'imax') or isinstance(self.scope.get(token), tuple)

    # Expressions.
    def binders(self):
        """(x y : A) (z : B) ..., as long as such groups stand here: the rest is read below them."""
        self.take('(')
        names = []
        while self.ahead() != ':':
            names.append(self.take())
        self.take(':')
        A = self.expression()
        self.take(')')
        return names, A

    def binders_here(self):
        n = 1
        while self.ahead(n)[:1].isalpha():
            n += 1
        return self.ahead() == '(' and n > 1 and self.ahead(n) == ':'

    def below(self, names, wrap, read):
        """What `read` finds, below variables for the names: wrap(x, what is below x)."""
        if not names:
            return read()
        x = new(names[0])
        return wrap(x, self.under(names[0], x, lambda: self.below(names[1:], wrap, read)))

    def expression(self):
        if self.ahead() == 'fun':
            self.take()
            return self.function()
        if self.binders_here():
            names, A = self.binders()
            self.take('->')
            return self.below(names, lambda x, B: pi(A, ('^', x, B)), self.expression)
        left = self.application()
        if self.ahead() != '->':
            return left
        self.take()
        return arrow(left, self.expression())

    def function(self):
        if self.ahead() == '=>':
            self.take()
            return self.expression()
        names, A = self.binders()
        return self.below(names, lambda x, b: lam(A, ('^', x, b)), self.function)

    def application(self):
        f = self.atom()
        if callable(f):
            f = f(self.atom())
        while self.ahead() == '(' or self.ahead()[:1].isalpha() and self.ahead() not in WORDS:
            f = app(f, self.atom())
        return f

    def atom(self):
        token = self.take()
        if token == '(':
            t = self.expression()
            self.take(')')
            return t
        if token == 'Prop':
            return PROP
        if token == 'Sort':
            return sort(self.level_atom())
        if token == 'Type':
            return sort(succ(self.level_atom())) if self.level_here() else TYPE
        if token in self.scope:
            return self.scope[token]
        return self.constant(token)

    def constant(self, name):
        given = []
        if self.ahead() == '.{':
            self.take()
            while self.ahead() != '}':
                given.append(self.level())
                if self.ahead() != '}':
                    self.take(',')
            self.take('}')
        if name not in self.constants:
            raise SyntaxError(f'{name} is not declared')
        return self.constants[name](given)

    # Texts of declarations.
    def block(self):
        word = self.take('Parameter', 'Former', 'Nested', 'Where')
        if word == 'Where':
            return (word, self.constructors())
        parts = [self.atom() for _ in range(2 if word == 'Nested' else 1)]
        name = self.take()[1:]
        x = new(name)
        return (word, *parts, ('^', x, self.under(name, x, self.block)))

    def constructors(self):
        word = self.take('Constructor', 'Complete', 'Structure', 'Repeats', 'Repeated', 'Done')
        if word == 'Done':
            return DONE
        if word == 'Structure':
            return (word, (self.take('WithEta', 'WithoutEta'),), self.constructors())
        parts = [self.atom() for _ in range({'Constructor': 1, 'Repeated': 2}.get(word, 0))]
        return (word, *parts, self.constructors())

    def elimination(self):
        word = self.take('Large', 'Small', 'Unbounded', 'WithK')
        return (word, self.elimination()) if word == 'WithK' else (word,)

    def scheme(self):
        if self.take('Inductive', 'Quotient') == 'Quotient':
            _, (_, head, _) = self.constant(self.take())
            return 'Quotient', head, self.level_atom()
        return ('Inductive', self.level_atom(), self.elimination(), (self.take('Recursive', 'NonRecursive'),),
                self.block())

    def statement(self):
        """(x : A) ... : T := v, or a = b : T, or only T; the type comes first in the result."""
        if self.binders_here():
            names, A = self.binders()
            return self.below(names, lambda x, rest: (pi(A, ('^', x, rest[0])),
                                                      *(lam(A, ('^', x, part)) for part in rest[1:])),
                              self.statement)
        self.take(':')
        first = self.expression()
        match self.take(':=', '=', ''):
            case ':=':
                return first, self.expression()
            case '=':
                second = self.expression()
                self.take(':')
                return self.expression(), first, second
        return first,

    def parameters(self):
        """The levels of a declaration, in braces"""
        names = []
        if self.ahead() == '.{':
            self.take()
            while self.ahead() != '}':
                names.append(self.take())
                self.scope[names[-1]] = par(new(names[-1]))
                if self.ahead() != '}':
                    self.take(',')
            self.take('}')
        return names


class Library:
    """Declarations in order: `items` has the variable of each declaration and its scheme."""

    def __init__(self, source):
        self.items, self.constants = [], {}
        for part in paragraphs(source):
            self.items.append(self.read(part))

    def read(self, source):
        """The variable of a declaration and its scheme; its names are known from here on.  Or None and a claim."""
        reader = Reader(source, self.constants)
        name = reader.take()
        parameters = reader.parameters()
        types = [[name]]
        while reader.ahead() not in ('(', ':'):
            token = reader.take()
            if token == ',':
                types.append([reader.take()])
            else:
                types[-1].append(token)
        if reader.ahead(1) in ('Inductive', 'Quotient'):
            reader.take(':')
            binder, part = 'ForLevels', reader.scheme()
        else:
            match reader.statement():
                case T, v:
                    binder, part = 'ForLevels', ('Says', T, ('Defined', v))
                case T, a, b:
                    binder, part = 'ForAll', ('Equal', a, b, T)
                case T, :
                    _, head = self.constants[name]([reader.scope[u] for u in parameters])
                    binder, part = 'ForAll', ('HasType', head, T)
        if reader.ahead():
            raise SyntaxError(f'{reader.ahead()} after the end of {name}')
        c = new(name)
        if binder == 'ForLevels':
            self.name(c, part, types, len(parameters))
        for u in reversed(parameters):
            part = (binder, ('^', reader.scope[u][1], part))
        return (c if binder == 'ForLevels' else None), part

    def name(self, c, scheme, types, count):
        def head(given):
            h = ('Declared', c)
            for l in given:
                h = ('AtLevel', h, l)
            return h

        if scheme[0] == 'Says':
            self.constants[types[0][0]] = lambda given: ('Const', head(given))
            return

        def recursor(k):
            def constant(given):
                m, given = (given[0], given[1:]) if len(given) > count else (zero, given)
                return ('Const', ('Recursor', ('Member', head(given), place(k)), m))
            return constant

        for k, (name, *constructors) in enumerate(types):
            def type_(given, k=k): return ('Member', head(given), place(k))
            self.constants[name] = lambda given, d=type_: ('Const', d(given))
            for i, constructor in enumerate(constructors):
                self.constants[f'{name}.{constructor}'] = (
                    lambda given, d=type_, i=i: ('Const', ('ConstructorOf', d(given), place(i))))
            self.constants[f'{name}.rec'] = recursor(k)
            for n in range(9):
                self.constants[f'{name}.{n + 1}'] = (
                    lambda given, k=k, n=n: lambda e: ('Field', c, place(k), place(n), e))
        first = types[0][0]
        for n in range(1, 9):
            self.constants[f'{first}.rec_{n}'] = recursor(len(types) + n - 1)
        if scheme[0] == 'Quotient':
            self.constants[f'{first}.lift'] = lambda given: recursor(0)([given[-1], *given[:-1]])
            self.constants[f'{first}.ind'] = lambda given: ('Const', ('Induction', ('Member', head(given), FIRST)))

    def with_needed(self, item):
        """The declarations whose names occur in this one or in this claim, those that they need, and itself"""
        wanted, found = free(item[1]), [item]
        for c, scheme in reversed(self.items):
            if c in wanted:
                found.append((c, scheme))
                wanted |= free(scheme)
        return found[::-1]


# Writing proofs.

def P(label, *parts): return ('proof:' + label, *parts)
def itself(l): return ('text', levels.itself(l))


class Proofs:
    """Proofs from what is assumed so far.

    Most methods stand for a judgment of the page: they return its proof and then what the judgment computes.  When
    a condition does not hold, they raise `Fails` with the name of the inference that needs it.  An inference in
    `misused` is applied all the same.  In this way a proof is written that is wrong in this place only."""

    def __init__(self):
        self.misused = ()
        self.comparing = False                      # a comparison never fails into a wrong proof
        self.constants = {}                         # the scheme and the proof that it was issued
        self.variables = {}                         # the type and the proof
        self.own = {}                               # the proof that a variable is among the types declared here
        self.motives, self.methods, self.new = [], [], []
        self.types = {}                             # what infer has found

    def misuse(self, where, why=''):
        if where not in self.misused:
            raise Fails(where, why)

    def level(self, l, m, where):
        """l ≈ m"""
        proof = levels.prove(l, m)
        if proof is None:
            self.misuse(where, f'{levels.text(l)} and {levels.text(m)} differ')
            return itself(l)
        return ('text', proof)

    def under(self, A, parts):
        """Bind a new element of A and its declaration in the proof, and the element in the other parts."""
        x, h = new('x'), new('h')
        self.variables[x] = A, h
        proof, *rest = parts(x)
        return [('^', x, ('^', h, proof)), *(('^', x, part) for part in rest)]

    # Constants.

    def says(self, h):
        match h:
            case ('Declared', c):
                scheme, issued = self.constants[c]
                return P('Start', issued), scheme
            case ('AtLevel', g, l):
                start, scheme = self.says(g)
                if scheme[0] != 'ForLevels':
                    raise Fails('Level', 'a level too many')
                return P('Level', start, itself(l)), at(scheme[1], l)
            case ('Induction', ('Member', g, _)):
                return self.quotient(h, *self.says(g))
        g = h[1] if h[0] == 'Member' else h[1][1]
        start, scheme = self.says(g)
        if scheme[0] == 'Quotient':
            return self.quotient(h, start, scheme)
        if scheme[0] != 'Inductive':
            raise Fails('TypeMember', 'not a declaration of types')
        _, _, E, r, B = scheme
        where = 'TypeMember' if h[0] == 'Member' else h[0].removesuffix('Of') + 'Member'
        B = self.text_for(where, B)
        if h[0] == 'Recursor':
            whole, _, _, T = self.whole(g, h[2], r, B, ('TypeOf', h[1]))
            return P(where, start, self.into(E, h[2]), whole), ('Says', T, ('Primitive',))
        member, T = self.member(g, h, CONSTANT, B)
        return P(where, start, member), ('Says', T, ('Primitive',))

    def text_for(self, where, B):
        """The text of a declaration.  If `where` is misused, it is another text: a proposition without the first
        constructor."""
        if where not in self.misused:
            return B
        _, _, (_, J, (_, (_, _, G))) = B
        return ('Former', PROP, ('^', J, ('Where', G)))

    def into(self, E, m):
        match E:
            case ('Large',):
                return P('IntoAny', itself(m))
            case ('WithK', inner):
                return P('IntoK', self.into(inner, m))
        where = 'IntoProp' if E == SMALL else 'IntoUnbounded'
        if m != zero:
            self.misuse(where, 'a recursor into a universe above Prop')
        return P(where)

    def same_head(self, g, h):
        """same(g, h)"""
        match g, h:
            case ('Declared', c), ('Declared', d) if c == d:
                return P('SameStart', self.constants[c][1])
            case ('AtLevel', a, l), ('AtLevel', b, m):
                return P('SameLevel', self.same_head(a, b), self.level(l, m, 'SameLevel'))
            case ('Member', a, k), ('Member', b, n) if k == n:
                return P('SameMember', k, self.same_head(a, b))
            case ('ConstructorOf', a, i), ('ConstructorOf', b, n) if i == n:
                return P('SameConstructor', i, self.same_head(a, b))
            case ('Recursor', a, l), ('Recursor', b, m):
                return P('SameRecursor', self.same_head(a, b), self.level(l, m, 'SameRecursor'))
            case ('Induction', a), ('Induction', b):
                return P('SameInduction', self.same_head(a, b))
        self.misuse('Constant', 'two constants')
        return self.same_head(g, g)

    # Types and equations.

    def infer(self, t):
        """t ≡ t : T, and T"""
        if t not in self.types:
            self.types[t] = self.during(False, lambda: self.type_of(t))
        return self.types[t]

    def type_of(self, t):
        match t:
            case str():
                T, h = self.variables[t]
                return P('Var', h), T
            case ('lean:sort', l):
                return P('SortEq', itself(l)), sort(succ(l))
            case ('lean:pi', A, B):
                domain, u = self.universe(A)
                target, (_, _, v) = self.under(A, lambda x: self.universe(at(B, x)))
                return P('Pi', domain, target), sort(imax(u, v))
            case ('lean:lam', A, b):
                domain, _ = self.universe(A)
                body, T = self.under(A, lambda x: self.infer(at(b, x)))
                return P('Lam', domain, body), pi(A, T)
            case ('lean:app', f, a):
                function, A, B = self.as_function(*self.infer(f))
                return P('App', function, self.check(a, A)), at(B, a)
            case ('Const', h):
                start, scheme = self.says(h)
                if scheme[0] != 'Says':
                    raise Fails('Constant', 'a constant without its levels')
                return P('Constant', start, self.same_head(h, h)), scheme[1]
            case ('Field', c, k, n, e):
                return self.field(c, k, n, *self.as_structure(*self.infer(e)), e)

    def as_type(self, proof, T):
        """The proof at the universe that T computes to, and its level."""
        steps, U, _ = self.head_form(T)
        if U[0] != 'lean:sort':
            self.mistype('not a type')
            return proof, zero
        return (P('Conv', steps, proof) if steps else proof), U[1]

    def as_function(self, proof, T):
        steps, F, _ = self.head_form(T)
        if F[0] != 'lean:pi':
            raise Fails('App', 'not a function')
        return (P('Conv', steps, proof) if steps else proof), F[1], F[2]

    def as_structure(self, proof, T):
        """The proof at the structure that T computes to, the structure, and structure(...) of it."""
        steps, S, _ = self.head_form(T)
        return (P('Conv', steps, proof) if steps else proof), S, self.structure(S)

    def universe(self, A):
        """A ≡ A : Sort u, and u"""
        return self.as_type(*self.infer(A))

    def mistype(self, why):
        if self.comparing:
            raise Fails('Conv', why)
        self.misuse('Conv', why)

    def convert(self, proof, T, U):
        """A proof at the type U from one at the type T"""
        if same(T, U):
            return proof
        try:
            types, _ = self.as_type(*self.equal(T, U))
        except Fails as reason:
            self.mistype(reason)
            return proof
        return P('Conv', types, proof)

    def check(self, t, T):
        """t ≡ t : T"""
        return self.during(False, lambda: self.convert(*self.infer(t), T))

    def equal(self, a, b):
        """a ≡ b : T, and T"""
        return self.during(True, lambda: self.equation(a, b))

    def during(self, comparing, write):
        outer, self.comparing = self.comparing, comparing
        try:
            return write()
        finally:
            self.comparing = outer

    def equation(self, a, b):
        if same(a, b):
            return self.infer(a)
        first, T = self.infer(a)
        for way in (self.proofs_of_a_proposition, self.congruence):
            try:
                return way(a, b, first, T)
            except Fails:
                pass
        found = self.step(b)
        if found:
            steps, c, U = found
            if same(a, c):
                return P('Symm', steps), U
            rest, V = self.equal(a, c)
            return P('Trans', rest, P('Symm', self.convert(steps, U, V))), V
        found = self.step(a)
        if found:
            steps, c, U = found
            if same(c, b):
                return steps, U
            rest, V = self.equal(c, b)
            return P('Trans', steps, self.convert(rest, V, U)), U
        return self.extensional_equation(a, b)

    def proofs_of_a_proposition(self, a, b, first, T):
        proposition, u = self.universe(T)
        at_zero = self.level(u, zero, 'ProofIrrel')
        if u != zero:
            proposition = P('Conv', P('SortEq', at_zero), proposition)
        return P('ProofIrrel', proposition, first, self.convert(*self.infer(b), T)), T

    def congruence(self, a, b, first, T):
        match a, b:
            case ('lean:sort', l), ('lean:sort', m):
                return P('SortEq', self.level(l, m, 'SortEq')), T
            case ('lean:pi', A, B), ('lean:pi', C, D):
                domain, u = self.as_type(*self.equal(A, C))
                target, (_, _, v) = self.under(A, lambda x: self.as_type(*self.equal(at(B, x), at(D, x))))
                return P('Pi', domain, target), sort(imax(u, v))
            case ('lean:lam', A, f), ('lean:lam', C, g):
                domain, _ = self.as_type(*self.equal(A, C))
                body, U = self.under(A, lambda x: self.equal(at(f, x), at(g, x)))
                return P('Lam', domain, body), pi(A, U)
            case ('lean:app', f, c), ('lean:app', g, d):
                function, A, B = self.as_function(*self.equal(f, g))
                return P('App', function, self.convert(*self.equal(c, d), A)), at(B, c)
            case ('Const', g), ('Const', h):
                start, scheme = self.says(g)
                return P('Constant', start, self.same_head(g, h)), scheme[1]
            case ('Field', c, k, n, e), ('Field', d, i, m, f) if (c, k, n) == (d, i, m):
                return self.field(c, k, n, *self.as_structure(*self.equal(e, f)), e)
        raise Fails('Conv', 'two forms')

    def extensional_equation(self, a, b):
        """A function is equal to a function expression, and an element of a structure to its constructor at the
        projections."""
        for x, y in (a, b), (b, a):
            if x[0] == 'lean:lam' and y[0] != 'lean:lam':
                function, A, B = self.as_function(*self.infer(y))
                proof, U = self.equal(x, lam(A, bind('x', lambda z: app(y, z))))
                proof = P('Trans', proof, self.convert(P('Eta', function), pi(A, B), U))
                return (proof if x is a else P('Symm', proof)), U
        steps, ends = [], []
        for x in a, b:
            f, _ = spine(x)
            if f[0] == 'Const' and f[1][0] == 'ConstructorOf':
                ends.append(x)
                continue
            c, eta, S = self.extensionality(x)
            steps.append((P('Symm', eta) if x is a else eta, S))
            ends.append(c)
        if len(steps) == 0 or len(steps) == 2 and ends[0][0] != 'Const':
            raise Fails('Extensionality', 'two elements')
        if not same(*ends):
            steps.insert(ends[0] is not a, self.equal(*ends))
        proof, V = steps[0]
        for step, U in steps[1:]:
            proof = P('Trans', proof, self.convert(step, U, V))
        return proof, V

    def head_form(self, t):
        """t ≡ s : T, s and T, where s has no step at its head.  The proof is None when s is t."""
        proof = T = None
        while found := self.step(t):
            step, t, U = found
            proof, T = (P('Trans', proof, self.convert(step, U, T)), T) if proof else (step, U)
        return proof, t, T

    def step(self, t):
        """t ≡ s : T, s and T, for a step at the head of t"""
        match t:
            case ('Const', ('Declared' | 'AtLevel', *_) as h):
                start, scheme = self.says(h)
                if scheme[0] == 'Says' and scheme[2][0] == 'Defined':
                    return P('Unfold', start), scheme[2][1], scheme[1]
            case ('lean:app', ('lean:lam', A, b), a):
                body, T = self.under(A, lambda x: self.infer(at(b, x)))
                return P('Beta', A, body, self.check(a, A)), at(b, a), at(T, a)
            case ('lean:app', f, a):
                found = self.computation(t)
                if found:
                    return found
                found = self.step(f)
                if found:
                    steps, g, F = found
                    function, A, B = self.as_function(steps, F)
                    return P('App', function, self.check(a, A)), app(g, a), at(B, a)
            case ('Field', c, k, n, e):
                element, S, found = self.as_structure(*self.infer(e))
                steps, f, T = self.head_form(e)
                if steps:
                    proof, A = self.field(c, k, n, self.convert(steps, T, S), S, found, e)
                    return proof, ('Field', c, k, n, f), A
                structure, _, b, C = found
                if spine(b)[0] == spine(e)[0]:
                    number, a = self.argument(b, e, n)
                    part, A = self.part(c, k, e, n, FIRST, C)
                    return P('FieldComputation', element, structure, number, part), a, A
        return None

    def computation(self, t):
        """The step of a recursor at a constructor"""
        f, arguments = spine(t)
        match f:
            case ('Const', ('Recursor', ('Member', g, _) as d, m)):
                pass
            case _:
                return None
        count, (_, T) = 0, self.infer(f)
        while T[0] == 'lean:pi':
            count, T = count + 1, T[2][2]
        if len(arguments) != count:
            return None
        start, scheme = self.says(g)
        steps, major, D = self.head_form(arguments[-1])
        head, given = spine(major)
        if head[0] != 'Const' or head[1][0] != 'ConstructorOf':
            if scheme[0] == 'Quotient':
                return None
            try:
                proof, major = self.constructed(major, scheme)
            except Fails:
                return None
            steps, D = (P('Trans', steps, self.convert(*proof, D)), D) if steps else proof
        if steps:
            function, A, B = self.as_function(*self.infer(t[1]))
            return P('App', function, self.convert(steps, D, A)), app(t[1], major), at(B, arguments[-1])
        if scheme[0] == 'Quotient':
            function, A, B = self.as_function(*self.infer(t[1]))
            a = given[-1]
            return (P('LiftOfClass', start, self.check(a, arguments[0]), function), app(arguments[3], a),
                    arguments[2])
        _, _, E, r, B = scheme
        _, (_, (_, origin, _), i) = head
        whole, L, R, Y = self.whole(g, m, r, B, ('RuleOf', ('ConstructorOf', d, i)))
        proof = P('Computation', start, self.into(E, m), whole)
        size, X = 0, L
        while X[0] == 'lean:lam':
            size, X = size + 1, X[2][2]
        fields = given[count_parameters(self.says(origin)[1][4]):]
        for a in arguments[:size - len(fields)] + fields:
            proof = P('App', proof, self.check(a, Y[1]))
            L, R, Y = app(L, a), app(R, a), at(Y[2], a)
        left, _, S = self.applied_steps(L, size)
        right, result, T = self.applied_steps(R, size)
        proof = P('Trans', proof, self.convert(right, T, Y))
        return P('Trans', P('Symm', self.convert(left, S, Y)), proof), result, Y

    def closed_computation(self, a, b, T):
        """The equation of a recursor as it stands in Computation, if a ≡ b : T is one"""
        body = a
        while body[0] == 'lean:lam':
            body = body[2][2]
        f, arguments = spine(body)
        match f, spine(arguments[-1])[0] if arguments else None:
            case ('Const', ('Recursor', ('Member', g, _) as d, m)), ('Const', ('ConstructorOf', _, i)):
                start, scheme = self.says(g)
                if scheme[0] == 'Inductive':
                    _, _, E, r, B = scheme
                    whole, *sides = self.whole(g, m, r, self.text_for('Computation', B),
                                               ('RuleOf', ('ConstructorOf', d, i)))
                    if all(map(same, sides, (a, b, T))):
                        return P('Computation', start, self.into(E, m), whole)
        return None

    def applied_steps(self, t, n):
        """The steps of a function expression at its first n arguments"""
        def inside(t):
            if t[1][0] == 'lean:lam':
                return self.step(t)
            steps, g, F = inside(t[1])
            function, A, B = self.as_function(steps, F)
            return P('App', function, self.check(t[2], A)), app(g, t[2]), at(B, t[2])
        if not n:
            return *self.infer(t)[:1], t, self.infer(t)[1]
        proof, t, T = inside(t)
        for _ in range(n - 1):
            step, t, U = inside(t)
            proof = P('Trans', proof, self.convert(step, U, T))
        return proof, t, T

    def constructed(self, e, scheme):
        """e ≡ c : T and T, and c, where c is a constructor: the only proof of a proposition with K, or the element
        of a structure from its projections"""
        proof, S = self.infer(e)
        if scheme[2][0] != 'WithK':
            c, eta, S = self.extensionality(e)
            return (P('Symm', eta), S), c
        _, S1, _ = self.head_form(S)
        (_, d), arguments = spine(S1)
        c = app(('Const', ('ConstructorOf', d, FIRST)), *arguments[:count_parameters(scheme[4])])
        return self.proofs_of_a_proposition(e, c, proof, S), c

    # Members of a declaration.

    def member(self, h, d, p, B):
        match B, d:
            case ('Parameter', A, C), _:
                proof, T = each('x', lambda x: self.member(h, d, then(p, x), at(C, x)))
                return P('MemberParameter', A, proof), pi(A, T)
            case _, ('Member', _, k):
                proof, T = self.former(h, k, FIRST, p, B)
                return P('MemberType', proof), T
            case _, ('ConstructorOf', (_, _, k), i):
                inside, G = self.inside(h, FIRST, p, B)
                after, H = self.after(k, G)
                nth, C = self.nth(i, H)
                return P('MemberConstructor', inside, after, nth), C

    def former(self, h, n, k, p, B):
        match B:
            case ('Former', T, C) if n == k:
                return P('FormerHere', h, k, p, T, C), T
            case ('Former', U, C):
                proof, T = self.former(h, n, following(k), p, at(C, at(p, ('Member', h, k))))
                return P('FormerAfter', U, C, proof), T
        raise Fails('FormerHere', 'no such type')

    def inside(self, h, k, p, B):
        match B:
            case ('Where', G):
                return P('InsideWhere', h, k, p, G), G
            case ('Former', T, C):
                proof, G = self.inside(h, following(k), p, at(C, at(p, ('Member', h, k))))
                return P('InsideType', T, C, proof), G
            case ('Nested', F, T, C):
                proof, G = self.inside(h, following(k), p, at(C, F))
                return P('InsideNested', F, T, C, proof), G

    def after(self, k, G):
        if k == FIRST:
            return P('AfterNone', G), G
        proof, H = self.after(k[1] if G[0] == 'Complete' else k, G[-1])
        if G[0] not in ('Constructor', 'Structure', 'Complete'):
            raise Fails('AfterComplete', 'no such type')
        return P('After' + G[0], *G[1:-1], proof), H

    def nth(self, i, G):
        match G:
            case ('Constructor', C, H) if i == FIRST:
                return P('NthFirst', C, H), C
            case ('Constructor', D, H):
                proof, C = self.nth(i[1], H)
                return P('NthNext', D, proof), C
            case ('Structure', w, H):
                proof, C = self.nth(i, H)
                return P('NthStructure', w, proof), C
        raise Fails('NthFirst', 'no such constructor')

    # Claims, declarations, and when they are well formed.

    def holds(self, claim):
        match claim:
            case ('ForAll', body):
                u = new(body[1])
                return P('ForAll', ('^', u, ('^', 'h_' + u, self.holds(at(body, par(u))))))
            case ('HasType', h, T):
                proof, scheme = self.says(h)
                if not same(scheme[1], T):
                    raise Fails('HasType', 'the constant has another type')
                return P('HasType', proof)
            case ('Equal', a, b, T):
                return P('Equal', self.closed_computation(a, b, T) or self.convert(*self.equal(a, b), T))

    def admitted(self, scheme):
        match scheme:
            case ('ForLevels', body):
                u = new(body[1])
                return P('Polymorphic', ('^', u, ('^', 'h_' + u, self.admitted(at(body, par(u))))))
            case ('Says', T, ('Defined', v)):
                proposition, _ = self.universe(T)
                return P('Definition', SEALED, proposition, self.check(v, T))
            case ('Quotient', e, u):
                start, said = self.says(e)
                if not same(said, EQUALITY(said)):
                    self.misuse('DeclareQuotient', 'not the equality')
                return P('DeclareQuotient', SEALED, itself(u), start)
            case ('Inductive', l, E, r, B):
                formed, eliminates = self.formed(l, E, B), self.eliminates(l, B, E)
                recursion = bind('h', lambda h: self.whole(h, zero, r, B, ('TypeOf', ('Member', h, FIRST)))[0])
                return P('Declare', SEALED, formed, eliminates, recursion)

    def formed(self, l, E, B):
        match B:
            case ('Parameter', A, C):
                type_, _ = self.universe(A)
                rest, = self.under(A, lambda x: [self.formed(l, E, at(C, x))])
                return P('FormedParameter', type_, rest)
            case ('Former', T, C):
                type_, _ = self.universe(T)
                return P('FormedType', type_, self.arity(T, l, 'AritySort'),
                         self.new_type(T, lambda J: self.formed(l, E, at(C, J))))
            case ('Where', G):
                proof, rest = self.constructors(l, E, G)
                if rest != DONE:
                    self.misuse('FormedWhere', 'constructors are repeated, and no type is nested')
                return P('FormedWhere', proof)
            case ('Nested', *_):
                return P('FormedNested', self.nested(l, E, B, B, ('^', 'r', 'r')))

    def new_type(self, T, rest, itself=None):
        """The rest of a declaration below a new type and what is known about it"""
        J, h, a = new('J'), new('h'), new('a')
        self.variables[J], self.own[itself or J] = (T, h), a
        return ('^', J, ('^', h, ('^', a, rest(itself or J))))

    def arity(self, T, l, where):
        match T:
            case ('lean:pi', A, B):
                return P('ArityOver', A, bind('i', lambda i: self.arity(at(B, i), l, where)))
            case ('lean:sort', m):
                return P('AritySort', self.level(m, l, where))
        raise Fails('AritySort', 'the type of a new type ends in no universe')

    def constructors(self, l, E, G):
        """constructors(l, E, G, R), and R"""
        match G:
            case ('Constructor', C, H):
                fields = self.fields(C, l, E)
                proof, rest = self.constructors(l, E, H)
                return P('FormedConstructor', fields, proof), rest
            case ('Complete', H):
                proof, rest = self.constructors(l, E, H)
                return P('FormedComplete', proof), rest
            case ('Structure', w, H):
                bounded = self.bounded(E)
                proof, rest = self.constructors(l, E, H)
                return P('FormedStructure', w, bounded, proof), rest
            case ('Repeats', H):
                return P('FormedRepeats', l, E, H), G
            case ('Done',):
                return P('FormedDone', E, itself(l)), G
        raise Fails('FormedConstructor', G[0])

    def fields(self, C, l, E):
        if C[0] == 'lean:pi' and 'FieldsEnd' not in self.misused:
            type_, u = self.universe(C[1])
            below = self.below(u, l, E)
            rest, = self.under(C[1], lambda x: [self.fields(at(C[2], x), l, E)])
            return P('FieldsOver', type_, below, rest)
        return P('FieldsEnd', E, self.among(C), self.check(C, sort(l)))

    def among(self, C):
        if C in self.own:
            return self.own[C]
        if C[0] == 'lean:app':
            return P('AmongIndex', C[2], self.among(C[1]))
        self.misuse('FieldsEnd', 'the fields end in no new type')
        return list(self.own.values())[-1]

    def below(self, u, l, E):
        if E == UNBOUNDED:
            return P('BelowAny', l, itself(u))
        return P('BelowLevel', E, self.level(larger(u, l), l, 'BelowLevel'))

    def bounded(self, E):
        match E:
            case ('WithK', inner):
                return P('BoundedK', self.bounded(inner))
            case ('Unbounded',):
                self.misuse('BoundedSmall', 'projections of a proposition with fields of any universe')
                return P('BoundedSmall')
        return P('Bounded' + E[0])

    def eliminates(self, l, B, E):
        if E == UNBOUNDED:
            return P('EliminatesUnbounded', B, self.level(l, zero, 'EliminatesUnbounded'))
        if E == SMALL:
            return P('EliminatesSmall', l, B)
        if E == LARGE and (levels.prove(larger(ONE, l), l) or 'EliminatesType' in self.misused):
            return P('EliminatesType', B, self.level(larger(ONE, l), l, 'EliminatesType'))
        match B:
            case ('Parameter', A, C):
                return P('EliminatesUnder', A, bind('x', lambda x: self.eliminates(l, at(C, x), E)))
            case ('Former', T, ('^', _, ('Where', ('Complete', ('Done',))))) if E == LARGE:
                return P('EliminatesEmpty', l, T)
            case ('Former', T, ('^', J, ('Where', ('Structure', ('WithEta',), (
                    'Constructor', C, ('Complete', ('Done',))))))) if E == LARGE:
                return P('EliminatesStructure', l, T, ('^', J, C))
            case ('Former', T, ('^', J, ('Where', ('Structure', w, G)))) if E != LARGE:
                return P('EliminatesUnit', w, self.eliminates(l, ('Former', T, ('^', J, ('Where', G))), E))
            case ('Former', T, ('^', J, ('Where', ('Constructor', C, ('Complete', ('Done',)))))) if E != LARGE:
                return P('EliminatesConstant', T, E[1], self.level(l, zero, 'EliminatesConstant'),
                         self.applied(J, C))
        raise Fails('EliminatesType', 'a recursor into every universe')

    def applied(self, J, C):
        """applied(^J.C)"""
        if C == J:
            return P('AppliedType')
        if C[0] == 'lean:app' and J not in free(C[2]):
            return P('AppliedIndex', C[2], self.applied(J, C[1]))
        self.misuse('AppliedType', 'not the new type at some indices')
        return P('AppliedType')

    # Recursors.  In these judgments ^j.F is a type as it depends on the declaration.

    def whole(self, h, m, r, B, goal):
        """The recursion for a whole declaration"""
        return self.recursion(h, m, FIRST, r, CONSTANT, ('^', 'd', ('Const', ('Recursor', 'd', m))),
                              ('^', new('j'), B), B, goal)

    def at(self, F):
        """at(F, d, P, i): the proof, d, P and i"""
        for d, _, G, _, motive, proof in self.motives:
            if same(F, G):
                return P('AtType', proof), d, motive, ('^', 'q', 'q')
        if F[2][0] == 'lean:app':
            _, j, (_, G, a) = F
            if j in free(a):
                self.misuse('AtIndex', 'an index that mentions a new type')
            proof, d, motive, i = self.at(('^', j, G))
            return P('AtIndex', a, proof), d, motive, then(i, a)
        raise Fails('AtType', 'not a new type')

    def recursive(self, F, a):
        """recursive(F, a, d, P, E, v): the proof, d, P, E and v"""
        try:
            proof, d, motive, i = self.at(F)
            return P('RecursiveType', a, proof), d, motive, then(i, a), then(i, a)
        except Fails:
            pass
        if F[2][0] != 'lean:pi':
            raise Fails('RecursiveType', 'not a new type')
        _, j, (_, A, G) = F
        if j in free(A):
            self.misuse('RecursiveOver', 'a function of a new type')
        x = new('x')
        proof, d, motive, E, v = self.recursive(('^', j, at(G, x)), app(a, x))
        return (P('RecursiveOver', A, ('^', x, proof)), d, motive, ('^', E[1], pi(A, ('^', x, E[2]))),
                ('^', v[1], lam(A, ('^', x, v[2]))))

    def every(self, T, S, q, K):
        match T:
            case ('lean:sort', m):
                return P('EverySort', m, S, q, K), pi(S, bind('t', lambda t: at(K, app(q, t))))
            case ('lean:pi', A, B):
                proof, Y = each('i', lambda i: self.every(at(B, i), app(S, i), app(q, i), K))
                return P('EveryOver', A, proof), pi(A, Y)

    def minor(self, r, d, F, D, c, H):
        _, j, C = F
        try:
            proof, e, motive, i = self.at(F)
        except Fails:
            if C[0] != 'lean:pi':
                raise
        else:
            if e != d:
                self.misuse('MinorEnd', 'the constructor of another type')
            return P('MinorEnd', r, D, c, H, proof), at(H, app(at(i, motive), c))
        (_, A, G), (_, S, K) = C, D
        if j in free(A):
            x = new('x')
            try:
                field, e, motive, E, v = self.recursive(('^', j, A), x)
            except Fails as reason:
                self.misuse('MinorField', reason)
                A = S
            else:
                if r != ('Recursive',):
                    self.misuse('MinorRecursive', 'a declaration that says that it has no recursive fields')
                hypothesis = at(E, motive)
                y, g = new('x'), new('g')
                inner = ('^', g, at(H, arrow(subst(hypothesis, x, y), g)))
                proof, N = self.minor(('Recursive',), d, ('^', j, at(G, y)), at(K, y), app(c, y), inner)
                return P('MinorRecursive', S, H, ('^', x, field), ('^', y, proof)), pi(S, ('^', y, N))
        proof, N = each('x', lambda x: self.minor(r, d, ('^', j, at(G, x)), at(K, x), app(c, x), H))
        return P('MinorField', A, proof), pi(A, N)

    def rule(self, s, F, D, c, z, k):
        """The proof, and the two sides of the equation and their type"""
        _, j, C = F
        try:
            proof, d, motive, i = self.at(F)
            return P('RuleEnd', s, D, c, z, k, proof), app(at(i, at(s, d)), c), at(k, z), app(at(i, motive), c)
        except Fails:
            pass
        (_, A, G), (_, S, K) = C, D
        values = k
        x = new('x')
        field = None
        if j in free(A):
            field, e, _, _, v = self.recursive(('^', j, A), x)
            values = then(k, at(v, at(s, e)))
        proof, L, R, Y = self.rule(s, ('^', j, at(G, x)), at(K, x), app(c, x), app(z, x), values)
        parts = ('^', x, proof), lam(S, ('^', x, L)), lam(S, ('^', x, R)), pi(S, ('^', x, Y))
        if field:
            return P('RuleRecursive', S, ('^', x, field), parts[0]), *parts[1:]
        return P('RuleField', S, parts[0]), *parts[1:]

    def recursion(self, h, m, k, r, p, s, B, D, goal):
        _, j, C = B
        match D:
            case ('Parameter', A, rest):
                proof, L, R, Y = each('x', lambda x: self.recursion(
                    h, m, k, r, then(p, x), then(s, x), ('^', j, at(C[2], x)), at(rest, x), goal))
                return P('RecursionParameter', A, proof), lam(A, L), lam(A, R), pi(A, Y)
            case ('Where', G):
                proof, L, R, Y = self.methods_of(h, FIRST, FIRST, r, p, s, ('^', j, C[1]), G, goal)
                return P('RecursionWhere', m, k, proof), L, R, Y
        own, (*_, T, rest) = D[0] == 'Former', D
        d = ('Member', h, k)
        S = at(p, d) if own else D[1]
        if j in free(C[-2]):
            self.misuse('RecursionType', 'the type of a new type mentions a new type')
        every, M = self.every(T, S, S, ('^', 'y', sort(m)))
        motive, proved, is_new = new('P'), new('h'), new('h')
        itself_ = at(p, ('Member', j, k))
        self.motives.append((d, T, ('^', j, itself_), S, motive, proved))
        if own:
            self.new.append((d, is_new))
        try:
            proof, L, R, Y = self.recursion(h, m, following(k), r, p, then(s, motive), ('^', j, at(C[-1], itself_)),
                                            at(rest, S), goal)
        finally:
            self.motives.pop()
            if own:
                self.new.pop()
        sides = [('^', motive, side) for side in (L, R, Y)]
        if own:
            proof = P('RecursionType', h, k, p, ('^', j, C[-1]), rest, every,
                      ('^', motive, ('^', proved, ('^', is_new, proof))))
        else:
            proof = P('RecursionNested', h, k, p, ('^', j, C[1]), ('^', j, C[-1]), rest, every,
                      ('^', motive, ('^', proved, proof)))
        return proof, lam(M, sides[0]), lam(M, sides[1]), pi(M, sides[2])

    def methods_of(self, h, k, i, r, p, s, B, H, goal):
        """methods(h, k, i, r, p, s, B, H, goal, L, R, Y)"""
        _, j, C = B
        d = ('Member', h, k)
        match H:
            case ('Constructor', D, rest) | ('Repeated', _, D, rest):
                own, c = H[0] == 'Constructor', ('ConstructorOf', d, i)
                b, F = at(p, c) if own else H[1], ('^', j, C[-2])
                minor, N = self.minor(r, d, F, D, b, ('^', 'g', 'g'))
                z, proved = new('z'), new('h')
                self.methods.append((c, F, D, b, z, proved))
                try:
                    proof, L, R, Y = self.methods_of(h, k, following(i), r, p, then(s, z), ('^', j, C[-1]), rest,
                                                     goal)
                finally:
                    self.methods.pop()
                proof = ('^', z, ('^', proved, proof))
                if own:
                    new_type = [is_new for e, is_new in self.new if e == d]
                    if not new_type:
                        self.misuse('MethodsConstructor', 'a constructor for a type that is not new')
                        new_type = [self.new[-1][1]]
                    proof = P('MethodsConstructor', i, p, new_type[0], minor, proof)
                else:
                    proof = P('MethodsRepeated', i, ('^', j, C[1]), minor, proof)
                return proof, lam(N, ('^', z, L)), lam(N, ('^', z, R)), pi(N, ('^', z, Y))
            case ('Complete', rest):
                proof, *sides = self.methods_of(h, following(k), FIRST, r, p, s, ('^', j, C[1]), rest, goal)
                return P('MethodsComplete', i, proof), *sides
            case ('Repeats', rest):
                proof, *sides = self.methods_of(h, k, i, r, p, s, ('^', j, C[1]), rest, goal)
                return P('MethodsRepeats', proof), *sides
            case ('Structure', w, rest):
                if i != FIRST or rest[0] != 'Constructor' or rest[2][0] != 'Complete':
                    self.misuse('MethodsStructure', 'not exactly one constructor')
                if w == ('WithEta',) and r == ('Recursive',):
                    self.misuse('ExtensionalEta', 'a recursive type')
                extensional = P('ExtensionalEta') if w == ('WithEta',) else P('ExtensionalNot', r)
                motive = [(T, proved) for e, T, _, _, _, proved in self.motives if e == d]
                if not motive:
                    raise Fails('MethodsStructure', 'no such type')
                if motive[0][0][0] != 'lean:sort':
                    self.misuse('MethodsStructure', 'a type with indices')
                proof, *sides = self.methods_of(h, k, i, r, p, s, ('^', j, C[2]), rest, goal)
                return P('MethodsStructure', extensional, motive[0][1], proof), *sides
        match goal:
            case ('TypeOf', d):
                for e, T, _, S, motive, proved in self.motives:
                    if e == d:
                        every, Y = self.every(T, S, motive, ('^', 'y', 'y'))
                        return P('MethodsType', h, k, i, r, p, s, proved, every), at(s, d), at(s, d), Y
            case ('RuleOf', c):
                for e, F, D, b, z, proved in self.methods:
                    if e == c:
                        proof, *sides = self.rule(s, F, D, b, z, ('^', 'g', 'g'))
                        return P('MethodsRule', h, k, i, r, p, proved, proof), *sides
        raise Fails('MethodsType', 'no such type or constructor')

    # Nested types.

    def instance(self, S):
        """instance(S, g, k, q, B): the proof, g, k, q and B"""
        match S:
            case ('Const', ('Member', g, k)):
                start, scheme = self.says(g)
                if scheme[0] == 'Inductive':
                    return P('InstanceStart', k, start), g, k, CONSTANT, scheme[4]
            case ('lean:app', F, a):
                proof, g, k, q, B = self.instance(F)
                if B[0] == 'Parameter':
                    return P('InstanceParameter', a, proof), g, k, then(q, a), at(B[2], a)
        raise Fails('InstanceStart', 'not a declared type at parameters')

    def nested(self, l, E, B, V, X):
        match V, B:
            case ('Nested', F, _, _), _:
                if 'InstanceStart' in self.misused:
                    instance, g, k, _, I = self.instance(self.empty_type(F))
                    q = ('^', 'd', F)
                else:
                    instance, g, k, q, I = self.instance(F)
                start, (_, _, O, _, _) = self.says(g)
                if k != FIRST:
                    self.misuse('NestedCopy', 'not the first type of its declaration')
                return P('NestedCopy', instance, start, self.plain(O), self.copy(l, E, g, FIRST, q, I, B, V, X))
            case ('Where', H), ('Where', G):
                constructors, rest = self.constructors(l, E, G)
                repeats, S = self.repeats(H)
                return P('NestedWhere', X, constructors, repeats, self.repeated(l, E, rest[1], S, at(X, DONE)))
        raise Fails('NestedCopy', f'{V[0]} after a nested type')

    def empty_type(self, a):
        """A type without constructors at the parameter a"""
        for c, (scheme, _) in self.constants.items():
            match scheme:
                case ('Inductive', _, _, _, ('Parameter', _, ('^', _, ('Former', _, ('^', _, (
                        'Where', ('Complete', ('Done',)))))))):
                    return app(('Const', ('Member', ('Declared', c), FIRST)), a)

    def plain(self, O):
        while O[0] == 'WithK':
            self.misuse('NestedCopy', 'a type nested in one with K')
            O = O[1]
        return P('Plain' + O[0])

    def copy(self, l, E, g, k, q, I, B, V, X):
        match I:
            case ('Former', U, J):
                F = at(q, ('Member', g, k))
                if V[0] != 'Nested' or not same(V[1], F):
                    self.misuse('CopyType', 'not the types of the other declaration in their order')
                _, G, T, rest = B
                return P('CopyType', U, J, V[3], self.check(G, T), self.arity(T, l, 'CopyType'), self.new_type(
                    T, lambda N: self.copy(l, E, g, following(k), q, at(J, F), at(rest, N), at(V[3], F), X),
                    F if 'Nested' in self.misused else None))
            case ('Nested', F, U, J):
                return P('CopyNested', F, U, J, self.copy(l, E, g, following(k), q, at(J, F), B, V, X))
            case ('Where', G):
                copied, Y = self.copied(E, g, FIRST, FIRST, q, G)
                rest = self.nested(l, E, B, V, ('^', Y[1], at(X, Y[2])))
                return P('CopyWhere', k, X, copied, rest)

    def copied(self, E, g, k, i, q, G):
        match G:
            case ('Constructor', C, H):
                proof, (_, r, Y) = self.copied(E, g, k, following(i), q, H)
                c = at(q, ('ConstructorOf', ('Member', g, k), i))
                return P('CopiedConstructor', C, proof), ('^', r, ('Repeated', c, C, Y))
            case ('Complete', H):
                proof, (_, r, Y) = self.copied(E, g, following(k), FIRST, q, H)
                return P('CopiedComplete', i, proof), ('^', r, ('Complete', Y))
            case ('Structure', w, H):
                bounded = self.bounded(E)
                proof, Y = self.copied(E, g, k, i, q, H)
                return P('CopiedStructure', w, bounded, proof), Y
            case ('Repeats', H):
                return P('CopiedRepeats', E, g, k, i, q, H), ('^', 'r', 'r')
            case ('Done',):
                return P('CopiedDone', E, g, k, i, q), ('^', 'r', 'r')

    def repeats(self, G):
        if G[0] == 'Repeats':
            return P('RepeatsHere', G[1]), G[1]
        if G == DONE:
            raise Fails('RepeatsHere', 'the constructors of a nested type are not repeated')
        proof, R = self.repeats(G[-1])
        return P('Repeats' + G[0], *G[1:-1], proof), R

    def repeated(self, l, E, R, S, X):
        match R, S, X:
            case ('Repeated', b, B, R1), ('Repeated', c, D, S1), ('Repeated', a, C, X1):
                if not same(a, c):
                    self.misuse('RepeatedConstructor', 'another constructor')
                fields = self.fields(B, l, E)
                try:
                    equal, _ = self.as_type(*self.equal(C, D))
                except Fails as reason:
                    self.misuse('RepeatedConstructor', reason)
                    equal, _ = self.universe(D)
                return P('RepeatedConstructor', b, c, fields, equal, self.repeated(l, E, R1, S1, X1))
            case ('Complete', R1), ('Complete', S1), ('Complete', X1):
                return P('RepeatedComplete', self.repeated(l, E, R1, S1, X1))
            case ('Done',), ('Done',), ('Done',):
                return P('RepeatedDone', l, E)
        self.misuse('RepeatedDone', 'not all constructors in their order')
        return P('RepeatedDone', l, E)

    # Structures.

    def structure(self, S):
        """structure(S, c, k, w, b, C): the proof, w, b and C"""
        instance, g, k, q, I = self.instance(S)
        above, h = [], g
        while h[0] == 'AtLevel':
            above.append(h[2])
            h = h[1]
        named = P('NamedStart', h[1])
        for l in reversed(above):
            named = P('NamedLevel', l, named)
        inside, G = self.inside(g, FIRST, q, I)
        after, H = self.after(k, G)
        if H[0] == 'Constructor':
            self.misuse('StructureOf', 'a type without projections')
            after, H = self.after(FIRST, ('Structure', ('WithoutEta',), H))
        if H[0] != 'Structure':
            raise Fails('StructureOf', 'no constructor')
        _, w, H = H
        b = at(q, ('ConstructorOf', ('Member', g, k), FIRST))
        return P('StructureOf', instance, named, inside, after), w, b, H[1]

    def field(self, c, k, n, element, S, found, e):
        """The proof of FieldOf, and the type of the projection of e"""
        structure, _, b, C = found
        (_, (_, (_, g, i), _)), _ = spine(b)
        while g[0] == 'AtLevel':
            g = g[1]
        if (g[1], i) != (c, k):
            self.misuse('FieldOf', 'a projection of another structure')
        part, A = self.part(c, k, e, n, FIRST, C)
        return P('FieldOf', element, structure, part), A

    def part(self, c, k, e, n, i, C):
        if C[0] != 'lean:pi':
            raise Fails('PartHere', 'no such field')
        if n == i:
            return P('PartHere', c, k, e, n, C[1], C[2]), C[1]
        proof, A = self.part(c, k, e, n, following(i), at(C[2], ('Field', c, k, i, e)))
        return P('PartAfter', C[1], C[2], proof), A

    def argument(self, b, e, n):
        """argument(b, e, n, a), and a"""
        given = spine(e)[1][len(spine(b)[1]):]
        number = 0
        while place(number) != n:
            number += 1
        if 'ArgumentLast' in self.misused:
            number = (number + 1) % len(given)
        proof = P('LengthNone', b)
        for a in given[:number]:
            proof = P('LengthNext', a, proof)
        proof = P('ArgumentLast', given[number], proof)
        for d in given[number + 1:]:
            proof = P('ArgumentBefore', d, proof)
        return proof, given[number]

    def extensionality(self, e):
        """The constructor at the projections of e, the proof that it is equal to e, and their type"""
        element, S, (structure, w, b, C) = self.as_structure(*self.infer(e))
        if w != ('WithEta',):
            self.misuse('Extensionality', 'a structure without eta')
        (_, (_, (_, g, k), _)), _ = spine(b)
        while g[0] == 'AtLevel':
            g = g[1]

        def rebuilt(i, C, b):
            if C[0] != 'lean:pi':
                return P('RebuiltEnd', S, g[1], k, e, i, b), b
            a = ('Field', g[1], k, i, e)
            proof, f = rebuilt(following(i), at(C[2], a), app(b, a))
            return P('RebuiltField', C[1], C[2], proof), f
        proof, f = rebuilt(FIRST, C, b)
        return f, P('Extensionality', element, structure, proof), S

    # Quotients.

    def quotient(self, h, start, scheme):
        """What a constant of a quotient says"""
        _, e, u = scheme
        d = h if h[0] == 'Member' else h[1]
        if d[2] != FIRST:
            raise Fails('QuotientMember', 'a quotient has one type')
        value = ('Primitive',)
        relation = lambda A: arrow(A, arrow(A, PROP))
        classes = lambda A, R: app(('Const', d), A, R)

        def over(target):
            return pi(sort(u), bind('A', lambda A: pi(relation(A), bind('R', lambda R: target(A, R)))))
        match h:
            case ('Member', *_):
                return P('QuotientMember', start), ('Says', over(lambda A, R: sort(larger(ONE, u))), value)
            case ('ConstructorOf', _, ('First',)):
                return P('ClassMember', start), ('Says', over(lambda A, R: arrow(A, classes(A, R))), value)
            case ('Recursor', _, v):
                equality = ('Const', ('Member', ('AtLevel', e, v), FIRST))

                def respects(A, R, B, f):
                    return pi(A, bind('a', lambda a: pi(A, bind('b', lambda b: arrow(
                        app(R, a, b), app(equality, B, app(f, a), app(f, b)))))))
                T = over(lambda A, R: pi(sort(v), bind('B', lambda B: pi(arrow(A, B), bind('f', lambda f: arrow(
                    respects(A, R, B, f), arrow(classes(A, R), B)))))))
                return P('LiftMember', start, itself(v)), ('Says', T, value)
            case ('Induction', _):
                def holds(A, R, B):
                    c = ('Const', ('ConstructorOf', d, FIRST))
                    return pi(A, bind('a', lambda a: app(B, app(c, A, R, a))))
                T = over(lambda A, R: pi(arrow(classes(A, R), PROP), bind('B', lambda B: arrow(
                    holds(A, R, B), pi(classes(A, R), bind('q', lambda q: app(B, q)))))))
                return P('InductionMember', start), ('Says', T, value)
        raise Fails('ClassMember', 'a quotient has one constructor')


def count_parameters(B):
    count = 0
    while B[0] == 'Parameter':
        count, B = count + 1, B[2][2]
    return count


def EQUALITY(said):
    """The text that DeclareQuotient asks for, with the permissions of what is said"""
    try:
        _, (_, _, (_, _, E, r, _)) = said
    except ValueError:
        return DONE
    v, A, a, J = 'v', 'A', 'a', 'J'
    G = ('Constructor', app(J, a), ('Complete', DONE))
    B = ('Parameter', A, ('^', a, ('Former', pi(A, ('^', 'b', PROP)), ('^', J, ('Where', G)))))
    return ('ForLevels', ('^', v, ('Inductive', zero, E, r, ('Parameter', sort(par(v)), ('^', A, B)))))


def article(items, misused=()):
    """The proof that the items hold in turn, and its statement.  `misused` is for the last one."""
    proofs, parts = Proofs(), []
    for c, scheme in items:
        proofs.misused = misused if scheme is items[-1][1] else ()
        if c is None:
            parts.append(lambda proof, statement, scheme=scheme, holds=proofs.holds(scheme): (
                P('Therefore', SEALED, holds), ('Therefore', scheme)))
            break
        h = new('h')
        parts.append(lambda proof, statement, c=c, h=h, scheme=scheme, admitted=proofs.admitted(scheme): (
            P('Extend', admitted, ('^', c, ('^', h, proof))), ('Publish', scheme, ('^', c, statement))))
        proofs.constants[c] = scheme, h
    whole = P('EmptyArticle', SEALED), ('End',)
    for part in reversed(parts):
        whole = part(*whole)
    return tuple(map(text, whole))
