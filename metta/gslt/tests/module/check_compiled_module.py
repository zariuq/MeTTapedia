"""Compare a compiled program with the modules that it was compiled from.

Each inference, judgment and constructor of the program must be one that the text of the modules states.  The text is
read here by a reader of its own, which shares nothing with the compiler.  Terms are compared as trees.  The names of
bound variables do not count, those of the unknowns do.

A module can ask the judgments of a logic through judgments that compute.  It says so with inferences called `Means...`:

    MeansEqual . e:Expr, f:Expr, T:Expr | equal(e, f, T) |- e ≡ f : T;

Then the program may have the premise equal(e, f, T) where the text has e ≡ f : T, and the same for what a premise
assumes.  Nothing else may differ.  An inference of the text that is not in the program is reported.  It can only lose
answers, unless a premise of the program asks that something is absent; then it counts as a difference.

With --changes N the comparison itself is tested: N single changes are made to the program, one at a time, and each of
them has to be found.
"""

import argparse
import collections
from pathlib import Path
import random
import re
import sys

WORD = re.compile(r'\s*("(?:[^"\\]|\\.)*"|\|-|->|::=|[A-Za-z_][A-Za-z0-9_\']*|-?\d+|[^\sA-Za-z0-9_"])')
Inference = collections.namedtuple('Inference', 'unknowns premises conclusion')
Mode = collections.namedtuple('Mode', 'sorts inputs first')


# ---- the text of a module

class Text:
    """A cursor over the words of a block."""

    def __init__(self, text):
        self.words, self.at, end = [], 0, 0
        while found := WORD.match(text, end):
            self.words.append((found[1], found.start(1) > end or not self.words))
            end = found.end()
        if text[end:].strip():
            raise SystemExit(f'cannot read {text[end:].strip()[:60]!r}')

    def next(self):
        return self.words[self.at][0] if self.at < len(self.words) else None

    def take(self, expected=None):
        word = self.next()
        if word is None or expected not in (None, word):
            near = ' '.join(w for w, _ in self.words[max(0, self.at - 12):self.at + 6])
            raise ValueError(f'expected {expected}, found {word} near: {near}')
        self.at += 1
        return word

    def listed(self, end, item):
        items = []
        while self.next() != end:
            items.append(item())
            if self.next() != end:
                self.take(',')
        self.take(end)
        return items

    def until(self, end):
        words = []
        while self.next() != end:
            words.append(self.take())
        self.take(end)
        return words

    def sort(self):
        if self.next() in ('(', '['):
            closing = {'(': ')', '[': ']'}[self.take()]
            sort = self.sort()
            self.take(closing)
        else:
            sort = self.take().strip('"')
            if self.next() == '(':
                self.take()
                sort = [sort, *self.listed(')', self.sort)]
        if self.next() != '->':
            return sort
        self.take()
        return ['Arrow', sort, self.sort()]

    def term(self, bound=()):
        """NAME, NUMBER, "WORD", HEAD(ARG, ...), (HEAD ARG ...), ^x.BODY, ?UNKNOWN[ARG, ...] or [ITEM, ...]"""
        word = self.take()
        if word == '^':
            name = self.take()
            self.take('.')
            return ['binder', self.term((name, *bound))]
        if word == '?':
            unknown = variable(self.take(), bound)
            self.take('[')
            return ['apply', unknown, *self.listed(']', lambda: self.term(bound))]
        if word == '[':
            return ['vector', *self.listed(']', lambda: self.term(bound))]
        if word == '(':
            items = []
            while self.next() != ')':
                items.append(self.term(bound))
            self.take()
            return [constant(items[0]), *items[1:]]
        if word[0] == '"':
            term = 'constant', word[1:-1]
        elif re.fullmatch(r'-?\d+', word):
            term = 'number', int(word)
        else:
            term = variable(word, bound)
        if self.next() == '(' and not self.words[self.at][1]:      # no space before it
            self.take()
            return [constant(term), *self.listed(')', lambda: self.term(bound))]
        return term

    def judgment(self, notations):
        """NAME(ARG, ...), or one of the notations NAME ::= PATTERN of the block"""
        start = self.at
        for name, pattern in notations:
            self.at, parts = start, []
            try:
                for word in pattern:
                    if word == '_':
                        parts.append(self.term())
                    else:
                        self.take(word)
            except (ValueError, IndexError, TypeError):
                continue
            if self.next() in (',', ';', '}', '|-', 'in', 'with'):
                return [name, *parts]
        self.at = start
        name = self.take()
        self.take('(')
        return [name, *self.listed(')', self.term)]

    def premise(self, notations):
        if self.next() == 'fresh':
            self.take()
            name = self.take()
            self.take(':')
            return ['fresh', name, self.sort(), self.scope(notations)]
        if self.next() == 'with':
            return self.scope(notations)
        if self.next() == '[':                                     # [SORT] TERM /= TERM or [SORT] TERM == TERM
            self.take()
            sort = self.sort()
            self.take(']')
            left, relation = self.term(), self.take()
            self.take('=')
            return ['check', ['apart', left, self.term()]] if relation == '/' else ['equation', sort, left, self.term()]
        return self.judgment(notations)

    def scope(self, notations):
        if self.next() == 'with':
            self.take()
            assumed = self.judgment(notations)
            return ['with', assumed, self.scope(notations)]
        self.take('in')
        self.take('{')
        premises = self.listed('}', lambda: self.premise(notations))
        return premises[0] if len(premises) == 1 else ['all', *premises]


def variable(name, bound):
    return ('bound', bound.index(name)) if name in bound else ('unknown', name)


def constant(head):
    """a name in the place of a head is a constructor"""
    return ('constant', head[1]) if isinstance(head, tuple) and head[0] == 'unknown' else head


class Module:
    """What the texts state: inferences, judgments and constructors by name, each with all of its statements."""

    def __init__(self, paths):
        self.inferences, self.judgments, self.constructors = (collections.defaultdict(list) for _ in range(3))
        self.given, self.asked = {}, {}
        for path in paths:
            text = re.sub(r'--[^\n]*', '', Path(path).read_text())
            text = re.sub(r'«([^»]*)»', r'"\1"', text)
            for block in re.finditer(r'\b(Inferences|Judgments|Terms|Strategy \w+ for \w+)\s*\{', text):
                body = text[block.end():closing(text, block.end())]
                {'I': self.read_inferences, 'J': self.read_judgments, 'T': self.read_constructors,
                 'S': self.read_strategy}[block[1][0]](body)

    def read_inferences(self, body):
        text, notations = Text(body), []
        while text.next() is not None:
            name = text.take()
            if text.next() == '::=':
                text.take()
                notations.append((name, text.until(';')))
                continue
            text.take('.')
            unknowns, premises = [], []
            while text.next() not in ('|', '|-'):
                unknown = text.take()
                text.take(':')
                unknowns.append((unknown, text.sort()))
                if text.next() == ',':
                    text.take()
            if text.next() == '|':
                text.take()
                premises = text.listed('|-', lambda: text.premise(notations))
            else:
                text.take('|-')
            conclusion = text.judgment(notations)
            text.take(';')
            self.inferences[name].append(Inference(unknowns, plain(premises), plain(conclusion)))

    def read_judgments(self, body):
        text = Text(body)
        while text.next() is not None:
            name = text.take()
            text.take('(')
            inputs, outputs = text.listed(')', text.sort), []
            if text.next() == '->':
                text.take()
                text.take('(')
                outputs = text.listed(')', text.sort)
            text.take(';')
            self.judgments[name].append((inputs + outputs, len(inputs)))

    def read_constructors(self, body):
        text = Text(body)
        while text.next() is not None:
            name = text.take().strip('"')
            if text.next() == '[':
                raise SystemExit(f'the constructor {name} has a sort as a parameter, which is not read here')
            text.take('.')
            fields = []
            while text.next() != '|-':
                scoped = text.next() == '^'
                if scoped:                                         # ^x.BODY : [SORT -> SORT]
                    text.take()
                    text.take()
                    text.take('.')
                text.take()
                text.take(':')
                sort = text.sort()
                fields.append((sort, sort[1] if scoped else None))     # with the sort of the bound variable
                if text.next() == ',':
                    text.take()
            line = text.until(';')
            result = line[len(line) - line[::-1].index(':'):]
            self.constructors[name].append((fields, Text(' '.join(result)).sort()))

    def read_strategy(self, body):
        """which places of a judgment are given, and which judgments end with their first answer"""
        start = body.index('{') + 1
        for name, places in re.findall(r'(\w+)\(([^)]*)\)', body[start:closing(body, start)]):
            self.given[name] = [place.strip() != '_' for place in places.split(',')]
        for names, how in re.findall(r'([\w*,\s]+):\s*(\w+)\s*;', body[closing(body, start) + 1:]):
            self.asked.update((name.strip(), how) for name in names.split(','))

    def means(self):
        """what a judgment that computes stands for: its premise and its conclusion"""
        return [(name, one.premises, one.conclusion) for name, all_of_it in self.inferences.items()
                if name.startswith('Means') for one in all_of_it]


def closing(text, start):
    depth, at = 1, start
    for brace in re.compile(r'"(?:[^"\\]|\\.)*"|[{}]').finditer(text, start):
        depth += {'{': 1, '}': -1}.get(brace[0], 0)
        if not depth:
            return brace.start()
    raise SystemExit('a block is not closed')


# ---- the program

class Program:
    def __init__(self, text):
        self.inferences, self.modes, self.families, self.others = collections.defaultdict(list), {}, {}, []
        self.fields, self.results = collections.defaultdict(dict), {}
        for line in text.splitlines():
            form = parsed(line)
            if not form:
                continue
            head, *rest = form
            if head == 'infer':
                self.inferences[rest[0]].append(inference(rest[1:]))
            elif head == 'mode':
                parts = {part[0]: part[1:] for part in rest[1:]}
                sorts, inputs = [sort_of(s) for s in parts.get('sorts', [])], parts.get('in', [])
                in_order = inputs + parts.get('out', []) == [str(n) for n in range(len(sorts))]
                self.modes[rest[0]] = Mode(sorts, len(inputs) if in_order else None, 'first' in parts)
            elif head == 'congruence':
                bound = sort_of(rest[3][1]) if len(rest) > 3 else None
                self.fields[rest[0].strip('"')][int(rest[1])] = sort_of(rest[2]), bound
            elif head == 'result-sort':
                self.results[rest[0].strip('"')] = sort_of(rest[1])
            elif head == 'family':
                self.families[rest[0]] = rest[1]
            else:
                self.others.append(line)


def parsed(line):
    stack = [[]]
    for word in re.findall(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+', line):
        if word == '(':
            stack.append([])
        elif word == ')':
            part = stack.pop()
            stack[-1].append(part)
        else:
            stack[-1].append(word)
    return stack[0][0] if stack[0] else None


def sort_of(form):
    return form.strip('"') if isinstance(form, str) else [form[0].strip('"'), *map(sort_of, form[1:])]


def term_of(form, bound=()):
    if isinstance(form, str):
        if form[0] == '"':
            return 'constant', form[1:-1]
        if form[0] == '$':
            return 'unknown', form[1:]
        return ('number', int(form)) if re.fullmatch(r'-?\d+', form) else ('bound', bound.index(form))
    head, *rest = form
    if isinstance(head, str) and re.fullmatch(r'\w+\.', head):
        return ['binder', term_of(rest[0], (head[:-1], *bound))]
    name = {'@apply': 'apply', 'vec': 'vector'}.get(head) if isinstance(head, str) else None
    return [name or term_of(head, bound), *(term_of(part, bound) for part in rest)]


def premise_of(form):
    head, *rest = form
    if head not in ('fresh', 'with'):
        return ['check', premise_of(rest[0])] if head == 'check' else [head, *map(term_of, rest)]
    inner = [premise_of(part) for part in rest[1:]]
    inner = inner[0] if len(inner) == 1 else ['all', *inner]
    if head == 'fresh':
        return ['fresh', rest[0][0][1:], sort_of(rest[0][1]), inner]
    return ['with', premise_of(rest[0]), inner]


def inference(forms):
    unknowns, bar = [], forms.index('---')
    if bar and isinstance(forms[0][0], list):
        unknowns, forms, bar = [(name[1:], sort_of(s)) for name, s in forms[0]], forms[1:], bar - 1
    return Inference(unknowns, plain([premise_of(p) for p in forms[:bar]]), plain(premise_of(forms[bar + 1])))


# ---- comparison

def plain(term):
    """a constructor without arguments is the same with and without parentheses"""
    if isinstance(term, tuple):
        return [term] if term[0] == 'constant' else term
    if isinstance(term, list) and term:
        return [term[0] if isinstance(term[0], (str, tuple)) else plain(term[0]), *map(plain, term[1:])]
    return term


def matches(pattern, term, values, depth=0):
    """whether the pattern is the term for some values of its unknowns; those found are added

    A value cannot mention the variables of the `depth` binders of the pattern around it."""
    if isinstance(pattern, tuple) and pattern[0] == 'unknown':
        return not mentions(term, 0, depth) and values.setdefault(pattern[1], term) == term
    if isinstance(pattern, list) and isinstance(term, list):
        depth += pattern[0] == 'binder'
        return len(pattern) == len(term) and all(matches(p, t, values, depth) for p, t in zip(pattern, term))
    return pattern == term


def mentions(term, inner, depth):
    if isinstance(term, tuple):
        return term[0] == 'bound' and inner <= term[1] < inner + depth
    return isinstance(term, list) and any(mentions(part, inner + (term[0] == 'binder'), depth) for part in term)


def filled(term, values):
    if isinstance(term, tuple) and term[0] == 'unknown':
        return values.get(term[1], term)
    return [filled(part, values) for part in term] if isinstance(term, list) else term


class Meaning:
    """Whether a premise of the program stands for one of the text, and by which inferences."""

    def __init__(self, means):
        self.means, self.used = means, collections.Counter()

    def of(self, stated):
        """all that an assumption of the program stands for"""
        found = []
        for name, premises, conclusion in self.means:
            values = {}
            if len(premises) == 1 and matches(premises[0], stated, values):
                found.append((name, filled(conclusion, values)))
        return found

    def premise(self, text, program):
        if text == program:
            return True
        if text[0] == program[0] == 'fresh':
            named = {text[1]: ('unknown', program[1])}
            return text[2] == program[2] and self.premise(filled(text[3], named), program[3])
        if text[0] == program[0] == 'all':
            return len(text) == len(program) and all(map(self.premise, text[1:], program[1:]))
        if text[0] == 'with':
            stated, assumed = [], []
            while text[0] == 'with':
                stated.append(repr(text[1]))
                text = text[2]
            while program[0] == 'with':
                assumed.append(self.of(program[1]) or [(None, program[1])])
                program = program[2]
            if sorted(stated) != sorted(repr(fact) for facts in assumed for _, fact in facts):
                return False
            self.used.update(name for facts in assumed for name, _ in facts if name)
            return self.premise(text, program)
        for name, premises, conclusion in self.means:
            values = {}
            if not matches(conclusion, text, values):
                continue
            # what the text does not mention, as the head of a value that is found, is told by the program
            if len(premises) == 1 and matches(premises[0], program, values):
                self.used[name] += 1
                return True
        return False


def compare(program, module):
    """the differences as lines, and what is worth knowing beside them"""
    faults, notes, meaning = [], [], Meaning(module.means())
    same = computed = 0
    for name, stated in program.inferences.items():
        if len(stated) > 1:
            faults.append(f'inference {name} stands in the program {len(stated)} times')
        texts = module.inferences.get(name, [])
        if stated[0] in texts:
            same += 1
        elif any(text.unknowns == stated[0].unknowns and text.conclusion == stated[0].conclusion and
                 len(text.premises) == len(stated[0].premises) and
                 all(map(meaning.premise, text.premises, stated[0].premises)) for text in texts):
            computed += 1
        else:
            faults.append('\n    '.join([f'inference {name} is not that of the text', f'program {stated[0]}',
                                         *(f'text    {text}' for text in texts)]))
    notes.append(f'{same + computed} inferences are those of the text, {computed} of them with computing premises: ' +
                 ', '.join(f'{name} {n}' for name, n in sorted(meaning.used.items())))
    absence = any(asks_absence(one.premises) for stated in program.inferences.values() for one in stated)
    left = collections.defaultdict(list)
    for name, texts in module.inferences.items():
        if name not in program.inferences and not name.startswith('Means'):
            left[texts[0].conclusion[0]].append(name)
    for judgment, names in left.items():
        line = f'inferences of {judgment} that the program does not have: {" ".join(names)}'
        (faults if absence and module.asked.get(judgment) != 'computed' else notes).append(line)

    concluded = {one.conclusion[0] for stated in program.inferences.values() for one in stated}
    for name, mode in program.modes.items():
        wanted = module.judgments.get(name, [])
        if name in module.given:
            places = module.given[name]
            wanted = [(sorts, sum(places)) for sorts, _ in wanted if places == sorted(places, reverse=True)]
        if (mode.sorts, mode.inputs) not in wanted:
            faults.append(f'judgment {name} is {mode}, in the text {wanted}')
        first = name in concluded and module.asked.get(name, module.asked.get('*')) == 'first'
        if mode.first != first:
            says = 'ends' if mode.first else 'does not end'
            faults.append(f'judgment {name} {says} with its first answer, unlike in the text')
    for name, judgment in program.families.items():
        if name != judgment:
            faults.append(f'an assumption {name} counts as {judgment}')
    first = sum(mode.first for mode in program.modes.values())
    notes.append(f'{len(program.modes)} judgments, {first} end with a first answer')

    for name, result in program.results.items():
        have = [field for _, field in sorted(program.fields[name].items())], result
        wanted = module.constructors.get(name, [])
        if have not in wanted:
            faults.append(f'constructor {name} has the fields and the sort {have}, in the text {wanted}')
    notes.append(f'{len(program.results)} constructors')
    for line in program.others:
        known = re.match(r'\((step|native-binder|object-signature)\b', line)
        (notes if known else faults).append(f'{"also" if known else "a line that is not read"}: {line}')
    return faults, notes


def asks_absence(premises):
    return any(isinstance(p, list) and (p[0] in ('absent', 'empty', 'each') or asks_absence(p[1:])) for p in premises)


# ---- the test of the comparison

def changed(lines, rng):
    """the program with one change, and what was changed"""
    kind = rng.choice(['exchange', 'replace', 'constructor', 'omit', 'input', 'sort', 'first', 'field', 'family'])
    if kind in ('input', 'first', 'field', 'family'):
        start = {'field': '(congruence ', 'family': '(family '}.get(kind, '(mode ')
        at = rng.choice([n for n, line in enumerate(lines) if line.startswith(start)])
        line = lines[at]
        if kind == 'family':
            new = line[:line.rindex(' ')] + ' lookup)'
        elif kind == 'input':
            new = re.sub(r'\(in ([\d ]*?)(\d+)\) \(out ?', r'(in \1) (out \2 ', line)
        elif kind == 'first':
            new = line.replace(' (first)', '') if '(first)' in line else line[:-1] + ' (first))'
        else:
            new = re.sub(r'"(\w+)"\)$', lambda sort: '"Bit")' if sort[1] != 'Bit' else '"Expr")', line)
    else:
        at = rng.choice([n for n, line in enumerate(lines) if line.startswith('(infer ')])
        line = lines[at]
        start = line.index(' ', len('(infer '))
        patterns = {'sort': r'\(\$\w+ "Expr"\)', 'constructor': r'\("[A-Za-z:]+"', 'omit': r'\((?!infer|\$)[a-z]+ '}
        pattern = patterns.get(kind, r'\$\w+')
        places = [m.span() for m in re.finditer(pattern, line) if m.start() > start]
        if len(places) < 2:
            return None, kind
        (a, b), (c, d) = sorted(rng.sample(places, 2))
        if kind == 'exchange':
            new = line[:a] + line[c:d] + line[b:c] + line[a:b] + line[d:]
        elif kind == 'sort':
            new = line[:a] + line[a:b].replace('"Expr"', '"Level"') + line[b:]
        elif kind == 'omit':
            depth, end = 0, a
            while not end or depth or end == a:
                depth += {'(': 1, ')': -1}.get(line[end], 0)
                end += 1
            new = line[:a] + line[end:] if '---' in line[end:] else line
        else:
            new = line[:a] + line[c:d] + line[b:]
    return (None if new == line else '\n'.join([*lines[:at], new, *lines[at + 1:]])), kind


def test(text, module, changes):
    lines, rng, found, missed = text.splitlines(), random.Random(1), collections.Counter(), []
    while sum(found.values()) + len(missed) < changes:
        new, kind = changed(lines, rng)
        if new is None:
            continue
        try:
            faults, _ = compare(Program(new), module)
        except (ValueError, IndexError):                           # not a program any more
            continue
        if faults:
            found[kind] += 1
        else:
            missed.append(next(b for a, b in zip(lines, new.splitlines()) if a != b))
    kinds = ', '.join(f'{k} {n}' for k, n in sorted(found.items()))
    print(f'{sum(found.values())} of {changes} changes are found: {kinds}')
    for line in missed:
        print('not found:', line)
    return missed


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('program', type=Path)
    parser.add_argument('modules', type=Path, nargs='+', help='the module and all those that it takes inferences from')
    parser.add_argument('--changes', type=int, default=0, help='test the comparison with so many single changes')
    options = parser.parse_args()
    module, text = Module(options.modules), options.program.read_text()
    faults, notes = compare(Program(text), module)
    print(*notes, *(f'DIFFERENT: {fault}' for fault in faults), sep='\n')
    missed = test(text, module, options.changes) if options.changes and not faults else []
    return 1 if faults or missed else 0


if __name__ == '__main__':
    sys.exit(main())
