"""What the kernel of DeduktiComputation.module finds for a rewrite rule, step by step.

show_dedukti_rule_steps.py BINARY QUESTION, where QUESTION is a question about a rule as check_dedukti_computation.py
leaves it with --keep. The variables of the rule are constants here."""

import subprocess
import sys
from pathlib import Path

from page_programs import parse, show

binary, file = (sys.argv[1], Path(sys.argv[2]))
text = file.read_text()
at = text.rindex('(query keeps ')
head = text[:at]
rule = parse(text[at:])[0][2]
facts, names = ([], [])


def rename(t, x, c):
    return [c] if t == x else t if isinstance(t, str) else [rename(y, x, c) for y in t]


def pretty(t):
    if isinstance(t, str):
        return t.strip('"')
    k = t[0].strip('"') if isinstance(t[0], str) else ''
    if k == 'App':
        out = []
        while isinstance(t, list) and t[0] == '"App"':
            out.append(t[2])
            t = t[1]
        return '(' + ' '.join(map(pretty, [t] + out[::-1])) + ')'
    if k in ('Lam', 'Pi'):
        return f"({t[2][0][:-1]}:{pretty(t[1])} {('=>' if k == 'Lam' else '->')} {pretty(t[2][1])})"
    if k == 'Fun':
        return f'({t[1][0][:-1]} => {pretty(t[1][1])})'
    if k == 'Sort':
        return pretty(t[1])
    if k == 'Has':
        return f'{pretty(t[1])} : {pretty(t[2])}'
    if k == 'Are':
        return f'{pretty(t[1])} ~ {pretty(t[2])}'
    if k == 'Gives':
        return f'{pretty(t[2])} := {pretty(t[3])}   [{depth(t[1])}]'
    if k == 'Waits':
        return f'{pretty(t[1])} ~ {pretty(t[2])}   (waits)'
    if k == 'Each':
        return 'for all ' + t[2][0][:-1] + ':' + pretty(t[1]) + '  ' + pretty(t[2][1])
    if len(t) == 1:
        return k.split('.')[-1]
    return '(' + ' '.join(map(pretty, t)) + ')'


def ask(judgment, *args, more=''):
    program = head
    for c in names:
        program = program.replace('(object-signature)\n', f'(result-sort "{c}" "Expr")\n(object-signature)\n', 1)
    program += '\n'.join(facts) + f"\n(query {judgment} {' '.join(map(show, args))})\n"
    f = file.parent / 'step.tcalc'
    f.write_text(program)
    out = subprocess.run(['timeout', '60', binary, '--lang', 'tcalc', str(f)], capture_output=True, text=True).stdout
    line = [l for l in out.split('\n') if l.startswith('(answer ')]
    if not line:
        return None
    a = parse(line[0])[0][2]
    return a[1:] if isinstance(a, list) else []


def tell(j):
    facts.append(f'(infer "told{len(facts)}" --- {show(j)})')

wanted = []
S = ['"Nothing"']
HERE = ['"Here"']
while rule[0] != '"Arrow"':
    x, body = (rule[-1][0][:-1], rule[-1][1])
    c = f'"{x}"'
    names.append(x)
    tell(['variable', [c]])
    if rule[0] == '"Annotated"':
        wanted.append(([c], rule[1]))
        print('annotated', x, pretty(rule[1]))
    if rule[0] == '"Guarded"':
        S = ['"Both"', ['"Gives"', HERE, [c], rule[1]], S]
    rule = rename(body, x, c)

l, r = (rule[1], rule[2])
print('left ', pretty(l))
print('right', pretty(r))
print('loose', ask('loose', l) is not None)
got = ask('pattern', l)
if got is None:
    print('the left side has no type')
    sys.exit()

p, B, F = got
print('type of the left side', pretty(B))


def depth(k):
    n = 0
    while k[0] == '"Below"':
        n += 1
        k = k[1]
    return n

L, todo, n = ([], [S, F], 0)
while todo and n < 300:
    n += 1
    f = todo.pop(0)
    kind = f[0].strip('"')
    if kind == 'Nothing':
        continue
    if kind == 'Both':
        todo[:0] = [f[1], f[2]]
        continue
    print(f"  {('(under binders) ' if kind == 'Each' else '')}{pretty(f)}")
    if kind == 'Has':
        C = ask('declared', f[1])
        if C is None:
            tell(['declared', f[1], f[2]])
        else:
            todo.insert(0, ['"Are"', C[0], f[2]])
    elif kind == 'Are':
        out = ask('splits', f[1], f[2])
        if out is None:
            print('    no answer')
            sys.exit()
        todo.insert(0, out[0])
    elif kind == 'Waits':
        L.append(['"Are"', f[1], f[2]])
    elif kind == 'Gives':
        k, v, w = (f[1], f[2], f[3])
        if ask('known', k, v) is not None:
            todo.insert(0, ['"Are"', ask('expands', k, v, w)[0], w])
            continue
        tell(['fires', v, w] if not depth(k) else ['gives', k, v, w])
        todo[:0] = L
        L = []

for f in L:
    print('  stays open:', pretty(f))
    tell(['fires', f[1], f[2]])

t = ask('type', r)
print('right side has the type:', t and pretty(t[1]))
out = ask('checks', r, B)
print('checks:', out and pretty(out[0]))
if out is None:
    h = ask('head', B)
    print('wanted, computed:', h and pretty(h[0]))
    h = t and ask('head', t[1])
    print('found, computed: ', h and pretty(h[0]))
    print('the wanted type has a sort:', ask('sorted', B) is not None)

for x, A in wanted:
    print('annotation', pretty(x), pretty(A), ask('declared', x) and ask('same', ask('declared', x)[0], A) is not None)
