"""Look through the clauses of a page that computes, and through the program that it gives.

Does every clause say what it computes?  What a question gives is known.  A premise can be asked when all that it takes
is known, and then what it gives is known.  If the premises of a clause cannot all be asked in some order, or if the
conclusion gives a value that nothing determines, then the machine would have to guess it.

Is every unknown of an inference used, and none declared twice?  Do two of the pages that are joined use the same name
for a judgment or an inference?"""

import argparse
from pathlib import Path
import re

from page_programs import parse


def forms(text, head):
    return [parse(line)[0] for line in text.split('\n') if line.startswith(f'({head} ')]


def unknowns(t):
    if isinstance(t, str):
        return {t} if t.startswith('$') else set()
    return set().union(*map(unknowns, t)) if t else set()


def asked(premise):
    """The judgments that a premise asks, without those that it assumes"""
    if premise[0] in ('fresh', 'with'):
        return [q for part in premise[2:] for q in asked(part)]
    return [premise]


def guesses(text):
    """(clause, unknowns that a premise needs, unknowns that the conclusion gives) where nothing determines them"""
    takes = {}
    for mode in forms(text, 'mode'):
        inputs = next((x[1:] for x in mode[2:] if isinstance(x, list) and x[0] == 'in'), None)
        if inputs is not None:
            takes[mode[1]] = {int(x[2:]) if x.startswith('$p') else int(x) for x in inputs}

    def parts(judgment, given):
        places = takes.get(judgment[0], set())
        return set().union(*(unknowns(a) for i, a in enumerate(judgment[1:]) if (i in places) == given), set())

    for clause in forms(text, 'infer'):
        end = clause.index('---')
        declared = clause[2] if (isinstance(clause[2], list) and clause[2] and isinstance(clause[2][0], list)
                                 and str(clause[2][0][0]).startswith('$')) else None
        own = {x[0] for x in declared or []}
        conclusion = clause[end + 1]
        known = parts(conclusion, True) if conclusion[0] in takes else set()
        waiting = [q for premise in clause[3 if declared else 2:end] for q in asked(premise) if q[0] in takes]
        while ready := [q for q in waiting if not parts(q, True) & own - known]:
            for q in ready:
                known |= unknowns(q[1:])
                waiting.remove(q)
        needed = set().union(*(parts(q, True) for q in waiting), set()) & own - known
        given = parts(conclusion, False) & own - known
        if waiting or given:
            yield clause[1], needed, given


def blocks(kind, text):
    return re.findall(kind + r' \{(.*?)\n    \}', text, re.S)


def inferences(text):
    """(name, declared unknowns, everything else) for the inferences of a page"""
    for name, whole in re.findall(r'^ +(\w+)(?:\[[^\]]*\])? \. ([^;]*);', '\n'.join(blocks('Inferences', text)), re.M):
        if '|-' in whole:
            bar = re.search(r'\|(?!-)', whole)
            at = bar.start() if bar else whole.index('|-')
            yield name, [p.split(':')[0].strip() for p in whole[:at].split(',') if ':' in p], whole[at:]


def faults(pages):
    seen = {}
    for page in pages:
        text = re.sub(r'--.*', '', page.read_text(encoding='utf-8'))
        for name, declared, rest in inferences(text):
            rest = re.sub(r'"[^"]*"', ' ', rest)
            for x in sorted(set(declared)):
                if not re.search(rf'(?<!\w){re.escape(x)}(?!\w)', rest):
                    yield f'{page.name}: {name} does not use {x}'
                if declared.count(x) > 1:
                    yield f'{page.name}: {name} declares {x} twice'
        names = set()
        for kind, name in (('Judgments', r'^\s*(\w+)\('), ('Inferences', r'^\s*(\w+)(?:\[[^\]]*\])? \.')):
            for block in blocks(kind, text):
                names |= {(kind, x) for x in re.findall(name, block, re.M)}
        for kind, name in sorted(names):
            if (kind, name) in seen:
                yield f'{name} stands under {kind} in {seen[kind, name]} and in {page.name}'
            seen[kind, name] = page.name


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('program', type=Path, help='the page as it was compiled')
    parser.add_argument('pages', type=Path, nargs='*', help='the page and those that are joined with it')
    args = parser.parse_args()
    text = args.program.read_text(encoding='utf-8')
    found = [f'{name} has to guess {" ".join(sorted(needed | given))}' for name, needed, given in guesses(text)]
    found += faults(args.pages)
    print(f'{len(forms(text, "infer"))} clauses, {len(found)} faults')
    if found:
        raise SystemExit('\n'.join(found))


if __name__ == '__main__':
    main()
