"""Ask the checker generated from LeanLevelEquality.module about equations between universe levels.

Every written proof of an equation that holds must be accepted with that very equation as its statement.
Each wrong proof stands beside a right one that differs from it in one place."""

import argparse
import itertools
import json
from pathlib import Path
import random
import re
import subprocess
import tempfile

from lean_level_proofs import equal, imax, itself, larger, par, params, proof, prove, succ, text, zero

MODULES = Path(__file__).resolve().parents[2] / 'module'

# A closed statement: an equation below the declarations of its parameters.
QUESTIONS = '''import "LeanLevelEquality.module" as levels
Module LevelQuestions {
  Theory Questions() {
    levels.LeanWithLevels()
    Types { Claim; }
    Terms {
      ForAll . ^u.c:[Level -> Claim] |- "ForAll" c : Claim;
      Same . l:Level, m:Level |- "Same" l m : Claim;
    }
    Judgments { holds(Claim); }
    Inferences {
      level ::= _ ≈ _;
      ForAll . c:Level -> Claim | fresh u:Level with u ≈ u in { holds(?c[u]) }
        |- holds((ForAll ^u.?c[u]));
      Same . l:Level, m:Level | l ≈ m |- holds((Same l m));
    }
  }
  theory Questions()
}
'''


def compile_page(binary, compiler, directory):
    source, target, driver = (directory / f'questions.{end}' for end in ('module', 'tcalc', 'metta'))
    source.write_text(QUESTIONS, encoding='utf-8')
    quote = lambda path: json.dumps(str(path), ensure_ascii=False)
    driver.write_text(f'''!(import! &self {quote(compiler)})
!(case (gslt:compile-with-proofs {quote(source)} "Questions" (LCons {quote(MODULES)} LNil))
  (((Compiled $rules $frames $text) (fs:write {quote(target)} $text))
   ($bad $bad)))
''', encoding='utf-8')
    result = subprocess.run([binary, '--lang', 'petta', driver], text=True, capture_output=True, cwd=directory)
    if not target.is_file():
        raise RuntimeError(f'Compilation failed: {result.stdout[-400:]} {result.stderr[-400:]}')
    return target.read_text(encoding='utf-8')


def closed(names, evidence):
    evidence = proof('Same', evidence)
    for u in reversed(names):
        evidence = proof('ForAll', f'({u}. (h_{u}. {evidence}))')
    return evidence


def statement(names, l, m):
    claim = f'("Same" {text(l)} {text(m)})'
    for u in reversed(names):
        claim = f'("ForAll" ({u}. {claim}))'
    return claim


def ask(binary, page, directory, questions):
    """Give each proof with the statement it is meant to show, and return the verdicts."""
    program = directory / 'levels.tcalc'
    program.write_text('(budget 100000000)\n' + page + '\n' + ''.join(
        f'(query holds {evidence} (out {claim}))\n' for evidence, claim in questions), encoding='utf-8')
    result = subprocess.run([binary, '--lang', 'tcalc', program], text=True, capture_output=True)
    verdicts = re.findall(r'^\(queried holds (\w+)\)$', result.stdout, re.M)
    if len(verdicts) != len(questions) or set(verdicts) - {'answered', 'refused'}:
        raise RuntimeError(f'{len(questions)} questions, verdicts {verdicts[-3:]}: {result.stderr[-400:]}')
    return verdicts


def level(rng, depth, names):
    kind = rng.random()
    if not depth or kind < .25:
        return par(rng.choice(names)) if rng.random() < .75 else zero
    if kind < .45:
        return succ(level(rng, depth - 1, names))
    return (larger if kind < .7 else imax)(level(rng, depth - 1, names), level(rng, depth - 1, names))


def equations(count, seed):
    u, v, w = map(par, 'uvw')
    one = succ(zero)
    yield imax(u, zero), zero
    yield imax(one, u), u
    yield imax(u, u), u
    yield larger(u, v), larger(v, u)
    yield imax(u, imax(v, w)), imax(larger(u, v), w)
    yield succ(larger(u, zero)), larger(one, succ(u))
    yield larger(u, succ(succ(succ(u)))), succ(succ(succ(u)))
    rng, found = random.Random(seed), 0
    while found < count:
        names = ['u', 'v', 'w'][:rng.randint(1, 3)]
        l, m = level(rng, 3, names), level(rng, 3, names)
        if l != m and equal(l, m):
            found += 1
            yield l, m


def different(count, seed):
    """Levels that differ get no proof."""
    rng, found = random.Random(seed), 0
    while found < count:
        names = ['u', 'v'][:rng.randint(1, 2)]
        l, m = level(rng, 3, names), level(rng, 3, names)
        if not equal(l, m):
            found += 1
            if prove(l, m) is not None:
                raise RuntimeError(f'A proof of {text(l)} = {text(m)}')
        elif prove(l, m) is None:
            raise RuntimeError(f'No proof of {text(l)} = {text(m)}')


def paired():
    """(label, right, wrong), each a proof with its parameters, its two levels."""
    u, v = par('u'), par('v')
    one, hu, hv = succ(zero), 'h_u', 'h_v'
    yield ('another statement', (['u', 'v'], prove(larger(u, v), larger(v, u)), larger(u, v), larger(v, u)),
           (['u', 'v'], prove(larger(u, v), larger(v, u)), larger(u, v), u))
    yield ('imax is no maximum', (['u', 'v'], proof('IMaxSucc', hu, hv), imax(u, succ(v)), larger(u, succ(v))),
           (['u', 'v'], proof('IMaxSucc', hu, hv), imax(u, v), larger(u, v)))
    yield ('the order of imax', (['u'], proof('IMaxZero', hu), imax(u, zero), zero),
           (['u'], proof('IMaxZero', hu), imax(zero, u), zero))
    yield ('a level above another', (['u'], proof('SuccAbove', hu), larger(u, succ(u)), succ(u)),
           (['u'], proof('SuccAbove', hu), larger(u, succ(u)), u))
    yield ('a declared parameter', (['u'], hu, u, u), (['u'], 'h_v', u, u))
    yield ('the proof of its own parameter', (['u', 'v'], hu, u, u), (['u', 'v'], hv, u, u))
    yield ('zero is no parameter', ([], proof('Zero'), zero, zero), (['u'], proof('Zero'), u, u))

    def cases(at_zero, above):
        """imax 1 u = u, by cases on u."""
        return proof('LevelCases', '(x. ("lean:imax" ("lean:succ" ("lean:zero")) x))', '(x. x)', hu, at_zero,
                     f'(n. (h_n. {above}))')

    n = par('n')
    zero_case = prove(imax(one, zero), zero)
    above = prove(imax(one, succ(n)), succ(n))
    right = (['u'], cases(zero_case, above), imax(one, u), u)
    yield 'both cases', right, (['u'], cases(zero_case, itself(succ(n))), imax(one, u), u)
    yield 'the case of zero', right, (['u'], cases(itself(zero), above), imax(one, u), u)
    yield 'the variable of a case', right, (['u'], cases(zero_case, above.replace('h_n', hu)), imax(one, u), u)

    # Zero and one agree in no case: a proof that uses the declaration of the case for zero is refused.
    def constant(at_zero, above):
        return proof('LevelCases', '(x. ("lean:succ" ("lean:zero")))', '(x. ("lean:succ" x))', hu, at_zero,
                     f'(n. (h_n. {above}))')
    yield ('a level that does not depend on the parameter',
           (['u'], proof('LevelCases', '(x. x)', '(x. x)', hu, proof('Zero'), '(n. (h_n. ("proof:Succ" h_n)))'), u, u),
           (['u'], constant(itself(one), '("proof:Succ" ("proof:Succ" h_n))'), one, succ(u)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--compiler', type=Path, required=True,
                        help='MeTTa library that provides gslt:compile-with-proofs')
    parser.add_argument('--count', type=int, default=30, help='random equations')
    parser.add_argument('--seed', type=int, default=1)
    args = parser.parse_args()
    different(1500, args.seed)
    questions, wanted, labels = [], [], []
    for l, m in equations(args.count, args.seed):
        names = sorted(params(l) | params(m))
        evidence = prove(l, m)
        if evidence is None:
            raise RuntimeError(f'No proof of {text(l)} = {text(m)}')
        questions.append((closed(names, evidence), statement(names, l, m)))
        wanted.append('answered')
        labels.append(f'{text(l)} = {text(m)}')
    for label, right, wrong in paired():
        for verdict, (names, evidence, l, m) in (('answered', right), ('refused', wrong)):
            questions.append((closed(names, evidence), statement(names, l, m)))
            wanted.append(verdict)
            labels.append(f'{label} ({verdict})')
    with tempfile.TemporaryDirectory() as work:
        directory, binary = Path(work), args.binary.resolve()
        page = compile_page(binary, args.compiler.resolve(), directory)
        verdicts = ask(binary, page, directory, questions)
    failed = [f'{label}: {verdict}' for label, want, verdict in zip(labels, wanted, verdicts) if verdict != want]
    print(f'{len(questions) - len(failed)} passed, {len(failed)} failed')
    if failed:
        raise SystemExit('\n'.join(failed))


if __name__ == '__main__':
    main()
