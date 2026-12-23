"""Exercise the checker generated from LeanConstants.module on higher-order proof terms."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile


def proof(label, *args):
    return '("proof:' + label + '"' + ''.join(' ' + arg for arg in args) + ')'


def bind(var, name, body):
    return f'({var}. ({name}. {body}))'


def extend(decl, name, rest):
    return proof('Extend', decl, bind(name, 'has' + name, rest))


def reference(name, *levels):
    head = proof('Start', 'has' + name)
    equal = proof('SameStart', 'has' + name)
    for level in levels:
        head = proof('Level', head, level)
        equal = proof('SameLevel', equal, level)
    return proof('Constant', head, equal)


def identity(policy):
    sort = proof('SortEq', 'hu')
    a = proof('Var', 'ha')
    x = proof('Var', 'hx')
    ty = proof('Pi', sort, bind('a', 'ha', proof('Pi', a, bind('x', 'hx', a))))
    body = proof('Lam', sort, bind('a', 'ha', proof('Lam', a, bind('x', 'hx', x))))
    return proof('Polymorphic', bind('u', 'hu', proof('Definition', policy, ty, body)))


def cases():
    sealed, opened = '("Sealed")', '("Open")'
    end = proof('EmptyArticle', sealed)
    done = proof('EmptyArticle', opened)
    zero = proof('Zero')
    prop = proof('SortEq', zero)
    axiom = proof('Axiom', prop)
    q = reference('Q')
    value = reference('q')
    theorem = proof('Theorem', opened, q, value)
    applied = proof('App', proof('App', reference('id', zero), q), value)

    def with_q(rest):
        return extend(axiom, 'Q', extend(proof('Axiom', q), 'q', rest))

    def use(decl, name, result):
        return with_q(extend(decl, name, extend(proof('Theorem', opened, q, result), 'th', done)))

    def unfold(name):
        step = proof('Unfold', proof('Start', 'has' + name))
        return proof('Trans', step, proof('Symm', step))

    definition = proof('Definition', opened, q, value)
    opaque = proof('Opaque', opened, q, value)
    yield 'empty', 'checked', end, sealed
    yield 'polymorphic identity', 'checked', extend(identity(sealed), 'id', end), sealed
    yield 'explicit assumptions', 'checked', with_q(done), opened
    yield 'earlier proof', 'checked', use(theorem, 'lemma', reference('lemma')), opened
    yield 'opaque reference', 'checked', use(opaque, 'hidden', reference('hidden')), opened
    yield 'definition unfolds', 'checked', use(definition, 'f', unfold('f')), opened
    yield 'instantiated identity', 'checked', with_q(extend(identity(opened), 'id',
        extend(proof('Theorem', opened, q, applied), 'th', done))), opened

    yield 'sealed axiom', 'checked', extend(axiom, 'Q', end), None
    yield 'policy switch inside article', 'checked', extend(identity(sealed), 'id', done), None
    yield 'opaque unfolding', 'checked', use(opaque, 'hidden', unfold('hidden')), None
    yield 'theorem unfolding', 'checked', use(theorem, 'lemma', unfold('lemma')), None
    yield 'assumption unfolding', 'checked', with_q(extend(
        proof('Theorem', opened, q, unfold('q')), 'th', done)), None
    yield 'body of wrong type', 'admitted', proof('Definition', sealed, prop, prop), None
    yield 'theorem of higher sort', 'admitted', proof('Theorem', sealed, prop, prop), None
    yield 'missing level', 'checked', with_q(extend(identity(opened), 'id',
        extend(proof('Theorem', opened, q, reference('id')), 'th', done))), None
    yield 'extra level', 'checked', with_q(extend(
        proof('Theorem', opened, q, reference('q', zero)), 'th', done)), None
    yield 'wrong issued type', 'checked', with_q(extend(
        proof('Theorem', opened, q, q), 'th', done)), None

    # These are well-formed proofs of other judgments. Neither one issues a constant.
    var = proof('Var', 'hx')
    for label, proposed in [('local axiom', proof('Axiom', var)),
                            ('local definition', proof('Definition', sealed, prop, var))]:
        forged = proof('Constant', proof('Start', proposed), proof('SameStart', proposed))
        yield label, 'eq', proof('Lam', prop, bind('x', 'hx', forged)), None
    other = proof('Constant', proof('Start', 'hasQ'), proof('SameStart', 'hasq'))
    yield 'mixed names', 'checked', with_q(extend(
        proof('Theorem', opened, q, other), 'th', done)), None

    # Check the exact article. Binder spelling may change. The binding
    # occurrence, value, policy and order of declarations may not.
    prop_term = '("lean:sort" ("lean:zero"))'
    type_term = '("lean:sort" ("lean:succ" ("lean:zero")))'
    def assumptions(first, second):
        return (f'("Publish" ("Says" {first} ("Assumed")) '
                f'(a. ("Publish" ("Says" {second} ("Assumed")) (b. ("End")))))')

    a = '("Const" ("Declared" a))'
    proof_of_two = with_q(done)
    claims = assumptions(prop_term, a)
    yield 'exact two declarations', 'checked', f'{proof_of_two} (out {opened} {claims})', opened
    yield 'changed first sort', 'checked', (
        f'{proof_of_two} (out {opened} {assumptions(type_term, a)})'), None
    yield 'different second type', 'checked', (
        f'{proof_of_two} (out {opened} {assumptions(prop_term, prop_term)})'), None
    yield 'different requested policy', 'checked', f'{proof_of_two} (out {sealed} {claims})', None
    yield 'truncated declaration list', 'checked', f'{proof_of_two} (out {opened} ("End"))', None

    def identity_term(bound):
        ty = '("lean:pi" ("lean:sort" level) (A. ("lean:pi" A (x. A))))'
        body = f'("lean:lam" ("lean:sort" level) (A. ("lean:lam" A (x. {bound}))))'
        scheme = f'("ForLevels" (level. ("Says" {ty} ("Defined" {body}))))'
        return f'("Publish" {scheme} (constant. ("End")))'

    library = extend(identity(sealed), 'id', end)
    yield 'identity up to renaming', 'checked', f'{library} (out {sealed} {identity_term("x")})', sealed
    yield 'changed bound variable', 'checked', f'{library} (out {sealed} {identity_term("A")})', None

    yield from paired_cases()


def paired_cases():
    """Compare nearly identical derivations, varying one premise or scope."""
    sealed, opened = '("Sealed")', '("Open")'
    end, done = proof('EmptyArticle', sealed), proof('EmptyArticle', opened)
    zero = proof('Zero')
    one = proof('Succ', zero)
    prop, type0 = proof('SortEq', zero), proof('SortEq', one)

    def pair(label, right, wrong, policy, judgment='checked'):
        yield label + ' (valid)', judgment, right, policy
        yield label + ' (invalid)', judgment, wrong, None

    def pi(domain, var, body):
        return proof('Pi', domain, bind(var, 'h' + var, body))

    def scheme(body):
        return proof('Polymorphic', bind('u', 'hu', body))

    false = pi(prop, 'p', proof('Var', 'hp'))
    axiom = proof('Axiom', false)
    def assume(policy, tail):
        use = proof('Definition', policy, false, reference('a'))
        return extend(axiom, 'a', extend(use, 'd', tail))

    yield from pair('explicit inconsistency', assume(opened, done), assume(sealed, end), opened)
    yield from pair('changing the tail policy', assume(opened, done), assume(opened, end), opened)
    poly_axiom = scheme(proof('Axiom', proof('SortEq', 'hu')))
    yield from pair('polymorphic assumption', extend(poly_axiom, 'A', done),
                    extend(poly_axiom, 'A', end), opened)
    use = proof('Definition', opened, false, reference('a'))
    yield from pair('self reference', extend(axiom, 'a', extend(use, 'd', done)),
                    extend(use, 'a', done), opened)

    def at(level):
        application = proof('App', reference('id', level), prop)
        use_id = proof('Definition', sealed, pi(prop, 'x', prop), application)
        return extend(identity(sealed), 'id', extend(use_id, 'f', end))

    yield from pair('universe of Prop in id', at(one), at(zero), sealed)
    yield from pair('universe of Prop', proof('Definition', sealed, type0, prop),
                    proof('Definition', sealed, prop, prop), sealed, 'admitted')
    sort = proof('SortEq', 'hu')
    valid = proof('Definition', sealed, proof('SortEq', proof('Succ', 'hu')), sort)
    yield from pair('unbound level variable', scheme(valid), valid, sealed, 'admitted')
    yield from pair('universe of Sort u', scheme(valid), scheme(proof('Definition', sealed, sort, sort)),
                    sealed, 'admitted')

    q = reference('Q')
    through = proof('Conv', proof('Symm', proof('Unfold', proof('Start', 'hasD'))), q)

    def defining(decl):
        checked = proof('Definition', opened, reference('D'), through)
        return extend(proof('Axiom', prop), 'Q', extend(decl, 'D', extend(checked, 'e', done)))

    transparent = defining(proof('Definition', opened, type0, prop))
    yield from pair('conversion through opaque', transparent,
                    defining(proof('Opaque', opened, type0, prop)), opened)
    yield from pair('conversion through axiom', transparent, defining(proof('Axiom', type0)), opened)

    def two(ty, term):
        a = proof('Axiom', ty)
        tail = extend(proof('Definition', opened, ty, term), 'd', done)
        return extend(proof('Axiom', prop), 'Q', extend(a, 'a', extend(a, 'b', tail)))

    def irrelevant(ty):
        step = proof('ProofIrrel', ty, reference('a'), reference('b'))
        return proof('Trans', step, proof('Symm', step))

    yield from pair('proof versus proposition', two(q, irrelevant(q)),
                    two(prop, irrelevant(prop)), opened)
    wrong = proof('Constant', proof('Start', 'hasa'), proof('SameStart', 'hasb'))
    yield from pair('distinct constants of one type', two(q, reference('a')), two(q, wrong), opened)

    p, x = proof('Var', 'hp'), proof('Var', 'hx')
    ty = pi(prop, 'p', pi(p, 'x', p))
    body = proof('Lam', prop, bind('p', 'hp', proof('Lam', p, bind('x', 'hx', x))))
    yield from pair('scope of x', proof('Definition', sealed, ty, body),
                    proof('Definition', sealed, ty, x), sealed, 'admitted')

    def infer_false(term):
        value = proof('Lam', prop, bind('p', 'hp', term))
        return extend(axiom, 'a', extend(proof('Definition', opened, false, value), 'f', done))

    bad = proof('Axiom', p)
    yield from pair('local axiom inside article', infer_false(proof('App', reference('a'), p)),
                    infer_false(proof('Constant', proof('Start', bad), proof('SameStart', bad))), opened)
    def copy(level):
        ty = pi(level, 'a', pi(proof('Var', 'ha'), 'x', proof('Var', 'ha')))
        return proof('Definition', sealed, ty, reference('id', 'hu'))

    yield from pair('different universe scopes',
                    extend(identity(sealed), 'id', extend(scheme(copy(sort)), 'c', end)),
                    extend(identity(sealed), 'id', extend(copy(prop), 'c', end)), sealed)


def ask(binary, code, directory, judgment, evidence):
    query = directory / 'query.tcalc'
    query.write_text(code + f'\n(query {judgment} {evidence})\n')
    proc = subprocess.run([binary, '--lang', 'tcalc', query], text=True,
                          capture_output=True, check=True)
    replies = re.findall(r'^\(queried (\S+) (\w+)\)$', proc.stdout, re.M)
    answers = [s for s in proc.stdout.splitlines() if s.startswith('(answer ')]
    if replies == [(judgment, 'refused')] and not answers:
        return None
    if replies == [(judgment, 'answered')] and len(answers) == 1:
        return answers[0]
    raise RuntimeError(f'No unique checker decision for {judgment}: {proc.stderr[-300:]} {replies}')


def run(binary, page, directory):
    code = page.read_text()
    passed = 0
    failed = []
    for label, judgment, evidence, expected in cases():
        result = ask(binary, code, directory, judgment, evidence)
        if expected is None:
            good = result is None
        else:
            good = result and result.startswith(f'(answer {judgment} (arguments {expected} ')
        if good:
            passed += 1
        else:
            failed.append(label)
    print(f'{passed} passed, {len(failed)} failed')
    if failed:
        raise SystemExit(', '.join(failed))


def compile_page(binary, compiler, directory, modules, label, content):
    import json
    source = directory / f'{label}.module'
    target = directory / f'{label}.tcalc'
    driver = directory / f'{label}.metta'
    source.write_text(content)
    quote = lambda path: json.dumps(str(path), ensure_ascii=False)
    driver.write_text(f'''!(import! &self {quote(compiler)})
!(case (gslt:compile-with-proofs {quote(source)} "Constants" (LCons {quote(modules)} LNil))
  (((Compiled $rules $frames $text) (fs:write {quote(target)} $text))
   ($bad $bad)))
''')
    result = subprocess.run([binary, '--lang', 'petta', driver], text=True,
                            capture_output=True, check=True, cwd=directory)
    if not target.is_file() or not target.stat().st_size:
        raise RuntimeError(f'Compilation failed for {label}: {result.stdout[-300:]}')
    return target


def source_tests(binary, compiler, directory):
    modules = Path(__file__).resolve().parents[2] / 'module'
    code = (modules / 'LeanConstants.module').read_text()

    def build(label, text):
        return compile_page(binary, compiler, directory, modules, label, text)

    original = build('original', code)
    run(binary, original, directory)
    # Removing unfolding must affect a valid proof that actually uses it.
    start = code.index('      Unfold .')
    without = build('without', code[:start] + code[code.index(';', start) + 1:])
    for label, judgment, evidence, _ in cases():
        if label == 'definition unfolds' and ask(binary, without.read_text(), directory,
                                                judgment, evidence) is not None:
            raise RuntimeError('Unfold deletion had no effect')

    # A proposal must never create a name. Weakening this premise changes
    # which arguments the compiler records, so the forged proof supplies the name.
    needle = '| issued(c, S) |-'
    if code.count(needle) != 2:
        raise RuntimeError('Review the issuance mutation against the current source')
    weak = build('weak', code.replace(needle, '| admitted((Open), S) |-'))
    local = proof('Axiom', proof('Var', 'hx'))
    name = '("lean:anonymous")'
    bad = proof('Constant', proof('Start', name, local), proof('SameStart', name, local))
    term = proof('Lam', proof('SortEq', proof('Zero')), bind('x', 'hx', bad))
    result = ask(binary, weak.read_text(), directory, 'eq', term)
    if not result or '("lean:pi" ("lean:sort" ("lean:zero")) (x. x))' not in result:
        raise RuntimeError('The weaker source no longer exhibits the local axiom counterexample')
    if ask(binary, original.read_text(), directory, 'eq', term) is not None:
        raise RuntimeError('Local axiom escaped its scope')
    print('Both source mutations distinguished')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('page', type=Path, nargs='?', help='output of compile-with-proofs for Constants()')
    parser.add_argument('--compiler', type=Path, help='MeTTa library providing gslt:compile-with-proofs')
    args = parser.parse_args()
    if bool(args.page) == bool(args.compiler):
        parser.error('Supply either the compiled page or --compiler')
    with tempfile.TemporaryDirectory() as work:
        if args.compiler:
            source_tests(args.binary.resolve(), args.compiler.resolve(), Path(work))
        else:
            run(args.binary.resolve(), args.page, Path(work))


if __name__ == '__main__':
    main()
