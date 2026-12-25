"""The program that a page gives, and questions to it."""

import json
from pathlib import Path
import re
import subprocess

MODULES = Path(__file__).resolve().parents[2] / 'module'


def compile_page(binary, compiler, page, directory, theory='Kernel', strategy='Answers'):
    """The program for THEORY() of a page, asked as its Strategy block says"""
    target, driver = directory / 'kernel.tcalc', directory / 'compile.metta'
    quote = lambda path: json.dumps(str(path), ensure_ascii=False)
    driver.write_text(f'''!(import! &self {quote(compiler / 'tcalc_gslt_proofs.metta')})
!(import! &self {quote(compiler / 'gslt/interpretation/computed_judgments.metta')})
!(case (gslt:compile-computing {quote(MODULES / page)} "{theory}" LNil "{strategy}")
  (((Compiled $rules $frames $text $left) (fs:write {quote(target)} $text))
   ($bad $bad)))
''', encoding='utf-8')
    result = subprocess.run([binary, '--lang', 'petta', driver], text=True, capture_output=True, cwd=directory)
    if not target.is_file():
        raise RuntimeError(f'Compilation failed: {result.stdout[-400:]} {result.stderr[-400:]}')
    return target.read_text(encoding='utf-8')


def add_arguments(parser):
    parser.add_argument('binary', type=Path, help='CeTTa')
    parser.add_argument('--compiler', type=Path,
                        help='directory of the MeTTa library that provides gslt:compile-computing')
    parser.add_argument('--program', type=Path, help='the page as it was compiled before')


def program(parser, args, page, directory):
    if not args.compiler and not args.program:
        parser.error('either --compiler or --program is needed')
    return (args.program.read_text(encoding='utf-8') if args.program
            else compile_page(args.binary.resolve(), args.compiler.resolve(), page, directory))


# A term of the calculus: a name is a string, everything else a list. A binder is ['x.', body].

def parse(text, i=0):
    """The form that begins at i, and where it ends"""
    while text[i].isspace():
        i += 1
    if text[i] == '(':
        out, i = [], i + 1
        while True:
            while text[i].isspace():
                i += 1
            if text[i] == ')':
                return out, i + 1
            x, i = parse(text, i)
            out.append(x)
    j = i
    if text[i] == '"':
        j = text.index('"', i + 1) + 1
    else:
        while j < len(text) and not text[j].isspace() and text[j] not in '()':
            j += 1
    return text[i:j], j


def show(t):
    return t if isinstance(t, str) else '(' + ' '.join(map(show, t)) + ')'


def distinct(t, names=None, count=None):
    """The same term, where no two binders have the same name"""
    names, count = names or {}, count if count is not None else [0]
    if isinstance(t, str):
        return names.get(t, t)
    if len(t) == 2 and isinstance(t[0], str) and t[0].endswith('.'):
        count[0] += 1
        x = f'b{count[0]}'
        return [x + '.', distinct(t[1], {**names, t[0][:-1]: x}, count)]
    return [distinct(x, names, count) for x in t]


def ask(binary, text, file, seconds=60):
    """The verdict on the question at the end of a program, and the outputs of its first answer"""
    file.write_text(text, encoding='utf-8')
    try:
        result = subprocess.run([binary, '--lang', 'tcalc', file], capture_output=True, timeout=seconds)
    except subprocess.TimeoutExpired:
        return 'time', None
    out = result.stdout.decode('utf-8', 'replace')
    said = re.findall(r'^\(queried \S+ (\w+)\)$', out, re.M)
    if not said:
        return f'exit {result.returncode}: {out[-200:].strip()} {result.stderr[-200:].decode("utf-8", "replace")}', None
    answers = [line for line in out.split('\n') if line.startswith('(answer ')]
    if said[-1] != 'answered' or not answers:
        return said[-1], None
    answer = distinct(parse(answers[0])[0][2])
    return said[-1], answer[1:] if isinstance(answer, list) else []
