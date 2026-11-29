#!/usr/bin/env bash
# The images of Lean's kernel rules (rule-images.metta) against the theorems they name.
#
# Every theorem an image names must be declared in the library check.sh checks with both
# Megalodon and mg-check, or in the Egal preamble, and every image must give the theorem
# exactly as many arguments as the theorem has binders and hypotheses.
#
#   kernel/rule-images.sh [TABLE]    (default: kernel/rule-images.metta)
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/../../../../../.." && pwd)
preamble=$root/megalodon/examples/egal/PfgEAug2022Preamble.mgs
table=${1:-$here/kernel/rule-images.metta}

python3 - "$here" "$preamble" "$table" <<'EOF'
import re, sys
here, preamble, table = sys.argv[1:4]

# The library check.sh assembles: the files it concatenates, in its own words.
check = open(f"{here}/check.sh").read()
cat = check[check.index('cat "$here/Library/Conversion.mg"'):]
cat = cat[:cat.index('> "$library"')]
files = re.findall(r'"\$here/([^"]+\.mg)"', cat)
files += [f[len('$here/'):] for f in re.findall(r'(\$here/Library/[A-Za-z]+\.mg)', check)
          if f[len('$here/'):] not in files]
sources = [(f, open(f"{here}/{f}").read()) for f in files] + [("preamble", open(preamble).read())]

def statement(name):
    for where, text in sources:
        m = re.search(r'^(?:Theorem|Axiom|Known) ' + re.escape(name) + r'\s*:\s*(.*?)\.\s*$', text,
                      re.M | re.S)
        if m:
            return where, " ".join(m.group(1).split())
    return None, None

def declared(name):
    """A term named as an argument: a definition, a parameter or a theorem."""
    return any(re.search(r'^(?:Definition|Parameter|Theorem|Axiom|Known) ' + re.escape(name) + r'\s*:',
                         text, re.M) for _, text in sources)

def top_split(s, sep):
    depth = 0
    for i in range(len(s)):
        c = s[i]
        if c == '(': depth += 1
        elif c == ')': depth -= 1
        elif depth == 0 and s.startswith(sep, i):
            return s[:i], s[i + len(sep):]
    return None

def arity(s):
    s = s.strip()
    if s.startswith('forall '):
        binder, rest = top_split(s[len('forall '):], ',')
        if ':e' in binder:
            return 2 * len(binder.split(':e')[0].split()) + arity(rest)
        return len(binder.split(':')[0].split()) + arity(rest)
    split = top_split(s, '->')
    return 1 + arity(split[1]) if split else 0

def sexprs(text):
    text = "\n".join(l.split(';', 1)[0] for l in text.splitlines())
    tokens = re.findall(r'\(|\)|"[^"]*"|[^\s()]+', text)
    out, stack = [], [[]]
    for t in tokens:
        if t == '(':
            stack.append([])
        elif t == ')':
            e = stack.pop(); stack[-1].append(e)
        else:
            stack[-1].append(t)
    return stack[0]

entries = sexprs(open(table).read())
forms = ('read', 'read-body', 'read-local', 'level', 'level-nat', 'levels', 'premise',
         'premise-under', 'needs', 'declaration', 'hypothesis')
failed, imaged, missing = [], [], []

def check_use(name, arguments, rule):
    where, stmt = statement(name)
    if stmt is None:
        failed.append(f"{rule}: {name} is declared nowhere in the checked library or the preamble")
        return
    want = arity(stmt)
    if want != len(arguments):
        failed.append(f"{rule}: {name} takes {want} arguments, the image gives {len(arguments)}")
    for a in arguments:
        if isinstance(a, list) and a and a[0] not in forms:
            check_use(a[0], a[1:], rule)
        elif isinstance(a, str) and a not in forms and not a.startswith('"'):
            if statement(a)[1] is None and not declared(a):
                failed.append(f"{rule}: {a} is declared nowhere in the checked library or the preamble")

for e in entries:
    if not isinstance(e, list) or not e: continue
    if e[0] == 'LeanRuleImage':
        rule, image, arguments = " ".join(e[1]), e[2], e[3]
        imaged.append(rule)
        if isinstance(image, str):
            check_use(image, arguments, rule)
    elif e[0] == 'LeanRuleImageMissing':
        missing.append(" ".join(e[1]))

print(f"rule images: {len(imaged)} rules imaged, {len(missing)} without an image yet")
for f in failed: print("FAIL", f)
sys.exit(1 if failed else 0)
EOF
