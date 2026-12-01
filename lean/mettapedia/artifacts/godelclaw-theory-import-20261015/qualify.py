"""Reproducible import inventory and qualification checks for the pinned bundle."""
from pathlib import Path
import hashlib
import difflib
import json
import re
import subprocess
import sys

ART = Path(__file__).resolve().parent
ROOT = ART.parents[1]
SOURCE = Path('/home/oruzi/repos/MeTTapedia')
PIN = '57b38e6b7862c90f5a9016922653619ef2d2bfd6'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write(name, data):
    (ART / name).write_text(json.dumps(data, indent=2) + '\n')


def git(*args):
    return subprocess.check_output(['git', '-c', f'safe.directory={SOURCE}',
                                    '-C', str(SOURCE), *args])


def stripped(source):
    depth = 0
    out = []
    i = 0
    while i < len(source):
        if source[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth and source[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth:
            if source[i] == '\n':
                out.append('\n')
            i += 1
        elif source[i:i+2] == '--':
            end = source.find('\n', i)
            if end < 0:
                break
            i = end
        else:
            out.append(source[i])
            i += 1
    assert depth == 0
    return ''.join(out)


def imports(source):
    return re.findall(r'^import\s+(\S+)', stripped(source), re.M)


def inventory():
    prefixes = ['CogArch/Attention', 'CogArch/Memory',
                'ProbabilityTheory/MarkovChain', 'Algorithms/Retrieval',
                'PLN/Bridges/CogArch']
    entries = git('ls-tree', '-r', '--name-only', PIN,
                  'lean/mettapedia/Mettapedia').decode().splitlines()
    selected = [p for p in entries if any(
        p == 'lean/mettapedia/Mettapedia/' + pre + '.lean' or
        p.startswith('lean/mettapedia/Mettapedia/' + pre + '/')
        for pre in prefixes)]
    selected += ['lean/mettapedia/Mettapedia/Logic/MarkovLogicLocalQueryApproximation.lean',
                 'lean/mettapedia/Mettapedia/Logic/MarkovLogicLocalQueryAudit.lean']
    records = []
    for source_path in sorted(selected):
        rel = source_path.removeprefix('lean/mettapedia/').replace('CogArch', 'CognitiveArchitecture')
        source = git('show', f'{PIN}:{source_path}')
        expected = source.decode().replace('CogArch', 'CognitiveArchitecture').encode()
        actual = (ROOT / rel).read_bytes()
        comments_only = actual != expected and re.sub(r'\s+', ' ', stripped(actual.decode())) == re.sub(r'\s+', ' ', stripped(expected.decode()))
        assert actual == expected or comments_only, f'unrecorded code adaptation: {rel}'
        if comments_only:
            (ART / (target_patch_name := rel.replace('/', '_') + '.patch')).write_text(''.join(
                difflib.unified_diff(expected.decode().splitlines(True), actual.decode().splitlines(True),
                                     fromfile='pinned-namespace-adapted', tofile=rel)))
        records.append({'source_path': source_path, 'target_path': rel,
                        'source_sha256': digest(source), 'target_sha256': digest(actual),
                        'adaptation': ('CogArch -> CognitiveArchitecture' if source != expected else 'none') +
                                      ('; comment clarification' if comments_only else ''),
                        'comment_patch': target_patch_name if comments_only else None,
                        'role': 'documentation' if rel.endswith('.md') else
                                'audit' if rel.endswith('Audit.lean') else 'production'})
    production = [r['target_path'][:-5].replace('/', '.') for r in records if r['role'] == 'production']
    write('PROVENANCE.json', {'source_commit': PIN, 'source_repo': str(SOURCE), 'files': records})
    write('TARGETS.json', production)
    audit = []
    for module in production:
        code = stripped((ROOT / (module.replace('.', '/') + '.lean')).read_text())
        forbidden = [{'line': n, 'text': line.strip()} for n, line in enumerate(code.splitlines(), 1)
                     if re.search(r'\b(?:sorry|axiom|native_decide|unsafe|partial)\b|_wanted|(?:\bby\s+|;\s*|=>\s*)admit\s*$|^\s*admit\s*$', line)]
        audit.append({'module': module,
                      'named_theorems': len(re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?theorem\s+\S+', code, re.M)),
                      'forbidden': forbidden,
                      'admit_identifier_lines': [n for n, line in enumerate(code.splitlines(), 1)
                                                if re.search(r'\badmit\b', line)]})
    write('SOURCE_AUDIT.json', audit)
    assert not any(r['forbidden'] for r in audit)
    template = (ROOT / 'artifacts/wellbeing-evidence-20261010/Audit.lean').read_text()
    header_end = template.index('import Lean.Util.CollectAxioms')
    template = '\n'.join('import ' + m for m in production) + '\n' + template[header_end:]
    lo = template.index('  let modules := #[')
    hi = template.index('\n  let allowed', lo)
    template = template[:lo] + '  let modules := #[\n    ' + ',\n    '.join('`' + m for m in production) + ']' + template[hi:]
    (ART / 'Audit.lean').write_text(template)
    print('Inventoried', len(records), 'files;', len(production), 'production modules;',
          sum(r['named_theorems'] for r in audit), 'named theorems; forbidden: 0')


def closure():
    pending = json.loads((ART / 'TARGETS.json').read_text())
    seen = {}
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        path = ROOT / (module.replace('.', '/') + '.lean')
        if not path.exists():
            assert not module.startswith('Mettapedia.'), f'missing local dependency: {module}'
            continue
        data = path.read_bytes()
        seen[module] = {'path': str(path.relative_to(ROOT)), 'sha256': digest(data)}
        pending.extend(imports(data.decode()))
    return seen


def snapshot(label):
    sources = closure()
    for path in ['lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        sources[path] = {'path': path, 'sha256': digest((ROOT/path).read_bytes())}
    write('SOURCES_' + label + '.json', sources)
    objects = {}
    for module in closure():
        for suffix in ['olean', 'ilean']:
            rel = '.lake/build/lib/lean/' + module.replace('.', '/') + '.' + suffix
            if (ROOT/rel).exists():
                objects[rel] = digest((ROOT/rel).read_bytes())
    write('OBJECTS_' + label + '.json', objects)
    print('Snapshot', label, ':', len(sources)-3, 'local dependency modules;', len(objects), 'objects')


def compare(before, after):
    a = json.loads((ART / ('SOURCES_' + before + '.json')).read_text())
    b = json.loads((ART / ('SOURCES_' + after + '.json')).read_text())
    changed = sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k))
    write('SOURCE_CHANGES.json', changed)
    print('Source changes between', before, 'and', after, ':', changed)
    assert not changed


def compare_source():
    owned = set(json.loads((ART / 'TARGETS.json').read_text()))
    comparison = []
    for module, record in closure().items():
        if module in owned:
            continue
        source_path = 'lean/mettapedia/' + record['path'].replace('CognitiveArchitecture', 'CogArch')
        original = git('show', f'{PIN}:{source_path}').decode().replace('CogArch', 'CognitiveArchitecture')
        local = (ROOT / record['path']).read_text()
        status = 'identical' if original == local else 'comments_only' if re.sub(r'\s+', ' ', stripped(original)) == re.sub(r'\s+', ' ', stripped(local)) else 'different_code'
        comparison.append({'module': module, 'status': status, 'source_path': source_path,
                           'target_sha256': digest(local.encode()), 'source_adapted_sha256': digest(original.encode())})
    write('SHARED_DEPENDENCIES.json', comparison)
    assert not any(r['status'] == 'different_code' for r in comparison)
    print('Shared dependencies:', {s: sum(r['status'] == s for r in comparison)
                                    for s in sorted({r['status'] for r in comparison})})


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'inventory':
        inventory()
    elif cmd == 'snapshot':
        snapshot(sys.argv[2])
    elif cmd == 'compare':
        compare(sys.argv[2], sys.argv[3])
    elif cmd == 'compare-source':
        compare_source()
    else:
        raise SystemExit('Unknown command')
