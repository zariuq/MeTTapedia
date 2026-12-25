"""Give Dedukti's files to the kernel generated from DeduktiComputation.module.

Every file is read declaration by declaration, and each declaration is a question to the program of the page. With
--official the program of Dedukti itself says which files are right. Then the test passes if the page accepts no file
that Dedukti refuses, except those in dedukti_differences.txt, and it lists the right files that are not accepted."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile

from dedukti_files import check
import page_programs


def official(program, path):
    result = subprocess.run([program, 'check', path.name], cwd=path.parent, capture_output=True)
    return result.returncode == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    page_programs.add_arguments(parser)
    parser.add_argument('files', type=Path, nargs='+', help='files with the ending .dk')
    parser.add_argument('--official', type=Path, help="Dedukti's own program dk")
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--budget', type=int, default=1000000, help='steps for one question')
    parser.add_argument('--seconds', type=float, default=30, help='time for one question')
    parser.add_argument('--questions', action='store_true', help='show every question')
    parser.add_argument('--keep', type=Path, metavar='DIRECTORY', help='leave the questions there, by file')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        directory, binary = Path(work), args.binary.resolve()
        page = page_programs.program(parser, args, 'DeduktiComputation.module', directory)
        lines = (Path(__file__).parent / 'dedukti_differences.txt').read_text(encoding='utf-8').splitlines()
        known = dict(line.split(None, 1) for line in lines if not line.startswith('#'))

        def one(numbered):
            n, path = numbered
            place = args.keep.resolve() / path.stem if args.keep else directory / str(n)
            place.mkdir(parents=True, exist_ok=True)
            verdict = check(binary, page, path.resolve(), place, args.budget, args.seconds)
            return path, verdict, official(args.official, path.resolve()) if args.official else None

        wrong, open_files, counts = [], [], {}
        with ThreadPoolExecutor(args.jobs) as pool:
            for path, (verdict, reason, asked), right in pool.map(one, enumerate(args.files)):
                counts[right, verdict] = counts.get((right, verdict), 0) + 1
                if right is False and verdict == 'accepted':
                    if path.name in known:
                        reason = known[path.name]
                    else:
                        wrong.append(str(path))
                if right and verdict != 'accepted':
                    open_files.append(f'{path}: {verdict} {reason}')
                says = {None: '', True: 'right', False: 'wrong'}[right]
                print(f'{verdict:9s} {says:6s}{len(asked):4d} questions  {path.name:36s} {reason}', flush=True)
                if args.questions:
                    for question in asked:
                        print('   ', *question)
    print(', '.join(f'{count} {dict([(None, ""), (True, "right "), (False, "wrong ")])[right]}{verdict}'
                    for (right, verdict), count in sorted(counts.items(), key=str)))
    if open_files:
        print('Right files that are not accepted:', *open_files, sep='\n  ')
    if wrong:
        raise SystemExit('\n  '.join(['Accepted, but Dedukti refuses them:', *wrong]))


if __name__ == '__main__':
    main()
