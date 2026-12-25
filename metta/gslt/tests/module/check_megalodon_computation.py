"""Give the theorems of a Megalodon export to the kernel generated from MegalodonComputation.module.

Every proof has to prove its theorem, and must not prove the statement of the next theorem with as many type
variables."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile

from megalodon_documents import Document, program
import page_programs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    page_programs.add_arguments(parser)
    parser.add_argument('export', type=Path, help='a document as Megalodon writes it out')
    parser.add_argument('--first', type=int, default=0)
    parser.add_argument('--count', type=int, help='how many theorems; all, if it is not given')
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--budget', type=int, default=1000000, help='steps for one question')
    parser.add_argument('--seconds', type=float, default=60, help='time for one question')
    args = parser.parse_args()
    document = Document(args.export)
    theorems = document.theorems
    chosen = range(len(theorems))[args.first:][:args.count]
    with tempfile.TemporaryDirectory() as work:
        directory, binary = Path(work), args.binary.resolve()
        page = page_programs.program(parser, args, 'MegalodonComputation.module', directory)

        def one(n):
            name, _, variables, statement, _ = theorems[n]
            other = next((t[3] for t in theorems[n + 1:] + theorems[:n]
                          if t[2] == variables and t[3] != statement), None)
            verdicts = []
            for kind, claim in (('own', None), ('other', other)):
                if kind == 'other' and other is None:
                    verdicts.append('none')
                    continue
                text = program(document, page, theorems[n], claim, args.budget)
                file = directory / f'{kind}{n}.tcalc'
                verdicts.append(page_programs.ask(binary, text, file, args.seconds)[0])
                file.unlink()
            return n, name, verdicts

        failed = []
        with ThreadPoolExecutor(args.jobs) as pool:
            for n, name, (own, other) in pool.map(one, chosen):
                if own != 'answered' or other not in ('undecided', 'refused', 'none'):
                    failed.append(f'{n} {name}: its statement {own}, another statement {other}')
    print(f'{len(chosen) - len(failed)} of {len(chosen)} theorems: proved, and nothing else proved by their proofs')
    if failed:
        raise SystemExit('\n'.join(failed))


if __name__ == '__main__':
    main()
