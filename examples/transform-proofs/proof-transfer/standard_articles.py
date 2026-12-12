"""Supply original OpenTheory imports from separately checked standard library articles."""

import os
import re
from common import HERE, WORKSPACE
from live_tools import Pipe
from sources import run
from article_session import response


def packages(theories):
    paths, seen = [], set()

    def visit(package):
        if package in seen:
            return
        seen.add(package)
        directory = theories / package
        text = (directory / (package + ".thy")).read_text()
        for name in re.findall(r"(?m)^requires: (\S+)", text):
            visit(name)
        for name in re.findall(r"(?m)^\s*package: ([\w-]+)-[.\d]+", text):
            visit(name)
        for article in re.findall(r'(?m)^\s*article: "([^"]+)"', text):
            paths.append(directory / article)

    for name in ("bool", "natural", "list"):
        visit(name)
    return list(dict.fromkeys(paths))


class StandardArticles:
    def __init__(self, base):
        directory = base / "standard-articles"
        directory.mkdir()
        stock = WORKSPACE / "repos/itp-curriculum-sources/opentheory"
        source = (
            (stock / "Makefile")
            .read_text()
            .split("SRC = ", 1)[1]
            .split("src/Article.sml", 1)[0]
        )
        files = [
            "src/Random.sig",
            "src/Random.sml",
            "src/Portable.sig",
            "src/PortablePolyml.sml",
            *re.findall(r"src/[\w]+\.(?:sig|sml)", source),
            "src/Article.sml",
        ]
        text = run([stock / "scripts/mlpp", "-c", "polyml", *files], stock)
        marker = "structure ObjectRead :> ObjectRead ="
        lookup = "SOME x => x\n              | NONE => Object.mkAxiom {savable = savable} objH objC seq"
        if text.count(marker) != 1 or text.count(lookup) != 1:
            raise ValueError("the stock OpenTheory import site changed")
        text = text.replace(
            marker,
            "val courseImportObserver = ref (fn (_:Sequent.sequent, _:Thm.thm) => ());\n"
            + marker,
        )
        # Observe both match and miss, in command order. Both arms still return the stock object.
        text = text.replace(
            lookup,
            "SOME x => ((!courseImportObserver)(seq,Object.destThm x);x)\n"
            "              | NONE => let val x=Object.mkAxiom {savable = savable} objH objC seq\n"
            "                        in (!courseImportObserver)(seq,Object.destThm x);x end",
        )
        ml = directory / "Reader.sml"
        ml.write_text(
            text + "\n" + (HERE / "compression/ArticleLibrary.sml").read_text()
        )
        (directory / "library.txt").write_text(
            "".join(str(p) + "\n" for p in packages(stock / "data/theories"))
        )
        (directory / "library.int").write_bytes(
            (HERE / "compression/standard-library.int").read_bytes()
        )
        poly = WORKSPACE / "CakeML/polyml-local"
        env = {
            **os.environ,
            "LD_LIBRARY_PATH": str(poly / "lib")
            + os.pathsep
            + os.environ.get("LD_LIBRARY_PATH", ""),
        }
        self.io = Pipe(
            [poly / "bin/poly", "--script", ml], directory, env
        )
        try:
            self.io.until(b"@ready")
        except BaseException:
            self.close()
            raise

    def close(self):
        self.io.close()

    def receive(self, path, identities):
        self.io.send(str(path.resolve()))
        text = response(self.io)
        sequence, unresolved, support = [], [], {}
        root = None
        for line in text.splitlines():
            fields = line.split("\t")
            if fields[0] == "import":
                sequence.append(fields[1:])
            elif fields[0] == "uses":
                if not sequence or sequence[-1][0] != "proved":
                    raise ValueError("unscoped standard library dependency")
                sequence[-1].append(fields[1:])
            elif fields[0] == "requires":
                unresolved.append(fields[1:])
            elif fields[0] == "root":
                root = fields[1]
        if len(identities) != len(sequence) or not root:
            raise ValueError("the stock article import and reference traces disagree")
        for key, receipt in zip(identities, sequence, strict=True):
            if key in support and support[key] != receipt:
                raise ValueError("inconsistent evidence for repeated source port")
            support[key] = receipt
        return dict(
            root=root,
            supplied={k: v[1:] for k, v in support.items() if v[0] == "proved"},
            requires=unresolved,
        )
