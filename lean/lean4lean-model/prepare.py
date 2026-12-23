"""Prepare Lean module headers from immutable lean4lean sources.

The Git checkout is a read-only object store. No working-tree edit or
untracked file there participates in the build. The model's mathematical
extensions are regular source files beside this script.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "upstream"
ORIGIN = "https://github.com/digama0/lean4lean.git"


def git(repository, *args, **kwargs):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    return subprocess.run(["git", "--no-replace-objects", "-C", str(repository), *args],
                          env=env, **kwargs)


def source_repository(revision, repository, fetch):
    """Prefer a local object. Fetch only into the model's private bare cache."""
    cache = ROOT / ".lake/lean4lean.git"
    for candidate in (repository, cache):
        if candidate.is_dir() and git(candidate, "cat-file", "-e", revision + "^{commit}",
                                       stderr=subprocess.DEVNULL).returncode == 0:
            return candidate
    if not fetch:
        raise ValueError(f"lean4lean {revision} is missing, run prepare.py --fetch")
    cache.mkdir(parents=True, exist_ok=True)
    if not (cache / "HEAD").exists():
        git(cache, "init", "--quiet", "--bare", check=True)
    git(cache, "fetch", "--quiet", "--depth=1", "--no-tags", ORIGIN,
        f"{revision}:refs/pins/{revision}", check=True)
    return cache


def split_once(text, marker):
    if text.count(marker) != 1:
        raise ValueError(f"review upstream change at {marker!r}")
    return text.split(marker)


def module_header(text, extra=()):
    """Expose the upstream definitions to Lean's module system."""
    lines = text.splitlines(keepends=True)
    start = next((i for i, line in enumerate(lines) if line.startswith("import ")), 0)
    end = start
    while end < len(lines) and lines[end].startswith("import "):
        end += 1
    imports = [*extra, *("public " + s.rstrip() for s in lines[start:end])]
    header = "module\n\n"
    if imports:
        header += "\n".join(imports) + "\n\n"
    return "".join(lines[:start]) + header + "@[expose] public section\n\n" + "".join(lines[end:]).lstrip("\n")


def adapt(name, text):
    # The elaborators and their helpers must be in separate modules
    # because the former execute the latter at elaboration time.
    if name in ("Theory.MetaCore", "Theory.Meta"):
        marker = 'syntax "vexpr("'
        helpers, syntax = split_once(text, marker)
        if name == "Theory.MetaCore":
            # Literal.toConstructor lives in Expr. No verifier or environment
            # loader is needed by these quotation helpers.
            return module_header(helpers.replace("import Lean4Lean.Inductive.Reduce",
                                                 "import Lean4Lean.Expr"))
        return ("module\n\npublic import Lean4Lean.Theory.MetaCore\n"
                "meta import Lean4Lean.Theory.MetaCore\n\n@[expose] public section\n\n"
                "namespace Lean4Lean\nnamespace Meta\nopen Lean Meta Elab Term\n\n" + marker + syntax)
    if name == "Theory.Typing.HeadReduction":
        # Import only the definition and the notion of major premise.
        # The standardization proof uses additional metatheory.
        _, body = split_once(text, "def IsMajorPremise (e : VExpr)")
        body, _ = split_once(body, "theorem WHRed.defeqDFC ")
        return ("module\n\npublic import Lean4Lean.Theory.Typing.RuleParameters\n\n"
                "@[expose] public section\n\nnamespace Lean4Lean.VEnv\n"
                "open VExpr\nvariable [Params]\nopen Params\n\n"
                "def IsMajorPremise (e : VExpr)" + body.rstrip() + "\n\nend Lean4Lean.VEnv\n")
    if name == "Std.ToExpr":
        before, after = split_once(text, "private def toExprMData ")
        text = before + "def toExprMData " + after
    extra = {
        "Theory.VLevel": ["import all Lean.Level"],
        "Theory.LevelDecide": ["import all Lean.Level"],
        "Theory.VExpr": ["meta import Batteries.Tactic.Alias"],
        "Theory.Quot": ["meta import Lean4Lean.Theory.Meta"],
    }
    return module_header(text, extra.get(name, ()))


def prepare(repository, check, fetch=False):
    revision = (ROOT / "REVISION").read_text().strip()
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("expected a full upstream revision")
    repository = source_repository(revision, repository, fetch)

    def read(path):
        return git(repository, "show", f"{revision}:{path}", check=True,
                   stdout=subprocess.PIPE).stdout.decode()

    if read("lean-toolchain").strip() != (ROOT / "lean-toolchain").read_text().strip():
        raise ValueError("upstream and model toolchains differ")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    libs = {lib["name"]: lib for lib in config["lean_lib"]}
    imports = libs["Lean4LeanSources"]["roots"]
    current = {str(f.relative_to(ROOT).with_suffix("")).replace("/", ".")
               for f in (ROOT / "Lean4Lean").rglob("*.lean")}
    if current != set(libs["Lean4LeanModel"]["roots"]) or current.intersection(imports):
        raise ValueError("model modules and library roots disagree")
    files = {}
    for stem in imports:
        path = stem.replace(".", "/") + ".lean"
        origin = "Lean4Lean/Theory/Meta.lean" if stem == "Lean4Lean.Theory.MetaCore" else path
        files[OUTPUT / path] = adapt(stem.removeprefix("Lean4Lean."), read(origin))
    unexpected = set(OUTPUT.rglob("*.lean")) - files.keys()
    if unexpected:
        raise ValueError(f"unexpected modules in generated directory: {sorted(unexpected)}")
    changed = [p for p, text in files.items() if not p.exists() or p.read_text() != text]
    if changed and check:
        raise ValueError(f"refresh generated imports with prepare.py: {changed}")
    for path in changed:
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as out:
            out.write(files[path])
        Path(out.name).replace(path)
    print(f"lean4lean {revision[:12]}: {len(files)} upstream modules, "
          f"{len(current)} model modules, {len(changed)} refreshed")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repository", type=Path, default=ROOT.parent / "externals/lean4lean")
    cli.add_argument("--fetch", action="store_true", help="obtain a missing pinned commit from upstream")
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    prepare(args.repository, args.check, args.fetch)

