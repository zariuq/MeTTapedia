"""Receive first-order operations and membership derivations in Cubical Agda's V."""

import shutil
from common import HERE, WORKSPACE, Missing, save_directory
from sources import AGDA, run
from transfer import beta, render
from live_tools import shared_tool

# The library gives direct typed realizations of these ports. Each binding is
# checked at the type recovered from the source. Scope is the reachable fragment.
PORTS = {
    "mem",
    "single",
    "union",
    "replace",
    "succ",
    "memSingle",
    "memUnionLeft",
    "memUnionRight",
    "memImage",
    "selfSucc",
}


def prepare(directory):
    lib = directory / "agda-material"
    lib.mkdir()
    module = HERE / "compression/MaterialHierarchy.agda"
    shutil.copyfile(module, lib / module.name)
    registry = lib / "registry"
    registry.write_text(
        str(WORKSPACE / "repos/itp-curriculum-sources/agda_cubical/cubical.agda-lib")
        + "\n"
    )
    args = [
        AGDA,
        "--safe",
        "--cubical",
        "--guardedness",
        "--library-file=" + str(registry),
        "-l",
        "cubical",
        "-i",
        lib,
    ]
    run([*args, lib / module.name], lib)
    return args


def refs(term):
    if term[0] == "const":
        yield term[1]
    elif term[0] != "var":
        for child in term[1:]:
            yield from refs(child)


class Hierarchy:
    def __init__(self):
        self.words = {"Type": "Type _", "Prop": "Type _"}
        self.definitions = {}
        self.roots = {}

    def add(self, key, typ, body, port, carrier):
        if carrier:
            self.words[key] = "M.U"
            return
        if body is None and port not in PORTS:
            return
        try:
            expected = render(beta(typ), self.words, "agda")
            actual = (
                render(beta(body), self.words, "agda")
                if body is not None
                else "M." + port
            )
        except Missing:
            return
        self.words[key] = key
        deps = set(refs(typ)) | (set(refs(body)) if body is not None else set())
        self.definitions[key] = (deps, f"{key} : {expected}\n{key} = {actual}\n")

    def audit(self, directory):
        if not self.roots:
            return
        closure = set()
        todo = list(self.roots.values())
        while todo:
            key = todo.pop()
            if key not in closure and key in self.definitions:
                closure.add(key)
                todo.extend(self.definitions[key][0])
        source = directory / "ReceivedHierarchy.agda"
        source.write_text(
            "{-# OPTIONS --safe --cubical --guardedness #-}\nmodule ReceivedHierarchy where\n"
            "open import Cubical.Foundations.Prelude using (Type)\nimport MaterialHierarchy as M\n"
            + "\n".join(
                obj for key, (_, obj) in self.definitions.items() if key in closure
            )
        )
        run(
            [*shared_tool("cubical-material", prepare), "-i", directory, source],
            directory,
        )
        for name in self.roots:
            folder = save_directory(name)
            if folder:
                shutil.copyfile(source, folder / source.name)
                library = HERE / "compression/MaterialHierarchy.agda"
                shutil.copyfile(library, folder / library.name)
