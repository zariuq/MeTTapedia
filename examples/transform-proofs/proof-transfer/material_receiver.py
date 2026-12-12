"""Read back the checked HOTG body in the receiver's material set theory."""

import csv
import os
import re
import shutil
from functools import lru_cache

from common import HERE, LEAN_ROOT, Missing, save_directory
from live_tools import shared_tool
from sources import run
from transfer import beta, render


@lru_cache(maxsize=1)
def interpretations():
    with (HERE / "compression/material-sets.tsv").open() as source:
        return {
            (r["source"], r["identity"]): r["receiver"]
            for r in csv.DictReader(source, delimiter="\t")
        }


def prepare(root):
    directory = root / "material-sets"
    directory.mkdir()
    paths = (
        run(["lake", "env", "printenv", "LEAN_PATH"], LEAN_ROOT)
        .strip()
        .split(os.pathsep)
    )
    paths = [str((LEAN_ROOT / p).resolve()) for p in paths if p]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(directory), *paths])}
    for module in ("MaterialSets", "MaterialUniverses"):
        source = directory / (module + ".lean")
        shutil.copyfile(HERE / "compression" / source.name, source)
        run(
            [
                "lean",
                "--root=" + str(directory),
                "-o",
                source.with_suffix(".olean"),
                source,
            ],
            LEAN_ROOT,
            env=env,
        )
    return env


class MaterialReceiver:
    def __init__(self):
        from cubical_material import Hierarchy

        self.hierarchy = Hierarchy()
        self.words = {"Type": "Type _", "Prop": "Prop"}
        self.definitions = []
        self.roots = {}
        self.conditional = set()

    def add(self, key, typ, body=None, *, source=None, carrier=False):
        self.hierarchy.add(key, typ, body, interpretations().get(source), carrier)
        if carrier:
            self.words[key] = "Material.U"
            return
        try:
            expected = render(beta(typ), self.words, "lean")
            if body is None:
                impl = interpretations().get(source)
                if impl is None:
                    return
                actual = (
                    impl + " enclosures"
                    if impl.startswith("MaterialUniverses.")
                    else "Material." + impl
                )
            else:
                actual = render(beta(body), self.words, "lean")
        except Missing:
            return
        # The type comes from the source derivation. Every cited receiver theorem must
        # inhabit it. Sharing a source name with the library is insufficient.
        self.definitions.append(f"noncomputable def {key} : {expected} := {actual}")
        if "enclosures" in actual or "enclosures" in expected:
            self.conditional.add(key)
            self.words[key] = f"({key} enclosures)"
        else:
            self.words[key] = key

    def audit(self, directory):
        if not self.roots:
            return {}
        source = directory / "ReturnedMaterial.lean"
        prelude = "import MaterialSets\n" + (
            "import MaterialUniverses\n" if self.conditional else ""
        )
        assumptions = (
            "variable (enclosures : MaterialUniverses.Enclosures)\n"
            if self.conditional
            else ""
        )
        source.write_text(
            prelude
            + "namespace ReceivedMaterial\n"
            + assumptions
            + "set_option linter.unusedVariables false\n"
            + "\n".join(
                self.definitions + ["#print axioms " + k for k in self.roots.values()]
            )
            + "\nend ReceivedMaterial\n"
        )
        env = shared_tool("material-set-library", prepare)
        out = run(["lean", source], LEAN_ROOT, env=env)
        support = {}
        for name, key in self.roots.items():
            status = re.search(
                r"'ReceivedMaterial\."
                + key
                + r"' (?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)",
                out,
            )
            if not status:
                raise ValueError(f"missing Lean assumption report for {name}")
            support[name] = sorted(
                w.strip() for w in (status[1] or "").split(",") if w.strip()
            )
            saved = save_directory(name)
            if saved:
                shutil.copyfile(source, saved / source.name)
                lib = HERE / "compression/MaterialSets.lean"
                shutil.copyfile(lib, saved / lib.name)
                if self.conditional:
                    lib = HERE / "compression/MaterialUniverses.lean"
                    shutil.copyfile(lib, saved / lib.name)
        return support


def church_proof(name, identity, host):
    """The impredicative natural numbers are definable over any zero and successor."""
    lemma = {
        "natZero": "zero_natural",
        "natTwo": "two_natural",
        "natSucc": "succ_natural",
        "natInd": "nat_induction",
    }.get(interpretations().get((name, identity)))
    if not lemma:
        return None
    ids = {n: h for n, h in interpretations() if n in ("Empty", "ordsucc")}
    # The source type has already loaded both constants via the nat_p definition.
    return " ".join(
        (lemma, host.carrier, host.types[ids["Empty"]], host.types[ids["ordsucc"]])
    )
