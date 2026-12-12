"""Share closed conversion subgraphs as scoped straight-line Lean recipes."""

from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
import re


MODULE = ("Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations."
          "NativeVectorConversionRecipes")
IMPORT = f"import {MODULE}\n"
HEADER = f"""module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionCode

/-! Straight-line conversion recipes with scoped leaves. -/

@[expose] public section
set_option autoImplicit false

namespace {MODULE}
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open StructuralConversionCode

"""
END = f"end {MODULE}\n"
NAME = re.compile(r"(?<![\w.])e\d+\b")
LOCAL_DEF = re.compile(r"(?m)^private def (e\d+) : ([^\n]+) :=\n([^\n]+(?:\n[ \t][^\n]*)*)\n(?:\n)?")
ROW_BLOCK = re.compile(r"(?m)^declare_private_scoped_replay \[\n((?:  [^\n]+\n)+)\]\n")
ROW_NAME = re.compile(r"^  (e\d+) :")
SINGLE_ROW = re.compile(r"(?m)^private def (e\d+) : C \d+ :=\n([^\n]+(?:\n[ \t][^\n]*)*)\n")
RECIPE_CALL = re.compile(rf"\b{re.escape(MODULE)}\.(recipe\w+)\b")
LITERAL_SLOT = re.compile(r"\b(steps|terms|block\d+)\[(\d+)\]")


@dataclass(frozen=True)
class Recipe:
    rows: tuple[tuple[str, tuple[int, ...]], ...]
    steps: int
    terms: int


@dataclass(frozen=True)
class SlotDemand:
    allocate_before_release: int
    reclaim_last_read: int
    cut: int
    live_at_cut: tuple[int, ...]


def slot_demand(references, roots):
    """Propose widths and a live-row witness for a fixed ordered replay.

    Absent outputs and repeated outputs need no distinct slots beyond their
    present row identities. The Lean placement validator checks assignments.
    """
    references = tuple(tuple(row) for row in references)
    last_use = [-1] * len(references)
    for row, inputs in enumerate(references):
        for earlier in inputs:
            if not 0 <= earlier < row:
                raise ValueError(f"row {row}: {earlier} is not an earlier row")
            last_use[earlier] = row
    for root in roots:
        if root < 0:
            raise ValueError(f"negative output row {root}")
        if root < len(references):
            last_use[root] = len(references)
    live = set()
    before_release = after_read = cut = 0
    witness = ()
    for row, inputs in enumerate(references):
        if len(live) > len(witness):
            cut, witness = row, tuple(sorted(live))
        released = {earlier for earlier in inputs if last_use[earlier] == row}
        before_release = max(before_release, len(live) + 1)
        after_read = max(after_read, len(live) - len(released) + 1)
        live.difference_update(released)
        if last_use[row] > row:
            live.add(row)
    if len(live) > len(witness):
        cut, witness = len(references), tuple(sorted(live))
    return SlotDemand(before_release, after_read, cut, witness)


@dataclass(frozen=True)
class Site:
    bundle: str
    root: str
    scope: int
    interior: frozenset[str]
    steps: tuple[str, ...]
    terms: tuple[str, ...]


def emit_row(number, row, reference, indent):
    constructor, references = row
    if constructor in (".single", ".refl"):
        slots = "steps" if constructor == ".single" else "terms"
        arguments = f"{slots}[{references[0]}]"
    else:
        arguments = " ".join(reference(index) for index in references)
    return f"{indent}let row{number} : Code Head RootCode n := Code{constructor} {arguments}\n"


def emit_chunks(rows, width=64):
    """Keep local lets shallow and carry exactly the cross-block references."""
    outputs = defaultdict(set)
    for index, (constructor, references) in enumerate(rows):
        if constructor in (".symm", ".trans"):
            for earlier in references:
                if earlier // width != index // width:
                    outputs[earlier // width].add(earlier)
    last = len(rows) - 1
    outputs[last // width].add(last)
    positions = {}
    text = ""
    for chunk, first in enumerate(range(0, len(rows), width)):
        live = sorted(outputs[chunk])
        text += f"  let block{chunk} : Vector (Code Head RootCode n) {len(live)} :=\n"
        def reference(earlier):
            return f"row{earlier}" if earlier >= first else positions[earlier]
        for index in range(first, min(first + width, len(rows))):
            text += emit_row(index, rows[index], reference, "    ")
        text += "    ⟨#[" + ", ".join(f"row{index}" for index in live) + "], rfl⟩\n"
        positions.update({index: f"block{chunk}[{position}]" for position, index in enumerate(live)})
    return text + f"  {positions[last]}\n\n"


def emit_recipe(name, recipe):
    chunked = len(recipe.rows) > 128
    preamble = "set_option maxRecDepth 8192 in\nset_option maxHeartbeats 2000000 in\n" if chunked else ""
    text = preamble + f"""def {name} {{Head : Type}} {{RootCode : Nat → Type}} {{n : Nat}}
    (steps : Vector (StepCode Head RootCode n) {recipe.steps})
    (terms : Vector (Tm Head n) {recipe.terms}) : Code Head RootCode n :=
"""
    if chunked:
        return text + emit_chunks(recipe.rows)
    for number, row in enumerate(recipe.rows):
        text += emit_row(number, row, lambda index: f"row{index}", "  ")
    return text + f"  row{len(recipe.rows) - 1}\n\n"


def bound_literal_slots(body):
    # The vector lengths and generated indices are concrete naturals.
    return LITERAL_SLOT.sub(lambda m: f"({m[1]}.get ⟨{m[2]}, by decide⟩)", body)


def vector(leaves):
    return "    ⟨#[\n" + ",\n".join("      " + leaf for leaf in leaves) + "\n    ], rfl⟩"


def application(name, site):
    return f"{MODULE}.{name}\n{vector(site.steps)}\n{vector(site.terms)}"


def find_site(bundle, root, bodies, offsets, uses):
    type_ = re.fullmatch(r"C (\d+)", bodies[root][0])
    if type_ is None:
        return None
    scope = type_[1]
    seen = {}
    rows = []
    leaves = {".single": [], ".refl": []}

    def visit(name):
        if name in seen:
            return seen[name]
        if name not in bodies or bodies[name][0] != f"C {scope}":
            raise ValueError(f"{name} has a different code family or scope")
        constructor, _, fields = bodies[name][1].strip().partition(" ")
        if constructor in leaves:
            items = leaves[constructor]
            row = (constructor, (len(items),))
            items.append(fields)
        else:
            count = {".symm": 1, ".trans": 2}.get(constructor)
            children = NAME.findall(fields)
            if count != len(children) or fields != " ".join(f"({child})" for child in children):
                raise ValueError(f"{name} does not have a supported conversion form")
            if any(child not in offsets or offsets[child] >= offsets[name] for child in children):
                raise ValueError(f"{name} has a missing or forward reference")
            row = (constructor, tuple(visit(child) for child in children))
        seen[name] = len(rows)
        rows.append(row)
        return seen[name]

    try:
        visit(root)
    except ValueError:
        return None
    interior = frozenset(seen) - {root}
    if any(uses[name] - seen.keys() for name in interior):
        return None
    steps, terms = tuple(leaves[".single"]), tuple(leaves[".refl"])
    return Recipe(tuple(rows), len(steps), len(terms)), Site(bundle, root, int(scope), interior, steps, terms)


def collect_sites(bundles, expand):
    sites = defaultdict(list)
    for name, source in bundles.items():
        expanded = expand(source)
        declarations = list(LOCAL_DEF.finditer(expanded))
        offsets = {row[1]: row.start() for row in declarations}
        if len(offsets) != len(declarations):
            continue
        bodies = {row[1]: (row[2], row[3]) for row in declarations}
        uses = defaultdict(set)
        roots = {}
        for owner, (type_, body) in bodies.items():
            children = NAME.findall(body)
            for child in children:
                uses[child].add(owner)
            if type_.startswith("T ") and body.startswith(".convert ") and children:
                root = children[-1]
                if bodies.get(root, ("", ""))[0].startswith("C "):
                    roots[root] = None
        for child in NAME.findall(LOCAL_DEF.sub("", expanded)):
            uses[child].add(None)
        for root in roots:
            if found := find_site(name, root, bodies, offsets, uses):
                recipe, site = found
                sites[recipe].append(site)
    return sites


def existing_recipes(source):
    if not source:
        return {}
    if not source.startswith(HEADER) or not source.endswith(END):
        raise ValueError("unexpected compiled conversion recipe module")
    bodies = source.removeprefix(HEADER).removesuffix(END).strip().split("\n\n")
    recipes = {}
    for body in bodies:
        found = re.search(r"(?m)^def (recipe\w*) ", body)
        if found is None or found[1] in recipes:
            raise ValueError("invalid or duplicate compiled conversion recipe")
        recipes[found[1]] = body + "\n\n"
    return recipes


def rewrite(source, sites, expand, canonicalize):
    roots = {site.root: (recipe, site) for recipe, site in sites}
    removed = set().union(*(site.interior for _, site in sites))
    touched = roots.keys() | removed
    changed = set()

    def replacement(name):
        recipe, site = roots[name]
        return f"private def {name} : C {site.scope} :=\n  {application(recipe, site)}\n"

    def replace_block(block):
        lines, output = [], []
        block_lines = [(ROW_NAME.match(line)[1], line) for line in block[1].splitlines(keepends=True)]
        if not any(name in touched for name, _ in block_lines):
            return block[0]

        def finish():
            if lines:
                body = "".join(lines).removesuffix("\n").removesuffix(",") + "\n"
                output.append(f"declare_private_scoped_replay [\n{body}]\n")
                lines.clear()

        for name, line in block_lines:
            if name in removed:
                changed.add(name)
            elif name in roots:
                changed.add(name)
                finish()
                output.append(replacement(name))
            else:
                lines.append(line)
        finish()
        return "\n".join(output)

    def replace_single(match):
        name = match[1]
        if name in changed:
            return match[0]
        if name in removed:
            changed.add(name)
            return ""
        if name in roots:
            changed.add(name)
            return replacement(name)
        return match[0]

    updated = SINGLE_ROW.sub(replace_single, ROW_BLOCK.sub(replace_block, source))
    if changed != touched:
        raise ValueError("the bundle changed after recipe selection")
    return IMPORT + canonicalize(expand(updated.removeprefix(IMPORT)))


def share_compiled_recipes(bundles, previous, expand, canonicalize, minimum_uses=8, maximum_rows=81):
    """Choose disjoint recipes and preserve definitions already used by the bundles."""
    definitions = existing_recipes(previous)
    by_body = {bound_literal_slots(re.sub(r"(?m)^def recipe\w+ ", "def recipe ", body, count=1)): name
               for name, body in definitions.items()}
    candidates = collect_sites(bundles, expand)
    selected = defaultdict(list)
    allocated = defaultdict(set)
    updated = dict(bundles)
    ranking = sorted(candidates, key=lambda recipe: len(recipe.rows) * (len(candidates[recipe]) - 1), reverse=True)
    for recipe in ranking:
        if len(recipe.rows) > maximum_rows:
            continue
        available = []
        reserved = defaultdict(set)
        for site in candidates[recipe]:
            touched = site.interior | {site.root}
            if touched.isdisjoint(allocated[site.bundle] | reserved[site.bundle]):
                reserved[site.bundle].update(touched)
                available.append(site)
        if len(available) < minimum_uses:
            continue
        canonical = emit_recipe("recipe", recipe)
        existing_name = by_body.get(bound_literal_slots(canonical))
        name = existing_name or "recipe_" + sha256(canonical.encode()).hexdigest()[:20]
        body = bound_literal_slots(emit_recipe(name, recipe))
        if existing_name is not None:
            body = definitions[existing_name]
        elif name in definitions and definitions[name] != body:
            raise ValueError(f"compiled conversion recipe name collision: {name}")
        additions = defaultdict(list)
        for site in available:
            additions[site.bundle].append((name, site))
        replacements = {bundle: rewrite(bundles[bundle], selected[bundle] + sites, expand, canonicalize)
                        for bundle, sites in additions.items()}
        savings = sum(updated[bundle].count("\n") - source.count("\n")
                      for bundle, source in replacements.items())
        if savings <= (0 if name in definitions else body.count("\n")):
            continue
        definitions[name] = body
        updated.update(replacements)
        for bundle, sites in additions.items():
            selected[bundle].extend(sites)
        for bundle, touched in reserved.items():
            allocated[bundle].update(touched)
    used = {name for source in updated.values() for name in RECIPE_CALL.findall(source)}
    if used - definitions.keys():
        raise ValueError(f"missing conversion recipes: {', '.join(sorted(used - definitions.keys()))}")
    table = HEADER + "".join(body for name, body in definitions.items() if name in used) + END if used else ""
    return updated, table
