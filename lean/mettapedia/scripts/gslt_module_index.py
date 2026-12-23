#!/usr/bin/env python3
"""Index GSLT mathematics by subject and client. Emit a tab-separated table."""

import csv
from collections import defaultdict
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LANGUAGE = "Mettapedia.GSLT.LanguageDef.ModuleSource."
THEORY = "Mettapedia.GSLT.Compilation.Correctness."
VALIDATION = "Mettapedia.Validation.GSLT."
FORMATS = "Mettapedia.Tools.Formats.GSLT."
SUBJECTS = (LANGUAGE, THEORY, VALIDATION, FORMATS)
IMPORT = re.compile(r"^(?:(?:public|meta|private) +)*import +(Mettapedia(?:\.\w+)+)", re.M)
HEADER = re.compile(r"^# (.+)$", re.M)
SOURCE = ("scripts.gslt_read_coverage", "scripts.CheckFamilyModules", "scripts.CheckSourceFormation")
MATH = "scripts.audit_gslt_contextual"


def closure(graph, roots):
    pending, reached = list(roots), set()
    while pending:
        module = pending.pop()
        if module not in reached:
            reached.add(module)
            pending.extend(graph.get(module, ()))
    return reached


# Use the mathematical namespace, not the age or fan-in of a source file.
# Several older compilation strategies share the same source grammar.
TOPICS = {
    "AuthoredStages.Derived.Ordered": "ordered firing transport",
    "AuthoredStages.Derived": "proof-relevant interpretations",
    "AuthoredStages.Typed": "typed observations",
    "AuthoredStages.Live": "live store programs",
    "AuthoredStages.Roots": "root interpretations",
    "AuthoredStages.Signature": "signature actions",
    "AuthoredCompilation": "compiling authored declarations",
    "CertifiedStages": "effective presentations and codes",
    "ContextualPresentation": "contextual presentations",
    "ContextualSeparation": "separation examples",
    "ReceivingOrigins": "declaration provenance",
    "FreeNames": "free names and renaming",
    "IndexedSource": "indexed declarations",
    "DeclarationComposition": "composition of declarations",
    "VerifiedAssignments": "assignments",
    "CollectionSelections": "collection occurrences",
    "JudgmentReduction": "judgment reduction",
    "ReplacementInterpretations": "declaration replacement",
    "FormationLaws": "formation and transport",
    "SharedJudgments": "shared judgment systems",
    "DependentJudgments": "dependent judgments",
    "DependentGuardStageTransport": "dependent transport",
    "PresentedRoutes": "presented diagrams and routes",
    "ModuleGrammar": "grammar and source certificates",
    "IndCompiler": "filtered compilation",
    "BinderProjection": "scope and substitution",
    "TypedConversion": "typed conversion",
}
NAMESPACE = re.compile(r"^namespace (\S+)", re.M)

# These are the old external formats and their readers. A dependency of
# one of these modules can independently supply mathematical results.
RETIRED_READERS = {
    VALIDATION + name for name in (
        "SharedProofTable", "SharedFirings", "SharedFields", "FamilyAnswers",
        "ReceiptGraph", "MovementAnswers", "JudgmentAnswers",
    )
}
ALTERNATIVES = (
    "AuthoredStages", "AuthoredCompilation", "CertifiedStages", "PresentedRoutes",
    "ContextualPresentation", "DependentGuardStageTransport", "ReplacementInterpretations",
)


def subject(name, namespace):
    if name.startswith(FORMATS):
        return "external formats"
    if name.startswith(VALIDATION):
        if name.startswith(VALIDATION + "RuntimeChecks."):
            return "retired runtime drivers"
        return namespace.removeprefix(VALIDATION).removeprefix(THEORY) or name.removeprefix(VALIDATION)
    if name.startswith(LANGUAGE):
        return "source language"
    stem = name.removeprefix(THEORY)
    if "." in stem:
        return stem.split(".")[0]
    space = namespace.removeprefix(THEORY)
    for prefix, topic in TOPICS.items():
        if space == prefix or space.startswith(prefix + "."):
            return topic
    return stem if space in ("", THEORY.rstrip(".")) else space


def role(name, namespace, core, sources, external):
    if name.startswith(VALIDATION + "RuntimeChecks.") or name in RETIRED_READERS:
        return "retired implementation validation"
    parts = namespace.split(".")
    if name.endswith(("Controls", "Examples", "Cases")) or "Controls" in parts:
        return "specialized applications and examples"
    if name.startswith(VALIDATION):
        return "validation or example"
    if name.startswith(FORMATS):
        return "external adapter"
    if name in external:
        if name in core or name in sources:
            return "shared foundations"
        return "other library clients"
    if name in core:
        return "contextual compiler"
    if name in sources:
        return "source installation"
    root = namespace.removeprefix(THEORY).split(".")[0]
    if root in ALTERNATIVES:
        return "alternative compilation constructions"
    if root == "ContextualSeparation":
        return "specialized applications and examples"
    return "related mathematics"


def main():
    graph, titles, namespaces = {}, {}, {}
    clients = defaultdict(set)
    sources = [ROOT / "Mettapedia.lean"]
    for folder in ("Mettapedia", "scripts"):
        sources.extend((ROOT / folder).rglob("*.lean"))
    for file in sources:
        name = ".".join(file.relative_to(ROOT).with_suffix("").parts)
        text = file.read_text(encoding="utf-8")
        graph[name] = set(IMPORT.findall(text))
        for dep in graph[name]:
            clients[dep].add(name)
        if name.startswith(SUBJECTS):
            ns = NAMESPACE.search(text)
            namespaces[name] = ns[1] if ns else ""
            title = HEADER.search(text)
            titles[name] = title[1].strip() if title else name.split(".")[-1]
    for dependency in sorted(clients):
        if dependency.startswith(SUBJECTS) and dependency not in graph:
            raise ValueError(f"unresolved module {dependency} used by {sorted(clients[dependency])}")
    core = closure(graph, [MATH])
    reading = closure(graph, SOURCE)
    for name in sorted(core | reading):
        if name.startswith("Mettapedia.Validation.") or (
                name in core and name.startswith("Mettapedia.Tools.Formats.")):
            raise ValueError(f"source and theory dependency boundary violated by {name}")
    for name in (MATH, *SOURCE, THEORY+"Families.ObservationTransport", THEORY+"Execution.ProofTransport"):
        if name not in graph or name not in core | reading:
            raise ValueError(f"missing compiler entry {name}")
    external = closure(graph, (m for m in graph if m.startswith("Mettapedia.") and
                               not m.startswith(SUBJECTS + ("Mettapedia.Validation.", "Mettapedia.Tools.Formats."))))
    scripts = closure(graph, (m for m in graph if m.startswith("scripts.") and m not in SOURCE + (MATH,)))
    retired = closure(graph, (m for m in graph if m in RETIRED_READERS or
                              m.startswith(VALIDATION + "RuntimeChecks.")))
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("module", "subject", "title", "mathematics", "source_tools", "other_libraries",
                     "other_scripts", "direct_clients", "namespace", "role", "retired_clients"))
    for name in sorted(titles):
        writer.writerow((name, subject(name, namespaces[name]), titles[name],
                         *(int(name in group) for group in (core, reading, external, scripts)),
                         " ".join(sorted(clients[name])), namespaces[name],
                         role(name, namespaces[name], core, reading, external), int(name in retired)))


if __name__ == "__main__":
    main()
