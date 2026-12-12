"""Measure Lean import edits and locate readers affected by stale providers."""

from collections import defaultdict, deque
from functools import cache


def ordered_import_headers(rows):
    """Validate the occurrence positions exported by lean_import_graph.lean."""
    if isinstance(rows, dict):
        rows = rows["modules"]
    graph = {}
    for row in rows:
        name = row["name"]
        if name in graph:
            raise ValueError(f"duplicate module in supplied graph: {name}")
        edges = row.get("importEdges")
        if not isinstance(edges, list) or not all(
            isinstance(e, dict) and type(e.get("order")) is int and e["order"] == i
            and isinstance(e.get("module"), str)
            and all(type(e.get(k)) is bool for k in ("isExported", "isMeta", "importAll"))
            for i, e in enumerate(edges)
        ) or [e["module"] for e in edges] != row.get("imports"):
            raise ValueError(f"{name} has no consistent ordered import header")
        graph[name] = row
    return graph


def reverse_import_graph(rows):
    """Index which modules import each provider, regardless of import mode.

    The occurrence list remains intact in the source snapshot. Collapsing
    repeated edges here only answers module reachability, not visibility.
    """
    reverse = defaultdict(set)
    for name, row in ordered_import_headers(rows).items():
        for edge in row["importEdges"]:
            reverse[edge["module"]].add(name)
    return dict(reverse)


def import_cone(reverse, providers):
    """Return each reached module and one of its nearest input providers.

    This is planning evidence. Absence from the cone is not a freshness proof.
    A caller still needs to check the retained targets with Lake.
    """
    pending = deque(sorted(set(providers)))
    reached = {name: name for name in pending}
    while pending:
        name = pending.popleft()
        for reader in sorted(reverse.get(name, ())):
            if reader not in reached:
                reached[reader] = reached[name]
                pending.append(reader)
    return reached


def import_impact(header, root, owner, position, replacement=None, limit=20):
    """The common graph omits only (owner, position). See reachable_after_replace."""
    if position < 0 or limit < 0:
        raise ValueError("import position and result limit must be nonnegative")
    unavailable = {}
    header = cache(header)

    def edges(name):
        entries, state = header(name)
        if entries is None:
            unavailable[name] = state
            return ()
        return entries

    def retained(start):
        seen = set()
        pending = [start]
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            for entry in edges(name):
                if (name, entry["order"]) != (owner, position):
                    pending.append(entry["module"])
        return seen

    original_edge = next((e for e in edges(owner) if e["order"] == position), None)
    if original_edge is None and owner not in unavailable:
        raise ValueError(f"{owner} has no import at position {position}")
    common = retained(root)
    reachable = owner in common
    old_arm = retained(original_edge["module"]) if reachable and original_edge else set()
    new_arm = retained(replacement) if replacement is not None and reachable else set()
    answer = dict(root=root, owner=owner, position=position, original=original_edge,
                  replacement=replacement, complete=not unavailable, missing_headers=unavailable)
    if unavailable:
        return answer
    before, after = common | old_arm, common | new_arm
    lost, gained = before - after, after - before
    return dict(answer, owner_reachable=reachable, original_modules=len(before),
                proposed_modules=len(after), removed_count=len(lost), added_count=len(gained),
                removed_sample=sorted(lost)[:limit], added_sample=sorted(gained)[:limit],
                reachable_cycle_via_replacement=owner in new_arm)
