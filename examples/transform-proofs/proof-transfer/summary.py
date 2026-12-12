"""Check the transfer ledger against the curriculum inventory and report coverage and spelling costs."""

import argparse, csv, statistics
from collections import Counter, defaultdict
from pathlib import Path
from common import HERE, declarations
from measure import baseline

SUCCESS = {"accepted", "relative", "specialized"}


def read(p):
    with p.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def validate(rows):
    source = {(p, l, n) for p, l, _, n, *_ in declarations()}
    actual = {(r["source"], int(r["line"]), r["name"]) for r in rows}
    if actual != source or len(rows) != len(source):
        raise ValueError("missing or duplicated declarations")
    for r in rows:
        if r["status"] not in SUCCESS | {"open", "declaration"}:
            raise ValueError(r)
        if r["status"] != "declaration" and len(r["body_id"]) != 64:
            raise ValueError("source body missing: " + r["name"])
        if r["status"] in SUCCESS and not (
            r["target"] and int(r["transform_chars"]) > 0
        ):
            raise ValueError(r)
        if r["status"] == "open" and not r["capability"]:
            raise ValueError("unclassified open input: " + r["name"])
        if any(s in r["detail"] for s in ("/home/", "/tmp/", "/shared/")):
            raise ValueError("local path in diagnostic")


def check_expansions(rows, coverage):
    """Check that the twenty proposals refer to the measured proof, including duplicate names."""
    import re
    from decimal import Decimal
    from fractions import Fraction

    column = (
        "largest source-proof expansions (rank, ratio, proposed checked abstraction)"
    )
    entries = {}
    for lesson in read(coverage):
        for entry in filter(None, lesson[column].split(" | ")):
            m = re.fullmatch(r"#(\d+) (\S+) (\S+) ([\d,.]+)× — (.+)", entry)
            if not m or int(m[1]) in entries:
                raise ValueError(f"invalid or duplicated expansion: {entry}")
            entries[int(m[1])] = (m[2], m[3], Decimal(m[4].replace(",", "")))
    history = HERE / "measurements.tsv"
    if history.exists():
        archive = read(history)
        old = {(r["source"], r["name"]): r for r in archive}
        current = {(r["source"], r["name"]): r for r in rows}
        if old.keys() != current.keys():
            raise ValueError("the measurement inventory changed")
        historical = all(
            str(r["length_ratio"]) == old[key]["before_ratio"]
            and r["status"] == old[key]["before_status"]
            for key, r in current.items()
        )
        if not historical:
            for key, r in current.items():
                m = old[key]
                if (
                    r["status"],
                    str(r["transform_chars"]),
                    str(r["length_ratio"]),
                    str(r["natural_chars"]),
                ) != (
                    m["after_status"],
                    m["after_chars"],
                    m["after_ratio"],
                    m["natural_chars"],
                ):
                    raise ValueError(f"stale after measurement for {key}")
            from compare_sizes import MEASURED, number
            import re

            items = [
                v
                for lesson in read(coverage)
                for v in filter(None, lesson[MEASURED].split(" | "))
            ]
            if len(items) != 20:
                raise ValueError("expected twenty measured comparisons")
            for v in items:
                rank, p, n, *_ = v.split()
                m = old[p, n]
                if (
                    f"{number(m['before_ratio'])}× → {number(m['after_ratio'])}×"
                    not in v
                    or f"{m['before_ms']} → {m['after_replay_ms']} ms" not in v
                ):
                    raise ValueError(f"stale comparison for {p} {n}")
            rows = [
                dict(
                    source=r["source"],
                    name=r["name"],
                    length_ratio=r["before_ratio"],
                    transform_chars=r["before_chars"],
                    natural_chars=r["natural_chars"],
                )
                for r in archive
            ]
    measured = sorted(
        (r for r in rows if r["length_ratio"] != ""),
        key=lambda r: Fraction(int(r["transform_chars"]), int(r["natural_chars"])),
        reverse=True,
    )
    expected = {
        i: (r["source"], r["name"], Decimal(str(r["length_ratio"])))
        for i, r in enumerate(measured[:20], 1)
    }
    if entries != expected:
        raise ValueError(
            "the ranked expansion annotations disagree with the transfer measurements"
        )
    print(
        f"{len(entries)} ranked abstraction proposals agree with the measured source proofs."
    )


def refresh(rows):
    for r in rows:
        size, where = baseline(r["source"], r["name"])
        r.update(
            natural_chars=size,
            natural_reference=where,
            length_ratio=round(int(r["transform_chars"]) / size, 2)
            if size and r["status"] in SUCCESS
            else "",
        )


def write(rows, p):
    from tempfile import NamedTemporaryFile

    with NamedTemporaryFile("w", dir=p.parent, prefix=p.name + ".", delete=False) as f:
        tmp = Path(f.name)
        try:
            w = csv.DictWriter(
                f, fieldnames=rows[0].keys(), delimiter="\t", lineterminator="\n"
            )
            w.writeheader()
            w.writerows(rows)
            f.flush()
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        if p.exists():
            tmp.chmod(p.stat().st_mode & 0o777)
        tmp.replace(p)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", nargs="?", type=Path, default=HERE / "results.tsv")
    parser.add_argument("--refresh-sizes", action="store_true")
    parser.add_argument(
        "--check-expansions",
        action="store_true",
        help="compare the twenty annotated ratios to this ledger",
    )
    parser.add_argument(
        "--top-expansions",
        action="store_true",
        help="show the twenty original expansion cases with both new sizes and their measured times",
    )
    ns = parser.parse_args()
    rows = read(ns.ledger)
    validate(rows)
    if ns.refresh_sizes:
        refresh(rows)
        write(rows, ns.ledger)
    if ns.check_expansions:
        check_expansions(rows, HERE.parent / "curriculum" / "coverage.tsv")
    groups = defaultdict(Counter)
    for r in rows:
        groups[r["source"].split("/")[0]][r["status"]] += 1
    print("source group\taccepted\trelative\tspecialized\topen\tdeclaration")
    for p, c in groups.items():
        print(
            p,
            *(
                c[s]
                for s in ["accepted", "relative", "specialized", "open", "declaration"]
            ),
            sep="\t",
        )
    ok = [r for r in rows if r["status"] in SUCCESS]
    measured = [r for r in ok if r["length_ratio"] != ""]
    rs = [int(r["transform_chars"]) / int(r["natural_chars"]) for r in measured]
    print(
        f"{len(ok)}/{len(rows)} transfers. {len(measured)} measured proof/program spellings. Median {statistics.median(rs):.2f}×. {sum(x > 1 for x in rs)} longer."
    )
    open_counts = Counter(r["capability"] for r in rows if r["status"] == "open")
    if open_counts:
        print(
            "Open transfers by capability:",
            ", ".join(f"{n} {cap}" for cap, n in open_counts.most_common()),
        )
    if ns.top_expansions:
        history = read(HERE / "measurements.tsv")
        ranked = sorted(
            (r for r in history if r["before_ratio"]),
            key=lambda r: int(r["before_chars"]) / int(r["natural_chars"]),
            reverse=True,
        )
        columns = (
            "source",
            "name",
            "before_ratio",
            "after_ratio",
            "alternative_ratio",
            "before_ms",
            "after_replay_ms",
            "alternative_ms",
        )
        print("\t".join(columns))
        for r in ranked[:20]:
            print("\t".join(r[k] for k in columns))
        return
    for r in sorted(
        measured,
        key=lambda r: int(r["transform_chars"]) / int(r["natural_chars"]),
        reverse=True,
    )[:3]:
        print(
            r["source"],
            r["name"],
            r["transform_chars"],
            r["natural_chars"],
            r["length_ratio"],
            sep="\t",
        )


if __name__ == "__main__":
    main()
