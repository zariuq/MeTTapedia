#!/usr/bin/env python3
"""Check the import direction between theory, formats and validation."""

from lean_module_manifest import PACKAGE, parse_headers
from plan_lean_source_coverage import sources


VALIDATION = "Mettapedia.Validation"
FORMATS = "Mettapedia.Tools.Formats"


def within(name, root):
    return name == root or name.startswith(root + ".")


def forbidden_imports(package=PACKAGE):
    candidates = []
    for path in sources(package, "Mettapedia"):
        module = ".".join(path.with_suffix("").parts)
        if within(module, VALIDATION):
            continue
        body = (package / path).read_bytes()
        if b"Validation" in body or b"Formats" in body:
            banned = (VALIDATION,) if within(module, FORMATS) else (VALIDATION, FORMATS)
            candidates.append((path, banned))

    headers = parse_headers([package / path for path, _ in candidates])
    return [
        (path, entry["module"])
        for (path, banned), header in zip(candidates, headers, strict=True)
        for entry in header["result"]["imports"]
        if any(within(entry["module"], root) for root in banned)
    ]


def main():
    violations = forbidden_imports()
    if violations:
        raise SystemExit("Forbidden format or validation imports\n" + "\n".join(
            f"{path} imports {name}" for path, name in violations
        ))
    print("Mettapedia theory, format tools and validation satisfy the import boundary.")


if __name__ == "__main__":
    main()
