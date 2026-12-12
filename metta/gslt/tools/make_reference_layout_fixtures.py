"""Exercise the authored comparison with different declaration and port orders."""

from pathlib import Path
import re
import sys


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected one fixture occurrence of {old!r}")
    return text.replace(old, new)


def reordered(text):
    sort_block = re.search(r"Types \{([^{}]+)\}", text)
    if sort_block is None:
        raise ValueError("missing fixture sort declarations")
    sorts = [name.strip() for name in sort_block[1].split(";") if name.strip()]
    text = replace_once(text, sort_block[0], "Types { " + "; ".join(reversed(sorts)) + "; }")
    declarations = r"(?ms)(^    (?:Terms|Rewrites|Equations) \{\n)(.*?)(^    \})"
    def reorder_block(match):
        items = list(reversed(match[2].splitlines(keepends=True)))
        if "Terms" in match[1]:
            items = items[1:] + items[:1]
        return match[1] + "".join(items) + match[3]

    text, count = re.subn(declarations, reorder_block, text)
    if count != 4:
        raise ValueError("missing fixture constructor, rewrite, or equation declarations")
    return replace_once(text, "Module MegalodonConversion {", "Module MegalodonReordered {")


def moved_ports(text):
    for old, new in (
        ('"App" . function:Tm, argument:Tm', '"App" . argument:Tm, function:Tm'),
        ('"TypeApp" . function:Tm, argument:Tp', '"TypeApp" . argument:Tp, function:Tm'),
        ('"Lam" . domain:Tp, ^x.body:[Tm -> Tm]', '"Lam" . ^x.body:[Tm -> Tm], domain:Tp'),
        ('"App"("Lam"(domain, ^.body), argument)', '"App"(argument, "Lam"(^.body, domain))'),
        ('"TypeApp"("TypeLam"(^.body), argument)', '"TypeApp"(argument, "TypeLam"(^.body))'),
        ('"Lam"(domain, ^x."App"(f, x))', '"Lam"(^x."App"(x, f), domain)'),
        ('"TypeLam"(^a."TypeApp"(f, a))', '"TypeLam"(^a."TypeApp"(a, f))'),
    ):
        text = replace_once(text, old, new)
    return replace_once(text, "Module MegalodonReordered {", "Module MegalodonMovedPorts {")


if __name__ == "__main__":
    source, reordered_file, moved_file = map(Path, sys.argv[1:])
    changed = reordered(source.read_text(encoding="utf-8"))
    reordered_file.write_text(changed, encoding="utf-8")
    moved_file.write_text(moved_ports(changed), encoding="utf-8")
