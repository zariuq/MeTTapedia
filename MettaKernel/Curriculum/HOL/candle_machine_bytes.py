"""Recover a word8-list constant from Candle's protected declaration context."""

import mmap
import re

from hol_sequent_identity import read_sexpr


def word8(term):
    op, word, numeral = term
    if op != "Comb" or word[:2] != ["Const", "word"]:
        raise ValueError("expected a word literal")
    ty = ["Tyapp", "1"]
    for _ in range(3):
        ty = ["Tyapp", "tybit0", ty]
    if word[2] != ["Tyapp", "fun", ["Tyapp", "num"], ["Tyapp", "word", ty]]:
        raise ValueError("expected an eight-bit word")
    if numeral[0] == "Comb" and numeral[1][:2] == ["Const", "NUMERAL"]:
        numeral = numeral[2]
    result = 0
    bit = 1
    while numeral[0] == "Comb":
        _, fn, numeral = numeral
        if fn[0] != "Const" or fn[1] not in ("BIT0", "BIT1") or bit > 128:
            raise ValueError("invalid byte numeral")
        if fn[1] == "BIT1":
            result |= bit
        bit *= 2
    if numeral != ["Const", "_0", ["Tyapp", "num"]]:
        raise ValueError("invalid bit-list tail")
    return result


def bytes_from_event(event, names, prefix):
    declaration = re.compile(rb"^\(ConstSpec\s+\(\(([^\s()]+)", re.MULTILINE)
    with event.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        offsets = {}
        for match in declaration.finditer(data):
            name = match[1].decode()
            if name in offsets:
                raise ValueError("duplicate protected constant definition")
            offsets[name] = match.start()
        result = {}
        for name in names:
            image = bytearray()
            part = name
            seen = set()
            while part != "NIL":
                if part in seen or (part != name and not part.startswith(prefix)):
                    raise ValueError("cyclic or unlicensed byte-list citation")
                seen.add(part)
                start = offsets[part]
                stop = data.find(b"\n\n", start)
                raw = data[start : stop if stop >= 0 else len(data)]
                tag, bindings, _ = read_sexpr(raw.decode().strip())
                [(declared, term)] = bindings
                if tag != "ConstSpec" or declared != part:
                    raise ValueError("incorrect protected definition")
                while term[0] == "Comb":
                    _, head, term = term
                    op, cons, first = head
                    if op != "Comb" or cons[:2] != ["Const", "CONS"]:
                        raise ValueError("expected a byte-list constructor")
                    image.append(word8(first))
                if term[0] != "Const":
                    raise ValueError("unbound or malformed byte-list tail")
                part = term[1]
            result[name] = bytes(image)
    return result
