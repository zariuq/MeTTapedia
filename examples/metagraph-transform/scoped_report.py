"""The effective-use token changes one header, never an outcome or a counter."""


def expected_report(private, needed):
    if not needed:
        return private
    header, newline, body = private.partition(b"\n")
    mark = b" (budget "
    if (not newline or not header.startswith(b"(interpretation ") or
            header.count(mark) != 1 or b" (store-atoms " in header or b"\n(interpretation " in private):
        raise ValueError("expected one complete, unmarked private interpretation")
    return header.replace(mark, b" (store-atoms open)"+mark) + newline + body


OPEN_REFUSALS = {
    b"error: tcalc on a CeTTa space: an initial atom has unknowns, which this store does not hold yet\n",
    b"error: tcalc on a CeTTa space: a firing made an atom with unknowns, which this store does not hold yet\n",
}
