"""Recover a source lambda telescope from its already checked declaration."""

from lesson import CETTA, display, parse
from sources import run
from common import HERE
from functools import lru_cache


@lru_cache(maxsize=256)
def trace(depth):
    # The computation is parametric in binder names, domains, and the final term.
    # Run once per arity on independent ports. Instantiations only replace leaves.
    from tempfile import TemporaryDirectory
    from pathlib import Path

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        path = work / "tel.tcalc"
        sig = "range"
        n = "z"
        for i in reversed(range(depth)):
            sig = ("pi", "v" + str(i), "d" + str(i), sig)
            n = ("s", n)
        path.write_text(
            (HERE / "compression/telescope.tcalc").read_text()
            + "\n"
            + display(("open", "root", n, sig, "hole", "end"))
            + "\n"
        )
        rows = run(
            [
                CETTA,
                "--lang",
                "tcalc",
                "--profile",
                "step=every;observe=outcomes",
                path,
            ],
            work,
        ).splitlines()
        (store,) = (parse(s) for s in rows if s.startswith("(outcome "))
        ((_, key, t),) = store[1:]
        if key != "root" or "(finished true)" not in rows[-1]:
            raise ValueError("unclosed telescope")
        return t


def shorten(typ, body):
    t, p = typ, body
    frames = []
    while (
        isinstance(t, tuple)
        and isinstance(p, tuple)
        and t[0] == "forall"
        and p[0] == "fn"
        and len(t[1]) == len(p[1]) == 1
        and p[1] == t[1]
    ):
        frames.append(t[1][0])
        t, p = t[2], p[2]
    n = len(frames)
    if not n:
        return body, body
    receipt = ("under", str(n), p)
    if len(display(receipt)) >= len(display(body)):
        return body, body
    restored = expand(typ, parse(display(receipt)))
    if restored != body:
        raise ValueError("telescope expansion changed a source operand")
    return receipt, restored


def expand(typ, receipt):
    if not isinstance(receipt, tuple) or receipt[0] != "under":
        return receipt
    if len(receipt) != 3:
        raise ValueError("malformed telescope")
    tau = typ
    env = {"hole": receipt[2]}
    for i in range(int(receipt[1])):
        if not isinstance(tau, tuple) or tau[0] != "forall" or len(tau[1]) != 1:
            raise ValueError("binder exceeds the declared telescope")
        env["v" + str(i)], env["d" + str(i)] = tau[1][0]
        tau = tau[2]

    def fill(t):
        if isinstance(t, str):
            return env[t]
        if t[0] != "lam":
            raise ValueError("unexpected expansion")
        return ("fn", ((env[t[1]], env[t[2]]),), fill(t[3]))

    return fill(trace(int(receipt[1])))
