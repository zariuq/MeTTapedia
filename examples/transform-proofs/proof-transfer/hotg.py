"""Export Megalodon's checked proof value; distinguish theorem citations from theory grants."""

from pathlib import Path
import hashlib, shutil, os
from common import COURSE, Missing
from lesson import parse, display
from sources import MEG, run
from transfer import Transfer, render
from lf_replay import raw
from material_receiver import MaterialReceiver, church_proof


def build(work):
    src = MEG.parents[1] / "src/megalodon.ml"
    old = src.read_text()
    marker = 'if (!verbosity > 19) then (Printf.printf "Double checking:'
    if old.count(marker) != 1:
        raise ValueError("unrecognized upstream proof export location")
    p = work / "wire_mega.ml"
    p.write_text(
        old.replace(
            marker,
            'if !sexprinfo then Printf.printf "(CHECKEDBODY %s)\\n" (pf_to_sexpr dgpf);\n              '
            + marker,
        )
    )
    lib = MEG.parent
    libs = "hashbtc ser hashaux hash hashold mathdata mathdatapfg syntax parser lexer megaauto interpret".split()
    out = work / "wire-mega"
    errors = []
    for compiler in dict.fromkeys(
        filter(
            None,
            [
                os.environ.get("MEGALODON_OCAMLOPT"),
                shutil.which("ocamlopt"),
                "/usr/bin/ocamlopt",
            ],
        )
    ):
        if not Path(compiler).exists():
            continue
        try:
            run([compiler, "-I", "+unix", "-I", lib, "-c", p], work)
            run(
                [
                    compiler,
                    "-I",
                    "+unix",
                    "-I",
                    lib,
                    "-o",
                    out,
                    "unix.cmxa",
                    lib / "hashbtcstub.o",
                    *[lib / (k + ".cmx") for k in libs],
                    work / "wire_mega.cmx",
                ],
                work,
            )
            return out
        except ValueError as ex:
            errors.append(str(ex))
    raise ValueError(
        "cannot link against the original Megalodon objects: " + " ".join(errors)
    )


def collect(source, compiled, work):
    side = source.with_suffix(".mg.pre")
    args = []
    pre = ()
    if side.exists():
        p = MEG.parents[1] / "examples/egal" / side.read_text().strip()
        args = ["-I", p]
        pre = parse("(" + run([MEG, "-sexprinfo", p], work) + ")")
    stock = run([MEG, *args, "-sexprinfo", source], work)
    out = run([compiled, *args, "-sexprinfo", source], work)
    filtered = "".join(
        l for l in out.splitlines(True) if not l.startswith("(CHECKEDBODY ")
    )
    if filtered != stock:
        raise ValueError("proof printer changed the stock event stream")
    events = parse("(" + out + ")")
    proofs = {}
    current = None
    for f in events:
        if f[0] == "THM":
            current = f[1]
        elif f[0] == "CHECKEDBODY":
            if not current or current in proofs:
                raise ValueError("unpaired proof body")
            proofs[current] = f[1]
        elif f[0] == "QED":
            current = None
        elif "ADMIT" in f[0]:
            raise ValueError("admitted source theorem")
    return pre, events, proofs


class Host:
    def __init__(self, t):
        self.t = t
        self.material = MaterialReceiver()
        self.discharged = {}
        self.types = {}
        self.thms = {}
        self.prims = {}
        self.serial = 0
        self.assumptions = {}
        self.grant_names = {}
        self.grant_terms = {}
        self.support = {}

    def expr(self, t, types, terms=(), hyps=(), used=None):
        h, *a = t
        val = lambda x: self.expr(x, types, terms, hyps, used)
        if h == "PROP":
            return "Prop"
        if h == "SET":
            if not hasattr(self, "carrier"):
                self.carrier = self.param("Type", "carrier")
            return self.carrier
        if h in ("TPV", "TPVAR"):
            return types[int(a[0])]
        if h == "DB":
            return terms[int(a[0])]
        if h == "HYP":
            return hyps[int(a[0])]
        if h in ("IMP", "AR"):
            return ("->", val(a[0]), val(a[1]))
        if h in ("ALL", "LAM", "TLAM", "PLAM"):
            isproof = h == "PLAM"
            v = ("h" if isproof else "x") + str(len(hyps if isproof else terms))
            b = self.expr(
                a[1],
                types,
                terms if isproof else (v, *terms),
                (v, *hyps) if isproof else hyps,
                used,
            )
            return ("forall" if h == "ALL" else "fn", ((v, val(a[0])),), b)
        if h in ("TMH", "KNOWN", "PRIM"):
            table = {"TMH": self.types, "KNOWN": self.thms, "PRIM": self.prims}[h]
            if a[0] not in table:
                raise Missing("content-addressed-import", h + " " + a[0])
            k = table[a[0]]
            if used is not None:
                used.update(self.assumptions.get(k, ()))
            return k
        if h in ("AP", "TPAP", "PTPAP", "PTMAP", "PPFAP"):
            return (val(a[0]), val(a[1]))
        raise Missing("hotg-constructor", h)

    def param(self, ty, role, source=None):
        k = "parameter" + str(self.serial)
        self.serial += 1
        self.t.m.checker.declare(k, ty)
        self.t.words["rocq"][k] = k
        typ = render(raw(ty), self.t.words["rocq"], "rocq")
        witness = church_proof(*source, self) if role == "axiom" and source else None
        if witness:
            from common import HERE

            helpers = (HERE / "compression/ChurchNat.v").read_text()
            if helpers not in self.t.code["rocq"]:
                self.t.code["rocq"].append(helpers)
            self.t.code["rocq"].append(f"Definition {k} : {typ} := {witness}.")
            self.discharged[k] = witness.split()[0]
        else:
            self.t.code["rocq"].append(f"Variable {k} : {typ}.")
        self.material.add(k, raw(ty), source=source, carrier=role == "carrier")
        if role == "axiom":
            self.assumptions[k] = {k}
        return k

    def load(self, f, proof=None):
        h = f[0]
        used = set()
        if h == "PRIM":
            _, i, n, hashid, ty, *_ = f
            k = self.param(self.expr(ty, ()), "constant", (n, hashid))
            self.types[hashid] = self.prims[i] = k
            return
        n, hashid = f[1:3]
        count = int(f[4] if h == "THM" else f[3])
        names = tuple("A" + str(i) for i in range(count))
        params = tuple((a, "Type") for a in names)

        def poly(term, kind):
            a = self.expr(term, names, used=used)
            return (kind, params, a) if params else a

        ty = poly(f[5] if h == "THM" else f[4], "forall")
        if h in ("PARAM", "AXIOM"):
            if h == "AXIOM":
                checked = next(
                    (
                        k
                        for k, support in self.assumptions.items()
                        if not support
                        and k in self.t.m.checker.defs
                        and self.t.m.checker.types[k] == raw(ty)
                    ),
                    None,
                )
                if checked is not None:
                    self.thms[hashid] = checked
                    return
            k = self.param(ty, h.lower(), (n, hashid))
            if h == "AXIOM":
                self.grant_names[k] = f"{n}@{hashid}"
                self.grant_terms[k] = display(f[4])
            (self.types if h == "PARAM" else self.thms)[hashid] = k
            return
        body = poly(proof if h == "THM" else f[5], "fn")
        k, checked, expected = self.t.add(n, ty, body)
        self.material.add(k, expected, checked)
        if used and k in self.material.words:
            self.material.roots[n] = k
            if k in self.material.hierarchy.words:
                self.material.hierarchy.roots[n] = k
        self.assumptions[k] = used
        self.support[n] = sorted(used)
        (self.thms if h == "THM" else self.types)[hashid] = k
        return len(display(self.t.last_wire)), used


def decl_deps(f):
    fields = f[4:5] if f[0] == "PRIM" else f[4:] if f[0] != "THM" else f[5:]
    return set().union(*(dependencies(v) for v in fields))


def dependencies(x):
    if not isinstance(x, tuple):
        return set()
    if x[0] in ("TMH", "KNOWN", "PRIM"):
        return {(x[0], x[1])}
    return set().union(*(dependencies(v) for v in x[1:]))


def check(path, group, work, shared):
    from replay import record

    if "mega" not in shared:
        shared["mega"] = build(shared["work"])
    pre, events, proofs = collect(COURSE / path, shared["mega"], work)
    host = Host(Transfer(["rocq"], work))
    idx = {}
    for f in pre:
        if f[0] == "PRIM":
            idx.setdefault(("PRIM", f[1]), f)
            idx.setdefault(("TMH", f[3]), f)
        elif f[0] in ("PARAM", "DEF", "AXIOM"):
            idx.setdefault(("KNOWN" if f[0] == "AXIOM" else "TMH", f[2]), f)
    # Resolve proof citations by statement identity, independently of chapter order.
    # This library is checked from the same source its standalone transfer uses.
    library_proofs = {}
    if not path.endswith("/01_basics.mg"):
        if "hotg-basics" not in shared:
            shared["hotg-basics"] = collect(
                COURSE / "Megalodon/01_basics.mg", shared["mega"], work
            )[1:]
        basics, bodies = shared["hotg-basics"]
        for item in basics:
            if item[0] == "DEF":
                idx.setdefault(("TMH", item[2]), item)
            elif item[0] == "THM":
                library_proofs[item[2]] = (item, bodies[item[1]])
    loaded = set()
    active = set()

    def prepare(key):
        if key in loaded or (
            key not in idx and not (key[0] == "KNOWN" and key[1] in library_proofs)
        ):
            return
        if key in active:
            raise Missing(
                "content-addressed-import",
                "recursive preamble resolution for " + repr(key),
            )
        if (
            key[1]
            in {"KNOWN": host.thms, "TMH": host.types, "PRIM": host.prims}[key[0]]
        ):
            return
        active.add(key)
        body = None
        if key in idx:
            f = idx[key]
        else:
            f, body = library_proofs[key[1]]
        try:
            for dep in sorted(decl_deps(f) | dependencies(body)):
                prepare(dep)
            host.load(f, body)
            loaded.add(key)
        finally:
            active.remove(key)

    byname = {n: (line, kind) for line, kind, n in group}
    rows = []
    from common import timed_items

    for f in timed_items(
        events,
        shared,
        path,
        lambda f: f[1]
        if f[0] in ("PARAM", "AXIOM", "DEF", "THM", "PRIM") and f[1] in byname
        else None,
    ):
        if f[0] not in ("PARAM", "AXIOM", "DEF", "THM", "PRIM"):
            continue
        n = f[1]
        b = proofs[n] if f[0] == "THM" else f[5] if f[0] == "DEF" else None
        try:
            for dep in sorted(decl_deps(f) | dependencies(b)):
                prepare(dep)
            result = host.load(f, b)
            if result is None:
                continue
            size, used = result
            remaining = used - host.discharged.keys()
            status = "relative" if remaining else "accepted"
            key = ""
            why = f"{len(remaining)} source axiom(s)"
            if remaining:
                why += " " + ", ".join(sorted(host.grant_names[k] for k in remaining))
            if used - remaining:
                why += "; Rocq supplies " + ", ".join(
                    sorted(host.discharged[k] for k in used - remaining)
                )
        except Missing as e:
            if b is None:
                continue
            status = "open"
            key = e.capability
            why = str(e)
            size = 0
        ln, kind = byname[n]
        rows.append(
            record(
                path,
                ln,
                kind,
                n,
                status,
                key,
                why,
                size,
                "rocq",
                hashlib.sha256(display(b).encode()).hexdigest(),
            )
        )
    support = host.material.audit(work)
    host.material.hierarchy.audit(work)
    for result in rows:
        n = result["name"]
        if n in support:
            result["target"] += "+lean-zfset"
            result["detail"] += (
                "; Lean material model supplies all source grants; receiver axioms "
                + (", ".join(support[n]) or "none")
            )
            if host.material.roots[n] in host.material.conditional:
                result["detail"] += (
                    "; hypothesis CofinalInaccessibles.{0} (least closed universe containing each set)"
                )
            elif not support[n]:
                result["status"] = "accepted"
        if n in host.material.hierarchy.roots:
            result["target"] += "+agda-V"
            result["detail"] += "; safe Cubical Agda V supplies every used set law"
            result["status"] = "accepted"
        if "timings" in shared and host.support.get(n):
            key = path + "#" + n
            stage = shared["timings"].setdefault(key, {})
            used = host.support[n]
            stage["required_source_facts"] = {
                host.grant_names[k]: host.grant_terms[k] for k in used
            }
            stage["rocq_supplies"] = {
                host.grant_names[k]: host.discharged[k]
                for k in used
                if k in host.discharged
            }
            if n in support:
                stage["material_axioms"] = support[n]
                stage["material_enclosure_hypothesis"] = (
                    host.material.roots[n] in host.material.conditional
                )
            stage["safe_material_receiver"] = n in host.material.hierarchy.roots
    return rows
