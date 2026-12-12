"""Measure the faithful receipt and any separately checked proof of the same sequent."""

import os, re, shutil, time
from hol_compression import compress_file, declarations
from hol_basis import interpret
from hol_sections import section, TOKEN
from hol_evaluation import evaluation, induction_or_rewrite, horn, definition
from lesson import display
from sources import DK, run


def verify(text, root, work, path, name, holdir, shared, save):
    clock = time.perf_counter
    work.mkdir(parents=True)
    shutil.copyfile(shared["hol-basis-source"], work / "hol.dk")
    run([DK, "check", "-e", "hol.dk"], work)
    start = clock()
    wire, rebuilt, chars, decode = compress_file(text, root, work)
    co = clock() - start
    (work / "Receipt.tcalc").write_text(wire)
    (work / "Expanded.dk").write_text(rebuilt)
    # A proof-preserving receipt must reproduce the source tree, including repeated premises.
    s = clock()
    obs = shared["observe-dk"]
    run(
        [obs, "--chain", "hol.dk", "Expanded.dk"],
        work,
        env={
            **os.environ,
            "COURSE_EXPORT_MODULE": "Expanded",
            "COURSE_EXPORT_FILE": str(work / "Rechecked.dk"),
        },
    )
    native = clock() - s
    s = clock()
    run([DK, "check", "Rechecked.dk"], work)
    recv = clock() - s
    start = clock()
    image, proved, alternate, recipes, semantic_seconds = interpret(rebuilt, work, root)
    decl = declarations(image)
    ports = {
        k: b
        for k, (_, _, b) in decl.items()
        if k.startswith("HOL4_") and b.startswith("HOLBasis.")
    }
    core, instance, grants = section(rebuilt, root, ports, proved)
    (work / "Section.dk").write_text(core)
    (work / "Image.dk").write_text(instance)
    run(
        [
            obs,
            "--chain",
            "hol.dk",
            "HOLBasis.dk",
            "BoolProof.dk",
            "EqualityProofs.dk",
            "Section.dk",
            "Image.dk",
        ],
        work,
        env={
            **os.environ,
            "COURSE_EXPORT_MODULE": "Image",
            "COURSE_EXPORT_FILE": str(work / "Received.dk"),
        },
    )
    run([DK, "check", "-e", "Section.dk"], work)
    run([DK, "check", "Received.dk"], work)
    used = [("supply", k, recipes[k]) for k in grants if k in recipes]
    (work / "Supplied.tcalc").write_text("".join(display(t) + "\n" for t in used))
    grant_chars = sum(len(display(t)) for t in used)
    grant_s = clock() - start - semantic_seconds
    start = clock()
    alt_size = ""
    alt_basis = ""
    alt_full = ""
    alt_steps = ""
    if alternate:
        proof, receipt, alt_basis = alternate
        vocab = {k for k in decl if not k.startswith("thm_")}
        deps = [k for k in grants if re.search(r"\b" + k + r"\b", proof)]
        if any(k in proved for k in deps):
            raise ValueError("classical evidence must remain traceable")
        # Restrict the vocabulary to the declarations needed by this judgment.
        # Its retained declarations have exactly the already-checked source types and bodies.
        alt = (
            "".join(k + " : " + decl[k][1] + ".\n" for k in deps)
            + "thm result : "
            + decl[root][1]
            + " := "
            + proof
            + ".\n"
        )
        needed = set()
        pending = list(set(TOKEN.findall(alt)) & vocab)
        while pending:
            k = pending.pop()
            if k not in needed:
                needed.add(k)
                pending.extend(
                    set(TOKEN.findall(decl[k][1] + " " + decl[k][2])) & vocab
                )
        signature = []
        for k, (tag, t, b) in decl.items():
            if k in needed:
                signature.append(
                    (tag + " " if tag else "")
                    + k
                    + " : "
                    + t
                    + (" := " + b if b else "")
                    + "."
                )
        dest = work / "Alternative.dk"
        dest.write_text("\n".join(signature) + "\n" + alt)
        shared["boolean-checker"].send(str(dest.resolve()))
        from article_session import response

        response(shared["boolean-checker"])
        run([DK, "check", dest.name], work)
        (work / "Alternative.tcalc").write_text(display(receipt) + "\n")
        alt_size = len(display(receipt))
        alt_full = dest.stat().st_size
    ground = evaluation(path, name, work, holdir, shared)
    resource = None
    if ground is not None:
        receipt, alt_steps = ground
        resource = work / "evaluation"
        alt_basis = (
            "compiled source equations" if "rulec" in shared else "source equations"
        )
    elif alt_size == "" or alt_basis == "source citation":
        for reader, label in (
            (induction_or_rewrite, "induction or rewriting"),
            (horn, "scoped rule application"),
            (definition, "structural admission"),
        ):
            result = reader(path, name, work, holdir, shared)
            if result is not None:
                receipt, alt_steps, resource = result
                alt_basis = (
                    "coefficient normalization" if receipt == "normalize" else label
                )
                break
    if resource is not None:
        (work / "Alternative.tcalc").write_text(display(receipt) + "\n")
        alt_size = len(display(receipt))
        alt_full = sum(
            f.stat().st_size for f in resource.glob("*.dk") if f.name != "hol.dk"
        )
    alt_s = clock() - start + semantic_seconds if alt_size != "" else ""
    from replay_receipt import interface
    import json
    from lesson import parse

    body_names = {t[1] for l in wire.splitlines() if (t := parse(l))[0] == "body"}
    boundary = (
        json.dumps(interface(text, root, body_names), separators=(",", ":")) + "\n"
    )
    if save:
        (save / "Interface.json").write_text(boundary)
        for f in (
            "Receipt.tcalc",
            "Expanded.dk",
            "hol.dk",
            "HOLBasis.dk",
            "BoolProof.dk",
            "EqualityProofs.dk",
            "Section.dk",
            "Image.dk",
            "Received.dk",
            "Supplied.tcalc",
            "Alternative.tcalc",
            "Decision.tcalc",
            "Valuation.v",
            "Decision-tree.tcalc",
            "Decision-justification.tcalc",
            "Alternative.dk",
            "Vocabulary.dk",
        ):
            if (work / f).exists():
                shutil.copyfile(work / f, save / f)
        if (work / "Valuation.v").exists():
            shutil.copyfile(
                shared["decision-library"] / "DecisionLibrary.v",
                save / "DecisionLibrary.v",
            )
        if resource:
            for f in (
                *resource.glob("*.tcalc"),
                *resource.glob("*.dk"),
                *resource.glob("roots.tsv"),
                *resource.glob("compiled-times.json"),
            ):
                if f.name != "hol.dk":
                    shutil.copyfile(f, save / ("alternate-" + f.name))
            for i, f in enumerate(
                sorted((resource / "readback").glob("source*/proof.art"))
            ):
                shutil.copyfile(f, save / f"alternate-{i}.art")
    imported = {}
    for entry in (work.parent / "imports.tsv").read_text().splitlines():
        ident, kind, sequent = entry.split("\t", 2)
        imported[ident] = [kind, sequent]
    outstanding = {k: imported[k] for k in grants if k not in proved}
    costs = dict(
        exact_chars=chars,
        grant_chars=grant_chars,
        full_receipt_bytes=len(wire.encode()),
        interface_bytes=len(boundary.encode()),
        encode_s=co - decode,
        expand_s=decode,
        native_s=native,
        receiver_s=recv,
        grant_s=grant_s,
        alt_justification_chars=len(
            (work / "Decision-justification.tcalc").read_text().strip()
        )
        if alternate and (work / "Decision-justification.tcalc").exists()
        else "",
        alternative=alt_basis,
        alt_chars=alt_size,
        alt_readback=alt_full,
        alt_steps=alt_steps,
        alt_s=alt_s,
        outstanding=outstanding,
        supplied_imports={
            k: [*imported[k], display(recipes[k])] for k in grants if k in proved
        },
        grants_before=len(grants),
        grants_after=len(set(grants) - set(proved)),
    )
    return chars + grant_chars, costs
