from common import HERE, COURSE, Missing, save_directory
from dedukti import Parser
from lesson import display
from sources import WORKSPACE, DK, run
from pathlib import Path
import re, os, shutil, hashlib


def observer(work):
    src = WORKSPACE / "tcalc"
    code = (src / "dk_tcalc.c").read_text()

    def before(anchor, insertion):
        nonlocal code
        if code.count(anchor) != 1:
            raise ValueError("native declaration observation site changed: " + anchor)
        code = code.replace(anchor, insertion + anchor)

    before(
        "static bool check_dk_buf(", (HERE / "receipt_printer.inc").read_text() + "\n"
    )
    before(
        "    uint32_t sid = sym_declare(sym_tok.text",
        '    Occ checked_for_export = (body_tm && getenv("COURSE_EXPORT_MODULE")) ? dk_check(dk->T_CTX_NIL, body_tm, decl_tp, NULL) : 0;\n    if (body_tm && getenv("COURSE_EXPORT_MODULE") && !checked_for_export) { ok=false; break; }\n',
    )
    before(
        "    if (is_thm) st->thms++",
        "    course_observe(sid, kind, tp_sort_occ, checked_for_export);\n",
    )
    before(
        "int tc_dk_cli(int argc, char **argv)",
        (HERE / "compression/dk_session.inc").read_text() + "\n",
    )
    before(
        '    if (strcmp(argv[i],"--live-module")',
        '    if (!strcmp(argv[i], "--checked-children")) return inited && chain_mode ? course_children() : 1;\n',
    )
    adapted = work / "dk_observer.c"
    adapted.write_text(code)
    out = work / "read-typing"
    run(
        [
            "cc",
            "-O2",
            "-I",
            src,
            src / "tcalc.c",
            src / "compiled/ordinary_flat_cesta_runtime.o",
            adapted,
            "-o",
            out,
        ],
        work,
    )
    return out


def holide(work):
    home = WORKSPACE / "repos/Holide"
    dir = work / "holide"
    dir.mkdir()
    shutil.copytree(home / "src", dir / "src")
    for f in (dir / "src").glob("*.ml"):
        s = f.read_text()
        f.write_text(s.replace("Pervasives.", "Stdlib."))
    path = dir / "src/thm.ml"
    code = path.read_text()
    admission = "let declare_axiom comment (gamma, p) ="
    address = "let id = ThmSharing.add (gamma, p, Axiom(gamma, p)) in"
    if code.count(admission) != 1 or code.count(address) != 1:
        raise ValueError("Holide import observation site changed")
    code = code.replace(
        admission,
        (HERE / "compression/ArticleImports.ml").read_text() + "\n" + admission,
    )
    code = code.replace(address, address + "\n      record_import id comment gamma p;")
    marker = 'define_thm "thm" thm'
    if code.count(marker) != 1:
        raise ValueError("Holide root publication changed")
    path.write_text(
        code.replace(
            marker,
            'let root = define_thm "thm" thm in\n  Printf.printf "COURSE-ROOT %d\\n" (ThmSharing.find root); root',
        )
    )
    article_src = dir / "src/article.ml"
    article_code = article_src.read_text()
    occurrence = "Thm(Thm.axiom gamma p) :: stack"
    if article_code.count(occurrence) != 1:
        raise ValueError("Holide axiom command changed")
    article_src.write_text(
        article_code.replace(
            occurrence,
            'let th=Thm.axiom gamma p in (if Sys.getenv_opt "COURSE_IMPORTS" <> None then '
            'Printf.printf "COURSE-IMPORT %d\\n" (Thm.ThmSharing.find th)); Thm(th) :: stack',
        )
    )
    shutil.copyfile(HERE / "compression/ArticleServer.ml", dir / "src/articleServer.ml")
    main = dir / "src/main.ml"
    entry = "let () =\n  Arg.parse"
    text = main.read_text()
    if text.count(entry) != 1:
        raise ValueError("unknown Holide entry point")
    main.write_text(
        text.replace(
            entry,
            'let () = if Array.length Sys.argv=4 && Sys.argv.(1)="--checked-prefix" then ArticleServer.serve Sys.argv.(2) Sys.argv.(3) else begin\n  Arg.parse',
        )
        + "\nend\n"
    )
    run(
        [
            "ocamlbuild",
            "-classic-display",
            "-no-links",
            "-libs",
            "str,unix",
            "-I",
            "src",
            "-build-dir",
            "build",
            "main.native",
        ],
        dir,
    )
    return dir / "build/src/main.native"


def make_articles(path, names, work, holdir):
    cake = WORKSPACE / "CakeML"
    poly = cake / "polyml-local"
    env = {
        **os.environ,
        "HOLDIR": str(holdir),
        "PATH": os.pathsep.join(
            map(
                str,
                [cake / "hol-shims", poly / "bin", holdir / "bin", os.environ["PATH"]],
            )
        ),
        "LD_LIBRARY_PATH": str(poly / "lib")
        + os.pathsep
        + os.environ.get("LD_LIBRARY_PATH", ""),
    }
    source = COURSE / path
    script = source.read_text()
    # Read each named theorem while its proof is still present in the logging kernel.
    handlers = """fun courseTy {Thy,Tyop} = (case (Thy,Tyop) of ("min","fun") => ([], "->") | ("min","bool") => ([], "bool") | _ => (["HOL4",Thy],Tyop));
fun courseConst {Thy,Name} = (case (Thy,Name) of ("min","=") => ([], "=") | ("arithmetic","NUMERAL") => (["Unwanted"],"id") | _ => (["HOL4",Thy],Name));
val _=Logging.set_tyop_name_handler courseTy;
val _=Logging.set_const_name_handler courseConst;
"""
    begin = re.search(r'new_theory\s*"[^"]+"\s*;', script)
    end = re.search(r"val _\s*=\s*export_theory\s*\(\s*\)", script)
    if not begin or not end:
        raise ValueError("missing HOL4 theory boundary")
    articles = []
    for i, n in enumerate(names):
        directory = work / ("source" + str(i))
        directory.mkdir(exist_ok=True)
        art = directory / "proof.art"
        recorder = (
            f'val _=Logging.raw_start_logging [] (TextIO.openOut "{art}");\n' + handlers
        )
        finish = (
            f"val _=ignore(Logging.export_thm {n});\nval _=Logging.stop_logging();\n"
        )
        text = (
            script[: begin.end()]
            + "\n"
            + recorder
            + script[begin.end() : end.start()]
            + finish
            + script[end.start() :]
        )
        (directory / source.name).write_text(text)
        run(
            [
                holdir / "bin/Holmake",
                "-j1",
                f"HOLDIR={holdir}",
                f"POLY={poly}/bin/poly",
                source.name.removesuffix("Script.sml") + "Theory.uo",
            ],
            directory,
            env=env,
        )
        articles.append(art)
    return articles


def check(path, group, work, shared):
    from contextlib import ExitStack

    with ExitStack() as lifetime:
        return _check(path, group, work, shared, lifetime)


def _check(path, group, work, shared, lifetime):
    from replay import record

    holdir = Path(
        os.environ.get("HOL_LOGGING_DIR", str(WORKSPACE / "CakeML/HOL4"))
    ).resolve()
    status = (
        (holdir / "tools/lastbuildoptions").read_text()
        if (holdir / "tools/lastbuildoptions").exists()
        else ""
    )
    if "--otknl" not in status or not (holdir / "sigobj/Logging.uo").is_file():
        raise ValueError(
            "HOL4 logging kernel is required; set HOL_LOGGING_DIR to its build"
        )
    if "observe-dk" not in shared:
        shared["observe-dk"] = observer(shared["work"])
    if "holide" not in shared:
        shared["holide"] = holide(shared["work"])
    from resident_hol import HOL
    from article_session import ArticleSession

    shared = dict(shared)
    hol = work / "hol.dk"
    shutil.copyfile(WORKSPACE / "repos/Holide/dedukti/hol.dk", hol)
    shared["hol-basis-source"] = hol
    run([DK, "check", "-e", hol.name], work)

    def own(x):
        lifetime.callback(x.close)
        return x

    from live_tools import shared_tool
    from decision_readback import prepare

    decision_dir, _ = shared_tool("decision-library", prepare)
    shared["decision-library"] = decision_dir
    primary = own(HOL(holdir, work / "source-session"))
    script = (COURSE / path).read_text()
    primary.source(script)
    shared["source-session"] = primary
    files = primary.emit([r[2] for r in group], work)
    if primary.definition_offsets:
        shared["fresh-sessions"] = {}
        shared["admission-bases"] = {}
        for name, offset in primary.definition_offsets.items():
            clauses = script[offset:].split("End", 1)[0]
            if "/\\" not in clauses:
                continue
            fresh = own(HOL(holdir, work / ("admission-session-" + name)))
            # The independent theory ends before the declaration being tested. Cache only its
            # prerequisites. Its article dictionary is the one both receivers actually check.
            fresh.source(script[:offset] + "\nval _ = export_theory();")
            library = """let open TypeBasePure
              fun relevant i = let val (thy, _) = ty_name_of i
                               in thy = current_theory() orelse thy = "num" end
              val datatypes = List.filter relevant (listItems (TypeBase.theTypeBase()))
              in List.concat (map (fn i => [axiom_of i,induction_of i]) datatypes) end"""
            prefix = fresh.extend("priorDatatypes", library)
            shared["fresh-sessions"][name] = fresh
            shared["admission-bases"][name] = own(
                ArticleSession(prefix, work / ("base-" + name), shared)
            )
    from hol_evaluation import prepare_programs

    common_proofs = prepare_programs(primary, script)
    lib = primary.extend("logical", common_proofs)
    shared["article-session"] = own(ArticleSession(lib, work / "article-base", shared))
    from live_tools import Pipe

    for libname in ("HOLBasis.dk", "BoolProof.dk"):
        shutil.copyfile(HERE / "compression" / libname, work / libname)
    bool_checker = own(
        Pipe(
            [
                shared["observe-dk"],
                "--chain",
                hol,
                "HOLBasis.dk",
                "BoolProof.dk",
                "--checked-children",
            ],
            work,
        )
    )
    bool_checker.until(b"@ready")
    shared["boolean-checker"] = bool_checker
    rows = []
    from common import timed_items

    for (line, kind, n), a in timed_items(
        zip(group, files, strict=True), shared, path, lambda item: item[0][2]
    ):
        checked_article = a.read_bytes()
        identity = hashlib.sha256(checked_article).hexdigest()
        size = 0
        costs = {}
        src = work / "Article.dk"
        dest = work / "Published.dk"
        try:
            try:
                result = run(
                    [shared["holide"], "--quiet", "-o", src, a],
                    work,
                    env={**os.environ, "COURSE_IMPORTS": str(work / "imports.tsv")},
                )
            except ValueError as ex:
                raise Missing("opentheory-command", str(ex)) from ex
            roots = re.findall(r"^COURSE-ROOT ([0-9]+)$", result, re.M)
            if not roots:
                raise Missing("opentheory-export", "article has no exported theorem")
            env = {
                **os.environ,
                "COURSE_EXPORT_MODULE": "Article",
                "COURSE_EXPORT_FILE": str(dest),
            }
            try:
                run([shared["observe-dk"], "--chain", hol, src], work, env=env)
            except ValueError as ex:
                raise Missing("hol-proof-replay", str(ex)) from ex
            text = dest.read_text()
            declarations = {}
            for decl in text.splitlines():
                m = re.match(r"^(?:(?:thm|def) )?(\w+) : (.*)\.$", decl)
                if not m:
                    raise ValueError("unreadable emitted declaration")
                name, _, body = m[2].partition(" := ")
                declarations[m[1]] = body
            root = "thm_" + roots[-1]
            if not declarations.get(root):
                raise Missing(
                    "source-proof-recording", "export is only an imported sequent"
                )
            seen = set()
            todo = [root]
            grants = []
            while todo:
                k = todo.pop()
                if k in seen:
                    continue
                seen.add(k)
                proof = declarations[k]
                if not proof:
                    grants.append(k)
                else:
                    todo.extend(re.findall(r"\bthm_[0-9]+\b", proof))
            # Preserve proof sharing; the printing unit is one normalized S-expression per proof body.
            size = sum(
                len(display(Parser(declarations[k]).exp()))
                for k in seen
                if declarations[k]
            )
            run([DK, "check", dest.name], work)
            folder = save_directory(n)
            if folder:
                for file in (a, src, dest, hol):
                    shutil.copyfile(file, folder / file.name)
                (folder / "root.txt").write_text(root + "\n")
            from measured_hol import verify

            shared["hol-basis-source"] = hol
            size, costs = verify(
                text,
                root,
                work / ("receipt-" + str(line)),
                path,
                n,
                holdir,
                shared,
                folder,
            )
            if "timings" in shared:
                shared["timings"][path + "#" + n] = costs
            status = "relative" if costs["grants_after"] else "accepted"
            key = ""
            why = f"{len(seen)} source proof declarations, {costs['grants_before'] - costs['grants_after']} imported sequents supplied, {costs['grants_after']} external theorem sequents"
            if costs["grants_after"]:
                from standard_articles import StandardArticles

                # This stock article is a proposed readback of the checked receipt.
                # compress_file compared every recovered proof operand against its
                # native image; the original byte sequence is held fixed across both checks.
                if a.read_bytes() != checked_article:
                    raise ValueError(
                        "the OpenTheory readback changed after Transform validation"
                    )
                identities = [
                    "thm_" + x
                    for x in re.findall(r"^COURSE-IMPORT (\d+)$", result, re.M)
                ]
                receiver = shared_tool("opentheory-standard", StandardArticles)
                stock = receiver.receive(a, identities)
                costs["standard_library"] = stock
                covered = set(stock["supplied"]) & set(costs["outstanding"])
                why += f"; stock OpenTheory supplies {len(covered)} further source ports, {len(stock['requires'])} remaining assumptions"
                if not stock["requires"]:
                    status = "accepted"
        except Missing as ex:
            status, key, why = "open", ex.capability, str(ex)
        rows.append(
            record(
                path,
                line,
                kind,
                n,
                status,
                key,
                why,
                size,
                "dedukti+opentheory" if costs.get("standard_library") else "dedukti",
                identity,
            )
        )
    return rows
