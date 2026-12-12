"""Keep a proof-recording HOL4 theory and immutable snapshots of its article dictionary."""

import json, os, re, shutil
from pathlib import Path
from common import WORKSPACE
from live_tools import Pipe

HANDLERS = """fun courseTy {Thy,Tyop} = (case (Thy,Tyop) of ("min","fun") => ([], "->") | ("min","bool") => ([], "bool") | _ => (["HOL4",Thy],Tyop));
fun courseConst {Thy,Name} = (case (Thy,Name) of ("min","=") => ([], "=") | ("arithmetic","NUMERAL") => (["Unwanted"],"id") | _ => (["HOL4",Thy],Name));
val _=CourseLogging.set_tyop_name_handler courseTy;
val _=CourseLogging.set_const_name_handler courseConst;
"""


def quoted(p):
    return json.dumps(str(p), ensure_ascii=False)


def logger(holdir, destination):
    # The stock printer is unchanged. Each snapshot saves its two persistent
    # dictionary roots and the next free address. Exporting a child must leave
    # the source theorem's proof available to subsequent children.
    text = (holdir / "src/opentheory/postbool/Logging.sml").read_text()

    def change(a, b):
        nonlocal text
        if text.count(a) != 1:
            raise ValueError("HOL4 logging interface changed: " + a)
        text = text.replace(a, b)

    change("structure Logging :> Logging =", "structure CourseLogging =")
    change(
        'register_trace("opentheory logging"', 'register_trace("course article logging"'
    )
    change(
        "val (log_term, log_thm, log_clear,",
        "val (log_term, log_thm, log_clear, snapshot,",
    )
    change("val (reset_key,next_key) = let", "val (reset_key,next_key,saveKey) = let")
    change(
        "in (reset,next) end",
        "in (reset,next,fn () => let val k = !key in fn () => key := k end) end",
    )
    change(
        "val (reset_dict,peek_dict,save_dict) = let",
        "val (reset_dict,peek_dict,save_dict,saveDict) = let",
    )
    change(
        "in (reset,peek,save) end",
        "in (reset,peek,save,fn () => let val d = !dict in fn () => dict := d end) end",
    )
    change(
        "in (log_term, log_thm, reset_dict,",
        "in (log_term, log_thm, reset_dict,\n    fn () => let val k=saveKey() and d=saveDict() in fn () => (k();d()) end,",
    )
    change("val _ = delete_proof th\nin th end", "in th end")
    change(
        "val (log_term, log_thm, log_clear, snapshot,",
        "val (log_term, log_thm, log_clear, snapshot, derived,",
    )
    change(
        "fn () => let val k=saveKey() and d=saveDict() in fn () => (k();d()) end,",
        "fn () => let val k=saveKey() and d=saveDict() in fn () => (k();d()) end, [DISCH_pth,MP_pth,SPEC_pth,EXISTS_pth,CHOOSE_pth,CONJ_pth,CONJUNCT1_pth,CONJUNCT2_pth,DISJ1_pth,DISJ2_pth,DISJ_CASES_pth,NOT_ELIM_pth,NOT_INTRO_pth,Def_tyop_pth],",
    )
    destination.write_text(text)


class HOL:
    def __init__(self, holdir, directory):
        self.home = Path(directory).resolve()
        self.home.mkdir(parents=True, exist_ok=True)
        self.holdir = holdir
        lib = self.home / "CourseLogging.sml"
        logger(holdir, lib)
        boot = self.home / "Server.sml"
        boot.write_text(
            'val _=PolyML.print_depth 0; val _=load "Logging";\n'
            + "val _=QUse.use "
            + quoted(lib)
            + ";\n"
            + "val courseEmpty=CourseLogging.snapshot();\n"
            + 'fun courseReply s=(print ("\\n"^s^"\\n"); TextIO.flushOut TextIO.stdOut);\n'
            + "fun courseLoop () = case TextIO.inputLine TextIO.stdIn of NONE => () | SOME line =>\n"
            + " (let val file=String.substring(line,0,size line-1) in\n"
            + ' ((QUse.use file;courseReply "@course-ok") handle e => (print(General.exnMessage e);courseReply "@course-error"));courseLoop() end);\n'
            + 'val _=courseReply "@course-ready"; val _=courseLoop();\n'
        )
        env = dict(os.environ)
        env["LD_LIBRARY_PATH"] = (
            str(WORKSPACE / "CakeML/polyml-local/lib")
            + os.pathsep
            + env.get("LD_LIBRARY_PATH", "")
        )
        self.io = Pipe(
            [
                holdir / "bin/hol",
                "run",
                "--holstate=" + str(holdir / "bin/hol.state"),
                boot,
            ],
            self.home,
            env,
        )
        try:
            self.io.until(b"@course-ready")
        except BaseException:
            self.close()
            raise
        self.prefix = self.home / "Prefix.art"
        self.restore = "courseRestore"

    def close(self):
        self.io.close()

    def exec(self, code):
        f = self.home / "Request.sml"
        f.write_text(code + "\n")
        self.io.send(str(f))
        log = []
        while True:
            line = self.io.p.stdout.readline()
            if line.strip() == b"@course-ok":
                return
            if not line or line.strip() == b"@course-error":
                raise ValueError(
                    "HOL4 request failed: "
                    + b"".join(log[-30:]).decode(errors="replace")
                )
            log.append(line)

    def source(self, script):
        self.prefix = self.home / "Prefix.art"
        self.restore = "courseRestore"
        begin = re.search(r'new_theory\s*"[^"]+"\s*;', script)
        end = re.search(r"val _\s*=\s*export_theory\s*\(\s*\)", script)
        if not begin or not end:
            raise ValueError("missing HOL theory boundary")
        body = script[begin.end() : end.start()]
        # Flush queued definition evidence at the stock declaration boundary. Preserve
        # the source coordinates for independent admission in an earlier theory.
        self.definition_offsets = {
            m[1]: begin.end() + m.start()
            for m in re.finditer(r"(?m)^Definition\s+([A-Za-z_][\w']*)\s*:", body)
        }
        body = re.sub(
            r"(?m)(^Definition\s+[A-Za-z_][\w']*\s*:)",
            r"val _=CourseLogging.log_definitions();\n\1",
            body,
        )
        self.exec(
            "val _=courseEmpty();\n"
            + script[: begin.end()]
            + "\nval coursePrefix=TextIO.openOut "
            + quoted(self.prefix)
            + ";\n"
            + "val _=CourseLogging.raw_start_logging [] coursePrefix;\n"
            + HANDLERS
            + body
        )
        self.freeze()

    def freeze(self):
        self.exec(
            "val _=CourseLogging.log_definitions(); val _=TextIO.flushOut coursePrefix;\n"
            + "val courseRestore=CourseLogging.snapshot(); val _=CourseLogging.stop_logging();"
        )

    def extend(self, label, extra):
        """Checkable library exports with their real HOL4 derivations, shared by queries."""
        tail = self.home / (label + "-library.tail")
        dest = self.home / (label + "-library.art")
        saved = "courseLib_" + label
        self.exec(
            "val _="
            + self.restore
            + "(); val _=CourseLogging.log_state:=CourseLogging.Active_logging (TextIO.openOut "
            + quoted(tail)
            + ");\n"
            + 'val _=List.app (fn th => (CourseLogging.log_thm th; CourseLogging.log_command "pop")) (CourseLogging.derived @ ('
            + extra
            + "));\n"
            + "val "
            + saved
            + "=CourseLogging.snapshot(); val _=CourseLogging.stop_logging();"
        )
        with dest.open("wb") as out:
            for part in (self.prefix, tail):
                with part.open("rb") as f:
                    shutil.copyfileobj(f, out)
        self.prefix = dest
        self.restore = saved
        return dest

    def emit(self, names, directory):
        paths = []
        for i, n in enumerate(names):
            if not re.fullmatch(r"[a-zA-Z_][\w']*", n):
                raise ValueError(n)
            d = directory / ("source" + str(i))
            d.mkdir(parents=True, exist_ok=True)
            tail = d / "tail.art"
            p = d / "proof.art"
            self.exec(
                "val _="
                + self.restore
                + "(); val _=CourseLogging.log_state:=CourseLogging.Active_logging (TextIO.openOut "
                + quoted(tail)
                + ");\n"
                + "val _=ignore(CourseLogging.export_thm "
                + n
                + "); val _=CourseLogging.stop_logging();"
            )
            with p.open("wb") as out:
                for f in (self.prefix, tail):
                    with f.open("rb") as inp:
                        shutil.copyfileobj(inp, out)
            paths.append(p)
        return paths

    def delta(self, names, directory):
        """Seal and export freshly admitted definitions and all their witnesses together."""
        d = directory / "source0"
        d.mkdir(parents=True, exist_ok=True)
        suffix = d / "tail.art"
        self.exec(
            "val _="
            + self.restore
            + "(); val _=CourseLogging.log_state:=CourseLogging.Active_logging (TextIO.openOut "
            + quoted(suffix)
            + ");\n"
            + "\n".join(
                "val _=ignore(CourseLogging.export_thm " + n + ");" for n in names
            )
            + "\nval _=CourseLogging.stop_logging();"
        )
        article = d / "proof.art"
        with article.open("wb") as out:
            for part in (self.prefix, suffix):
                with part.open("rb") as f:
                    shutil.copyfileobj(f, out)
        return article
