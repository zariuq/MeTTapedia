"""Incremental receiver for the suffix of an exact, previously checked OpenTheory article."""

import re, shutil
from live_tools import Pipe
from sources import DK, run

# Holide generates simple global names disjoint from its binder spellings.
# Leave qualified names and comments intact, also at the end of a declaration.
LEX = re.compile(r"\(;.*?;\)|[\w\']+(?:\.[\w\']+)*", re.S)
DECL = re.compile(r"^(?:(?:def|thm) )?([\w']+)\s*:", re.M)


def response(io):
    lines = []
    while True:
        s = io.p.stdout.readline()
        if s.strip() == b"@ok":
            return b"".join(lines).decode(errors="replace")
        if not s or s.strip() == b"@error":
            raise ValueError(
                "incremental proof check failed: "
                + b"".join(lines[-15:]).decode(errors="replace")
            )
        lines.append(s)


class ArticleSession:
    def __init__(self, prefix, work, shared):
        self.work = work.resolve()
        self.work.mkdir(exist_ok=True, parents=True)
        self.prefix = prefix.read_bytes()
        self.base = self.work / "ArticleBase.dk"
        self.translation = Pipe(
            [shared["holide"], "--checked-prefix", prefix, self.base], self.work
        )
        self.kernel = None
        try:
            self.translation.until(b"@ready")
            self.base_text = self.base.read_text()
            self.names = set(DECL.findall(self.base_text))
            shutil.copyfile(shared["hol-basis-source"], self.work / "hol.dk")
            run([DK, "check", "-e", "hol.dk", self.base.name], self.work)
            self.kernel = Pipe(
                [
                    shared["observe-dk"],
                    "--chain",
                    "hol.dk",
                    self.base.name,
                    "--checked-children",
                ],
                self.work,
            )
            self.kernel.until(b"@ready")
        except BaseException:
            self.close()
            raise

    def close(self):
        if self.kernel:
            self.kernel.close()
        self.translation.close()

    def check(self, article, destination, expected_roots=1):
        content = article.read_bytes()
        if not content.startswith(self.prefix):
            raise ValueError("the article does not extend the checked prefix")
        tail = destination.with_suffix(".tail")
        tail.write_bytes(content[len(self.prefix) :])
        raw = destination.with_suffix(".delta")
        out = self.translation
        out.send(str(tail))
        out.send(str(raw))
        messages = response(out)
        roots = re.findall(r"^COURSE-ROOT (\d+)$", messages, re.M)
        if len(roots) != expected_roots:
            raise ValueError("missing or ambiguous OpenTheory export")
        text = raw.read_text()
        if self.names.intersection(DECL.findall(text)):
            raise ValueError("redefinition across the article boundary")
        qualified = LEX.sub(
            lambda m: "ArticleBase." + m[0] if m[0] in self.names else m[0], text
        )
        delta = self.work / "ArticleDelta.dk"
        delta.write_text(qualified)
        self.kernel.send(str(delta))
        try:
            run([DK, "check", delta.name], self.work)
        finally:
            response(self.kernel)
        # Portable source readback has no dependency on either running process.
        destination.write_text(self.base_text + text)
        return roots
