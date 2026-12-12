"""Reuse kernel-checked receiving libraries across independently checked declarations."""

import hashlib
from common import HERE, LEAN_ROOT
from live_tools import RocqSession, shared_tool


def check_rocq(prelude, context, code, work):
    contents = (
        prelude
        + "\nSection SourceWorld.\n"
        + "\n".join(context)
        + "\nEnd SourceWorld.\n"
    )
    key = hashlib.sha256(contents.encode()).hexdigest()

    def prepare(root):
        d = root / ("rocq-lib-" + key[:16])
        d.mkdir()
        source = d / "Init.v"
        source.write_text(prelude)
        s = RocqSession(d)
        try:
            s.load(source)
            s.sentence("Section SourceWorld.")
            if context:
                header = d / "Context.v"
                header.write_text("\n".join(context))
                s.load(header)
        except BaseException:
            s.close()
            raise
        return s

    rocq = shared_tool(("rocq", key), prepare)
    f = work / "Candidate.v"
    f.write_text("\n".join(code) + "\nEnd SourceWorld.\n")
    return rocq.check(f)


class LeanSession:
    """Check independent commands from immutable environments elaborated by stock Lean."""

    def __init__(self, directory):
        from live_tools import Pipe

        self.directory = directory
        self.io = Pipe(
            ["lean", "--run", HERE / "compression/LeanSession.lean"],
            LEAN_ROOT,
        )
        self.contexts = set()
        try:
            self.io.until(b"@ready")
        except BaseException:
            self.close()
            raise

    def close(self):
        self.io.close()

    def request(self, operation, key, path):
        from article_session import response

        for line in (operation, key, str(path.resolve())):
            self.io.send(line)
        return response(self.io)


def check_lean(prelude, context, code, work):
    first, body = prelude.split("\n", 1)
    if first != "import Std":
        raise ValueError("the Lean receiver's initial imports changed")
    contents = body + "\n" + "\n".join(context) + "\n"
    key = hashlib.sha256(contents.encode()).hexdigest()
    server = shared_tool("lean", LeanSession)
    if key not in server.contexts:
        lib = server.directory / ("context-" + key + ".lean")
        lib.write_text(contents)
        server.request("context", key, lib)
        server.contexts.add(key)
    candidate = work / "Candidate.lean"
    candidate.write_text("\n".join(code) + "\nend Received\n")
    return server.request("check", key, candidate)
