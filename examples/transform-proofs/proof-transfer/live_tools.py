"""Checked sessions live for one qualification run; no proof verdict survives its run."""

import os
import subprocess
from contextlib import ExitStack, contextmanager
from contextvars import ContextVar
from pathlib import Path

_active = ContextVar("transfer_tools", default=None)


@contextmanager
def tool_session(directory):
    with ExitStack() as stack:
        state = (Path(directory), {}, stack)
        token = _active.set(state)
        try:
            yield state
        finally:
            _active.reset(token)


def active():
    return _active.get()


class Pipe:
    """One synchronous request at a time; children inherit the caller's resource group."""

    def __init__(self, cmd, work, env=None):
        self.p = subprocess.Popen(
            list(map(str, cmd)),
            cwd=work,
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            bufsize=0,
        )

    def send(self, line):
        if "\n" in line or "\r" in line:
            raise ValueError("newline in worker request")
        self.p.stdin.write((line + "\n").encode())
        self.p.stdin.flush()

    def until(self, marker):
        log = bytearray()
        while True:
            line = self.p.stdout.readline()
            if not line:
                raise RuntimeError(
                    "checker exited: " + log[-3000:].decode(errors="replace")
                )
            if line.rstrip(b"\r\n") == marker:
                return log.decode(errors="replace")
            log.extend(line)
            if len(log) > 64000:
                del log[:-32000]

    def close(self):
        if self.p.stdin and not self.p.stdin.closed:
            self.p.stdin.close()
        try:
            self.p.wait(timeout=3)
        except subprocess.TimeoutExpired:
            self.p.terminate()
            try:
                self.p.wait(timeout=2)
            except subprocess.TimeoutExpired:
                self.p.kill()
                self.p.wait()
        self.p.stdout.close()


def shared_tool(key, create):
    state = active()
    if state is None:
        raise ValueError("checker session has no owner")
    directory, values, stack = state
    if key not in values:
        obj = create(directory)
        if hasattr(obj, "close"):
            stack.callback(obj.close)
        values[key] = obj
    return values[key]


class RocqSession:
    """Load a checked context once. Roll back each independent candidate, including failures."""

    prompt_end = b"</prompt>"

    def __init__(self, work, extra=()):
        work.mkdir(parents=True, exist_ok=True)
        self.io = Pipe(["rocq", "top", "-quiet", "-emacs", *extra], work)
        self.buffer = b""
        self.last = 0
        try:
            self._read()
        except BaseException:
            self.close()
            raise

    def _read(self):
        import re

        while self.prompt_end not in self.buffer:
            chunk = os.read(self.io.p.stdout.fileno(), 65536)
            if not chunk:
                raise RuntimeError(
                    "Rocq worker exited: "
                    + self.buffer[-1000:].decode(errors="replace")
                )
            self.buffer += chunk
        result, self.buffer = self.buffer.split(self.prompt_end, 1)
        message, prompt = result.rsplit(b"<prompt>", 1)
        m = re.search(rb"<\s*(\d+)\s*\|", prompt)
        if not m:
            raise ValueError("unrecognized Rocq prompt")
        self.last = int(m[1])
        return message.decode(errors="replace")

    def sentence(self, s):
        self.io.send(s)
        result = self._read()
        if "Error:" in result or "Anomaly " in result:
            raise ValueError(result[-2500:])
        return result

    def load(self, file):
        name = str(file.resolve()).replace('"', '""')
        return self.sentence(f'Load "{name}".')

    def check(self, file):
        initial = self.last
        try:
            result = self.load(file)
            if self.last == initial:
                raise ValueError("Rocq did not accept the transaction")
            return result
        finally:
            if self.last != initial:
                self.sentence(f"BackTo {initial}.")
                if self.last != initial:
                    raise ValueError("Rocq rollback failed")

    def close(self):
        self.io.close()
