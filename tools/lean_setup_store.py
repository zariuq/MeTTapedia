#!/usr/bin/env python3
"""Share repeated import lists across Lake setup files without changing the build.

pack BUILD SNAPSHOT checks every file against the original before publishing.
refresh BUILD SNAPSHOT NEW NAME... replaces selected records in a new snapshot.
verify BUILD SNAPSHOT compares the entire inventory with a live build.
read SNAPSHOT NAME emits the exact saved bytes. With --build it also requires
the same Lake trace and output hash, and checks any live copy.
extract SNAPSHOT NEW_DIR [NAME...] writes into a new private directory.

Names are relative to the build directory, e.g. ir/Example.setup.json.
Treat a snapshot like the build that created it. It can contain private paths,
compiler options, plugins and native libraries. Hashes detect corruption.
They do not authorize any code or certify the current source or import graph.
"""

import argparse
from contextlib import closing
import hashlib
from functools import lru_cache
import os
from pathlib import Path
import sqlite3
import stat
import struct
import sys
import tempfile
import zlib

FORMAT = 1
PAGE = 128
SUFFIXES = (".setup.json", ".irsetup.json")
LAYOUTS = (
    (b'"importArts":\n {', b',\n  "', b'},\n "dynlibs":'),
    (b'"importArts":{', b']],"', b'},"dynlibs":'),
)


def split(data):
    """Factor typical pretty and compact encodings. Unusual files stay literal.

    Splitting is a byte transform. No parsing or normalization of names, JSON
    fields, escape sequences, whitespace or path components is needed.
    """
    for begin, sep, end in LAYOUTS:
        head, found, rest = data.partition(begin)
        if found:
            entries, found, tail = rest.rpartition(end)
            if found and entries.startswith(b'"'):
                return head + begin + b'"', entries[1:].split(sep), sep, end + tail
    return data, [], b"", b""


def numbers(values):
    return struct.pack(f"<{len(values)}I", *values)


def unpack(blob):
    if len(blob) % 4:
        raise ValueError("incomplete setup index")
    return struct.unpack(f"<{len(blob)//4}I", blob)


def encode_page(rows):
    return zlib.compress(numbers([len(rows), *map(len, rows)]) + b"".join(rows))


def decode_page(blob):
    page = zlib.decompress(blob)
    count = int.from_bytes(page[:4], "little")
    i = 4 * (count + 1)
    if not 0 < count <= PAGE or i > len(page):
        raise ValueError("invalid setup page")
    rows = []
    for length in unpack(page[4:i]):
        rows.append(page[i:i + length])
        i += length
    if i != len(page):
        raise ValueError("invalid row lengths")
    return rows


def relative(name):
    rel = Path(name)
    if (rel.anchor or rel.as_posix() != name or ".." in rel.parts
            or "\\" in name or not name.endswith(SUFFIXES)):
        raise ValueError(f"invalid setup name {name!r}")
    return rel


def markers(name):
    """Objects associated with Lake's default build layout."""
    rel = relative(name)
    if rel.parts[0] != "ir" or len(rel.parts) < 2:
        return ()
    stem = Path("lib/lean", *rel.parts[1:]).with_suffix("")
    if name.endswith(".irsetup.json"):
        return (stem.with_suffix(".ir.trace"), stem.with_suffix(".ir.hash"))
    return (stem.with_suffix(".trace"), stem.with_suffix(".olean.hash"))


def stamp(st):
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


def observe(path):
    try:
        info = path.lstat()
    except FileNotFoundError:
        return None
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f"expected regular file {path.name}")
    return stamp(info)


def state(root, name):
    return tuple(observe(root / p) for p in (relative(name), *markers(name)))


def inventory(root, selected=None):
    if selected is None:
        selected = sorted(p.relative_to(root).as_posix() for p in root.rglob("*setup.json")
                          if p.name.endswith(SUFFIXES))
    found = {name: state(root, name) for name in selected}
    for name, marks in found.items():
        if marks[0] is None:
            raise FileNotFoundError(name)
    return found


def read_checked(path, before):
    with path.open("rb") as stream:
        if stamp(os.fstat(stream.fileno())) != before:
            raise ValueError(f"changed before reading {path.name}")
        data = stream.read()
        if stamp(os.fstat(stream.fileno())) != before or len(data) != before[2]:
            raise ValueError(f"changed while reading {path.name}")
    return data


def provenance(root, name, marks):
    if len(marks) != 3 or None in marks[1:]:
        return b""
    pin = hashlib.sha256(os.fsencode(root.resolve()))
    for p, mark in zip(markers(name), marks[1:], strict=True):
        data = read_checked(root / p, mark)
        if not data:
            return b""
        pin.update(hashlib.sha256(data).digest())
    return pin.digest()


def checksum(name, pin, data):
    digest = hashlib.sha256(name.encode() + b"\0" + numbers([len(pin)]) + pin)
    digest.update(data)
    return digest.digest()


class Writer:
    """Assign indices by full equality. Chunk boundaries affect size only."""
    def __init__(self, db):
        self.db = db
        db.executescript(f"""
            PRAGMA user_version={FORMAT};
            CREATE TABLE IF NOT EXISTS pages(id INTEGER PRIMARY KEY, payload BLOB NOT NULL);
            CREATE TABLE IF NOT EXISTS runs(id INTEGER PRIMARY KEY, entries BLOB NOT NULL);
            CREATE TABLE IF NOT EXISTS tails(id INTEGER PRIMARY KEY, payload BLOB NOT NULL);
            CREATE TABLE IF NOT EXISTS files(
                path TEXT PRIMARY KEY, size INTEGER NOT NULL, digest BLOB NOT NULL,
                pin BLOB NOT NULL, head BLOB NOT NULL, runs BLOB NOT NULL,
                sep BLOB NOT NULL, tail INTEGER NOT NULL) WITHOUT ROWID;
        """)
        self.ids = {}
        self.next_page = 0
        for n, blob in db.execute("SELECT id,payload FROM pages ORDER BY id"):
            for i, row in enumerate(decode_page(blob)):
                self.ids[row] = n * PAGE + i
            self.next_page = n + 1
        self.runs = {data: n for n, data in db.execute("SELECT id,entries FROM runs")}
        self.tails = {data: n for n, data in db.execute("SELECT id,payload FROM tails")}
        self.page = []
        self.rows = 0
        self.literal = 0

    def flush(self):
        if self.page:
            self.db.execute("INSERT INTO pages VALUES (?, ?)",
                            (self.next_page, encode_page(self.page)))
            self.next_page += 1
            self.page.clear()

    def intern(self, row):
        number = self.ids.get(row)
        if number is None:
            number = self.next_page * PAGE + len(self.page)
            self.ids[row] = number
            self.page.append(row)
            if len(self.page) == PAGE:
                self.flush()
        return number

    def run(self, entries):
        data = numbers(entries)
        number = self.runs.get(data)
        if number is None:
            number = len(self.runs)
            self.runs[data] = number
            self.db.execute("INSERT INTO runs VALUES (?, ?)", (number, data))
        return number

    def add(self, name, data, pin):
        head, rows, sep, tail = split(data)
        self.rows += len(rows)
        self.literal += not rows
        sequence = []
        entries = []
        for row in rows:
            number = self.intern(row)
            entries.append(number)
            # Finish a run based on its content. After an insertion,
            # the next shared boundary recovers the common suffix.
            if number % 64 == 7 or len(entries) == 128:
                sequence.append(self.run(entries))
                entries.clear()
        if entries:
            sequence.append(self.run(entries))
        if tail not in self.tails:
            self.tails[tail] = len(self.tails)
            self.db.execute("INSERT INTO tails VALUES (?, ?)", (self.tails[tail], tail))
        self.db.execute("INSERT OR REPLACE INTO files VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                        (name, len(data), checksum(name, pin, data), pin,
                         zlib.compress(head), numbers(sequence), sep, self.tails[tail]))


class Store:
    def __init__(self, path):
        self.db = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)
        self.db.execute("PRAGMA trusted_schema=OFF")
        self.db.execute("BEGIN")
        if self.db.execute("PRAGMA user_version").fetchone()[0] != FORMAT:
            self.db.close()
            raise ValueError("unsupported setup snapshot")
        self.page = lru_cache(maxsize=256)(self._page)
        self.run = lru_cache(maxsize=512)(self._run)

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.page.cache_clear()
        self.run.cache_clear()
        self.db.close()

    def _page(self, n):
        found = self.db.execute("SELECT payload FROM pages WHERE id=?", (n,)).fetchone()
        if not found:
            raise ValueError("missing setup page")
        return decode_page(found[0])

    def _run(self, n, sep):
        found = self.db.execute("SELECT entries FROM runs WHERE id=?", (n,)).fetchone()
        if not found:
            raise ValueError("missing setup run")
        try:
            return sep.join(self.page(i // PAGE)[i % PAGE] for i in unpack(found[0]))
        except IndexError as e:
            raise ValueError("missing setup entry") from e

    def record(self, name):
        relative(name)
        record = self.db.execute("""
            SELECT size,digest,pin,head,runs,sep,payload
            FROM files JOIN tails ON files.tail=tails.id WHERE path=?
        """, (name,)).fetchone()
        if not record:
            raise KeyError(name)
        size, digest, pin, head, runs, sep, tail = record
        body = sep.join(self.run(n, sep) for n in unpack(runs))
        data = zlib.decompress(head) + body + tail
        if len(data) != size or checksum(name, pin, data) != digest:
            raise ValueError(f"corrupt setup record {name}")
        return data, pin

    def read(self, name, build=None):
        data, pin = self.record(name)
        if build is not None:
            current = state(build, name)
            if not pin or provenance(build, name, current) != pin:
                raise ValueError(f"unmatched Lake artifacts for {name}")
            if current[0] and read_checked(build / name, current[0]) != data:
                raise ValueError(f"live setup differs for {name}")
            if current != state(build, name):
                raise ValueError(f"build changed while reading {name}")
        return data

    def names(self):
        return [r[0] for r in self.db.execute("SELECT path FROM files ORDER BY path")]

    def extract(self, target, names=()):
        """Only write into a new directory. Never replace live files."""
        names = names or self.names()
        for name in names:
            relative(name)
        target.mkdir(mode=0o700)
        for name in names:
            data = self.read(name)
            out = target / name
            out.parent.mkdir(parents=True, exist_ok=True)
            with out.open("xb") as fp:
                fp.write(data)


def recorded_setup(snapshot, build, name):
    """Read an explicitly trusted archive for a module with matching artifacts."""
    try:
        with Store(snapshot) as store:
            return store.read(name, build)
    except (OSError, sqlite3.Error, KeyError, struct.error, zlib.error) as error:
        raise ValueError(f"unavailable stored setup {name}") from error


def _compare(root, path, entries, report, full, retry):
    """Only mark a row checked if the same files survived both reads."""
    checked = {}
    with Store(path) as store:
        if full and store.names() != sorted(entries):
            raise ValueError("setup file list differs")
        for index, (name, marks) in enumerate(entries.items(), 1):
            data, pin = store.record(name)
            try:
                if data != read_checked(root / name, marks[0]) or pin != provenance(root, name, marks):
                    raise ValueError(f"setup or build artifacts differ for {name}")
            except (ValueError, FileNotFoundError):
                if retry and state(root, name) != marks:
                    continue
                raise
            checked[name] = marks
            if report:
                report("verified", index)
    return checked


def verify(root, path):
    entries = inventory(root)
    _compare(root, path, entries, None, full=True, retry=False)
    if inventory(root) != entries:
        raise ValueError("build changed during verification")


def pack(root, path, *, base=None, selected=None, report=None, retries=0):
    """Publish only after a second, independent read of every selected input."""
    if retries < 0:
        raise ValueError("negative retry count")
    if path.exists() or path.is_symlink():
        raise FileExistsError(path)
    if (selected is not None) != (base is not None):
        raise ValueError("refresh requires a base and one or more names")
    if selected is not None:
        for name in selected:
            candidate = root.resolve() / relative(name)
            if candidate.resolve() != candidate:
                raise ValueError(f"linked setup path {name}")
    entries = inventory(root, selected)
    if not entries:
        raise ValueError("no setup files")
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        target = Path(tmp) / "snapshot.sqlite"
        with closing(sqlite3.connect(target)) as db:
            db.execute("PRAGMA trusted_schema=OFF")
            if base is not None:
                with Store(base) as prior:
                    prior.db.backup(db)
            writer = Writer(db)
            checked = {}
            while True:
                changed = {}
                for index, (name, marks) in enumerate(entries.items(), 1):
                    if checked.get(name) == marks:
                        continue
                    checked.pop(name, None)
                    try:
                        data = read_checked(root / name, marks[0])
                        pin = provenance(root, name, marks)
                    except (ValueError, FileNotFoundError):
                        if retries and state(root, name) != marks:
                            continue
                        raise
                    writer.add(name, data, pin)
                    changed[name] = marks
                    if report:
                        report("packed", index)
                writer.flush()
                db.commit()
                checked.update(_compare(root, target, changed, report, full=False, retry=retries > 0))
                current = inventory(root, selected)
                if entries.keys() - current.keys():
                    raise ValueError("setup removed during snapshot")
                if current == checked:
                    break
                if not retries:
                    raise ValueError("build changed during snapshot")
                if report:
                    report("changed", sum(checked.get(n) != v for n, v in current.items()))
                entries = current
                retries -= 1
            if selected is None:
                saved = [r[0] for r in db.execute("SELECT path FROM files ORDER BY path")]
                if saved != sorted(checked):
                    raise ValueError("setup file list differs")
            pinned = db.execute("SELECT COUNT(*) FROM files WHERE length(pin) > 0").fetchone()[0]
        os.link(target, path)
        return dict(checked_files=len(entries), pinned_in_snapshot=pinned,
                    checked_bytes=sum(m[0][2] for m in entries.values()),
                    stored_bytes=path.stat().st_size, encoded_rows=writer.rows,
                    unique_rows=len(writer.ids), runs=len(writer.runs), literal=writer.literal)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="operation", required=True)
    for action in ("pack", "verify", "refresh"):
        cmd = sub.add_parser(action)
        cmd.add_argument("build", type=Path)
        cmd.add_argument("snapshot", type=Path)
        if action == "pack":
            cmd.add_argument("--retries", type=int, default=0,
                             help="repeat only changed reads while a build is active")
        if action == "refresh":
            cmd.add_argument("new", type=Path)
            cmd.add_argument("names", nargs="+")
    cmd = sub.add_parser("read")
    cmd.add_argument("snapshot", type=Path)
    cmd.add_argument("name")
    cmd.add_argument("--build", type=Path)
    cmd = sub.add_parser("extract")
    cmd.add_argument("snapshot", type=Path)
    cmd.add_argument("new_dir", type=Path)
    cmd.add_argument("names", nargs="*")
    args = parser.parse_args()
    if args.operation in ("pack", "refresh"):
        if args.operation == "pack":
            stats = pack(args.build, args.snapshot, retries=args.retries)
        else:
            stats = pack(args.build, args.new, base=args.snapshot, selected=args.names)
        for name, count in stats.items():
            print(name, count)
    elif args.operation == "verify":
        verify(args.build, args.snapshot)
        print("Setup inventory, bytes and recorded build markers agree.")
    else:
        with Store(args.snapshot) as store:
            if args.operation == "extract":
                store.extract(args.new_dir, args.names)
            else:
                sys.stdout.buffer.write(store.read(args.name, args.build))


if __name__ == "__main__":
    try:
        main()
    except (OSError, sqlite3.Error, ValueError, KeyError, struct.error, zlib.error) as error:
        sys.exit(f"setup store error: {error}")
