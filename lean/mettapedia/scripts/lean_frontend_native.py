#!/usr/bin/env python3
"""Execute exported presentation expressions with the existing ParserPack GLL/GLR API.

The input is grammar data exported by Lean. This adapter encodes expressions
as ParserPack productions and retains a derivation tree for source readback.
ABI provenance identifies source rows; it is not an independently checked
compiler proof. No Lean source parser or command splitter is implemented here.
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import importlib
import json
from pathlib import Path
import sys


class NativeResponse(ctypes.Structure):
    _fields_ = [("bytes", ctypes.POINTER(ctypes.c_uint8)), ("length", ctypes.c_size_t)]


class Driver:
    def __init__(self, library: Path, tools: Path):
        sys.path.insert(0, str(tools))
        self.schema = importlib.import_module("gslt2parse_schema_v1")
        self.inline = importlib.import_module("parser_pack_transparent_inline_v1")
        self.library = ctypes.CDLL(str(library.resolve()))
        self.library.ppnative_api_v1_response_init.argtypes = [ctypes.POINTER(NativeResponse)]
        self.library.ppnative_api_v1_response_free.argtypes = [ctypes.POINTER(NativeResponse)]
        self.library.ppnative_api_v1_parse.argtypes = [
            ctypes.c_int, ctypes.c_char_p, ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t,
            ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t, ctypes.c_uint32, ctypes.c_uint32,
            ctypes.c_uint32, ctypes.POINTER(NativeResponse), ctypes.c_char_p, ctypes.c_size_t,
        ]
        self.library.ppnative_api_v1_parse.restype = ctypes.c_bool

    def symbol(self, name):
        return self.schema.Symbol(name)

    def app(self, name, *arguments):
        return (self.symbol(name), *arguments)

    def chain(self, items, cons="cons", nil="nil"):
        result = self.symbol(nil)
        for item in reversed(items):
            result = self.app(cons, item, result)
        return result

    def slot(self, index):
        position = self.symbol("q-zero")
        for _ in range(index):
            position = self.app("q-succ", position)
        return self.app("pa-slot", position)

    def action(self, label, count):
        children = self.app("pa-const", self.symbol("nil"))
        for index in reversed(range(count)):
            children = self.app("pa-apply", self.symbol("cons"),
                                self.chain([self.slot(index), children], "pa-cons", "pa-nil"))
        return self.app("pa-apply", self.symbol("tree"),
                        self.chain([self.app("pa-const", self.symbol(label)), children], "pa-cons", "pa-nil"))

    def compile(self, source, destination: Path):
        expressions, expression_ids, productions, metadata = [], {}, [], {}

        def intern(expression):
            key = json.dumps(expression, ensure_ascii=False, separators=(",", ":"))
            if key not in expression_ids:
                expression_ids[key] = len(expressions)
                expressions.append(expression)
            return self.symbol(f"expression{expression_ids[key]}")

        def nonterminal(state):
            return self.app("pp-nonterminal", state)

        def terminal(matcher):
            return self.app("pp-terminal", matcher)

        def emit(state, rhs, description):
            label = f"production{len(productions)}"
            metadata[label] = description
            productions.append(self.app("pp-production", self.symbol(label), state,
                self.chain(rhs, "pp-items-cons", "pp-items-nil"), self.action(label, len(rhs))))

        definitions = source["definitions"]
        names = [definition["name"] for definition in definitions]
        name_set = set(names)
        for index, definition in enumerate(definitions):
            emit(self.app("definition", self.schema.StringLiteral(definition["name"])),
                 [nonterminal(intern(definition["body"]))],
                 {"kind": "definition", "name": definition["name"], "occurrence": index})

        position = 0
        while position < len(expressions):
            expression = expressions[position]
            state = self.symbol(f"expression{position}")
            kind, *arguments = expression
            info = {"kind": kind, "expression": expression}
            if kind == "epsilon":
                emit(state, [], info)
            elif kind == "char":
                emit(state, [terminal(self.app("pp-terminal-char", self.app("cp", arguments[0])))], info)
            elif kind == "class":
                emit(state, [terminal(self.app("pp-terminal-class", self.symbol(arguments[0])))], info)
            elif kind == "literal":
                emit(state, [terminal(self.app("pp-terminal-char", self.app("cp", cp))) for cp in arguments[0]], info)
            elif kind in ("seq", "left", "right"):
                emit(state, [nonterminal(intern(child)) for child in arguments], info)
            elif kind == "node":
                emit(state, [nonterminal(intern(arguments[1]))], info)
            elif kind == "ref":
                if arguments[0] not in name_set:
                    raise ValueError(f"unresolved presentation reference: {arguments[0]}")
                emit(state, [nonterminal(self.app("definition", self.schema.StringLiteral(arguments[0])))], info)
            elif kind == "alt":
                for choice, child in enumerate(arguments):
                    emit(state, [nonterminal(intern(child))], dict(info, choice=choice))
            elif kind == "star":
                emit(state, [], dict(info, choice=0))
                emit(state, [nonterminal(intern(arguments[0])), nonterminal(state)], dict(info, choice=1))
            elif kind == "plus":
                emit(state, [nonterminal(intern(arguments[0])), nonterminal(intern(["star", arguments[0]]))], info)
            elif kind == "eof":
                emit(state, [terminal(self.symbol("pp-terminal-eof"))], info)
            else:
                raise ValueError(f"unsupported presentation expression: {kind}")
            position += 1

        classes = []
        class_names = [declaration["name"] for declaration in source.get("classes", [])]
        if len(class_names) != len(set(class_names)):
            raise ValueError("duplicate lexical class declaration")
        for declaration in source.get("classes", []):
            name, kind = declaration["name"], declaration["kind"]
            values = sorted(set(declaration["values"]))
            if kind == "points":
                classes.extend(self.app("pp-class-point", self.symbol(name), self.app("cp", cp))
                               for cp in values)
            elif kind == "except":
                classes.append(self.app("pp-class-except", self.symbol(name),
                    self.chain([self.app("cp", cp) for cp in values], "pp-points-cons", "pp-points-nil")))
            else:
                raise ValueError(f"unsupported character class: {kind}")

        render = self.inline._deep_render
        productions = sorted(productions, key=render)
        classes = sorted(classes, key=render)
        source_digest = hashlib.sha256(json.dumps(source, sort_keys=True, ensure_ascii=False).encode()).hexdigest()
        compiler_digest = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        environment_digest = hashlib.sha256(json.dumps(source.get("environment", {}), sort_keys=True).encode()).hexdigest()
        root = self.app("definition", self.schema.StringLiteral(source["root"]))
        lines = ["parser-pack-abi-v1", f"source-digest\t{source_digest}", f"compiler-digest\t{compiler_digest}",
                 f"environment-digest\t{environment_digest}",
                 f"pack-digest\t{self.inline.parser_pack_digest(productions, classes)}",
                 f"start\t{render(root)}", "closure\tclosed"]
        lines.extend("production\t" + render(production) for production in productions)
        lines.extend("class-clause\t" + render(clause) for clause in classes)
        for kind, artifacts in [("production", productions), ("class", classes)]:
            for ordinal, artifact in enumerate(artifacts):
                answer = self.app("compile-pack-production" if kind == "production" else "compile-pack-class-clause",
                                  self.symbol("lean-presentation-export"), artifact)
                provenance = self.app("source-row-provenance-v1", self.schema.StringLiteral(source_digest),
                                     self.schema.StringLiteral(compiler_digest), ordinal)
                lines.append(kind + "-evidence\t" + "\t".join(map(render, [artifact, answer, provenance])))
        destination.write_text("\n".join(lines + ["end"]) + "\n", encoding="utf-8")
        return render(root), metadata

    def parse(self, abi, root, text, backend, work_limit, replay_depth, result_limit):
        root_bytes, input_bytes = root.encode(), text.encode()
        root_array = (ctypes.c_uint8 * len(root_bytes)).from_buffer_copy(root_bytes)
        input_array = (ctypes.c_uint8 * len(input_bytes)).from_buffer_copy(input_bytes)
        result, error = NativeResponse(), ctypes.create_string_buffer(2048)
        self.library.ppnative_api_v1_response_init(ctypes.byref(result))
        try:
            ok = self.library.ppnative_api_v1_parse(
                {"gll": 0, "glr": 1}[backend], str(abi).encode(), root_array, len(root_bytes),
                input_array, len(input_bytes), work_limit, replay_depth, result_limit,
                ctypes.byref(result), error, len(error))
            if not ok:
                raise RuntimeError(error.value.decode(errors="replace"))
            raw = ctypes.string_at(result.bytes, result.length).decode()
            forms = self.schema.parse_sexprs(raw, source="ParserPack response")
            if len(forms) != 1 or forms[0][0] != self.symbol("pp-native-response-v1"):
                raise RuntimeError("malformed native response")
            fields = {}
            for name, value in forms[0][1:]:
                if name.text in fields:
                    raise RuntimeError("duplicate response field")
                fields[name.text] = value
            if fields["outcome"] != self.symbol("completed"):
                raise RuntimeError("native parsing incomplete: " + self.inline._deep_render(fields["outcome"]))
            return fields
        finally:
            self.library.ppnative_api_v1_response_free(ctypes.byref(result))

    def unlist(self, term):
        values = []
        while term != self.symbol("nil"):
            if not isinstance(term, tuple) or len(term) != 3 or term[0] != self.symbol("cons"):
                raise ValueError("malformed native result list")
            values.append(term[1])
            term = term[2]
        return values

    def certificate(self, term, metadata):
        if not isinstance(term, tuple) or len(term) != 3 or term[0] != self.symbol("tree"):
            raise ValueError("malformed native derivation tree")
        label = term[1].text
        info = metadata[label]
        children = self.unlist(term[2])
        kind = info["kind"]
        if kind in ("epsilon", "char", "class", "literal", "eof"):
            return ["leaf"]
        if kind == "definition":
            if len(children) != 1:
                raise ValueError("bad definition arity")
            return ["reference", info["occurrence"], self.certificate(children[0], metadata)]
        if kind == "ref":
            if len(children) != 1:
                raise ValueError("bad reference arity")
            return self.certificate(children[0], metadata)
        if kind == "node":
            if len(children) != 1:
                raise ValueError("bad node arity")
            return ["unary", self.certificate(children[0], metadata)]
        if kind == "alt":
            if len(children) != 1:
                raise ValueError("bad alternative arity")
            return ["choice", info["choice"] == 1, self.certificate(children[0], metadata)]
        if kind == "star" and info["choice"] == 0:
            if children:
                raise ValueError("nonempty empty repetition")
            return ["leaf"]
        if kind in ("seq", "left", "right", "plus", "star"):
            if len(children) != 2:
                raise ValueError("bad sequence arity")
            return ["pair", self.certificate(children[0], metadata), self.certificate(children[1], metadata)]
        raise ValueError(f"unknown derivation kind: {kind}")

    def certificates(self, fields, metadata):
        if fields["decision"] not in (self.symbol("accepted"), self.symbol("rejected")):
            raise ValueError("unrecognized native decision")
        output = []
        for result in self.unlist(fields["results"]):
            if not isinstance(result, tuple) or len(result) != 3 or result[0] != self.symbol("result"):
                raise ValueError("malformed native result")
            if result[2] != self.symbol("nil"):
                raise ValueError("native root left unconsumed input")
            output.append(self.certificate(result[1], metadata))
        if fields["decision"] == self.symbol("accepted") and not output:
            raise ValueError("accepted parse has no finite certificate")
        if fields["decision"] == self.symbol("rejected") and output:
            raise ValueError("rejected parse has certificates")
        return output



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--cetta-tools", type=Path, required=True)
    parser.add_argument("--grammar", type=Path, required=True)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--backend", choices=["gll", "glr"], required=True)
    parser.add_argument("--work-limit", type=int, required=True)
    parser.add_argument("--replay-depth", type=int, required=True)
    parser.add_argument("--result-limit", type=int, required=True)
    args = parser.parse_args()
    args.work_dir.mkdir(parents=True, exist_ok=True)
    driver = Driver(args.library, args.cetta_tools)
    root, metadata = driver.compile(json.loads(args.grammar.read_text()), args.work_dir / "grammar.ppabi")
    fields = driver.parse(args.work_dir / "grammar.ppabi", root, args.input.read_text(), args.backend,
                          args.work_limit, args.replay_depth, args.result_limit)
    (args.work_dir / "productions.json").write_text(json.dumps(metadata, ensure_ascii=False, indent=2) + "\n")
    (args.work_dir / "response.json").write_text(json.dumps(
        {key: driver.inline._deep_render(value) for key, value in fields.items()}, ensure_ascii=False, indent=2) + "\n")
    (args.work_dir / "certificates.json").write_text(json.dumps(driver.certificates(fields, metadata)) + "\n")
    print(driver.inline._deep_render(fields["decision"]))


if __name__ == "__main__":
    main()
