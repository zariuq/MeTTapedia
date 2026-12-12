"""Reversible ordered incidence records for generated structural replay."""
from dataclasses import dataclass
import re

SYNTAX_NAMESPACE = ("Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations."
                    "NativeVectorEvidenceSyntax")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
DECIMAL = re.compile(r"0|[1-9][0-9]*")
HEX = re.compile(r"[a-f0-9]{20}")
LOCAL = re.compile(r"e[0-9]+")
RECORDS = re.compile(r"(?m)^(declare_scoped_replay \(RootCode\)|declare_private_scoped_replay)"
                     r" \[\n((?:  [^\n]+\n)+)\]\n\n")
ROW = re.compile(r"  (e[0-9]+|replay_[a-f0-9]{20}) : ([SCTX]) (\d+) := (.+)")
APP = re.compile(r"\.([A-Za-z]+)((?: \([A-Za-z0-9_.]+\))*)")
PACKED = re.compile(
    rf"(?m)^(declare_packed_scoped_replay \(RootCode\)|declare_packed_private_replay)"
    rf" {re.escape(SYNTAX_NAMESPACE)} \[\n((?:  \"[^\"\n]*\",?\n)+)\] \[\n((?:  [^\n]+\n)*)\]\n\n"
)

@dataclass(frozen=True)
class Row:
    name: str
    kind: str
    scope: str
    body: str

    def line(self):
        return f"  {self.name} : {self.kind} {self.scope} := {self.body}"

def parse_rows(body):
    rows = []
    lines=body.splitlines()
    for i, line in enumerate(lines):
        numbered = i+1 < len(lines)
        if line.endswith(",") != numbered:
            raise ValueError("invalid replay row separators")
        hit = ROW.fullmatch(line.removesuffix(","))
        if not hit or not DECIMAL.fullmatch(hit[3]):
            raise ValueError("invalid replay row")
        rows.append(Row(*hit.groups()))
    return rows

def label_token(name):
    return "r" + name[7:] if name.startswith("replay_") else name

def label_name(token):
    if token.startswith("r") and HEX.fullmatch(token[1:]):
        return "replay_"+token[1:]
    if LOCAL.fullmatch(token):
        return token
    raise ValueError("invalid replay label")

def arg_token(name, locations, position):
    if name in locations:
        j = locations[name]
        if j >= position:
            raise ValueError(f"forward replay reference to {name}")
        return "i"+str(j)
    if name.startswith(SYNTAX_NAMESPACE+".syntax_") and HEX.fullmatch(name.rsplit('_',1)[1]):
        return "x"+name.rsplit('_',1)[1]
    if name.startswith("replay_") and HEX.fullmatch(name[7:]):
        return "r"+name[7:]
    if LOCAL.fullmatch(name):
        return name
    if IDENT.fullmatch(name):
        return "q"+name
    raise ValueError("unsupported replay argument")

def arg_name(token, names):
    if token.startswith("i") and DECIMAL.fullmatch(token[1:]):
        j=int(token[1:])
        if j >= len(names):
            raise ValueError("forward replay reference")
        return names[j]
    if token.startswith("x") and HEX.fullmatch(token[1:]):
        return SYNTAX_NAMESPACE+".syntax_"+token[1:]
    if token.startswith("q") and IDENT.fullmatch(token[1:]):
        return token[1:]
    return label_name(token)

def expand_replay(source):
    def expand(block):
        ordinary = iter(parse_rows(block[3]))
        names, rows = [], []
        seen=set()
        lines=block[2].splitlines()
        for i,line in enumerate(lines):
            if line.endswith(",") != (i+1<len(lines)):
                raise ValueError("invalid replay wire separators")
            for entry in line.removesuffix(",")[3:-1].split(";"):
                if entry=="-":
                    row=next(ordinary,None)
                    if row is None:
                        raise ValueError("missing ordinary replay row")
                else:
                    fields=entry.split(":")
                    if len(fields)!=4:
                        raise ValueError("invalid packed replay row")
                    label,scope,op,args=fields
                    if len(scope)<2 or scope[0] not in "SCTX" or not DECIMAL.fullmatch(scope[1:]):
                        raise ValueError("invalid scoped replay kind")
                    if not re.fullmatch(r"[A-Za-z]+",op):
                        raise ValueError("invalid constructor name")
                    child = [arg_name(a,names) for a in args.split(",")] if args else []
                    row=Row(label_name(label),scope[0],scope[1:],"."+op+
                            "".join(f" ({n})" for n in child))
                if row.name in seen:
                    raise ValueError("duplicate replay row")
                names.append(row.name)
                seen.add(row.name)
                rows.append(row.line())
        if next(ordinary,None) is not None:
            raise ValueError("unused ordinary replay row")
        intro = ("declare_scoped_replay (RootCode)" if "(RootCode)" in block[1]
                 else "declare_private_scoped_replay")
        return f"{intro} [\n" + ",\n".join(rows) + "\n]\n\n"

    result=PACKED.sub(expand,source)
    if re.search(r"(?m)^declare_packed_(?:scoped|private)_replay\b",result):
        raise ValueError("unrecognized packed replay block")
    return result

def pack_replay(source, *, width=10):
    blocks,selected=0,0
    def pack(block):
        nonlocal blocks,selected
        rows=parse_rows(block[2])
        indices={r.name:i for i,r in enumerate(rows)}
        if len(indices)!=len(rows):
            raise ValueError("duplicate replay row")
        payload,fallback=[],[]
        for i,row in enumerate(rows):
            hit=APP.fullmatch(row.body)
            if not hit:
                payload.append("-")
                fallback.append(row.line())
                continue
            op=hit[1]
            args=re.findall(r"\(([^()]*)\)",hit[2])
            tokens=",".join(arg_token(a,indices,i) for a in args)
            payload.append(":".join((label_token(row.name),row.kind+row.scope,op,tokens)))
        packed=(",\n".join('  "'+";".join(payload[start:start+width])+'"'
                           for start in range(0,len(payload),width)))
        intro = ("declare_packed_scoped_replay (RootCode)" if "(RootCode)" in block[1]
                 else "declare_packed_private_replay")
        ordinary=",\n".join(fallback)+("\n" if fallback else "")
        result=f"{intro} {SYNTAX_NAMESPACE} [\n{packed}\n] [\n{ordinary}]\n\n"
        if (result.count("\n"),len(result.encode())) >= (block[0].count("\n"),len(block[0].encode())):
            return block[0]
        blocks+=1
        selected+=len(rows)-len(fallback)
        return result
    result=RECORDS.sub(pack,source)
    assert expand_replay(result)==source
    return result,dict(blocks=blocks,selected=selected,linesBefore=source.count("\n"),
                       linesAfter=result.count("\n"),bytesBefore=len(source.encode()),bytesAfter=len(result.encode()))
