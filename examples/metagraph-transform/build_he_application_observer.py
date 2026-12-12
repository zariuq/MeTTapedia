"""Observe the literal native HE equation bucket at its original result sink.

The probe covers local ordinary bags whose bucket gives physical positions.
Marks are translated to logical ranks. A separate raw scan supplies the
entry for the oracle; no emission identity is recovered by that scan.
With --members the oracle snapshots each visited ordinary dependency. Aliases,
overlays and paths that bypass this equation bucket remain outside the check.
The link inputs belong to the already frozen control.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
from build_petta_application_observer import digest

PIN = "c6c366299715dae709b85872a9c0c73170c60c47db5ad7830c795f396c08cbfd"
SINK = "typedef struct QueryResultSink {"
FIELDS = """
    bool port_scope;
    Atom *port_caller;
    uint64_t port_instance, port_revision, port_index;
"""
START = "    bool emitted = stored\n        ? query_equation_emit_stored("
ASSIGN = """    sink->port_scope = query->kind == ATOM_EXPR && query->expr.len > 0 &&
        atom_is_symbol(query->expr.elems[0], "port-he-origin") &&
        !space_has_overlay_base(s) && bucket->atom_indices;
    if (sink->port_scope) {
        SpaceReadToken origin = space_read_token(s);
        sink->port_instance = origin.instance_id;
        sink->port_revision = origin.revision;
        sink->port_caller = query->expr.len == 3 && query->expr.elems[2]->kind == ATOM_VAR ? query->expr.elems[2] : NULL;
        CettaIndex stored_at = bucket->atom_indices[position];
        sink->port_index = space_has_marks(s) ? space_row_logical(s,stored_at) : stored_at;
    }
"""
END = "    if (substitution && emitted)"
RECORD = """    if (sink->port_scope) {
        fprintf(stderr, "[he-original] %" PRIu64 " %" PRIu64 " %" PRIu64 " ",
                sink->port_instance, sink->port_revision, sink->port_index);
        atom_print(result, stderr);
        if (sink->port_caller) {
            Arena local;
            arena_init_detached(&local);
            Atom *value = bindings_apply_if_vars(bindings, &local, sink->port_caller);
            fputs(" caller=",stderr);
            if (value) atom_print(value,stderr); else fputs("<unavailable>",stderr);
            arena_free(&local);
        }
        fputc('\\n', stderr);
    }
"""
EMIT = """    if (!sink || sink->stop)
        return false;
    if (sink->results) {"""


HEAD_SCAN = "    query_equations_member(s, query, a, sink, false);"
SNAPSHOT = """    if (query && query->kind == ATOM_EXPR && query->expr.len > 0 &&
        atom_is_symbol(query->expr.elems[0], "port-he-origin")) {
        SpaceReadToken origin = space_read_token(s);
        fprintf(stderr, "[he-entry] %" PRIu64 " %" PRIu64 " ", origin.instance_id, origin.revision);
        atom_print(query,stderr); fputc('\\n',stderr);
        for (CettaIndex i = 0; i < space_length64(s); ++i) {
            Atom *atom = space_get_at64(s,i), *left = NULL, *right = NULL;
            if (atom && is_equation_atom(atom,&left,&right) && left && left->kind == ATOM_EXPR &&
                left->expr.len && atom_is_symbol(left->expr.elems[0],"port-he-origin")) {
                fprintf(stderr, "[he-declaration] %" PRIu64 " ",(uint64_t)i);
                atom_print(atom,stderr); fputc('\\n',stderr);
            }
        }
    }
"""

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider",type=Path)
    parser.add_argument("frozen",type=Path,help="PeTTa observer build with frozen inputs and control")
    parser.add_argument("output",type=Path,help="new output outside the provider")
    parser.add_argument("--members",action="store_true",help="snapshot each visited ordinary member at lookup entry")
    args = parser.parse_args()
    provider, frozen, output = args.provider.resolve(strict=True),args.frozen.resolve(strict=True),args.output.resolve()
    if output.exists() or output.is_relative_to(provider) or provider.is_relative_to(output):
        parser.error("output must be new and separate from the provider")
    source = provider/"src/space.c"
    raw = source.read_bytes()
    text = raw.decode()
    if hashlib.sha256(raw).hexdigest()!=PIN or any(text.count(k)!=1 for k in (SINK,START,END,EMIT,HEAD_SCAN)) or text.count("    sink->stop = false;")!=2:
        parser.error("storage/collector changed: review the event boundary")
    meta = dict((line.split("  ",1)[1],line.split("  ",1)[0]) for line in (frozen/"inputs.sha256").read_text().splitlines())
    cmd=["make","--no-print-directory","-s","-f","Makefile","-f",Path(__file__).with_name("he-application-origin.mk").resolve(),
         f"OUTPUT={output}",f"FROZEN={frozen}"]
    names = subprocess.check_output([*cmd,"he-origin-inputs"],cwd=provider,text=True).splitlines()
    if not names or digest(frozen/"control")!=meta["control"] or any(
            Path(n).is_absolute() or ".." in Path(n).parts or digest(frozen/"inputs"/n)!=meta[n] for n in names):
        parser.error("build configuration does not match frozen link inputs")
    output.mkdir()
    text = text.replace(SINK,SINK+FIELDS).replace("    sink->stop = false;","    sink->port_scope = false;\n    sink->stop = false;")
    text = text.replace(START,ASSIGN+START).replace(END,"    sink->port_scope = false;\n"+END)
    text = text.replace(EMIT,EMIT.replace("    if (sink->results) {",RECORD+"    if (sink->results) {"))
    if args.members:
        member = """                       QueryResultSink *sink, bool own_only) {
    if (space_has_overlay_base(s)) {"""
        if text.count(member)!=1:
            parser.error("member entry changed; recheck snapshot placement")
        text=text.replace(member,member.replace("    if (space_has_overlay_base(s)) {",
            SNAPSHOT.replace("[he-entry]", "[he-member]")+"    if (space_has_overlay_base(s)) {"))
    else:
        text=text.replace(HEAD_SCAN,SNAPSHOT+HEAD_SCAN)
    (output/"space.c").write_text("#include <inttypes.h>\n"+text)
    subprocess.run([*cmd,"he-origin-observer"],cwd=provider,check=True)
    (output/"inputs.sha256").write_text(
        f"{PIN}  src/space.c\n{digest(frozen/'inputs.sha256')}  frozen-manifest\n"
        f"{digest(output/'space.c')}  space.c\n{meta['control']}  control\n{digest(output/'observer')}  observer\n")
    print("control",meta["control"],"observer",digest(output/"observer"))


if __name__=="__main__":
    main()

