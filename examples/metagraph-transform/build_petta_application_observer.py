"""Link a private PeTTa machine observer; do not modify any provider source.

The ordinary search-machine merge and compiled open-equation activation at
one fixture head are covered. Other dispatch routes can bypass them. A zero-event
run is not evidence that the route used the right occurrence.
"""
import argparse
import hashlib
import shutil
from pathlib import Path
import subprocess


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


SOURCE_PIN = "3f414f82b82349bb523836f4d9c858afe1c967bc3dc0219634f84dadd08deefc"
ANCHOR = """                choice->as.equation.matched_equation = true;
                Atom *result = match.result;"""
# No freshening, term materialization, unification, lookup or evaluation here.
# Record BEFORE executing the selected body, on the ordinary PeTTa route.
EVENT = """
                if (!machine->host.record_equation_use &&
                    equation && equation->kind == ATOM_EXPR && equation->expr.len == 3 &&
                    lhs_shape && lhs_shape->kind == ATOM_EXPR && lhs_shape->expr.len &&
                    atom_is_symbol(lhs_shape->expr.elems[0], "port-origin")) {
                    fprintf(stderr, "[application-origin] search %" PRIu64 " %" PRIu64 " %" PRIu64 " ",
                            candidate.occurrence.read.instance_id, candidate.occurrence.read.revision,
                            (uint64_t)candidate.occurrence.logical_index);
                    atom_print(equation, stderr);
                    fputc('\\n', stderr);
                }"""


OPEN_PIN = "8c936a66ab28b316afc1a00f80e6b65a01a22970bbf3eb94987c60b42b0f741f"
# The three scalars have program lifetime; no borrowed source atom is retained.
FIELDS = "    uint32_t first_op;\n    uint32_t op_count;\n    uint32_t register_count;"
SELECT = """                                  lhs, equation->expr.elems[2], rhs_plan,
                                  NULL, reason);"""
RETAIN = """
        if (ok && atom_is_symbol(lhs->expr.elems[0], "port-origin")) {
            OemEquation *compiled = &program->equations[program->equation_len - 1u];
            compiled->port_observed = true;
            compiled->port_instance = candidates[index].occurrence.read.instance_id;
            compiled->port_revision = candidates[index].occurrence.read.revision;
            compiled->port_index = candidates[index].occurrence.logical_index;
            fprintf(stderr, "[compiled-declaration] %" PRIu64 " %" PRIu64 " %" PRIu64 " ",
                    compiled->port_instance, compiled->port_revision, compiled->port_index);
            atom_print(equation, stderr);
            fputc('\\n', stderr);
        }"""
ACTIVATION = """    cursor->stats.activations++;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OPEN_EQUATION_ACTIVATION);
    *entry = (OemEntry){"""
CURSOR = "struct CettaOpenEquationCursor {"
CURSOR_FIELDS = """
    bool port_pending;
    uint64_t port_instance, port_revision, port_index;
"""
PUBLISH = """    if (eq->port_observed) {
        cursor->port_pending = true;
        cursor->port_instance = eq->port_instance;
        cursor->port_revision = eq->port_revision;
        cursor->port_index = eq->port_index;
        fprintf(stderr, "[application-attempt] %" PRIu64 " %" PRIu64 " %" PRIu64 "\\n",
                eq->port_instance, eq->port_revision, eq->port_index);
    }
"""
# Restricted to the fixture's single, nonrecursive, single-valued quoted
# body per root activation. Competing cursors must never share this record.
CONFIRM = """
bool port_origin_take(CettaOpenEquationCursor *cursor, uint64_t origin[3]) {
    if (!cursor || !cursor->port_pending) return false;
    origin[0]=cursor->port_instance; origin[1]=cursor->port_revision; origin[2]=cursor->port_index;
    cursor->port_pending=false;
    return true;
}
void port_origin_log(const uint64_t origin[3]) {
    fprintf(stderr, "[application-origin] compiled %" PRIu64 " %" PRIu64 " %" PRIu64 "\\n",
            origin[0], origin[1], origin[2]);
}
void port_origin_confirm(CettaOpenEquationCursor *cursor) {
    uint64_t origin[3];
    if (port_origin_take(cursor,origin)) port_origin_log(origin);
}
"""
CONSUME = "    petta_open_answer_meet_range(machine, open);"
CONSUMER = """
    extern void port_origin_confirm(CettaOpenEquationCursor *);
    port_origin_confirm(open->cursor);"""
TRANSFER = "    bool terminal = holder + 1u == machine->choice_len &&"
EXTRACT = """    extern bool port_origin_take(CettaOpenEquationCursor *,uint64_t [3]);
    extern void port_origin_log(const uint64_t [3]);
    uint64_t port_origin[3];
    bool port_captured = port_origin_take(open->cursor,port_origin);
"""
PUSH = """    return pushed && (!query_vars ||
        petta_push_unify(machine, query_bound, query_vars, barrier));"""
TRANSFERRED = """    bool port_issued = pushed && (!query_vars ||
        petta_push_unify(machine, query_bound, query_vars, barrier));
    if (port_issued && port_captured) port_origin_log(port_origin);
    return port_issued;"""

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", type=Path)
    parser.add_argument("output", type=Path, help="new directory outside provider")
    args = parser.parse_args()
    provider = args.provider.resolve(strict=True)
    target = args.output.resolve()
    if provider.is_relative_to(target) or target.is_relative_to(provider) or target.exists():
        parser.error("output must be new and separate from the provider")
    machine = provider / "src/petta_search_machine.c"
    raw = machine.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_PIN or any(raw.count(k.encode())!=1 for k in (ANCHOR,CONSUME,TRANSFER,PUSH)):
        parser.error("machine has changed; review the observation point")
    mk = Path(__file__).with_name("petta-application-origin.mk").resolve(strict=True)
    cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile", "-f", mk, f"OUTPUT={target}"]
    names = subprocess.check_output([*cmd, "application-objects"], cwd=provider, text=True).splitlines()
    if not names or not all((provider / n).is_file() for n in names):
        parser.error("build a normal provider first")
    source_open = provider / "src/open_equation_machine.c"
    raw_open = source_open.read_text()
    if digest(source_open) != OPEN_PIN or any(raw_open.count(k)!=1 for k in (FIELDS, SELECT, ACTIVATION,CURSOR)):
        parser.error("compiled machine has changed; review its capture and publication")
    target.mkdir()
    inputs = []
    for n in names:
        if Path(n).is_absolute() or ".." in Path(n).parts:
            parser.error("expected provider-relative object")
        src, dst = provider/n, target/"inputs"/n
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,dst)
        h = digest(dst)
        if digest(src)!=h:
            raise ValueError(f"{n} changed during copy; do not use this build")
        inputs.append((n,h))
    frozen = raw_open.replace(FIELDS, "    bool port_observed;\n    uint64_t port_instance, port_revision, port_index;\n"+FIELDS)
    frozen = frozen.replace(CURSOR,CURSOR+CURSOR_FIELDS).replace(SELECT,SELECT+RETAIN).replace(ACTIVATION,PUBLISH+ACTIVATION)
    (target/"open.c").write_text("#include <inttypes.h>\n"+frozen+CONFIRM)
    observed = raw.decode().replace(ANCHOR,ANCHOR+EVENT).replace(CONSUME,CONSUME+CONSUMER)
    (target/"observed.c").write_text(observed.replace(TRANSFER,EXTRACT+TRANSFER).replace(PUSH,TRANSFERRED))
    subprocess.run([*cmd, "application-observer"], cwd=provider, check=True)
    if digest(machine) != SOURCE_PIN or digest(source_open) != OPEN_PIN:
        raise ValueError("machine sources changed during link: do not qualify these artifacts")
    lines = [f"{h}  {n}" for n, h in inputs]
    lines += [f"{SOURCE_PIN}  src/petta_search_machine.c", f"{OPEN_PIN}  src/open_equation_machine.c"]
    lines += [f"{digest(target/n)}  {n}" for n in ("observed.c","open.c","control","observer")]
    (target/"inputs.sha256").write_text("\n".join(lines)+"\n")
    print("control", digest(target/"control"), "observer", digest(target/"observer"))


if __name__ == "__main__":
    main()

