"""Build the passive native HE equation check and its frozen control."""
import argparse
from pathlib import Path
import subprocess

from build_petta_application_observer import digest
from build_petta_open_origin_observer import insert

PIN = "a4f6603be6df0f937cda7458eaa7e77419866f32b54832d8d474cd845222986d"
HERE = Path(__file__).resolve().parent


def instrument(text):
    sink = "typedef struct QueryResultSink {"
    text = insert(text, sink, sink + """
    uint64_t port_ticket, port_member, port_owner, port_revision, port_index, port_frame;""")
    text = insert(text, "} QueryResultSink;", "} QueryResultSink;\n" +
                  (HERE / "he-equation-check-port.inc").read_text())
    zero = "    sink->stop = false;"
    if text.count(zero) != 2:
        raise ValueError("review the two sink initializers")
    text = text.replace(zero, "    sink->port_ticket = sink->port_member = sink->port_frame = 0u;\n" + zero)
    collected = """        if (!query_results_push_move(sink->results, result, bindings))
            return false;
        sink->emitted++;
        return true;"""
    text = insert(text, collected, collected.replace("        return true;",
        "        he_check_offer(sink, result, &sink->results->items[sink->results->len - 1u].bindings);\n"
        "        return true;"))
    visitor = "    if (!sink->visitor)\n        return false;\n    sink->emitted++;"
    text = insert(text, visitor, visitor + "\n    he_check_offer(sink, result, bindings);")
    veto = """    if (sink->candidate_plan &&
        !query_result_sink_candidate_plan(
            sink, query_bucket_equation_at(s, bucket, position), &plan))
        return false;"""
    # The bucket observer is void. Keep a veto separate from a match attempt.
    veto = veto.replace("return false;", "return;")
    text = insert(text, veto, veto.removesuffix("        return;") +
                  '    {\n        he_check_attempt(sink, s, bucket, position, 0u, "veto");\n        return;\n    }')
    attempt = "    bool emitted = stored\n        ? query_equation_emit_stored("
    text = insert(text, attempt,
                  '    he_check_attempt(sink, s, bucket, position, epoch.word, "attempt");\n' + attempt)
    end_attempt = "    if (substitution && emitted)"
    text = insert(text, end_attempt, "    sink->port_frame = 0u;\n" + end_attempt)
    member = """                       QueryResultSink *sink, bool own_only) {
    if (space_has_overlay_base(s)) {"""
    text = insert(text, member, member.replace("    if (space_has_overlay_base(s)) {",
        "    he_check_member(sink, s);\n    if (space_has_overlay_base(s)) {"))
    begin = """    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_QUERY_EQUATIONS);
    query_equations_member(s, query, a, sink, false);"""
    text = insert(text, begin, "    he_check_begin(sink, query);\n" + begin)
    end = """        query_equations_dependencies(s, query, a, sink);
    return sink->emitted;"""
    text = insert(text, end, end.replace("    return sink->emitted;", "    he_check_end(sink);\n    return sink->emitted;"))
    return "#include <inttypes.h>\n#include <stdatomic.h>\n" + text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", type=Path)
    parser.add_argument("frozen", type=Path, help="qualified private equation comparison inputs")
    parser.add_argument("output", type=Path, help="new directory outside provider and frozen inputs")
    a = parser.parse_args()
    provider = a.provider.resolve(strict=True)
    frozen = a.frozen.resolve(strict=True)
    output = a.output.resolve()
    if output.exists() or output.is_relative_to(provider) or output.is_relative_to(frozen) or frozen.is_relative_to(provider):
        parser.error("output and frozen inputs must stay separate from the provider")
    source = provider / "src/space.c"
    if digest(source) != PIN:
        parser.error("review the changed HE query and visitor boundaries")
    manifest = dict((line.split("  ", 1)[1],line.split("  ", 1)[0])
                    for line in (frozen / "inputs.sha256").read_text().splitlines())
    cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile",
           "-f", HERE / "he-application-origin.mk", f"FROZEN={frozen}", f"OUTPUT={output}"]
    names = subprocess.check_output([*cmd, "he-origin-inputs"], cwd=provider, text=True).splitlines()
    if not names or any(Path(n).is_absolute() or ".." in Path(n).parts or
                        manifest.get(n) != digest(frozen / "inputs" / n) for n in names):
        parser.error("the configured link is not the frozen input set")
    text = instrument(source.read_text())
    output.mkdir()
    (output / "space.c").write_text(text)
    if digest(frozen / "control") != manifest["control"]:
        parser.error("changed frozen guest control")
    subprocess.run([*cmd, "he-equation-check-pair"], cwd=provider, check=True)
    subprocess.run([*cmd, "he-equation-check-guest"], cwd=provider, check=True)
    if digest(source) != PIN:
        raise ValueError("provider changed during the private build")
    names = ["control", "observer", "space.c", "space.o", "guest-observer"]
    lines = [f"{digest(output / part)}  {part}" for part in names]
    lines += [f"{PIN}  src/space.c", f"{digest(frozen / 'inputs.sha256')}  frozen-manifest",
              f"{manifest['control']}  guest-control"]
    (output / "inputs.sha256").write_text("\n".join(lines)+"\n")
    print("control",digest(output / "control"),"HE observer",digest(output / "observer"))


if __name__ == "__main__":
    main()
