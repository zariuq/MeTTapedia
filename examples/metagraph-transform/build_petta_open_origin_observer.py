"""Privately link an original-event probe of ordinary open PeTTa calls."""
import argparse
from pathlib import Path
import shutil
import subprocess

from build_petta_application_observer import digest

PIN = "ec132b0f463e8d28ea34795d49c6f15ec9b8100b1a56e0abf448d9dfb1fcbd18"
# Support units added after the configured binary was linked. These
# may be built privately; never replace the frozen search unit.
PRIVATE_SUPPORT = {
    "native/megalodon/mg_binder_kernel",
    "native/megalodon/mg_paper_kernel",
    "native/megalodon/mg_live_guest",
    "native/hol_light/hol_graph_store",
    "native/hol_light/hol_physical",
    "native/tcalc/tcalc_notation",
}
# These callers/providers changed together with the support additions.
REFRESH_SUPPORT = {
    "native/hol_light/hol_api",
    "native/megalodon/mg_session",
    "native/megalodon/mg_kernel_instance",
    "native/tcalc/tcalc_cli",
    "native/tcalc/tcalc_cetta_module",
}


def insert(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"review changed or ambiguous event port: {before!r}")
    return source.replace(before, after, 1)


def instrument(text):
    text = insert(
        text,
        "            uint64_t call_occurrence;\n            Atom *query;",
        "            uint64_t call_occurrence;\n            uint64_t port_ticket;\n            Atom *query;",
    )
    text = insert(text, "} PettaChoice;", "} PettaChoice;\n" + Path(__file__).with_name(
        "petta-open-origin-port.inc"
    ).read_text())
    text = insert(
        text,
        "            .call_occurrence = call_occurrence,\n            .query = whole_query,",
        "            .call_occurrence = call_occurrence,\n"
        "            .port_ticket = port_open_begin(query->head, equation_len, machine->space),\n"
        "            .query = whole_query,",
    )
    text = insert(
        text,
        "            machine->current_source_root = candidate.source_root\n",
        "            port_open_inspect(choice->as.equation.port_ticket, selected_index, &candidate, machine->space);\n"
        "            machine->current_source_root = candidate.source_root\n",
    )
    select = "    bool selected = equation_len > 0u &&\n        petta_machine_advance_choice("
    text = insert(text, select, "    if (!equation_len) port_open_boundary(\"prefilter-empty\", &choice);\n" + select)
    match = "                Atom *result = match.result;\n                bool activation_supported ="
    text = insert(
        text, match,
        "                Atom *result = match.result;\n"
        "                port_open_match(choice->as.equation.port_ticket, selected_index,\n"
        "                    match.activation_epoch, match.result_is_activation, result,\n"
        "                    search_context_bindings(&machine->search));\n"
        "                bool activation_supported =",
    )
    end = "        return false;\n    }\n\n    if (choice->kind == PETTA_CHOICE_PROVIDER) {"
    text = insert(text, end, '        port_open_boundary("exhausted", choice);\n' + end)
    release = "        petta_program_equation_projection_release(choice->as.equation.projection);"
    text = insert(text, release, '        port_open_boundary("release", choice);\n' + release)
    cut = """        petta_choice_truncate(machine, barrier);
        return petta_machine_boolean(machine, true, first);
    }

    if (goal.kind == PETTA_GOAL_OPEN_RESUME)"""
    text = insert(text, cut, "        port_open_prune(machine->choices, barrier, machine->choice_len);\n" + cut)
    once = """        petta_choice_truncate(machine, goal.choice_index);
        return true;
    }

    if (goal.kind == PETTA_GOAL_TRANSACTION_COMMIT)"""
    text = insert(text, once, "        port_open_prune(machine->choices, goal.choice_index, machine->choice_len);\n" + once)
    return "#include <inttypes.h>\n#include <stdatomic.h>\n" + text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", type=Path)
    parser.add_argument("output", type=Path, help="new directory outside provider")
    args = parser.parse_args()
    provider = args.provider.resolve(strict=True)
    output = args.output.resolve()
    if output.exists() or output.is_relative_to(provider) or provider.is_relative_to(output):
        parser.error("output must be new and separate from the provider")
    machine = provider / "src/petta_search_machine.c"
    if digest(machine) != PIN:
        parser.error("review the changed ordinary PeTTa search machine")
    observed = instrument(machine.read_text())
    mk = Path(__file__).with_name("petta-application-origin.mk").resolve(strict=True)
    command = ["make", "--no-print-directory", "-s", "-f", "Makefile", "-f", mk, f"OUTPUT={output}"]
    names = subprocess.check_output([*command, "application-objects"], cwd=provider, text=True).splitlines()
    if not names or len(set(names)) != len(names):
        parser.error("expected a unique configured set of link inputs")
    private = {}
    for name in names:
        if Path(name).is_absolute() or ".." in Path(name).parts:
            parser.error(f"not a provider-relative input: {name}")
        stem = name.split(".", 1)[0]
        if not (provider / name).is_file() or stem in REFRESH_SUPPORT:
            source = stem + ".c"
            if (stem not in PRIVATE_SUPPORT | REFRESH_SUPPORT or not name.endswith(".o")
                    or not (provider / source).is_file()):
                parser.error(f"missing configured input: {name}")
            private[name] = source
    output.mkdir()
    manifest = []
    for name in names:
        src, dst = provider / name, output / "inputs" / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        if name in private:
            source = private[name]
            before = digest(provider / source)
            subprocess.run(
                [*command, f"INPUT_SOURCE={source}", f"INPUT_OBJECT={name}", "open-observer-input"],
                cwd=provider, check=True,
            )
            if digest(provider / source) != before:
                raise ValueError(f"private support source changed during compilation: {source}")
            manifest.append(f"{before}  {source}")
        else:
            shutil.copyfile(src, dst)
            if digest(src) != digest(dst):
                raise ValueError(f"link input changed during copy: {name}")
        manifest.append(f"{digest(dst)}  {name}")
    (output / "observed.c").write_text(observed)
    subprocess.run([*command, "open-application-observer"], cwd=provider, check=True)
    if digest(machine) != PIN:
        raise ValueError("the observed source changed during linking")
    manifest += [f"{PIN}  src/petta_search_machine.c"]
    manifest += [f"{digest(output / part)}  {part}" for part in ("observed.c", "control", "observer")]
    (output / "inputs.sha256").write_text("\n".join(manifest) + "\n")
    print("control", digest(output / "control"), "observer", digest(output / "observer"))


if __name__ == "__main__":
    main()
