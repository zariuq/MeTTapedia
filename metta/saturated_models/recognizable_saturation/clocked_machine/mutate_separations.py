"""Altered copies of the separation theorems must be refused, each for the stated reason.

    python3 -I -B mutate_separations.py LEAN_ROOT

LEAN_ROOT is a built Mettapedia project (at least `lake build
Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ReadSeparations`). Each module of the separation theorems is
copied with one change and compiled. Three kinds of change per module: the target of a theorem changes while its type
stays a proposition; a step uses another lemma or value while the stated conclusion stays; an obligation of a checked
definition or proof is dropped. The copy must fail, its first error must lie inside the named theorem, and no error may
come from the tools (an unknown name, a missing build). As a control, each unchanged copy must compile
without an error in the same place. One text change: with another predicate in one reported
clause, the kernel must prove that the check `report_onlySep` fails.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
R = "Mettapedia/Logic/SaturatedModels/RecognizableSaturation/"

# file, kind, name, old, new, theorem in which the first error must lie
MUTATIONS = [
    ("KnuthBendixOrders", "target", "the empty clause dropped from the conclusion",
     "    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) :=\n"
     "  no_saturation_effective hlt",
     "    ¬ SelSaturated S (instances Data F) :=\n  no_saturation_effective hlt", "no_saturation_bounded"),
    ("KnuthBendixOrders", "parent", "the bound by the size of the term instead of its weight",
     "(primrec_bound.comp (primrec_gw κ)) (code_le_kbo κ hκ)", "(primrec_bound.comp primrec_tsize) (code_le_kbo κ hκ)",
     "no_saturation_kbo"),
    ("KnuthBendixOrders", "obligation", "the equal case of the bound left out",
     "    · exact κ.gw_le_of_lt ((hκ _ _).mp h)\n    · exact le_rfl\n",
     "    · exact κ.gw_le_of_lt ((hκ _ _).mp h)\n", "code_le_kbo"),
    ("UnitTables", "target", "the empty clause dropped from the conclusion",
     "    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) := by\n"
     "  rintro ⟨saturated, noEmpty⟩\n  have theory := hF (candidateModel (dataUnits F))",
     "    ¬ SelSaturated S (instances Data F) := by\n"
     "  rintro ⟨saturated, noEmpty⟩\n  have theory := hF (candidateModel (dataUnits F))", "no_saturation_negative"),
    ("UnitTables", "parent", "the normal form of the first term used for both",
     "joins_iff_ordNormal horn picks saturated noEmpty h1 h2", "joins_iff_ordNormal horn picks saturated noEmpty h1 h1",
     "computable_units"),
    ("UnitTables", "obligation", "a table entry no longer needs its arguments listed",
     "  (∀ s ∈ argList e.1, (tab.lookup s).isSome = true) ∧\n    ((rootStep F",
     "  True ∧\n    ((rootStep F", "valid_normal"),
    ("MissingVariables", "target", "the conclusion negated",
     "    ¬ NoMissing S F := by\n  intro hnm", "    NoMissing S F := by\n  intro hnm", "no_saturation_noMissing"),
    ("MissingVariables", "parent", "the other side taken for the larger one",
     "      exact value_mem_subT θ _ x (h1 hlt x hx)", "      exact value_mem_subT θ _ x (h2 hlt x hx)",
     "candsAt_complete"),
    ("MissingVariables", "obligation", "a table entry no longer needs the smaller terms of the listed clauses",
     "    (∀ w ∈ sidesAt F sel (withLook tab e.1), w < withLook tab e.1 → (tab.lookup w).isSome = true) ∧\n",
     "    True ∧\n", "validM_normal"),
    ("ReadSeparations", "target", "another theory in the conclusion",
     "    Theory machine ⟨true, true, true⟩ (quotient I) := by\n  have hsat",
     "    Theory machine ⟨true, true, false⟩ (quotient I) := by\n  have hsat", "theory_of_instances"),
    ("ReadSeparations", "parent", "the first argument rewritten twice",
     "      show eval (ofClocked (quotient I)) _ a = eval (ofClocked (quotient I)) _ b ↔ _\n"
     "      rw [eval_quotient I θ hθ a, eval_quotient I θ hθ b]",
     "      show eval (ofClocked (quotient I)) _ a = eval (ofClocked (quotient I)) _ b ↔ _\n"
     "      rw [eval_quotient I θ hθ a, eval_quotient I θ hθ a]", "holds_quotient"),
    ("ReadSeparations", "obligation", "the predicates no longer checked",
     "refine valid_quotient I (fun l hl => hsep e.body hmem l hl) fun θ hθ => ?_",
     "refine valid_quotient I (fun l hl => rfl) fun θ hθ => ?_", "theory_of_instances"),
    ("GeneralKBO", "target", "strictly fewer symbols than the weight",
     "theorem tsize_le_gw : ∀ t : GroundTerm σ, tsize t ≤ κ.gw t", "theorem tsize_le_gw : ∀ t : GroundTerm σ, tsize t < κ.gw t",
     "tsize_le_gw"),
    ("GeneralKBO", "parent", "the size of the larger term used for the smaller",
     "(bound_mono Sg ((tsize_le_gw κ u).trans hg))", "(bound_mono Sg ((tsize_le_gw κ m).trans hg))", "code_le_kbo"),
    ("GeneralKBO", "obligation", "the listed numbers no longer filtered by the order",
     "((List.range (bnd m + 1)).filterMap (Encodable.decode₂ (GroundTerm σ))).filter fun u => decide (u ≤ m)",
     "(List.range (bnd m + 1)).filterMap (Encodable.decode₂ (GroundTerm σ))", "mem_belowBy"),
    ("GeneralUnits", "target", "the model of the instances without selection instead of that of the units",
     "    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (units P F)).rel p.1 p.2 := by\n  classical",
     "    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (free S (instances P F))).rel p.1 p.2 := by\n"
     "  classical", "computable_units"),
    ("GeneralUnits", "parent", "the normal form of the first term used for both",
     "joins_iff_ordNormal horn picks saturated noEmpty h1 h2", "joins_iff_ordNormal horn picks saturated noEmpty h1 h1",
     "computable_units"),
    ("GeneralUnits", "obligation", "a table entry no longer needs its arguments listed",
     "  (∀ s ∈ argList e.1, (tab.lookup s).isSome = true) ∧\n    ((rootStep P hd F",
     "  True ∧\n    ((rootStep P hd F", "valid_normal"),
    ("GeneralMissing", "target", "the model of the units instead of that of the instances without selection",
     "    ComputablePred fun p : (GroundTerm σ) × (GroundTerm σ) => (candidateModel (free S (instances P F))).rel p.1 p.2 := by",
     "    ComputablePred fun p : (GroundTerm σ) × (GroundTerm σ) => (candidateModel (units P F)).rel p.1 p.2 := by",
     "computable_noMissing"),
    ("GeneralMissing", "parent", "the other side taken for the larger one",
     "      exact value_mem_subterms θ _ (h1 hlt x hx)", "      exact value_mem_subterms θ _ (h2 hlt x hx)",
     "candsAt_complete"),
    ("GeneralMissing", "obligation", "a table entry no longer needs the smaller terms of the listed clauses",
     "    (∀ w ∈ sidesAt P d F sel (withLook tab e.1), w < withLook tab e.1 → (tab.lookup w).isSome = true) ∧\n",
     "    True ∧\n", "validM_normal"),
    ("MachineGeneral", "target", "the general number off by one",
     "theorem gN_code (t : T) : gN (code t) = machineSig.code t := by",
     "theorem gN_code (t : T) : gN (code t) = machineSig.code t + 1 := by", "gN_code"),
    ("MachineGeneral", "parent", "one step of the recursion instead of the recursion",
     "Primrec.encode_iff.mp ((primrec_gN.comp primrec_code).of_eq fun t => gN_code t)",
     "Primrec.encode_iff.mp ((primrec_gStep.comp (Primrec.list_range.comp primrec_code)).of_eq fun t => gN_code t)",
     "primrec_toG"),
    ("MachineGeneral", "obligation", "the machine's theorem no longer applied",
     "  apply hno _ ((models_iff _).mpr theory)\n", "", "noComputableModel_machine_of"),
    ("GeneralLifting", "target", "the instances with data values instead of all",
     "    groundInstances {C | C ∈ N} = instances (fun _ => True) (N.map toV) := by",
     "    groundInstances {C | C ∈ N} = instances (fun _ => False) (N.map toV) := by", "groundInstances_eq"),
    ("GeneralLifting", "parent", "the saturation of the instances taken from another order",
     "    exact selSaturated_none (saturated.saturated κ.grounded supply)",
     "    exact selSaturated_none (saturated.saturated subtermOrder supply)", "no_run_kbo"),
    ("GeneralLifting", "obligation", "the empty clause no longer excluded",
     "    (saturated : NSaturated ord.toStableOrder {C | C ∈ N}) (noEmpty : [] ∉ N) :\n"
     "    ¬ NoMissing (fun _ => True) (Selection.none (GroundTerm σ)) (N.map toV) := by",
     "    (saturated : NSaturated ord.toStableOrder {C | C ∈ N}) (noEmpty : True) :\n"
     "    ¬ NoMissing (fun _ => True) (Selection.none (GroundTerm σ)) (N.map toV) := by", "no_run_noMissing"),
    ("SelectionLifting", "target", "the induced selection said to select nothing",
     "      (inducedSel Sel N).sel D = (Sel.sel C).map (NLit.ground θ) := by",
     "      (inducedSel Sel N).sel D = none := by", "inducedSel_spec"),
    ("SelectionLifting", "parent", "the instance of the literal before renaming used for the renamed one",
     "        rw [split, NClause.ground_middle, groundK'] at this", "        rw [split, NClause.ground_middle, groundK] at this",
     "NSelSaturated.selSaturated"),
    ("SelectionLifting", "obligation", "a selection that need not pick a negative literal",
     "  negative : ∀ {C K}, sel C = some K → K.negative = true\n", "", "inducedSel"),
]

REPORT = """import Mettapedia.Tools.Formats.SaturatedModels.FileChars
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ReadSeparations

set_option maxRecDepth 100000
open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

def reportText : List Char := file_chars% "report"

theorem refused : ((readReport reportText).any fun R => decide (OnlySep (bodies R.clauses))) = false := by
  decide +kernel
"""

TOOL_ERRORS = ("unknown identifier", "unknown constant", "unknown namespace", "unexpected token", "failed to read",
               "incompatible header", "object file", "no such file", "unknown module")


def lean(root, path):
    proc = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True, cwd=root)
    return proc.returncode, proc.stdout + proc.stderr


def errors(out):
    return [(int(m[1]), m[2]) for m in re.finditer(r":(\d+):\d+: error(?:\([^)]*\))?: (.*)", out)]


def region(lines, name):
    start = next(i for i, l in enumerate(lines, 1)
                 if re.match(rf"(theorem|def|noncomputable def) {re.escape(name)}\b", l))
    end = next((i for i, l in enumerate(lines[start:], start + 1)
                if re.match(r"(theorem|def|noncomputable def|end|section|omit|/--|/-!)\b", l)), len(lines) + 1)
    return start, end


def main():
    root = Path(sys.argv[1]).resolve()
    checks = wrong = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for module in dict.fromkeys(m[0] for m in MUTATIONS):
            checks += 1
            path = tmp / f"{module}.lean"
            path.write_text((root / R / f"{module}.lean").read_text())
            status, out = lean(root, path)
            ok = status == 0 and not errors(out)
            wrong += not ok
            print(f"{'ok   ' if ok else 'WRONG'} {module}, unchanged copy: compiles" + ("" if ok else f"\n{out[-1500:]}"))
        for module, kind, name, old, new, theorem in MUTATIONS:
            checks += 1
            source = (root / R / f"{module}.lean").read_text()
            if source.count(old) != 1:
                raise SystemExit(f"test is out of date: {old[:60]!r} does not occur once in {module}")
            changed = source.replace(old, new)
            start, end = region(changed.splitlines(), theorem)
            path = tmp / f"{module}.lean"
            path.write_text(changed)
            status, out = lean(root, path)
            errs = errors(out)
            tool = any(t in msg.lower() for _, msg in errs for t in TOOL_ERRORS)
            ok = status != 0 and bool(errs) and start <= errs[0][0] < end and not tool
            wrong += not ok
            first = f"line {errs[0][0]}: {errs[0][1][:70]}" if errs else "no error"
            print(f"{'ok   ' if ok else 'WRONG'} {module}, {kind}: {name}; first error inside {theorem} ({first})"
                  + ("" if ok else f"\n{out[-1500:]}"))
        checks += 1
        report = (HERE / "vampire_universal.tptp").read_text()
        old = "~sep(X1) | run(X0,step(X1)) != step(p(p(l,l),p(l,p(p(l,l),l))))"
        if report.count(old) != 1:
            raise SystemExit("test is out of date: the clause to change does not occur once in the report")
        (tmp / "report").write_text(report.replace(old, old.replace("~sep(", "~sap(")))
        (tmp / "Refused.lean").write_text(REPORT)
        status, out = lean(root, tmp / "Refused.lean")
        ok = status == 0 and not errors(out)
        wrong += not ok
        print(f"{'ok   ' if ok else 'WRONG'} report: a predicate other than sep in one clause; the kernel proves "
              f"report_onlySep false" + ("" if ok else f"\n{out[-1500:]}"))
    print(f"{checks} mutations, {wrong} wrong")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
