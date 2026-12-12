"""Compare the public Megalodon WeakHead observer with source root receipts."""

import json
from pathlib import Path
import subprocess
import sys


SUBJECTS = {
    "type-beta": '"TypeApp"("TypeLam"(^a."Lam"(a,^x."TypeLam"(^b."Lam"("Arr"(a,b),^y.x)))), "Prop")',
    "term-beta": '"App"("Lam"("Prop",^x."TypeLam"(^a."Lam"(a,^y.x))),"Lam"("Prop",^z.z))',
    "no-step": '"App"("TypeLam"(^a."Lam"(a,^x.x)),"Lam"("Prop",^y.y))',
    "wrong-sort": '"TypeApp"("TypeLam"(^a."Lam"(a,^x.a)),"Prop")',
}
EXTERNAL = '"App"("Lam"("Prop",^x."Imp"("Named"(d),x)),"Prim"(p))'
PUBLICATION = '"App"("Lam"("Prop",^x."Imp"(x,x)),"Named"(o))'
IDENTITY = '"Lam"("Prop",^.#0)'
DECLARED_D = '"Named"(d)'
IMPLICATION = f'"Imp"({DECLARED_D},{DECLARED_D})'
THEOREM = '"All"("Prop",^."Imp"(#0,#0))'


def application(function, argument):
    return f'"App"({function},{argument})'


def type_application(term):
    return f'"TypeApp"({term},"Prop")'


HEADS = {
    "head-value": IMPLICATION,
    "head-nested": type_application(application(DECLARED_D, IMPLICATION)),
    "head-failed-resume": application(IMPLICATION, IDENTITY),
    "head-contract": type_application(application(IDENTITY, DECLARED_D)),
}


def comparison_calls():
    q = json.dumps
    d, e, o = (f'"Named"({name})' for name in "deo")
    p = application(d, IMPLICATION)
    r = application(e, f'"Imp"({e},{e})')
    def found(head, rank):
        return f'(found "Tm" {q(head)} {rank} {q(IDENTITY)})'

    def folded(head):
        return f'(folded "Tm" {q(head)})'

    return [
        ("lazy-later", p, r, 9, f"{found(d, 404)} {found(e, 4294967300)}", 4096),
        ("lazy-reverse", p, r, 10, f"{found(d, 4294967300)} {found(e, 404)}", 4096),
        ("lazy-tie", p, r, 11, f"{found(d, 404)} {found(e, 404)}", 4096),
        ("lazy-only", p, r, 12, f"{folded(d)} {found(e, 910)}", 4096),
        ("lazy-folded", p, r, 13, f"{folded(d)} {folded(e)}", 4096),
        ("lazy-missing", p, r, 14, folded(d), 4096),
        ("lazy-equal", p, p, 15, "", 4096),
        ("lazy-share", p, application(d, f'"Imp"({e},{e})'), 16, "", 4096),
        ("lazy-duplicate", p, r, 17, f"{found(d, 404)} {found(d, 405)} {found(e, 910)}", 4096),
        ("lazy-publication", THEOREM, application(o, THEOREM), 1, found(o, 0), 4096),
        ("lazy-cut", THEOREM, application(o, THEOREM), 1, found(o, 0), 0),
    ]


def verdict_calls():
    from check_comparison_delivery import CASES, RANKS

    q = json.dumps
    defined, alias, predicate = (f'"Named"({name})' for name in ("d", "do", "i"))

    def found(head, definition, rank):
        return f'(found "Tm" {q(head)} {rank} {q(definition)})'

    def folded(head):
        return f'(folded "Tm" {q(head)})'

    cases = []
    for label, left, right, verdict in CASES:
        body = '"Lam"("Prop",^."Lam"("Prop",^.#1))' if label == "retry-common-head" else IDENTITY
        if label in RANKS:
            left_rank, right_rank = RANKS[label]
            entries = f"{found(defined, body, left_rank)} {found(alias, defined, right_rank)}"
        else:
            entries = f"{found(defined, body, 0)} {folded(alias)}"
        cases.append((f"complete-{label}", left[0], right[0], 19, entries, 8192, verdict))

    eta = f'"Lam"("Prop",^.{application(defined, "#0")})'
    type_eta = f'"TypeLam"(^."TypeApp"({defined},#0))'
    original = '"Named"(o)'
    expanded = f'"Lam"("Prop",^.{application(original, "#0")})'
    proposition = application(predicate, original)
    original_claim = f'"Imp"({proposition},{proposition})'
    eta_claim = f'"Imp"({application(predicate, expanded)},{proposition})'
    predicate_body = f'"Lam"("Arr"("Prop","Prop"),^.{THEOREM})'
    eta_entries = f"{found(original, IDENTITY, 0)} {found(predicate, predicate_body, 1)}"
    const = f'"Lam"("Prop",^.{IMPLICATION})'
    cases.extend([
        ("complete-retry", application(defined, IMPLICATION), application(defined, THEOREM), 19,
         found(defined, const, 0), 8192, "yes"),
        ("complete-unknown-frame", application(defined, original), application(defined, predicate), 19,
         found(defined, const, 0), 8192, "pending"),
        ("complete-eta-priority-left", eta, defined, 19, found(defined, IDENTITY, 0), 8192, "yes"),
        ("complete-eta-priority-right", defined, eta, 19, found(defined, IDENTITY, 0), 8192, "yes"),
        ("complete-type-eta-right", defined, type_eta, 19, found(defined, IDENTITY, 0), 8192, "yes"),
        ("complete-fixed-type", IDENTITY, '"Lam"("Base"(p),^.#0)', 19, "", 8192, "no"),
        ("complete-eta-publication", original_claim, eta_claim, 2, eta_entries, 8192, "yes"),
        ("complete-cut", original_claim, eta_claim, 2, eta_entries, 0, "pending"),
    ])
    return cases


def write_comparison_replay(work):
    from check_comparison_delivery import CASES, RANKS

    q = json.dumps
    module = Path(__file__).resolve().parents[1] / "examples/evaluation/MegalodonConversion.module"
    imports = '''import Mettapedia.Validation.Megalodon.ComparisonEvidence
import Mettapedia.Languages.Megalodon.ComparisonTextControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

open Mettapedia.GSLT.Compilation.EvaluationComparison (Theory)
open Mettapedia.Validation.GSLT
open Mettapedia.Validation.Megalodon
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.Languages.Megalodon
open RuleModuleBindings (Tm UNat)
open RuleModuleLazyConv (TermTrie)
open AuthoredTerms (Spelling)
open Mettapedia.Languages.Megalodon.ComparisonText
'''
    lines = [imports, f"#module_tree {q(str(module))} as Megalodon", '''
private def spelling : Spelling :=
  ⟨fun n => "d" ++ Controls.spelling.name n,
   fun n => "p" ++ Controls.spelling.index n,
   fun _ _ eq => Controls.spelling.name_injective ((String.append_right_inj _).mp eq),
   fun _ _ eq => Controls.spelling.index_injective ((String.append_right_inj _).mp eq)⟩

private def aliases (a b : Nat) : TermTrie :=
  .node (.defn (.arr .prop .prop) (.lam .prop (.db .z))) (UNat.ofNat a)
    (.node (.defn (.arr .prop .prop) (.named .nil)) (UNat.ofNat b) .nil .nil) .nil

private def constantFunction : TermTrie :=
  .node (.defn (.arr .prop (.arr .prop .prop)) (.lam .prop (.lam .prop (.db (.s .z))))) .z .nil .nil

private def verify (packets : Lean.Json) (label : String) (definitions : TermTrie)
    (left right : Tm) (expected : Bool) : IO Unit := do
  let free := FreeTypeContext.ofList
    [("d",.base "Name"),("do",.base "Name"),("p",.base "Index"),("pp",.base "Index")]
  let model ← IO.ofExcept (Theory.read Megalodon.library Megalodon.document "Computation" "Conversion" "WeakHead"
    (fun rel => if rel = "defined" then AuthoredConversion.definitions spelling definitions else []))
  let packet ← IO.ofExcept (packets.getObjVal? label)
  let check revision packet := ComparisonReplay.check model free (.base "Tm")
    (Controls.top.write spelling left) (Controls.top.write spelling right) 7 revision packet
  let result ← IO.ofExcept ((check 19 packet)
    |>.mapError fun error => label ++ ": " ++ error)
  unless result.verdict == expected do throw (IO.userError ("wrong verdict for " ++ label))
  match ComparisonEvidence.certifyChecked spelling definitions Controls.top left right result with
  | .ok certificate =>
    unless expected do throw (IO.userError ("negative comparison has a proof for " ++ label))
    if label == "complete-shared-redex" then
      let events ← IO.ofExcept (ComparisonEvidence.events result)
      unless events.length == 1 && certificate.receipt.uses.length == 2 do
        throw (IO.userError "expected one shared native event and two ordered proof uses")
  | .error error => if expected then throw (IO.userError (label ++ ": " ++ error))
  if label == "complete-beta" then
    if (check 20 packet).isOk then throw (IO.userError "replay accepted a stale snapshot")
    let .arr #[owner,revision,.arr #[status,work,.arr #[.arr #[_,trace]],nodes]] := packet
      | throw (IO.userError "bad beta control packet")
    let altered : Lean.Json := .arr #[owner,revision,.arr #[status,work,.arr #[.arr #[.str "No",trace]],nodes]]
    if (check 19 altered).isOk then throw (IO.userError "replay accepted a changed verdict")

#eval show IO Unit from do''',
             f"  let packets ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile {q(str(work / 'WeakHead.json'))}))"]
    for label, left, right, verdict in CASES:
        if label in RANKS:
            a, b = RANKS[label]
            definitions = f"(aliases {a} {b})"
        elif label == "retry-common-head":
            definitions = "constantFunction"
        else:
            definitions = "Controls.one"
        expected = "true" if verdict == "yes" else "false"
        lines.append(f'  verify packets "complete-{label}" {definitions} {left[1]} {right[1]} {expected}')
    lines.append(f'  IO.println "Lean checked {len(CASES)} verdicts, replayed their positive proofs,'
                 ' and refused a stale snapshot and a changed verdict"')
    (work / "CheckCompiledComparison.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")


def read_packets(stdout):
    packets = {}
    for line in stdout.splitlines():
        try:
            packet = json.loads(line)
            if isinstance(packet, str):
                packet = json.loads(packet)
        except json.JSONDecodeError:
            continue
        if isinstance(packet, list) and len(packet) == 2:
            name, result = packet
            assert name not in packets, name
            packets[name] = result
    return packets


def check_answer(name, packet, expected, port):
    status, _, answers, rows = packet
    assert status == "exhausted" and len(answers) == 1, (name, packet)
    graph = {}

    def read(ref):
        if isinstance(ref, int):
            return graph[ref]
        if isinstance(ref, list):
            kind, index = ref
            assert kind == "bound", ref
            return f"^{index}"
        return ref

    for handle, tag, fields in rows:
        assert handle not in graph, handle
        if tag == "PcBinder":
            tag = "lam"
        arguments = [json.dumps(read(ref)) for ref in fields] if tag == "PcFree" else list(map(read, fields))
        graph[handle] = "(" + " ".join([tag, *arguments]) + ")"
    value, history = answers[0]
    target, proof = expected[name]
    assert read(value) == target, (name, read(value), target)
    assert read(history) == f"(PcVisit {port} PcEnd (PcRoot {proof} PcEnd))", (name, read(history), proof)


def main(tree, cetta, observer, work, comparison=False):
    q = json.dumps
    calls = [(name, source, "(answers all 4096)") for name, source in SUBJECTS.items()]
    calls.extend([
        ("zero-work", SUBJECTS["type-beta"], "(answers all 0)"),
        ("must-type", SUBJECTS["type-beta"], "(must 4096)"),
        ("must-miss", SUBJECTS["no-step"], "(must 4096)"),
        ("external-beta", EXTERNAL, '(using (("d" "Name") ("p" "Index")) (answers all 4096))'),
        ("external-undeclared", EXTERNAL, "(answers all 4096)"),
        ("external-short-context", EXTERNAL, '(using (("d" "Name")) (answers all 4096))'),
        ("external-wrong-sort", EXTERNAL, '(using (("d" "Index") ("p" "Name")) (answers all 4096))'),
        ("external-duplicate", EXTERNAL, '(using (("d" "Name") ("d" "Index") ("p" "Index")) (answers all 4096))'),
        ("external-shadowed", '"Lam"("Prop",^d."Named"(d))', '(using (("d" "Name")) (answers all 4096))'),
        ("publication-beta", PUBLICATION, '(using (("o" "Name")) (answers all 4096))'),
        ("publication-cut", PUBLICATION, '(using (("o" "Name")) (answers all 0))'),
    ])
    comparisons = comparison_calls() if comparison else []
    verdicts = verdict_calls() if comparison else []
    if comparison:
        calls.extend((name, source, '(using (("d" "Name")) (head 4096))') for name, source in HEADS.items())
        calls.append(("head-cut", HEADS["head-contract"], '(using (("d" "Name")) (head 0))'))
    code = [f'!(import! &self {q(str(tree / "lib/tcalc_gslt_private_calls.metta"))})',
            '(= (report $name (tcalc:word-report $theory $mode $sort $packet))'
            ' (println! (json:stringify (JsonArray ($name $packet)))))',
            f'!(let $program (tcalc:word-install {q(str(observer))}) (let* (']
    for name, source, query in calls:
        code.append(f'  ($_ (report {q(name)} (tcalc:word-run $program "Tm" {q(source)} {query})))')
    for name, left, right, revision, entries, limit in comparisons:
        declarations = '(("d" "Name") ("e" "Name") ("o" "Name"))'
        code.append(f'  ($_ (report {q(name)} (tcalc:word-compare-step $program "Tm" {q(left)} {q(right)}'
                    f' {declarations} (snapshot 7 {revision} ({entries})) {limit})))')
    for name, left, right, revision, entries, limit, _ in verdicts:
        declarations = '(("d" "Name") ("do" "Name") ("o" "Name") ("i" "Name") ("p" "Index") ("pp" "Index"))'
        code.append(f'  ($_ (report {q(name)} (tcalc:word-compare $program "Tm" {q(left)} {q(right)}'
                    f' {declarations} (snapshot 7 {revision} ({entries})) {limit})))')
    code.append('  ($closed (tcalc:word-close $program))) checked))')
    program = work / "WeakHead.metta"
    program.write_text("\n".join(code) + "\n", encoding="utf-8")
    expected = {}
    for file in ("scoped-roots.tsv", "scoped-external.tsv"):
        for line in (work / file).read_text(encoding="utf-8").splitlines():
            name, _, value, proof = line.split("\t")
            expected[name] = value, proof

    previous = None
    for dialect in ("he", "petta"):
        stdout = subprocess.check_output(
            [cetta, "--lang", dialect, "--profile", "extended", program], cwd=tree, text=True)
        packets = read_packets(stdout)
        assert set(packets) == {case[0] for case in calls + comparisons + verdicts}, stdout
        check_answer("type-beta", packets["type-beta"], expected, "PcPort10_0")
        check_answer("term-beta", packets["term-beta"], expected, "PcPort6_0")
        check_answer("external-beta", packets["external-beta"], expected, "PcPort6_0")
        assert packets["no-step"][0] == "exhausted" and packets["no-step"][2:] == [[], []], packets
        assert packets["wrong-sort"][0] == "refused", packets
        assert packets["zero-work"] == ["pending", 0, [], []], packets
        assert packets["must-type"][0] == "yes" and packets["must-miss"][0] == "no", packets
        for name in ("external-undeclared", "external-short-context", "external-wrong-sort", "external-shadowed"):
            assert packets[name][0] == "refused", (name, packets[name])
        assert packets["external-duplicate"] == ["refused", "invalid external declarations"], packets
        assert packets["publication-beta"][:1] == ["exhausted"] and len(packets["publication-beta"][2]) == 1, packets
        assert packets["publication-cut"] == ["pending", 0, [], []], packets
        if comparison:
            assert all(packets[name][0] == "ended" and len(packets[name][2]) == 1 for name in HEADS), packets
            assert packets["head-cut"] == ["pending", 0, [], []], packets
            for name, _, _, revision, _, limit in comparisons:
                if name == "lazy-duplicate":
                    assert packets[name] == ["refused", "invalid comparison subject or prepared snapshot"], packets[name]
                    continue
                owner, stamp, report = packets[name]
                assert (owner, stamp) == (7, revision), packets[name]
                if limit == 0:
                    assert report == ["pending", 0, [], []], report
                elif name == "lazy-missing":
                    assert report[0] == "pending" and report[2:] == [[], []], report
                else:
                    assert report[0] == "ready" and len(report[2]) == 1, report
                    value = report[2][0][0]
                    tag = {handle: label for handle, label, _ in report[3]}[value] if type(value) is int else value
                    expected_tag = {"lazy-equal": "PcLazyEqual", "lazy-share": "PcLazyMeet",
                                    "lazy-folded": "PcLazyFolded"}.get(name, "PcLazyResumed")
                    assert tag == expected_tag, (name, report)
            for name, _, _, revision, _, _, expected_bit in verdicts:
                owner, stamp, report = packets[name]
                assert (owner, stamp) == (7, revision), (name, packets[name])
                if expected_bit == "pending":
                    assert report[0] == "pending" and report[2:] == [[], []], (name, report)
                else:
                    assert report[0] == "ready" and len(report[2]) == 1, (name, report)
                    assert report[2][0][0] == expected_bit.capitalize(), (name, report)
            for name in ("complete-eta-priority-left", "complete-eta-priority-right", "complete-eta-publication"):
                tags = [tag for _,tag,_ in packets[name][2][3]]
                assert tags.count("PcCmpEta") == 1 and "PcDefinitionUse" not in tags, (name, tags)
            assert "PcCmpRetry" in [tag for _,tag,_ in packets["complete-retry"][2][3]]
        assert previous is None or packets == previous, packets
        previous = packets
        print(f"Megalodon on {dialect}: {len(calls) + len(comparisons) + len(verdicts)} observations passed")
    (work / "WeakHead.json").write_text(json.dumps(previous) + "\n", encoding="utf-8")
    if comparison:
        write_comparison_replay(work)


if __name__ == "__main__":
    args = sys.argv[1:]
    comparison = bool(args and args[-1] == "--comparison")
    if comparison:
        args.pop()
    main(*(Path(arg).resolve() for arg in args), comparison=comparison)
