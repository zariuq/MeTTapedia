# The derived Megalodon comparison with binding built into the step: same machine rules, one firing per beta, no clause rules.
# Reads derived.tcalc (the comparison as clause rules) beside this file and writes native.tcalc there:  python3 port.py
import re
from pathlib import Path
H = Path(__file__).parent
text = (H / "derived.tcalc").read_text()
rules, rows = {}, []
for line in text.splitlines():
    m = re.match(r"\(rule (\S+) ", line)
    if m: rules[m.group(1)] = line
    elif line.startswith("(plain"): rows.append(line)
drop = re.compile(r"^(instantiate|lift|liftList|instantiateList|add|atMost)(\.|List|$)|^lift/Tm$|^Beta/ask$|^TypeBeta/ask$|^end/Tm/bound$")
keep = {n: r for n, r in rules.items() if not drop.match(n)}
B = lambda v: f"(lam (@apply {v} ^0))"
at = lambda v, x: f"(@apply {v} {x})"
new = {}
new["Beta"] = f'''(rule Beta (read (at $v0 (ap "CekReduce_Tm" (cell (ap "App" (cell (ap "Lam" (cell $v1 (cell {B("$v2")} nil))) (cell $v3 nil))) (cell $v4 nil))))) (make (at $v0 (ap "CekEval_Tm" (cell {at("$v2","$v3")} (cell $v4 nil))))))'''
new["TypeBeta"] = f'''(rule TypeBeta (read (at $v0 (ap "CekReduce_Tm" (cell (ap "TypeApp" (cell (ap "TypeLam" (cell {B("$v1")} nil)) (cell $v2 nil))) (cell $v3 nil))))) (make (at $v0 (ap "CekEval_Tm" (cell {at("$v1","$v2")} (cell $v3 nil))))))'''
for c in ("Lam", "TypeLam", "All", "TypeAll"):
    new[f"{c}/cekVal"] = f'(rule {c}/cekVal (read (at $v0 (ap "CekEval_Tm" (cell (ap "{c}" $v1) (cell $v3 nil))))) (make (at $v0 (ap "CekApply_Tm" (cell (ap "{c}" $v1) (cell $v3 nil))))))'
e2 = "(fv (new $v4 $v5))"
for c in ("Lam", "All"):
    new[f"value/{c}"] = (f'(rule value/{c} (read (meet $v0 $v1 $v2 (done (ap "{c}" (cell $v3 (cell {B("$v4")} nil)))) (done (ap "{c}" (cell $v3 (cell {B("$v5")} nil)))))) '
                         f'(make (pairs $v0 $v1 $v2 (cell (pair "Tm" {at("$v4", e2)} {at("$v5", e2)}) nil))))')
    new[f"value/{c}/differ/0"] = (f'(rule value/{c}/differ/0 (read (meet $v0 $v1 $v2 (done (ap "{c}" (cell $v3 $v4))) (done (ap "{c}" (cell $v5 $v6))))) (check (/= $v3 $v5)) (make (compared $v0 $v1 $v2 no)))')
for c in ("TypeLam", "TypeAll"):
    new[f"value/{c}"] = (f'(rule value/{c} (read (meet $v0 $v1 $v2 (done (ap "{c}" (cell {B("$v4")} nil))) (done (ap "{c}" (cell {B("$v5")} nil))))) '
                         f'(make (pairs $v0 $v1 $v2 (cell (pair "Tm" {at("$v4", e2)} {at("$v5", e2)}) nil))))')
eta = "(fv (new $v4 $v7))"
new["Eta/whole/right"] = '(rule Eta/whole/right (read (meet $v0 $v1 $v2 (done (ap "Lam" $v3)) (stuck $v5 $v6))) (make (whole $v5 $v6 $v5 $v6)))'
new["Eta/whole/left"] = '(rule Eta/whole/left (read (meet $v0 $v1 $v2 (stuck $v5 $v6) (done (ap "Lam" $v3)))) (make (whole $v5 $v6 $v5 $v6)))'
new["TypeEta/whole/right"] = '(rule TypeEta/whole/right (read (meet $v0 $v1 $v2 (done (ap "TypeLam" $v3)) (stuck $v5 $v6))) (make (whole $v5 $v6 $v5 $v6)))'
new["TypeEta/whole/left"] = '(rule TypeEta/whole/left (read (meet $v0 $v1 $v2 (stuck $v5 $v6) (done (ap "TypeLam" $v3)))) (make (whole $v5 $v6 $v5 $v6)))'
whole = '(read (whole $v5 $v6 $v7 (ap "CekHalt_Tm" nil)))'
lam = lambda: f'(done (ap "Lam" (cell $v3 (cell {B("$v4")} nil))))'
tlam = lambda: f'(done (ap "TypeLam" (cell {B("$v4")} nil)))'
body, app = at("$v4", eta), f'(ap "App" (cell $v7 (cell {eta} nil)))'
tapp = f'(ap "TypeApp" (cell $v7 (cell {eta} nil)))'
new["Eta/right"] = f'(rule Eta/right (read (meet $v0 $v1 $v2 {lam()} (stuck $v5 $v6))) {whole} (make (pairs $v0 $v1 $v2 (cell (pair "Tm" {body} {app}) nil))))'
new["Eta/left"] = f'(rule Eta/left (read (meet $v0 $v1 $v2 (stuck $v5 $v6) {lam()})) {whole} (make (pairs $v0 $v1 $v2 (cell (pair "Tm" {app} {body}) nil))))'
new["TypeEta/right"] = f'(rule TypeEta/right (read (meet $v0 $v1 $v2 {tlam()} (stuck $v5 $v6))) {whole} (make (pairs $v0 $v1 $v2 (cell (pair "Tm" {body} {tapp}) nil))))'
new["TypeEta/left"] = f'(rule TypeEta/left (read (meet $v0 $v1 $v2 (stuck $v5 $v6) {tlam()})) {whole} (make (pairs $v0 $v1 $v2 (cell (pair "Tm" {tapp} {body}) nil))))'
for n in new: assert n in keep, n
keep.update(new)
left = [n for n, r in keep.items() if "(lam none" in r or "(bv " in r or "demand" in r or "answer" in r]
assert not left, left
(H / "native.tcalc").write_text("(store set)\n(native-binder lam)\n" + "\n".join([*keep.values(), *rows]) + "\n")
print(len(rules), "rules with substitution as clauses;", len(keep), "with binding built in")
