"""Dynamic behavioural types test suite for Relay (`dynamic-behaviour`).

Exercises (with `cyclic-producer` strictly absent on replay):
  1. Namespace hygiene, `&self` untouched, alias identity (`import-as!`).
  2. Live 23-rule `blockedGateMachine` (`flip-easy-111.fixed.txt`, pure BTree rules,
     NO hardcoded table) through a single persistent `ModelHandle`:
       none (5) -> three (8) -> plus (11) -> three (8) -> none (5)
     with exact separating formula `mu X. (plus v <>go X)` on `(hitStart, missStart)`,
     differential equality against direct concrete rule evaluation at every stage,
     and cached proof reuse vs transitive invalidation.
  3. Honest depth-bound refusal on `countdownSystem` when depth exceeds bound,
     plus eventual-deadlock evaluation on bounded countdown runs.
  4. Persistent `FiniteLTS` handle dynamic revisions:
     - Unrelated observer addition (proof reused);
     - Same-size predicate replacement / shadowing breaking an absence/universal proof
       with transitive invalidation of downstream dependent proofs;
     - Action edit preserving quotient (reused) vs action edit breaking bounded morphism
       (fair 3-state branch -> unfair 3-state branch: universal Buchi invalidated,
       existential Buchi preserved);
     - Budget-only resume filling a typed hole in a `PartialGraph` without rebuilding
       the quotient;
     - Lossy quotient refusal (`drop-source`): attempting to split a merged class
       without the source returns `(Refused LossyQuotientCannotSplitSourceAbsent ...)`;
     - Higher-order `(pred fn)` descent success vs splitting refusal returning the exact
       distinguishing representative pair;
     - Consumer making a different decision after revision, and refusal preventing an
       unsafe action.
  5. The present source: a function that an observer calls is edited, so the observer means
     something else although nothing in the handle changed.
  6. Nothing missing counts as false: labels without observers, observers without a Boolean
     answer, unknown actions, open questions, unbound rule variables, graphs with variables.
  7. Names are data: labels, states, rule variables and function symbols that are also names
     of functions of the client.
  8. Forged state: a handle whose tables were changed by hand, and entries written by hand.
Checks named `control ...` have to pass on every version of the modules.

Run with:
  python3 -O -I -B test_dynamic_behaviour.py --cetta PATH_TO_CETTA [--receipt OUT.txt]
"""
import argparse
import ast
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REC_RUNS = HERE.parent / "recognition" / "runs"
FAILS = []
LOG = []


def expect(name, ok, detail=""):
    line = ("ok   " if ok else "FAIL ") + name + ("" if ok else f" :: {detail[:350]}")
    print(line)
    LOG.append(line)
    if not ok:
        FAILS.append((name, detail))


def run_relay_snippet(cetta, body, timeout=120):
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
        tf.write(body)
        tmp = Path(tf.name)
    try:
        p = subprocess.run(
            [str(cetta), "--quiet", "--lang", "relay", str(tmp)],
            cwd=HERE,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        if p.returncode != 0 or "[(Error " in p.stdout:
            raise RuntimeError(f"rc={p.returncode} stderr={p.stderr[-400:]} stdout={p.stdout[-400:]}")
        return p.stdout
    finally:
        tmp.unlink(missing_ok=True)


def parse_btree_pat(text):
    def conv(node):
        if isinstance(node, ast.Name):
            if node.id == "l":
                return "PLeaf"
            if re.fullmatch(r"X[0-9]+", node.id):
                return f"(PVar {node.id})"
            raise ValueError(node.id)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "p":
            return f"(PPair {conv(node.args[0])} {conv(node.args[1])})"
        raise ValueError(text)
    return conv(ast.parse(text, mode="eval").body)


def parse_pure_btree_rules(path):
    """Extract all pure `step(BTreePat) = BTreePat` transition rules from a saturation file."""
    txt = path.read_text()
    if "% SZS output start Saturation.\n" in txt:
        txt = txt.split("% SZS output start Saturation.\n", 1)[1].split("% SZS output end Saturation.", 1)[0]
    out = []
    for block in re.findall(r"cnf\([^.]+\)\.", txt, re.S):
        flat = " ".join(block.split())
        if "step(" not in flat or "=" not in flat or "!=" in flat or "|" in flat:
            continue
        m_eq = re.match(r"cnf\([^,]+,[^,]+,\s*(.*)\)\.$", flat)
        if not m_eq:
            continue
        eq = m_eq.group(1).strip()
        while eq.startswith("(") and eq.endswith(")"):
            d = 0
            ok = True
            for i, ch in enumerate(eq):
                if ch == "(":
                    d += 1
                elif ch == ")":
                    d -= 1
                    if d == 0 and i != len(eq) - 1:
                        ok = False
                        break
            if ok:
                eq = eq[1:-1].strip()
            else:
                break
        if "=" not in eq:
            continue
        lhs, rhs = [s.strip() for s in eq.split("=", 1)]
        if lhs.startswith("step(") and lhs.endswith(")"):
            inner, target = lhs[5:-1].strip(), rhs
        elif rhs.startswith("step(") and rhs.endswith(")"):
            inner, target = rhs[5:-1].strip(), lhs
        else:
            continue
        try:
            pl = parse_btree_pat(inner)
            pr = parse_btree_pat(target)
            out.append(f"(BRule {pl} {pr})")
        except ValueError:
            continue
    return out


def btree_str(spec):
    if spec == "l":
        return "Leaf"
    return f"(Pair {btree_str(spec[0])} {btree_str(spec[1])})"


def bnum_spec(n):
    cur = "l"
    for _ in range(n):
        cur = ("l", cur)
    return cur


def answers(cetta, body, timeout=60, memory_mb=3000):
    """The answer of each query !(TAG ...). A program that fails gives what it printed before,
    and the reason: this never raises."""
    import resource

    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
        tf.write(body)
        tmp = Path(tf.name)
    try:
        p = subprocess.run(
            [str(cetta), "--quiet", "--lang", "relay", str(tmp)], cwd=HERE, capture_output=True,
            text=True, timeout=timeout,
            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (memory_mb << 20, memory_mb << 20)))
        out, note = p.stdout, "" if p.returncode == 0 else f"rc={p.returncode} {p.stderr[-300:]}"
    except subprocess.TimeoutExpired:
        out, note = "", f"no answer within {timeout} s"
    finally:
        tmp.unlink(missing_ok=True)
    found = {}
    for line in out.splitlines():
        m = re.fullmatch(r"\[\((\S+) (.*)\)\]", line.strip())
        if m:
            found[m.group(1)] = m.group(2)
    return found, note


def check_table(cetta, group, body, table, **limits):
    got, note = answers(cetta, body, **limits)
    for tag, title, want in table:
        value = got.get(tag, "no answer")
        expect(f"{group}: {title}", value == want, f"wanted {want} got {value} {note}")


def tuples_with_data_heads(path):
    """Places where a module writes ($x ...) or ((car-atom ...) ...) in a term that is evaluated.
    If the first part is the name of a function of the client, that is a call."""
    tokens = re.findall(r'"(?:\\\\.|[^"\\\\])*"|;[^\n]*|[()]|[^\s();]+', path.read_text())
    stack, forms = [], []
    for tok in tokens:
        if tok.startswith(";"):
            continue
        if tok == "(":
            stack.append([])
        elif tok == ")":
            done = stack.pop()
            (stack[-1] if stack else forms).append(done)
        else:
            (stack[-1] if stack else forms).append(tok)
    found = []

    def walk(t):
        if not isinstance(t, list) or not t:
            return
        head = t[0]
        if head == "let" and len(t) == 4:
            parts = t[2:]
        elif head == "let*" and len(t) == 3:
            parts = [b[1] for b in t[1]] + [t[2]]
        elif head == "case" and len(t) == 3:
            parts = [t[1]] + [branch[1] for branch in t[2]]
        elif head == "foldl-atom" and len(t) == 6:
            parts = [t[1], t[2], t[5]]
        elif head == "fn":
            parts = t[-1:]
        elif head == "quote":
            parts = []
        else:
            if (isinstance(head, str) and head.startswith("$")) or (
                    isinstance(head, list) and head and head[0] in ("car-atom", "index-atom")):
                found.append(t)
            parts = t
        for part in parts:
            walk(part)

    for form in forms:
        if isinstance(form, list) and form and form[0] == "=":
            walk(form[2])
    return found


def test_present_source(cetta):
    common = """
!(import! &self dynamic-behaviour)
!(import! &self cyclic-consumer)
(= (t1) (Pair Leaf Leaf))
(= (r1) (BRule (PPair PLeaf PLeaf) PLeaf))
(= (good $t) (== $t Leaf))
(= (other $t) False)
(= (env) ((ok (fn t (good t))) (aside (fn t (other t)))))
(= (phi) (quote (dia go (obs ok))))
(= (w1) (((False False) (True False)) ))
(= (graph $q $r)
   (ProofGraph MaxEven (Pos $q 0 True) ((Pos $q 0 True) (Pos $r 1 True))
     (((Pos $q 0 True) (Pos $r 1 True)) ((Pos $r 1 True) (Pos $r 1 True))) () ()))
(= (handle) (case (dynamic-behaviour:make-rules-handle ((r1)) ((t1)) 3 (env) (ok aside)) (((OkHandle $h $n) $h))))
(= (first $x) (if (== (get-metatype $x) Expression) (car-atom $x) $x))
(= (certified $h $k)
   (case (dynamic-behaviour:certify-query $h $k (phi) (t1)
           (graph (dynamic-behaviour:project $h (t1)) (dynamic-behaviour:project $h Leaf)) ())
     (((QueryResult $v $h1) $h1) ($bad $bad))))
(= (decide $h $k) (case (dynamic-behaviour:decide-action $h $k (fn v (first v)))
   (((ConsumerAction $v $a) $a) ((ConsumerAction $v $a $q $b) $a))))
!(bind! &h (certified (handle) k))
"""
    edit_other = """
!(remove-atom &self (= (other $t) False))
!(add-atom &self (= (other $t) True))
"""
    edit_good = """
!(remove-atom &self (= (good $t) (== $t Leaf)))
!(add-atom &self (= (good $t) False))
"""
    check_table(cetta, "present", common + f"""
!(before (decide &h k))
{edit_other}
!(unrelated (decide &h k))
{edit_good}
!(act (decide &h k))
!(evaluate (first (dynamic-behaviour:eval-on-handle &h (phi) (t1))))
!(anew (first (certified &h k2)))
!(cold (dynamic-behaviour:differential-check (handle) (phi) (t1)))
""", [
        ("before", "control: a decision on fresh evidence", "VerifiedSuccess"),
        ("unrelated", "control: it stands when a function changes that the question does not use", "VerifiedSuccess"),
        ("act", "no decision to act after an edit of a function that the observer calls", "Refused"),
        ("evaluate", "control: nor an evaluation on classes that were found before the edit", "Refused"),
        ("anew", "nor a new certificate on these classes", "Refused"),
        ("cold", "control: a cold evaluation says that it is false now", "(DiffMatch False ((False True) (False True)))"),
    ])
    check_table(cetta, "present", common + f"""
!(bind! &d (dynamic-behaviour:drop-source &h))
!(kept (decide &d k))
{edit_good}
!(asked-again (decide &d k))
""", [
        ("kept", "control: without the source the answer for the source as it was last read stands", "VerifiedSuccess"),
        ("asked-again", "but the observers are asked again on the states that were kept", "Refused"),
    ])
    check_table(cetta, "present", common + f"""
(= (states) (case (dynamic-behaviour:make-lts-handle (LTS (s0 s1) (go) ((Edge s0 go s1))) ((ok (fn s (goal s)))) (ok))
   (((OkHandle $h $n) $h))))
(= (goal $s) (== $s s1))
!(bind! &l (states))
!(finite (dynamic-behaviour:differential-check &l (phi) s0))
!(remove-atom &self (= (goal $s) (== $s s1)))
!(add-atom &self (= (goal $s) False))
!(finite-old-table (first (dynamic-behaviour:eval-on-handle &l (phi) s0)))
!(finite-anew (dynamic-behaviour:differential-check (states) (phi) s0))
""", [
        ("finite", "control: the same for a finite system", "(DiffMatch True (QClass 0))"),
        ("finite-old-table", "a table of classes gives no answer after such an edit", "Refused"),
        ("finite-anew", "control: a new table gives the answer of now", "(DiffMatch False (QClass 0))"),
    ])
    check_table(cetta, "present", common + """
!(held (dynamic-behaviour:drop-source (case (dynamic-behaviour:make-rules-handle ((r1)) ((t1)) 3 () ()) (((OkHandle $h $n) $h)))))
""", [("held", "a handle that dropped its rules holds no function that captured them",
       "(ModelHandle RuleSys (SourceDropped ((Pair Leaf Leaf))) () () (LTS ((()) (() ())) (go) ((Edge (() ()) go (())))) ()"
       " (((() ()) ((Pair Leaf Leaf))) ((()) (Leaf))) ())")])


def test_missing_is_not_false(cetta):
    check_table(cetta, "missing", """
!(import! &self dynamic-behaviour)
(= (r1) (BRule (PPair PLeaf PLeaf) PLeaf))
(= (asked $rules $bound $env $labels $phi)
   (case (dynamic-behaviour:make-rules-handle $rules (Leaf (Pair Leaf Leaf)) $bound $env $labels)
     (((OkHandle $h $n) (dynamic-behaviour:eval-on-handle $h $phi (Pair Leaf Leaf))) ($bad $bad))))
!(seen (asked ((r1)) 3 ((alarm (fn t False))) (alarm) (quote (neg (obs alarm)))))
!(no-observer (asked ((r1)) 3 () (alarm) (quote (neg (obs alarm)))))
!(no-boolean (asked ((r1)) 3 ((alarm (fn t (undefined t)))) (alarm) (quote (neg (obs alarm)))))
!(pred-no-boolean (asked ((r1)) 3 () () (cons-atom neg (cons-atom (cons-atom pred (cons-atom (fn t maybe) ())) ()))))
(= (torn) True)
(= (torn) False)
!(own-patterns (asked ((r1)) 3 ((pair (fn t (case t (((Pair $a $b) True) ($other False)))))) (pair) (quote (obs pair))))
!(two-answers (asked ((r1)) 3 ((alarm (fn t (torn)))) (alarm) (quote (neg (obs alarm)))))
!(no-answer (asked ((r1)) 3 ((alarm (fn t (case t (((Pair $a $b) False)))))) (alarm) (quote (neg (obs alarm)))))
!(pred-own-patterns (asked ((r1)) 3 () () (cons-atom pred (cons-atom (fn t (case t (((Pair $a $b) True) ($other False)))) ()))))
!(pred-two-answers (asked ((r1)) 3 () () (cons-atom pred (cons-atom (fn t (torn)) ()))))
!(known (asked ((r1)) 3 () () (quote (box go ff))))
!(unknown (asked ((r1)) 3 () () (quote (box og ff))))
!(open (car-atom (asked ((r1)) 3 () () (quote (box $a ff)))))
!(unbound (asked ((BRule (PPair PLeaf PLeaf) (PVar y))) 3 () () (quote (dia go (box go ff)))))
!(bad-rule (asked ((Rule a b)) 3 () () (quote tt)))
!(open-rule (asked ((BRule (PPair PLeaf PLeaf) $where)) 3 () () (quote tt)))
!(bound (asked ((r1)) many () () (quote tt)))
""", [
        ("seen", "control: an absence that was observed", "(EvalAnswer True ((False) (False)))"),
        ("no-observer", "a label without an observer shows no absence", "(Refused NoObserverForLabel alarm)"),
        ("no-boolean", "nor does an observer without a Boolean answer",
         "(Refused ObserverGaveNoBoolean alarm Leaf (undefined Leaf))"),
        ("pred-no-boolean", "nor a predicate without a Boolean answer", "(Refused PredicateGaveNoBoolean Leaf maybe)"),
        ("own-patterns", "control: an observer may use pattern variables of its own", "(EvalAnswer True ((True) (False)))"),
        ("two-answers", "an observer with two answers is refused, not followed both ways",
         "(Refused ObserverGaveNoBoolean alarm Leaf (Answers 2))"),
        ("no-answer", "an observer without an answer is refused, and does not make the question vanish",
         "(Refused ObserverGaveNoBoolean alarm Leaf (Answers 0))"),
        ("pred-own-patterns", "control: so may a predicate", "(EvalAnswer True (() ()))"),
        ("pred-two-answers", "a predicate with two answers is refused", "(Refused PredicateGaveNoBoolean Leaf (Answers 2))"),
        ("known", "control: a known action with a successor", "(EvalAnswer False (() ()))"),
        ("unknown", "an unknown action is not an action without successors", "(Refused UnknownAction og)"),
        ("open", "a question with a variable for the action is no question", "Refused"),
        ("unbound", "a variable that only the right side of a rule has is no Leaf",
         "(Refused MalformedRule UnboundVariable (BRule (PPair PLeaf PLeaf) (PVar y)))"),
        ("bad-rule", "what is no rule is refused, not passed over in silence", "(Refused MalformedRule ExpectedBRule (Rule a b))"),
        ("open-rule", "a rule with a variable of Relay is refused", "(Refused SourceNotClosed)"),
        ("bound", "a bound that is no number is refused", "(Refused BoundIsNoNatural many)"),
    ])
    # A variable in a graph used to suspend the whole computation, so each runs by itself.
    active = "((Pos (() ()) 0 True) (Pos (()) 1 True))"
    moves = "(((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True)))"
    root = "(Pos (() ()) 0 True)"
    for title, graph, want in [
        ("control: a well-formed graph is accepted", f"(ProofGraph MaxEven {root} {active} {moves} () ())",
         "(VerifiedSuccess StrategyChecked (Pos (() ()) 0 True) 2)"),
        ("control: a graph with a word for its positions is refused", f"(ProofGraph MaxEven {root} positions {moves} () ())",
         "(Refused RootNotActive (Pos (() ()) 0 True))"),
        ("a graph with a variable for its positions is refused", f"(ProofGraph MaxEven {root} $a {moves} () ())", "(Refused EvidenceNotClosed)"),
        ("a graph with a variable for its moves is refused", f"(ProofGraph MaxEven {root} {active} $c () ())", "(Refused EvidenceNotClosed)"),
        ("a graph with a variable for its links is refused", f"(ProofGraph MaxEven {root} {active} {moves} $b ())", "(Refused EvidenceNotClosed)"),
        ("a graph with a variable for its holes is refused", f"(ProofGraph MaxEven {root} {active} {moves} () $h)", "(Refused EvidenceNotClosed)"),
    ]:
        check_table(cetta, "malformed", f"""
!(import! &self dynamic-behaviour)
!(verdict (case (dynamic-behaviour:make-rules-handle ((BRule (PPair PLeaf PLeaf) PLeaf)) ((Pair Leaf Leaf)) 3 () ())
   (((OkHandle $handle $n)
      (case (dynamic-behaviour:certify-query $handle k (quote (dia go tt)) (Pair Leaf Leaf) {graph} ())
        (((QueryResult $v $h1) $v) ($bad $bad)))))))
""", [("verdict", title, want)])


def test_names_are_data(cetta):
    for name in ("dynamic_behaviour", "cyclic_transfer", "revisable_memory"):
        # counts and whole records at the head of a tuple are no names of functions
        harmless = {"$old-n", "$n0", "$query", "$broken"}
        found = [t for t in tuples_with_data_heads(HERE / f"{name}.metta") if str(t[0]) not in harmless]
        expect(f"names: {name} builds no tuple with a name from outside at its head", not found, f"{len(found)}: {found[:3]}")
    lists = """
!(import! &self dynamic-behaviour)
!(import! &self cyclic-transfer)
!(import! &self cyclic-horn)
(= (one $x) (cons-atom $x ()))
(= (two $x $y) (cons-atom $x (cons-atom $y ())))
"""
    label = """
(= (env) (one (two good (fn t (is-leaf t)))))
(= (is-leaf $t) (== $t Leaf))
!(is (case (dynamic-behaviour:make-rules-handle ((BRule (PPair PLeaf PLeaf) PLeaf)) (Leaf) 3 (env) (one good))
   (((OkHandle $h $n) (dynamic-behaviour:differential-check $h (quote (obs good)) Leaf)) ($bad $bad))))
"""
    state = """
!(is (case (dynamic-behaviour:make-lts-handle (quote (LTS (s0 s1) (go) ((Edge s0 go s1)))) (one (two ok (fn s (== s s1)))) (one ok))
   (((OkHandle $h $n) (dynamic-behaviour:differential-check $h (quote (dia go (obs ok))) s0)) ($bad $bad))))
"""
    variable = """
!(is (cyclic-transfer:bstep ((BRule (PPair PLeaf (PVar x)) (PPair (PVar x) PLeaf))) (Pair Leaf (Pair Leaf Leaf))))
"""
    symbol = """
!(is (cyclic-horn:verify-closed (quote (DTA (0) ((z 0)) (((s (0)) 0)) (((p (0)) True))))
    (quote ((Clause (Atom p ((Const z))) ()) (Clause (Atom p ((App s ((Var x))))) ((Atom p ((Var x)))))))))
"""
    split = """
!(is (cyclic-transfer:verify-program-cover () (one s) () (quote ((ActiveFailsBranch ((s False)) (DTA (0) ((z 0)) () (((s ()) False) ((q ()) False))))
     (ActiveFailsBranch ((s True)) (DTA (0) ((z 0)) () (((s ()) True) ((q ()) False)))))) (quote (Atom q ()))))
"""
    for what, body, functions, want in [
        ("label", label, "(= (good $t) Launched)", "(DiffMatch True ((True)))"),
        ("state", state, "(= (s0) Launched)\n(= (s1 $x) Launched)", "(DiffMatch True (QClass 0))"),
        ("rule variable", variable, "(= (x $t) Launched)", "(Stepped (Pair (Pair Leaf Leaf) Leaf))"),
        ("function symbol", symbol, "(= (s $n) (+ $n 1))", "(VerifiedSuccess ClosedUnder 1 2)"),
        ("split atom", split, "(= (s $n) (+ $n 1))", None),
    ]:
        plain, note = answers(cetta, lists + body, timeout=20, memory_mb=1500)
        if want is None:                        # the tag of this verdict was corrected, its kind was not
            expect(f"names: control: a {what} that is nothing else", plain.get("is", note).startswith("(CheckedCountermodel "), f"{plain} {note}")
            want = plain.get("is")
        else:
            expect(f"names: control: a {what} that is nothing else", plain.get("is") == want, f"{plain} {note}")
        both, note = answers(cetta, lists + functions + body, timeout=20, memory_mb=1500)
        expect(f"names: a {what} that is also a function of the client", want is not None and both.get("is") == want, f"{both} {note}")


def test_forged_state(cetta):
    check_table(cetta, "forged", """
!(import! &self dynamic-behaviour)
!(import! &self cyclic-consumer)
(= (t1) (Pair Leaf Leaf))
(= (phi) (quote (dia go tt)))
(= (rules) ((BRule (PPair PLeaf PLeaf) PLeaf)))
(= (path) (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True) (Pos (()) 1 True))
     (((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True))) () ()))
(= (loop) (ProofGraph MaxEven (Pos (()) 0 True)
     ((Pos (()) 0 True) (Pos (()) 1 True))
     (((Pos (()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True))) () ()))
(= (handle $rules) (case (dynamic-behaviour:make-rules-handle $rules ((t1) Leaf) 3 () ()) (((OkHandle $h $n) $h))))
(= (eval $h $t) (car-atom (dynamic-behaviour:eval-on-handle $h (phi) $t)))
(= (settled $h $k $t) (car-atom (dynamic-behaviour:settle $h $k (phi) $t)))
; the true tables, then the tables of one system with the rules of another
!(true-tables (dynamic-behaviour:eval-on-handle (handle (rules)) (phi) (t1)))
!(foreign-tables (case ((handle (rules)) (handle ()))
   ((((ModelHandle $k $s $e $l $q $o $r $c) (ModelHandle $k1 $s1 $e1 $l1 $q1 $o1 $r1 $c1))
      (eval (ModelHandle $k $s1 $e $l $q $o $r $c) (t1))))))
; a loop drawn into the quotient by hand
!(drawn-edge (case (handle (rules))
   (((ModelHandle $k $s $e $l (LTS $qs $as $es) $o $r $c)
      (eval (ModelHandle $k $s $e $l (LTS $qs $as (cons-atom (Edge (()) go (())) $es)) $o $r $c) Leaf)))))
; a state moved to another class by hand
!(moved-state (case (handle (rules))
   (((ModelHandle $k $s $e $l $q $o $r $c)
      (eval (ModelHandle $k $s $e $l $q $o (((() ()) ((t1) Leaf)) ((()) ())) $c) Leaf)))))
; entries written by hand: with an invented model, with a gap in it, and without a class for the start
(= (with $entry) (dynamic-behaviour:with-cache (handle (rules)) (cons-atom $entry ())))
!(own-entry (settled (with (CachedProof k (phi) (t1)
   (Model (LTS ((() ()) (())) (go) ((Edge (() ()) go (())))) () (((t1) (() ())) (Leaf (())))) (path) ())) k (t1)))
!(invented (settled (with (CachedProof k (phi) Leaf
   (Model (LTS ((())) (go) ((Edge (()) go (())))) () ((Leaf (())))) (loop) ())) k Leaf))
!(with-a-gap (settled (with (CachedProof k (phi) (t1)
   (Model (LTS ((() ()) (())) (go) ((Edge (() ()) go (())))) () (((t1) (() ())))) (path) ())) k (t1)))
!(without-actions (settled (with (CachedProof k (quote (box go ff)) (t1)
   (Model (LTS ((() ())) () ()) () (((t1) (() ())))) (path) ())) k (t1)))
""", [
        ("true-tables", "control: a handle with its own tables answers", "(EvalAnswer True (() ()))"),
        ("foreign-tables", "tables of another rule system give no answer", "Refused"),
        ("drawn-edge", "nor does an edge drawn into the quotient by hand", "Refused"),
        ("moved-state", "nor a state that was moved to another class by hand", "Refused"),
        ("own-entry", "an entry is worth what its evidence shows, whoever wrote it", "Settled"),
        ("invented", "an invented model shows nothing", "Unsettled"),
        ("with-a-gap", "nor does a model that leaves out a state", "Unsettled"),
        ("without-actions", "nor one that leaves out the actions", "Unsettled"),
    ])
    # Support that branches and joins again: 2^18 ways through 18 levels, each entry checked once.
    levels = 18
    steps = "\n".join(
        f"!(bind! &h{2 * i + j + 1} (put &h{2 * i + j} {'ab'[j]}{i} ({f'a{i - 1} b{i - 1}' if i else ''})))"
        for i in range(levels) for j in range(2))
    check_table(cetta, "support", f"""
!(import! &self dynamic-behaviour)
(= (start) (Pair Leaf Leaf))
(= (path) (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True) (Pos (()) 1 True))
     (((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True))) () ()))
(= (put $h $k $needs) (case (dynamic-behaviour:certify-query $h $k (quote (dia go tt)) (start) (path) $needs) (((QueryResult $v $h1) $h1))))
!(bind! &h0 (case (dynamic-behaviour:make-rules-handle ((BRule (PPair PLeaf PLeaf) PLeaf)) ((start)) 3 () ()) (((OkHandle $h $n) $h))))
{steps}
!(whole (car-atom (cdr-atom (dynamic-behaviour:decide-action &h{2 * levels} a{levels - 1} (fn v Seen)))))
!(cut (car-atom (cdr-atom (dynamic-behaviour:decide-action
   (dynamic-behaviour:with-cache &h{2 * levels} (dynamic-behaviour:remove-cached b0 (dynamic-behaviour:cached-proofs &h{2 * levels})))
   a{levels - 1} (fn v Seen)))))
""", [
        ("whole", "control: a decision that rests on 35 others", "(VerifiedSuccess StrategyChecked (Pos (() ()) 0 True) 2)"),
        ("cut", "without one of them, 17 levels below, there is none", "RefusedMissingDependency"),
    ], timeout=30)


def test_hygiene_and_alias(cetta):
    # 1. Verify no producer import in dynamic_behaviour.metta (non-comment code)
    src = (HERE / "dynamic_behaviour.metta").read_text()
    code_only = "\n".join(ln.split(";")[0] for ln in src.splitlines())
    expect("hygiene_no_producer_import", "cyclic-producer" not in code_only, "found cyclic-producer")
    # Every top-level (= (NAME ...) ...) must start with dynamic-behaviour:
    bad_defs = [
        m.group(1)
        for m in re.finditer(r"^\(=\s*\(([^\s\)]+)", src, re.M)
        if not m.group(1).startswith("dynamic-behaviour:")
    ]
    expect("hygiene_prefix_all_defs", len(bad_defs) == 0, f"bad defs: {bad_defs}")
    # 2. Alias import works identically and leaves &self clean
    out = run_relay_snippet(
        cetta,
        """
!(import-as! &self dynamic-behaviour db)
(= (lts1) (LTS (s0 s1) (go) ((Edge s0 go s1))))
(= (obs1) ((ok (fn s (== s s1)))))
!(case (db:make-lts-handle (lts1) (obs1) (ok))
   (((OkHandle $h $n) (AliasOk $n (db:quotient-size $h)))
    ($other $other)))
!(== (db:eval-obs-env (obs1) ok s1) True)
""",
    )
    expect("hygiene_alias_identical", "[(AliasOk 2 2)]" in out and "[True]" in out, out)


def test_blocked_gate_5_8_11_dynamic(cetta):
    flip_easy = REC_RUNS / "raw" / "flip-easy-111.fixed.txt"
    rules = parse_pure_btree_rules(flip_easy)
    expect("blocked_gate_23_pure_rules_parsed", len(rules) == 23, f"got {len(rules)}")
    rules_metta = "(\n    " + "\n    ".join(rules) + "\n  )"

    # Construct exact m2Hit, m2Miss, hitStart, missStart, threeChainStart, resetQuery
    opening = (("l", "l"), ("l", ("l", "l")))
    b1 = bnum_spec(1)
    b8 = bnum_spec(8)

    def box1(g, w):
        return (("l", ("l", g)), w)

    def reset1(w):
        return (("l", "l"), w)

    # mL 0 = pN pZero' (pV 2) (pV 3) = p(l, p(p(l, l), p(X2, X3)))
    m2_hit = ("l", (("l", "l"), ("l", "l")))
    m2_miss = ("l", (("l", "l"), (("l", "l"), "l")))

    hit_start = box1(opening, m2_hit)
    miss_start = box1(opening, m2_miss)
    three_start = box1(opening, opening)
    reset_q = reset1(opening)
    b1_open = box1(b1, opening)

    # Generic finite-depth trace quotient discovery on the live 23 rules!
    # Persistent handle transitions: none (5) -> three (8) -> plus (11) -> three (8) -> none (5)
    body = f"""
!(import! &self dynamic-behaviour)
!(import! &self cyclic-mu)

(= (bg-rules) {rules_metta})
(= (opening) {btree_str(opening)})
(= (t-b8) {btree_str(b8)})
(= (t-b1-open) {btree_str(b1_open)})
(= (t-three-start) {btree_str(three_start)})
(= (t-reset-q) {btree_str(reset_q)})
(= (t-hit-start) {btree_str(hit_start)})
(= (t-miss-start) {btree_str(miss_start)})

(= (bg-seeds) ((t-hit-start) (t-miss-start) (t-three-start)))

(= (is-three $t)
   (or (== $t (t-b8)) (or (== $t (t-b1-open)) (== $t (t-three-start)))))
(= (is-plus $t)
   (or (is-three $t) (== $t (t-reset-q))))

(= (env-all)
   ((three (fn t (is-three t)))
    (plus  (fn t (is-plus t)))))

; Formula 1: depth-4 exact structure (uses NO observations — support = ())
(= (phi-d4) (quote (dia go (dia go (dia go (dia go (box go ff)))))))
; Formula 2: mu X. (three v <>go X) (support = (three))
(= (phi-reach-three) (quote (mu (fn x (or (obs three) (dia go x))))))
; Formula 3: mu X. (plus v <>go X) (support = (plus))
(= (phi-reach-plus) (quote (mu (fn x (or (obs plus) (dia go x))))))

; Build exact receiver-checked proof graphs (MaxEven, (Pos state addr True), choices = ((pos next) ...)):
(= (w-none-5) (() () () () ()))
(= (w-none-4) (() () () ()))
(= (w-none-3) (() () ()))
(= (w-none-2) (() ()))
(= (w-none-1) (()))

(= (pg-d4-none)
   (ProofGraph MaxEven
     (Pos (w-none-5) 0 True)
     ((Pos (w-none-5) 0 True) (Pos (w-none-4) 1 True) (Pos (w-none-3) 2 True)
      (Pos (w-none-2) 3 True) (Pos (w-none-1) 4 True))
     (((Pos (w-none-5) 0 True) (Pos (w-none-4) 1 True))
      ((Pos (w-none-4) 1 True) (Pos (w-none-3) 2 True))
      ((Pos (w-none-3) 2 True) (Pos (w-none-2) 3 True))
      ((Pos (w-none-2) 3 True) (Pos (w-none-1) 4 True)))
     () ()))

(= (w-plus-hit5) ((False) (False) (True) (False) (False)))
(= (w-plus-hit4) ((False) (True) (False) (False)))
(= (w-plus-hit3) ((True) (False) (False)))

; Compiled nodes of (mu (fn x (or (obs plus) (dia go x)))):
;   0: mu(1), 1: or(2, 3), 2: obs(plus), 3: dia(go, 4), 4: var(0)
(= (pg-reach-plus-hit)
   (ProofGraph MaxEven
     (Pos (w-plus-hit5) 0 True)
     ((Pos (w-plus-hit5) 0 True) (Pos (w-plus-hit5) 1 True) (Pos (w-plus-hit5) 3 True)
      (Pos (w-plus-hit4) 4 True) (Pos (w-plus-hit4) 0 True) (Pos (w-plus-hit4) 1 True) (Pos (w-plus-hit4) 3 True)
      (Pos (w-plus-hit3) 4 True) (Pos (w-plus-hit3) 0 True) (Pos (w-plus-hit3) 1 True) (Pos (w-plus-hit3) 2 True))
     (((Pos (w-plus-hit5) 0 True) (Pos (w-plus-hit5) 1 True))
      ((Pos (w-plus-hit5) 1 True) (Pos (w-plus-hit5) 3 True))
      ((Pos (w-plus-hit5) 3 True) (Pos (w-plus-hit4) 4 True))
      ((Pos (w-plus-hit4) 4 True) (Pos (w-plus-hit4) 0 True))
      ((Pos (w-plus-hit4) 0 True) (Pos (w-plus-hit4) 1 True))
      ((Pos (w-plus-hit4) 1 True) (Pos (w-plus-hit4) 3 True))
      ((Pos (w-plus-hit4) 3 True) (Pos (w-plus-hit3) 4 True))
      ((Pos (w-plus-hit3) 4 True) (Pos (w-plus-hit3) 0 True))
      ((Pos (w-plus-hit3) 0 True) (Pos (w-plus-hit3) 1 True))
      ((Pos (w-plus-hit3) 1 True) (Pos (w-plus-hit3) 2 True))
      ((Pos (w-plus-hit3) 2 True) (Pos (w-plus-hit3) 2 True)))
     () ()))

!(case (dynamic-behaviour:make-rules-handle (bg-rules) (bg-seeds) 4 (env-all) ())
   (((OkHandle $h0 $n0)
      (let* (
        ($diff0-hit (dynamic-behaviour:differential-check $h0 (phi-d4) (t-hit-start)))
        ($diff0-miss (dynamic-behaviour:differential-check $h0 (phi-d4) (t-miss-start)))
        ; Cache a verified proof for phi-d4 (support = ())
        ((QueryResult $v-d4 $h0c) (dynamic-behaviour:certify-query $h0 q-d4 (phi-d4) (t-hit-start) (pg-d4-none) ()))
        ; Step 1: Refine none (5) -> three (8)
        ((HandleUpdated $k1 $sz1 $reu1 $inv1 $sp1 $h1)
          (dynamic-behaviour:change-observer $h0c (env-all) (three)))
        ($proj1-hit (dynamic-behaviour:project $h1 (t-hit-start)))
        ($proj1-miss (dynamic-behaviour:project $h1 (t-miss-start)))
        ($merged-under-three (== $proj1-hit $proj1-miss))
        ($diff1-hit (dynamic-behaviour:differential-check $h1 (phi-reach-three) (t-hit-start)))
        ($diff1-three (dynamic-behaviour:differential-check $h1 (phi-reach-three) (t-three-start)))
        ; Unobserved label `plus` must be refused on 8-state handle!
        ($refuse-plus-on-8 (dynamic-behaviour:eval-on-handle $h1 (phi-reach-plus) (t-hit-start)))
        ; Step 2: Refine three (8) -> plus (11)
        ((HandleUpdated $k2 $sz2 $reu2 $inv2 $sp2 $h2)
          (dynamic-behaviour:change-observer $h1 (env-all) (plus)))
        ($proj2-hit (dynamic-behaviour:project $h2 (t-hit-start)))
        ($proj2-miss (dynamic-behaviour:project $h2 (t-miss-start)))
        ($split-under-plus (not (== $proj2-hit $proj2-miss)))
        ($dist2 (dynamic-behaviour:distinguish-pair $h2 (phi-reach-plus) (t-hit-start) (t-miss-start)))
        ($diff2-hit (dynamic-behaviour:differential-check $h2 (phi-reach-plus) (t-hit-start)))
        ($diff2-miss (dynamic-behaviour:differential-check $h2 (phi-reach-plus) (t-miss-start)))
        ($diff2-three (dynamic-behaviour:differential-check $h2 (phi-reach-plus) (t-three-start)))
        ; Certify proof of phi-reach-plus on hitStart AND a downstream dependent proof!
        ((QueryResult $v-rp $h2a)
          (dynamic-behaviour:certify-query $h2 q-reach-plus (phi-reach-plus) (t-hit-start) (pg-reach-plus-hit) ()))
        ((QueryResult $v-dep $h2b)
          (dynamic-behaviour:certify-query $h2a q-downstream (phi-reach-plus) (t-hit-start) (pg-reach-plus-hit) (q-reach-plus)))
        ; Step 3: Coarsen plus (11) -> three (8): q-d4 survives, q-reach-plus + q-downstream transitively invalidated!
        ((HandleUpdated $k3 $sz3 $reu3 $inv3 $sp3 $h3)
          (dynamic-behaviour:change-observer $h2b (env-all) (three)))
        ($diff3-hit (dynamic-behaviour:differential-check $h3 (phi-reach-three) (t-hit-start)))
        ; Step 4: Coarsen three (8) -> none (5)
        ((HandleUpdated $k4 $sz4 $reu4 $inv4 $sp4 $h4)
          (dynamic-behaviour:change-observer $h3 (env-all) ()))
        ($diff4-hit (dynamic-behaviour:differential-check $h4 (phi-d4) (t-hit-start)))
        ; Lossy check: drop source on 8-state handle $h1, try to switch to (plus) -> MUST REFUSE!
        ($lossy-h1 (dynamic-behaviour:drop-source $h1))
        ($lossy-refusal (dynamic-behaviour:change-observer $lossy-h1 (env-all) (plus)))
      )
        (Summary
          (N0 $n0) (Diff0 $diff0-hit $diff0-miss) (VD4 $v-d4)
          (Step1 $k1 $sz1 $reu1 $inv1 (Merged $merged-under-three) $diff1-hit $diff1-three $refuse-plus-on-8)
          (Step2 $k2 $sz2 $reu2 $inv2 (Split $split-under-plus) $dist2 $diff2-hit $diff2-miss $diff2-three $v-rp $v-dep)
          (Step3 $k3 $sz3 $reu3 $inv3 $diff3-hit)
          (Step4 $k4 $sz4 $reu4 $inv4 $diff4-hit)
          (Lossy $lossy-refusal))))))
"""
    out = run_relay_snippet(cetta, body, timeout=180)
    expect("bg_discover_none_5", "(N0 5)" in out, out)
    expect("bg_diff0_true_both", "(Diff0 (DiffMatch True (() () () () ())) (DiffMatch True (() () () () ())))" in out, out)
    expect("bg_cert_d4_verified", "(VD4 (VerifiedSuccess StrategyChecked " in out, out)
    expect("bg_step1_refine_5_to_8", "(Step1 Refined (5 -> 8) (Reused (q-d4)) (Invalidated ()) (Merged True)" in out, out)
    expect("bg_step1_diff_three", "(DiffMatch False ((False) (False) (False) (False) (False))) (DiffMatch True ((True) (True) (True)))" in out, out)
    expect("bg_step1_refuse_unobserved_plus", "(Refused UnobservedLabel plus)" in out, out)
    expect("bg_step2_refine_8_to_11", "(Step2 Refined (8 -> 11) (Reused (q-d4)) (Invalidated ()) (Split True)" in out, out)
    expect("bg_step2_distinguish_mu_plus", "(DistinguishedPair (mu " in out and "True ((False) (False) (True) (False) (False)))" in out and "False ((False) (False) (False) (False) (False)))" in out, out)
    expect("bg_step2_diff_plus_all", "(DiffMatch True ((False) (False) (True) (False) (False))) (DiffMatch False ((False) (False) (False) (False) (False))) (DiffMatch True ((True) (True) (True)))" in out, out)
    expect("bg_step2_cert_reach_plus", "(VerifiedSuccess StrategyChecked (Pos ((False) (False) (True) (False) (False)) 0 True) 11)" in out, out)
    expect("bg_step3_coarsen_11_to_8_trans_inv", "(Step3 Coarsened (11 -> 8) (Reused (q-d4))" in out and "q-reach-plus" in out and "q-downstream" in out, out)
    expect("bg_step4_coarsen_8_to_5", "(Step4 Coarsened (8 -> 5) (Reused (q-d4)) (Invalidated ())" in out, out)
    expect("bg_lossy_quotient_refuses_split", "(Lossy (Refused LossyQuotientCannotSplitSourceAbsent " in out, out)


def test_countdown_depth_honesty(cetta):
    body = """
!(import! &self dynamic-behaviour)
(= (cd-rules) ((BRule (PPair PLeaf (PVar x)) (PVar x))))
(= (bnum $n) (if (<= $n 0) Leaf (Pair Leaf (bnum (- $n 1)))))
(= (cd-env) ((done (fn t (== t Leaf)))))
(= (phi-deadlock) (quote (mu (fn x (or (box go ff) (and (dia go tt) (box go x)))))))

!(TooDeep (dynamic-behaviour:make-rules-handle (cd-rules) ((bnum 6)) 4 (cd-env) (done)))
!(case (dynamic-behaviour:make-rules-handle (cd-rules) ((bnum 3)) 4 (cd-env) (done))
   (((OkHandle $h $n)
      (BoundedOk $n
        (dynamic-behaviour:differential-check $h (phi-deadlock) (bnum 3))
        (dynamic-behaviour:differential-check $h (phi-deadlock) (bnum 0))))
    ($other $other)))
"""
    out = run_relay_snippet(cetta, body)
    expect("countdown_refuses_exceeded_depth", "[(TooDeep (Refused DepthBoundExceeded " in out, out)
    expect("countdown_bounded_mu_deadlock_diff", "(BoundedOk 4 (DiffMatch True " in out and "(DiffMatch True ((True))))" in out, out)


def test_finite_lts_revisions_ho_resume_consumer(cetta):
    body = """
!(import! &self dynamic-behaviour)
!(import! &self cyclic-mu)
!(import! &self cyclic-consumer)

; 4-state concrete LTS where s1 and s2 are bisimilar under `ok` (both step to s3, s3 -> s0)
;   s0 -> s1, s0 -> s2, s1 -> s3, s2 -> s3, s3 -> s0; ok = {s3}
; Quotient collapses {s1, s2} into one class (3 quotient states total)!
(= (fair4) (LTS (s0 s1 s2 s3) (go)
             ((Edge s0 go s1) (Edge s0 go s2) (Edge s1 go s3) (Edge s2 go s3) (Edge s3 go s0))))
; Unfair edit: add self-loop s2 -> s2 (breaks bisimulation of {s1, s2} AND universal Buchi!)
(= (unfair4) (LTS (s0 s1 s2 s3) (go)
               ((Edge s0 go s1) (Edge s0 go s2) (Edge s1 go s3) (Edge s2 go s3)
                (Edge s2 go s2) (Edge s3 go s0))))

(= (env-base)
   ((ok (fn s (== s s3)))
    (bad (fn s False))))

; Unrelated edit: adds `extra` label, keeps `ok` and `bad` identical.
(= (env-unrelated)
   ((ok (fn s (== s s3)))
    (bad (fn s False))
    (extra (fn s (== s s0)))))

; Same-size predicate replacement / shadowing: `bad` now true at s3 (breaks absence `nu X. (~bad ^ []go X)`!)
(= (env-shadow-bad)
   ((ok (fn s (== s s3)))
    (bad (fn s (== s s3)))))

; Higher-order predicates: one descends (`is-s3`), one splits `{s1, s2}` (`is-s1`)!
(= (ho-desc) (fn s (== s s3)))
(= (ho-split) (fn s (== s s1)))

; Absence / safety formula: nu X. (~bad ^ []go X)
(= (phi-safe) (quote (nu (fn x (and (neg (obs bad)) (box go x))))))
; Universal Buchi: nu Z. mu Y. ((ok ^ []go Z) v (~ok ^ <>go tt ^ []go Y))
(= (phi-ubuchi)
   (quote (nu (fn z (mu (fn y (or (and (obs ok) (box go z))
                                  (and (neg (obs ok)) (and (dia go tt) (box go y))))))))))
; Existential Buchi: nu Z. mu Y. ((ok ^ <>go Z) v (~ok ^ <>go Y))
(= (phi-ebuchi)
   (quote (nu (fn z (mu (fn y (or (and (obs ok) (dia go z))
                                  (and (neg (obs ok)) (dia go y)))))))))

; Simple consumer policy
(= (my-policy) (fn v (cyclic-consumer:default-policy v)))

; Build a proof graph for phi-safe on a 3-state quotient (q0 -> q1 -> q2 -> q0):
; Compiled nodes of (nu (fn x (and (neg (obs bad)) (box go x)))):
;   0: nu(1), 1: and(2, 4), 2: neg(3), 3: obs(bad) [pol=False], 4: box(go, 5), 5: var(0)
(= (make-safe-pg $q0 $q1 $q2)
   (ProofGraph MaxEven
     (Pos $q0 0 True)
     ((Pos $q0 0 True) (Pos $q0 1 True) (Pos $q0 2 True) (Pos $q0 3 False) (Pos $q0 4 True) (Pos $q1 5 True)
      (Pos $q1 0 True) (Pos $q1 1 True) (Pos $q1 2 True) (Pos $q1 3 False) (Pos $q1 4 True) (Pos $q2 5 True)
      (Pos $q2 0 True) (Pos $q2 1 True) (Pos $q2 2 True) (Pos $q2 3 False) (Pos $q2 4 True) (Pos $q0 5 True))
     (((Pos $q0 0 True) (Pos $q0 1 True)) ((Pos $q0 2 True) (Pos $q0 3 False)) ((Pos $q0 3 False) (Pos $q0 3 False)) ((Pos $q1 5 True) (Pos $q1 0 True))
      ((Pos $q1 0 True) (Pos $q1 1 True)) ((Pos $q1 2 True) (Pos $q1 3 False)) ((Pos $q1 3 False) (Pos $q1 3 False)) ((Pos $q2 5 True) (Pos $q2 0 True))
      ((Pos $q2 0 True) (Pos $q2 1 True)) ((Pos $q2 2 True) (Pos $q2 3 False)) ((Pos $q2 3 False) (Pos $q2 3 False)) ((Pos $q0 5 True) (Pos $q0 0 True)))
     ((BackLink (Pos $q1 5 True) (Pos $q1 0 True))
      (BackLink (Pos $q2 5 True) (Pos $q2 0 True))
      (BackLink (Pos $q0 5 True) (Pos $q0 0 True)))
     ()))

; Partial proof graph with one typed hole at (Pos $q2 0 True) for budget-only resume!
(= (make-safe-partial $q0 $q1 $q2)
   (ProofGraph MaxEven
     (Pos $q0 0 True)
     ((Pos $q0 0 True) (Pos $q0 1 True) (Pos $q0 2 True) (Pos $q0 3 False) (Pos $q0 4 True) (Pos $q1 5 True)
      (Pos $q1 0 True) (Pos $q1 1 True) (Pos $q1 2 True) (Pos $q1 3 False) (Pos $q1 4 True) (Pos $q2 5 True))
     (((Pos $q0 0 True) (Pos $q0 1 True)) ((Pos $q0 2 True) (Pos $q0 3 False)) ((Pos $q0 3 False) (Pos $q0 3 False)) ((Pos $q1 5 True) (Pos $q1 0 True))
      ((Pos $q1 0 True) (Pos $q1 1 True)) ((Pos $q1 2 True) (Pos $q1 3 False)) ((Pos $q1 3 False) (Pos $q1 3 False)) ((Pos $q2 5 True) (Pos $q2 0 True)))
     ((BackLink (Pos $q1 5 True) (Pos $q1 0 True)))
     ((Hole (Pos $q2 0 True) UncheckedSubtree))))

!(case (dynamic-behaviour:make-lts-handle (fair4) (env-base) (ok bad))
   (((OkHandle $h $n)
      (let* (
        ($q0 (dynamic-behaviour:project $h s0))
        ($q1 (dynamic-behaviour:project $h s1))
        ($q2 (dynamic-behaviour:project $h s2))
        ($q3 (dynamic-behaviour:project $h s3))
        ($s12-merged (== $q1 $q2))
        ; HO predicate checks: ho-desc succeeds, ho-split refuses with witness pair (s1, s2)!
        ($phi-ho-ok (cons-atom dia (cons-atom go (cons-atom (cons-atom dia (cons-atom go (cons-atom (cons-atom pred (cons-atom (ho-desc) ())) ()))) ()))))
        ($phi-ho-bad (cons-atom dia (cons-atom go (cons-atom (cons-atom pred (cons-atom (ho-split) ())) ()))))
        ($ho-ok (dynamic-behaviour:differential-check $h $phi-ho-ok s0))
        ($ho-bad (dynamic-behaviour:eval-on-handle $h $phi-ho-bad s0))
        ; Certify partial proof graph then resume budget (filling hole without rebuilding quotient!)
        ((QueryResult $v-part $hp)
          (dynamic-behaviour:certify-query $h q-safe (phi-safe) s0 (make-safe-partial $q0 $q1 $q3) ()))
        ((BudgetResumed $rid $v-res $hr)
          (dynamic-behaviour:resume-budget $hp q-safe (Pos $q3 0 True)
            ((Pos $q3 0 True) (Pos $q3 1 True) (Pos $q3 2 True) (Pos $q3 3 False) (Pos $q3 4 True) (Pos $q0 5 True))
            (((Pos $q3 0 True) (Pos $q3 1 True)) ((Pos $q3 2 True) (Pos $q3 3 False)) ((Pos $q3 3 False) (Pos $q3 3 False)) ((Pos $q0 5 True) (Pos $q0 0 True)))
            ((BackLink (Pos $q3 5 True) (Pos $q3 0 True)) (BackLink (Pos $q0 5 True) (Pos $q0 0 True))) ()))
        ; Add downstream proof depending on q-safe
        ((QueryResult $v-dep $hr2)
          (dynamic-behaviour:certify-query $hr q-derived (phi-safe) s0 (make-safe-pg $q0 $q1 $q3) (q-safe)))
        ; Consumer decision BEFORE revision -> Act Certified!
        ($act-before (dynamic-behaviour:decide-action $hr2 q-derived (my-policy)))
        ; Revision A: Unrelated observer edit (`extra` added, not in active support of q-safe)
        ((HandleUpdated $ku $szu $reuu $invu $spu $hu)
          (dynamic-behaviour:change-observer $hr2 (env-unrelated) (ok bad)))
        ; Revision B: Same-size predicate swap (`bad` now true at s3) -> breaks q-safe AND transitively q-derived!
        ((HandleUpdated $ks $szs $reus $invs $sps $hs)
          (dynamic-behaviour:change-observer $hr2 (env-shadow-bad) (ok bad)))
        ; Consumer decision AFTER revision -> RefusedNoCertifiedProof (prevents unsafe action!)
        ($act-after (dynamic-behaviour:decide-action $hs q-derived (my-policy)))
        ($safe-after-diff (dynamic-behaviour:differential-check $hs (phi-safe) s0))
        ; Revision C: Action edit breaking bisimulation (fair4 -> unfair4)
        ($ub-fair (dynamic-behaviour:differential-check $h (phi-ubuchi) s0))
        ((HandleUpdated $ka $sza $reua $inva $spa $ha)
          (dynamic-behaviour:change-lts-actions $hr2 (unfair4)))
        ($ub-unfair (dynamic-behaviour:differential-check $ha (phi-ubuchi) s0))
        ($eb-unfair (dynamic-behaviour:differential-check $ha (phi-ebuchi) s0))
      )
        (LTSSummary
          (N $n) (Merged12 $s12-merged)
          (HOOk $ho-ok) (HOBad $ho-bad)
          (Partial $v-part) (Resumed $rid $v-res)
          (ActBefore $act-before)
          (Unrelated $ku $szu $reuu $invu)
          (Shadow $ks $szs $reus $invs)
          (ActAfter $act-after) (SafeAfter $safe-after-diff)
          (FairUB $ub-fair) (ActEdit $ka $sza $reua $inva)
          (UnfairUB $ub-unfair) (UnfairEB $eb-unfair))))))
"""
    out = run_relay_snippet(cetta, body)
    expect("lts_3state_quotient_merges_s1_s2", "(N 3) (Merged12 True)" in out, out)
    expect("lts_ho_descends_diff_match", "(HOOk (DiffMatch True " in out, out)
    expect("lts_ho_splits_returns_witness", "(HOBad (Refused HigherOrderPredicateSplitsClass " in out and "s1" in out and "s2" in out, out)
    expect("lts_partial_then_resume_verified", "(Partial (PartialGraph " in out and "(Resumed q-safe (VerifiedSuccess StrategyChecked " in out, out)
    expect("lts_consumer_acts_certified_before", "(ActBefore (ConsumerAction (VerifiedSuccess StrategyChecked " in out and "(Act Certified " in out, out)
    expect("lts_unrelated_edit_reuses_both", "(Unrelated UnrelatedOrSame (3 -> 3)" in out and "q-safe" in out and "q-derived" in out and "(Invalidated ())" in out, out)
    expect("lts_shadow_same_size_trans_invalid", "(Shadow SameSizeEdit (3 -> 3) (Reused ())" in out and "q-safe" in out and "q-derived" in out, out)
    expect("lts_consumer_refuses_unsafe_after", "(ActAfter (ConsumerAction RefusedNoCertifiedProof (AskMoreSearch RepairRefusedCertificate (Refused ProofAbsentOrInvalidated q-derived))))" in out, out)
    expect("lts_absence_broken_diff_false", "(SafeAfter (DiffMatch False " in out, out)
    expect("lts_fair_ubuchi_true", "(FairUB (DiffMatch True " in out, out)
    expect("lts_unfair_action_breaks_quotient_3_to_4", "(ActEdit ActionEditInvalidatedQuotient (3 -> 4) (Reused ())" in out, out)
    expect("lts_unfair_separates_ubuchi_vs_ebuchi", "(UnfairUB (DiffMatch False " in out and "(UnfairEB (DiffMatch True " in out, out)


def test_hostile_stageB_attacks(cetta):
    body = """
!(import! &self dynamic-behaviour)
!(import! &self cyclic-mu)

(= (fair4) (LTS (s0 s1 s2 s3) (go) ((Edge s0 go s1) (Edge s0 go s2) (Edge s1 go s3) (Edge s2 go s3) (Edge s3 go s0))))
(= (env0) ((ok (fn s (== s s3)))))
(= (env1) ((ok (fn s (== s s3))) (only1 (fn s (== s s1)))))
(= (phi-d1) (quote (dia go tt)))
(= (phi-nonpos) (quote (mu (fn x (neg x)))))
(= (phi-forged) (quote (mu (fn x (dia go (BinderRef 0 Nu 0 True))))))

(= (cd-rules) ((BRule (PPair PLeaf (PVar x)) (PVar x))))
(= (cycle-rules)
   ((BRule (PPair PLeaf (PPair PLeaf PLeaf)) (PPair PLeaf PLeaf))
    (BRule (PPair PLeaf PLeaf) (PPair PLeaf (PPair PLeaf PLeaf)))))
(= (bnum $n) (if (<= $n 0) Leaf (Pair Leaf (bnum (- $n 1)))))

!(case (dynamic-behaviour:make-lts-handle (fair4) (env0) (ok))
   (((OkHandle $h $n)
      (let* (
        ($q0 (dynamic-behaviour:project $h s0))
        ($q1 (dynamic-behaviour:project $h s1))
        ($q3 (dynamic-behaviour:project $h s3))
        ; Attack B1: Forged BinderRef into certify-query
        ($b1 (dynamic-behaviour:certify-query $h q-forge (phi-forged) s0
               (ProofGraph MaxEven (Pos $q0 0 True) () () () ()) ()))
        ; Attack B2: Non-positive fixed point into eval-on-handle
        ($b2 (dynamic-behaviour:eval-on-handle $h (phi-nonpos) s0))
        ; Attack B3: Unfinished PartialHoleGraph must be invalidated when quotient changes (3 -> 4)
        ($pg-part (ProofGraph MaxEven (Pos $q0 0 True) ((Pos $q0 0 True)) () ()
                    ((Hole (Pos $q1 1 True) Unchecked))))
        ((QueryResult $vp $hp) (dynamic-behaviour:certify-query $h q-part (phi-d1) s0 $pg-part ()))
        ((HandleUpdated $k3 $sz3 $reu3 $inv3 $sp3 $h3)
          (dynamic-behaviour:change-observer $hp (env1) (ok only1)))
        ($b3-resume (dynamic-behaviour:resume-budget $h3 q-part (Pos $q1 1 True) () () () ()))
        ; Attack B5: Wrong start state proof (root at $q3, receiver asks start = s0)
        ($pg-wrong-start (ProofGraph MaxEven (Pos $q3 0 True) ((Pos $q3 0 True) (Pos $q0 1 True))
                           (((Pos $q3 0 True) (Pos $q0 1 True))) () ()))
        ((QueryResult $b5 $h5) (dynamic-behaviour:certify-query $h q-ws (phi-d1) s0 $pg-wrong-start ()))
      )
        (HostileLTS (B1 $b1) (B2 $b2) (B3 $k3 $sz3 $reu3 $inv3 $b3-resume) (B5 $b5))))))

; Attack B4: RuleSys rule edit introducing cycle refuses DepthBoundExceeded!
; Attack B6: Lossy RuleSys handle refuses change-rules!
!(case (dynamic-behaviour:make-rules-handle (cd-rules) ((bnum 2)) 4 ((done (fn t (== t Leaf)))) (done))
   (((OkHandle $hr $nr)
      (let* (
        ($b4 (dynamic-behaviour:change-rules $hr (cycle-rules)))
        ($b6 (dynamic-behaviour:change-rules (dynamic-behaviour:drop-source $hr) (cd-rules)))
      )
        (HostileRules (B4 $b4) (B6 $b6))))))
"""
    out = run_relay_snippet(cetta, body)
    expect("hostile_B1_forged_binderref_refused", "(B1 (CompileError EscapedInternalConstructor " in out, out)
    expect("hostile_B2_nonpositive_mu_refused", "(B2 (CompileError NonPositiveBinder " in out, out)
    expect("hostile_B3_partial_invalidated_on_quotient_change", "(B3 Refined (3 -> 4) (Reused ()) (Invalidated (q-part)) (Refused UnknownCachedQuery q-part))" in out, out)
    expect("hostile_B5_wrong_start_state_refused", "(B5 (Refused MismatchedQuestion " in out, out)
    expect("hostile_B4_cycle_rule_edit_refuses_depth_bound", "(B4 (Refused DepthBoundExceeded " in out, out)
    expect("hostile_B6_lossy_rules_refuses_revision", "(B6 (Refused LossyQuotientCannotReviseRulesSourceAbsent))" in out, out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--receipt", default=None)
    args = ap.parse_args()
    cetta = Path(args.cetta).resolve()

    test_hygiene_and_alias(cetta)
    test_blocked_gate_5_8_11_dynamic(cetta)
    test_countdown_depth_honesty(cetta)
    test_finite_lts_revisions_ho_resume_consumer(cetta)
    test_hostile_stageB_attacks(cetta)
    test_present_source(cetta)
    test_missing_is_not_false(cetta)
    test_names_are_data(cetta)
    test_forged_state(cetta)

    total = len(LOG)
    passed = total - len(FAILS)
    summary = f"SUMMARY: {passed}/{total} passed, {len(FAILS)} failed"
    print(summary)
    LOG.append(summary)
    if args.receipt:
        Path(args.receipt).write_text("\n".join(LOG) + "\n")
    sys.exit(0 if not FAILS else 1)


if __name__ == "__main__":
    main()
