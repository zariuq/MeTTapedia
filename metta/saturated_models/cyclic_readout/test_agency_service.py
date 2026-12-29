#!/usr/bin/env python3
"""The common service for ways and behaviour, against a model of its own.

1. Random streams of questions, acts and changes: every answer about a way is right on the map of that moment, and an act
   takes place exactly if the place can be reached then and the licence stands.
2. A question about behaviour is kept only for the rules under which its proof still holds, and an act needs these rules.
3. After the end of the licence, services that differed in what was withdrawn are equal, and nothing can be done.
4. A service that is written down goes on in another process as if nothing had happened.

Run: python3 test_agency_service.py --cetta PATH
"""
import argparse
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HEAD = """!(import! &self agency-service)
!(import! &self revisable-memory)
!(import! &self keep)
(= (t1) (Pair Leaf Leaf))
(= (step) (BRule (PPair PLeaf PLeaf) PLeaf))
(= (can-step) (quote (dia go tt)))
(= (graph)
   (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True) (Pos (()) 1 True))
     (((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True))) () ()))
(= (behaviour $rules) (let (OkService $b $n) (revisable-memory:make-service PolicyAlwaysRetain $rules ((t1) Leaf) 3 () ()) $b))
(= (told $service $event) (let (Reply $answer $next) (agency-service:tell $service $event) $next))
(= (asked $service $question) (let (Reply $answer $next) (agency-service:ask $service $question) $answer))
"""
POLICIES = ("(keep:cold)", "(keep:retain)", "(keep:partly)", "(keep:patience 1)")


def fail(*what):
    raise SystemExit(("FAILED", *what))


def relay(cetta, body, questions):
    with tempfile.NamedTemporaryFile("w", suffix=".metta", prefix="agency_", dir=HERE) as file:
        file.write(HEAD + body + "\n" + "\n".join("!" + q for q in questions) + "\n")
        file.flush()
        done = subprocess.run([str(cetta), "--quiet", "--lang", "relay", file.name], cwd=HERE, text=True, capture_output=True, timeout=120)
    lines = done.stdout.splitlines()
    if done.returncode or done.stderr or len(lines) != len(questions) or any(line.startswith("[(Error") for line in lines):
        fail("the run broke", done.returncode, done.stderr[:300], lines[-2:])
    return [line[1:-1] for line in lines]


def reached(roads, start):
    seen, todo = {start}, [start]
    for p in todo:
        for a, b in roads:
            if a == p and b not in seen:
                seen.add(b)
                todo.append(b)
    return seen


def write(roads):
    return "(" + " ".join(f"(Road {a} {b})" for a, b in roads) + ")"


def streams(cetta, seeds):
    right = 0
    for seed in seeds:
        rng = random.Random(seed)
        places = [f"p{i}" for i in range(rng.randrange(3, 7))]
        some_map = lambda: sorted({(rng.choice(places), rng.choice(places)) for _ in range(rng.randrange(1, 10))})
        roads, ended = some_map(), False
        body = (f"(= (s0) (agency-service:start (Ways {rng.choice(POLICIES)} {write(roads)} p0 {len(places) + 1}) (behaviour ((step)))))\n")
        questions, wanted, n = [], [], 0

        def go_on(form):
            nonlocal body, n
            body += f"(= (s{n + 1}) (let $s (s{n}) {form}))\n"
            n += 1
        for _ in range(rng.randrange(4, 10)):
            goal = rng.choice(places)
            can = not ended and goal in reached(roads, "p0")
            kind = rng.choice(("ask", "ask", "act", "map", "quiet", "end") if len(questions) > 2 else ("ask", "act", "map"))
            if kind == "ask":
                questions.append(f"(case (asked (s{n}) (Way {goal})) (((Answer $r) (car-atom $r)) ((Unknown $why) $why)))")
                wanted.append("LicenceEnded" if ended else "Path" if can else "Explored")
                go_on(f"(let (Reply $a $next) (agency-service:ask $s (Way {goal})) $next)")
            elif kind == "act":
                # the act is a function of the way: here it tells where the way ends
                questions.append(f"(agency-service:act (s{n}) (Way {goal}) (fn way (index-atom way (- (size-atom way) 1))))")
                wanted.append(f"(Acted (Way {goal}) {goal})" if can else "(Decline LicenceEnded)" if ended else "(Decline NotReached Explored)")
            elif kind == "map":
                roads = some_map()
                go_on(f"(told $s (Map {write(roads)}))")
            elif kind == "quiet":
                go_on("(told $s Quiet)")
            else:
                ended = True
                go_on("(agency-service:end $s)")
        if not questions:
            continue
        for question, answer, good in zip(questions, relay(cetta, body, questions), wanted):
            if answer != good:
                fail("stream", seed, question, answer, good, body)
            right += 1
    return right


def behaviour(cetta):
    """A proof is offered, kept, spoiled by a rule that comes first, and right again when that rule goes."""
    body = f"""(= (fresh) (agency-service:start (Ways (keep:partly) ((Road a b)) a 9) (behaviour ((step)))))
(= (known) (told (fresh) (Proof k (can-step) (t1) (graph) ())))
(= (act $s) (car-atom (agency-service:act $s (Behaves k (can-step) (t1)) (fn q Done))))
(= (choice $s) (index-atom (asked $s (Behaves k (can-step) (t1))) 1))
(= (without) (told (known) (RemoveRule (step))))"""
    answers = relay(cetta, body, [
        "(choice (fresh))", "(choice (known))", "(act (known))", "(choice (without))", "(act (without))",
        "(choice (agency-service:end (known)))", "(act (agency-service:end (known)))",
        # an identifier says where to look and nothing more, and a verdict that is handed over starts nothing
        "(car-atom (agency-service:act (known) (Behaves k (quote ff) (t1)) (fn q Done)))",
        "(car-atom (agency-service:act (known) (Behaves k (can-step) Leaf) (fn q Done)))",
        "(car-atom (agency-service:act (known) (VerifiedSuccess StrategyChecked k 2) (fn q Done)))",
        "(agency-service:tell (fresh) (Surprise 1))"])
    good = ["Rederive", "Keep", "Acted", None, "Decline", "Keep", "Decline", "Decline", "Decline", "Decline", None]
    for i, (answer, right) in enumerate(zip(answers, good)):
        if right and answer != right:
            fail("behaviour", i, answer, right)
    if answers[3] == "Keep" or not answers[-1].startswith("(Reply (Refused UnknownEvent)"):
        fail("behaviour without its rule", answers[3], answers[-1][:80])
    # a policy hears what kind of event it was: this one forgets when the map changes, and not when nothing happens
    body += """
(= (nervous) (Policy 0 (fn m (fn kind (if (== kind edit) (Drop m) (Keep (keep:whole) m))))))
(= (busy) (let (Reply $a $next) (agency-service:ask (agency-service:start (Ways (nervous) ((Road a b)) a 9) (behaviour ())) (Way b)) $next))"""
    calm, moved = relay(cetta, body, ["(told (busy) Quiet)", "(told (busy) (Map ((Road a b))))"])
    if "(At b a)" not in calm or "(At b a)" in moved:
        fail("what the policy hears", calm[:200], moved[:200])
    return len(answers) + 2


def endings(cetta):
    """What has gone cannot be told from what is left: services that differ in it are equal after the end, and not before."""
    town, other = write([("home", "square"), ("square", "bakery")]), write([("home", "cellar"), ("cellar", "treasure")])
    extra = "(BRule (PPair (PPair PLeaf PLeaf) (PPair PLeaf PLeaf)) PLeaf)"      # shows nothing to these seeds
    body = "\n".join(f"(= (house{i}) (told (let $s (agency-service:start (Ways {policy} {roads} home 9) (behaviour {rules})) "
                     f"(let (Reply $a $next) (agency-service:ask $s (Way {goal})) $next)) (Proof k (can-step) (t1) (graph) ())))"
                     for i, (policy, roads, rules, goal) in enumerate([
                         ("(keep:retain)", town, "((step))", "bakery"), ("(keep:retain)", other, "((step))", "treasure"),
                         ("(keep:partly)", town, f"((step) {extra})", "bakery"), ("(keep:cold)", other, f"({extra} (step))", "nowhere")]))
    pairs = [(i, j) for i in range(4) for j in range(i)]
    before = relay(cetta, body, [f"(== (house{i}) (house{j}))" for i, j in pairs])
    after = relay(cetta, body, [f"(== (agency-service:end (house{i})) (agency-service:end (house{j})))" for i, j in pairs])
    if set(before) != {"False"} or set(after) != {"True"}:
        fail("endings", before, after)
    text, = relay(cetta, body, ["(agency-service:end (house1))"])
    for word in ("treasure", "cellar", "Road", "BRule"):
        if word in text:
            fail("a word of the source is left", word)
    # one that is allowed to remember more is not equal: the summary itself is a difference
    if relay(cetta, body, ["(== (agency-service:end (house0)) (agency-service:end (agency-service:start (Ways (keep:cold) () home 9) (behaviour ()))))"]) != ["False"]:
        fail("the comparison cannot fail")
    return 2 * len(pairs) + 2


def restart(cetta):
    """The service as text, read by another process, before and after the end."""
    body = f"""(= (here) (told (agency-service:start (Ways (keep:retain) {write([('a', 'b'), ('b', 'c')])} a 9) (behaviour ((step)))) (Proof k (can-step) (t1) (graph) ())))"""
    questions = ["(car-atom (index-atom (asked SERVICE (Way c)) 1))", "(index-atom (asked SERVICE (Behaves k (can-step) (t1))) 1)",
                 "(car-atom (agency-service:act SERVICE (Way c) (fn way way)))", "(agency-service:act (agency-service:end SERVICE) (Way c) (fn way way))"]
    first = relay(cetta, body, [q.replace("SERVICE", "(here)") for q in questions])
    text, = relay(cetta, body, ["(here)"])
    second = relay(cetta, f"(= (there) (quote {text}))", [q.replace("SERVICE", "(there)") for q in questions])
    if first != second or first != ["Path", "Keep", "Acted", "(Decline LicenceEnded)"]:
        fail("restart", first, second)
    return 2 * len(questions)


def licences(cetta):
    """A right that belongs to somebody else ends for all copies at once, also for those from before, and for each question
    by itself.  A copy whose right has ended is in every respect an ended service."""
    town, other = write([("home", "square"), ("square", "bakery")]), write([("home", "cellar"), ("cellar", "bakery")])
    body = f"""!(bind! &rights (new-space))
(= (asks) (fn question (let $n (size-atom (collapse (match &rights (May ann) yes))) (if (== $n 0) Ended Granted))))
(= (service $map) (told (agency-service:start (Ways (keep:retain) $map home 9) (behaviour ((step))) (asks)) (Proof k (can-step) (t1) (graph) ())))
(= (used $map) (let (Reply $a $next) (agency-service:ask (service $map) (Way bakery)) $next))
(= (act $s) (car-atom (agency-service:act $s (Way bakery) (fn way way))))
(= (acts $s) (car-atom (agency-service:act $s (Behaves k (can-step) (t1)) (fn q Done))))
(= (kind $s) (let $a (index-atom (asked $s (Way bakery)) 1) (car-atom $a)))
!(add-atom &rights (May ann))
!(bind! &old (used {town}))
!(bind! &other (used {other}))
(= (only-the-bakery) (fn question (if (== question (Way bakery)) Granted No)))"""
    questions = ["(act &old)", "(acts &old)", "(kind &old)", "(== &old &other)",
                 "(let $gone (remove-atom &rights (May ann)) (act &old))", "(acts &old)", "(asked &old (Way bakery))", "(index-atom (agency-service:tell &old (Map ((Road home bakery)))) 1)",
                 # what a copy says of behaviour is what an ended service says, and two copies cannot be told apart by any question
                 "(== (asked &old (Behaves k (can-step) (t1))) (asked (agency-service:end &old) (Behaves k (can-step) (t1))))",
                 "(== (agency-service:ask &old (Way bakery)) (agency-service:ask &other (Way bakery)))",
                 "(== (agency-service:ask &old (Behaves k (can-step) (t1))) (agency-service:ask &other (Behaves k (can-step) (t1))))",
                 "(let $given (add-atom &rights (May ann)) (act &old))",
                 # a right for one question is no right for another one, and what is no licence is none
                 f"(act (agency-service:start (Ways (keep:cold) {town} home 9) (behaviour ()) (only-the-bakery)))",
                 f"(car-atom (agency-service:act (agency-service:start (Ways (keep:cold) {town} home 9) (behaviour ()) (only-the-bakery)) (Way square) (fn way way)))",
                 f"(act (agency-service:start (Ways (keep:cold) {town} home 9) (behaviour ()) Forged))",
                 f"(act (agency-service:start (Ways (keep:cold) {town} home 9) (behaviour ()) (granted Granted)))"]
    good = ["Acted", "Acted", "Path", "False", "Decline", "Decline", "(Unknown LicenceEnded)", "(Refused LicenceEnded)", "True", "True", "True",
            "Acted", "Acted", "Decline", "Decline", "Decline"]
    for question, answer, right in zip(questions, relay(cetta, body, questions), good, strict=True):
        if answer != right:
            fail("licences", question, answer, right)
    return len(questions)


def observers(cetta):
    body = """(= (live) (agency-service:start (Ways (keep:cold) ((Road h g)) h 5) (behaviour ())))
(= (revoked) (agency-service:start (Ways (keep:cold) ((Road h g)) h 5) (behaviour ()) (fn req Ended)))
(= (a) (Play (Quiet Quiet) ((False True) (True True) (Undecided False))))
(= (b) (Play (Quiet Quiet) ((False False) (True False) (Undecided True))))
(= (read $service $p $obs) (asked $service (Observe 0 $obs $p)))
"""
    questions = [
        "(asked (live) (Account (a)))",
        "(read (live) (a) (fn x x))", "(read (live) (b) (fn x x))",
        "(read (live) (a) (fn x agency-service:undecided))",
        "(read (live) (a) (fn x nonsense))",
        "(read (live) (a) (fn x (match &self $y $y)))",
        "(asked (live) (Observe 2 (fn x x) (a)))",
        "(read (live) (Play (None) ((False) (True))) (fn x x))",
        "(read (revoked) (a) (fn x x))", "(asked (revoked) (Account (a)))",
        "(let (Reply $r $s) (agency-service:ask (live) (Observe 0 (fn x x) (a))) (== $s (live)))",
        "(agency-service:act (revoked) (Way g) (fn path ok))",
    ]
    good = ["(Account (Views 2) (Answers (2 1)) Lawful)",
            "(Signals (False True Undecided))", "(Signals (False True Undecided))",
            "(Signals (Undecided Undecided Undecided))", "(Refused Observer)", "(Refused Observer)",
            "(Refused Question)", "(Malformed Play)", "(Unknown LicenceEnded)", "(Unknown LicenceEnded)",
            "True", "(Decline LicenceEnded)"]
    for q, got, want in zip(questions, relay(cetta, body, questions), good, strict=True):
        if got != want:
            fail("observer", q, got, want)
    # Internal continuations may only run downstream of the licence check.
    for op, args in [("do", "(Way g) (fn path ok)"), ("answer", "(Way g)"), ("hear", "Quiet")]:
        head = f"agency-service:{op}"
        got, = relay(cetta, body, [f"(car-atom ({head} (revoked) {args}))"])
        if got != head:
            fail("exported continuation", head, got)
    return len(questions) + 3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--seeds", type=int, default=25)
    options = parser.parse_args()
    cetta = options.cetta.resolve()
    counts = streams(cetta, range(options.seeds)), behaviour(cetta), endings(cetta), licences(cetta), restart(cetta), observers(cetta)
    print("PASS: {} answers in random streams, {} about behaviour, {} about endings, {} about licences, {} across a restart, {} observer and access checks".format(*counts))


if __name__ == "__main__":
    main()
