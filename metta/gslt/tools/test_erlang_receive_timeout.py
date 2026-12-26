#!/usr/bin/env python3
"""Compare a receive with a time limit in the authored rules, in a list model and in Erlang/OTP.

Every small timeline is tried: a limit of zero, one or two units, and some batches of events (a message that
the receive accepts, one that it refuses, a unit of time). The process may run between two batches.

* The list model gives the set of permitted answers. The first look at the messages comes before the clock.
  Later an accepted message and the end of the time may both be there before the process runs again; then
  either decides.
* With --cetta the operations of ErlangReceiveTimeout.module are run as a program of the transform calculus
  and composed into one receive: peek, then remove or next, and at the end of the messages wait. Its set of
  answers must be the permitted one.
* With --erlang-bin the timelines are run by one scheduler. Every answer must be a permitted one.
"""

import argparse
import itertools
import json
from pathlib import Path
import re
import subprocess

ACCEPTED = ("a1", "a2")
VALUES = {name: '("ErAtom" ((Vec "R16Nibble") ("R16Nibble%d")))' % (index + 1)
          for index, name in enumerate(["x1", "a1", "x2", "a2"])}


def timelines(looks, per_look):
    batches = [batch for size in range(per_look + 1)
               for batch in itertools.product(("x", "a", "tick"), repeat=size)]
    for limit in (0, 1, 2):
        for chosen in itertools.product(batches, repeat=looks):
            names = {"x": itertools.cycle(("x1", "x2")), "a": itertools.cycle(("a1", "a2"))}
            yield limit, [[event if event == "tick" else next(names[event]) for event in batch] for batch in chosen]


def permitted(limit, batches):
    """Answers are (received, message, rest), (timeout, None, rest) or (asleep, time left, messages)."""
    answers, running = set(), {((), None)}
    for number, batch in enumerate(batches):
        sleeping = set()
        for queue, left in running:
            for event in batch:
                if event != "tick":
                    queue += (event,)
                elif left is not None:
                    left = max(0, left - 1)
            found = next((index for index, message in enumerate(queue) if message in ACCEPTED), None)
            first = number == 0
            if first:
                left = limit
            if found is not None:
                answers.add(("received", queue[found], queue[:found] + queue[found + 1:]))
            if left == 0 and (found is None or not first):
                answers.add(("timeout", None, queue))
            if left > 0 and found is None:
                sleeping.add((queue, left))
        running = sleeping
    return answers | {("asleep", left, queue) for queue, left in running}


# ---------------------------------------------------------------- the authored rules
def term(constructor, *arguments):
    return "(%s)" % " ".join(['"%s"' % constructor, *arguments])


def values(messages):
    return term("ErValuesCons", VALUES[messages[0]], values(messages[1:])) if messages else term("ErValuesNil")


def count(number):
    return term("ErSucc", count(number - 1)) if number else term("ErZero")


def timer(left):
    return term("ErTimerOff") if left is None else term("ErTimerLeft", count(left))


def mailbox(box):
    return term("ErMailbox", *map(values, box))


def parse(text):
    tokens = re.findall(r'\(|\)|"[^"]*"|[^\s()]+', text)

    def item(index):
        if tokens[index] != "(":
            return tokens[index].strip('"'), index + 1
        items, index = [], index + 1
        while tokens[index] != ")":
            value, index = item(index)
            items.append(value)
        return items, index + 1

    return item(0)[0]


READ_VALUE = {repr(parse(text)): name for name, text in VALUES.items()}


def read_values(tree):
    return () if tree[0] == "ErValuesNil" else (READ_VALUE[repr(tree[1])],) + read_values(tree[2])


def read_mailbox(tree):
    return tuple(map(read_values, tree[1:]))


def read_timer(tree):
    if tree[0] == "ErTimerOff":
        return None
    left, tree = 0, tree[1]
    while tree[0] == "ErSucc":
        left, tree = left + 1, tree[1]
    return left


def contents(box):
    saved, front, rear = box
    return saved[::-1] + front + rear[::-1]


class Rules:
    """The authored rules, compiled by CeTTa's module reader and run to their final states."""

    def __init__(self, cetta, root, module, output):
        self.cetta, self.root, self.output, self.answers = cetta, root, output, {}
        self.program = output / "rules.tcalc"
        source = output / "compile.metta"
        source.write_text('!(import! &self "%s/lib/tcalc_gslt_transform.metta")\n'
                          '!(let $c (gslt:compile-transform "%s" "" LNil) (case $c\n'
                          '  (((Compiled $rules $facts $text) (fs:write "%s" $text)) ($error (println! $error)))))\n'
                          % (root, module, self.program))
        done = self.run("--lang", "petta", str(source))
        if not self.program.is_file():
            raise RuntimeError("the module was not compiled: " + done.stdout + done.stderr)

    def run(self, *arguments):
        return subprocess.run([str(self.cetta), *arguments], cwd=self.root, capture_output=True, text=True)

    def outcomes(self, source):
        if source not in self.answers:
            program = self.output / "question.tcalc"
            program.write_text(self.program.read_text() + source + "\n")
            done = self.run("--lang", "tcalc", "--profile", "budget=40000", str(program))
            if "(finished true)" not in done.stdout:
                raise RuntimeError("no complete answer for " + source + "\n" + done.stdout + done.stderr)
            self.answers[source] = [parse(line[len("(outcome "):-1]) for line in done.stdout.splitlines()
                                    if line.startswith("(outcome ")]
        return self.answers[source]

    def one(self, source, expected):
        (outcome,) = self.outcomes(source)
        if outcome[0] != expected:
            raise RuntimeError("%s became %s" % (source, outcome))
        return outcome

    def receive(self, limit, batches):
        def scan(left, box):
            while True:
                (peeked,) = self.outcomes(term("ErPeek", mailbox(box)))
                if peeked[0] == "ErPeekEmpty":
                    return wait(left, read_mailbox(peeked[1]))
                message, box = READ_VALUE[repr(peeked[1])], read_mailbox(peeked[2])
                if message in ACCEPTED:
                    removed = self.one(term("ErRemove", mailbox(box)), "ErRemoved")
                    return {("received", message, contents(read_mailbox(removed[1])))}
                box = read_mailbox(self.one(term("ErNext", mailbox(box)), "ErAdvanced")[1])

        def wait(left, box):
            answers = set()
            for outcome in self.outcomes(term("ErWaitTimeout", count(limit), timer(left), mailbox(box))):
                if outcome[0] == "ErTimedOut":
                    answers.add(("timeout", None, contents(read_mailbox(outcome[1]))))
                elif outcome[0] == "ErTimedReady":
                    answers |= scan(read_timer(outcome[1]), read_mailbox(outcome[2]))
                elif outcome[0] == "ErTimedWaiting":
                    answers.add(("asleep", read_timer(outcome[1]), read_mailbox(outcome[2])))
                else:
                    raise RuntimeError("a wait became %s" % outcome)
            return answers

        def happen(event, left, box):
            if event == "tick":
                return read_timer(self.one(term("ErTick", timer(left)), "ErTicked")[1]), box
            delivered = self.one(term("ErDeliver", VALUES[event], mailbox(box)), "ErDelivered")
            return left, read_mailbox(delivered[1])

        left, box = None, ((), (), ())
        for event in batches[0]:
            left, box = happen(event, left, box)
        answers = scan(left, box)
        for batch in batches[1:]:
            later = set()
            for answer in answers:
                if answer[0] == "asleep":
                    left, box = answer[1:]
                    for event in batch:
                        left, box = happen(event, left, box)
                    later |= wait(left, box)
                else:
                    later.add(answer)
            answers = later
        return {(kind, what, contents(box)) if kind == "asleep" else (kind, what, box) for kind, what, box in answers}


# ---------------------------------------------------------------- Erlang/OTP
def erlang(message):
    return message if message == "tick" else "{%s,%s}" % (message[0], message[1])


def erlang_line(limit, batches):
    return "{%d,[%s]}" % (limit, ",".join("[%s]" % ",".join(map(erlang, batch)) for batch in batches))


def erlang_answer(answer):
    kind, what, rest = answer
    if kind == "asleep":
        return "asleep"
    head = "timeout" if kind == "timeout" else "{received,%s}" % erlang(what)
    return "{%s,[%s]}" % (head, ",".join(map(erlang, rest)))


def run_erlang(binaries, source, lines, unit, output):
    subprocess.run([str(binaries / "erlc"), "-Werror", "-o", str(output), str(source)], check=True)
    questions, answers = output / "timelines.txt", output / "answers.txt"
    questions.write_text("".join(erlang_line(*line) + ".\n" for line in lines))
    subprocess.run([str(binaries / "erl"), "+S", "1:1", "-noshell", "-pa", str(output), "-eval",
                    'receive_timeout:main(["%d","%s","%s"]).' % (unit, questions, answers)], check=True)
    return answers.read_text().splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("output", type=Path)
    parser.add_argument("--erlang-bin", type=Path)
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--cetta-root", type=Path, help="the directory that holds CeTTa's lib")
    parser.add_argument("--looks", type=int, default=2)
    parser.add_argument("--per-look", type=int, default=2)
    parser.add_argument("--unit", type=int, default=40, help="milliseconds of one unit of time")
    args = parser.parse_args()
    module = Path(__file__).resolve().parents[1] / "module"
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    lines = list(timelines(args.looks, args.per_look))
    result = {"timelines": len(lines), "both_permitted": sum(len(permitted(*line)) == 2 for line in lines)}
    passed = True
    if args.cetta:
        rules = Rules(args.cetta.resolve(), (args.cetta_root or args.cetta.parent).resolve(),
                      module / "ErlangReceiveTimeout.module", output)
        different = [erlang_line(*line) for line in lines if rules.receive(*line) != permitted(*line)]
        result.update(rules_different=different, rule_questions=len(rules.answers))
        passed &= not different
    if args.erlang_bin:
        answers = run_erlang(args.erlang_bin.resolve(), module / "gold/Erlang/examples/receive_timeout.erl",
                             lines, args.unit, output)
        outside, kinds = [], {}
        for line, answer in zip(lines, answers, strict=True):
            allowed = {"{%s,%s}." % (erlang_line(*line), erlang_answer(one)): one[0] for one in permitted(*line)}
            if answer not in allowed:
                outside.append(answer)
            elif len(allowed) == 2:
                kinds[allowed[answer]] = kinds.get(allowed[answer], 0) + 1
        result.update(erlang_outside=outside, erlang_when_both=kinds)
        passed &= not outside
    result["passed"] = passed
    (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    raise SystemExit(not passed)


if __name__ == "__main__":
    main()
