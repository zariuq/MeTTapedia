"""Splice private observers into the pinned prepared return/accept boundaries."""
import re

from build_he_checked_visit import append_rows
from build_petta_open_origin_observer import insert


OWNED_PIN = "39fea58db4ab57321195cce5f653d23bd53ff3d142332d34faee85470f3259e8"
ADAPTER_PIN = "0c7b0d5a4501e7f7d66458530e55c565c9adcbe622e2eea4b5f0c9bf09f975c5"


def guarded(code):
    return "#ifndef CETTA_CHECKED_EXECUTION_OFF\n" + code + "#endif\n"


def rows(table):
    table = append_rows(table, "(Row 9 HE_PREPARED_ATTEMPTS",
        '      (Row 10 HE_PREPARED_DELIVERY "he-prepared-delivery" sequence none identity '
        '"original typed loans, consumer refusal, acceptance and final authority")')
    table = append_rows(table, "(Row HE_PREPARED_ATTEMPTS PREPARED_SOURCE_UNCOVERED",
        '      (Row HE_PREPARED_DELIVERY RESOURCE)\n'
        '      (Row HE_PREPARED_DELIVERY PREPARED_SOURCE_UNCOVERED)')
    table = append_rows(table, "HE_PREPARED_ATTEMPTS fast fast true false true false flag",
        '      (Row 10 EVALUATOR_HE_PREPARED_DELIVERY "evaluator.he-prepared-delivery" evaluator\n'
        '        "actual prepared HE producer and its owned execution borrower"\n'
        '        "compare synchronous issued packet, retained occurrence, and acceptance-time authority"\n'
        '        "NativeCallReturn and NativeCallDeliveryAudit; no replay or new scheduling authority"\n'
        '        HE_PREPARED_DELIVERY fast fast true false true false flag)')
    return append_rows(table, "(Row 49 HE_PREPARED_HEAD_DEFER",
        '      (Row 50 HE_DELIVERY_INSTALL EVALUATOR_HE_PREPARED_DELIVERY "install" '
        '"the original typed return becomes the actual pending loan")\n'
        '      (Row 51 HE_DELIVERY_RETAIN EVALUATOR_HE_PREPARED_DELIVERY "retained" '
        '"a declined consumer leaves the same occurrence pending")\n'
        '      (Row 52 HE_DELIVERY_ACCEPT EVALUATOR_HE_PREPARED_DELIVERY "accept" '
        '"an original occurrence is accepted once with its role intact")\n'
        '      (Row 53 HE_DELIVERY_CLOSURE EVALUATOR_HE_PREPARED_DELIVERY "closure" '
        '"accepted final authorization, not merely an offered final flag")\n'
        '      (Row 54 HE_DELIVERY_STOP EVALUATOR_HE_PREPARED_DELIVERY "stop" '
        '"a producer stop is neither an accepted loan nor an implicit exhaustion")')


def owned(text, renames):
    text = insert(text, '#include <string.h>\n', '#include <string.h>\n' +
                  guarded('#include "he-prepared-delivery-owner.inc"\n'))
    pull = """        CettaOwnedReturn returned = {0};
        CettaOwnedExecutionStep step = execution->next("""
    text = insert(text, pull, pull.replace("        CettaOwnedExecutionStep", guarded(
        "        HdPull delivery;\n        hd_begin(&delivery, execution, &returned);\n") +
        "        CettaOwnedExecutionStep"))
    terminal = "            execution->terminal = step != CETTA_OWNED_EXECUTION_PAUSED;\n"
    text = insert(text, terminal, terminal +
                  guarded("            hd_end(&delivery, execution, step);\n"))
    installed = "        execution->pending = returned;\n        execution->has_pending = true;\n"
    text = insert(text, installed, installed +
                  guarded("        hd_end(&delivery, execution, step);\n"))
    before = "static inline void owned_execution_accept(CettaOwnedExecution *execution) {\n"
    text = insert(text, before, before + guarded(
        "    bool consulted = false, current = false;\n"))
    authority = "         execution->final_is_current(execution->computation));\n"
    text = insert(text, authority,
        guarded("         (consulted = true, current = execution->final_is_current(execution->computation)));\n"
                "    HdAcceptance receipt = hd_start_accept(execution, consulted, current);\n")
        .replace("#endif\n", "#else\n" + authority + "#endif\n"))
    done = """        execution->terminal = true;
    }
}

CettaOwnedExecutionStep cetta_owned_execution_loan("""
    text = insert(text, done, done.replace("    }\n}", "    }\n" +
                  guarded("    hd_finish_accept(execution, receipt);\n") + "}"))
    refused = """        if (!consume(consumer, &execution->pending)) {
            execution->stop = CETTA_OWNED_EXECUTION_PAUSED;
            return execution->stop;
        }"""
    text = insert(text, refused, refused.replace("            return execution->stop;", guarded(
        "            hd_refuse(execution);\n") + "            return execution->stop;"))
    cancel = """void cetta_owned_execution_cancel(CettaOwnedExecution *execution) {
    if (!execution)
        return;
"""
    return guarded(renames) + insert(text, cancel, cancel + guarded("    hd_cancel(execution);\n"))


def producer(text):
    first = text.index("CettaOwnedExecutionStep cetta_prepared_pure_answer_cursor_return(")
    last = text.index("static void prepared_pure_answer_owned_release", first)
    seams = 0

    def observe(match):
        nonlocal seams
        seams += 1
        leading, step = match.groups()
        # Some returns are under an unbraced if; the hook must stay one statement.
        return ("#ifndef CETTA_CHECKED_EXECUTION_OFF\n" +
                f"{leading}return (he_prepared_delivery_issue(cursor, returned, {step}, *completion),\n"
                f"{leading}        {step});\n#else\n{match[0]}\n#endif")

    body = re.sub(r"^( +)return (CETTA_OWNED_EXECUTION_[A-Z]+);$",
                  observe, text[first:last], flags=re.M)
    if seams != 7:
        raise ValueError(f"review the {seams} native prepared return/stop seams")
    text = text[:first] + body + text[last:]
    exact = "    execution->final_is_current = prepared_pure_answer_final_is_current;\n"
    text = insert(text, exact, exact + guarded(
        "    if (cursor && trail_producer(cursor->program))\n"
        "        he_prepared_delivery_bind(execution, cursor);\n"))
    names = '#include "prepared-observed-symbols.h"\n'
    return insert(text, names, names + '#include "he-prepared-delivery-port.h"\n')


DISPATCH = """#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "he-prepared-delivery-port.h"
#define HE_DELIVERY_SEQUENCE (he_prepared_delivery_enabled() ? \
    he_delivery_cetta_owned_execution_sequence : cetta_owned_execution_sequence)
#define HE_DELIVERY_CANCEL (he_prepared_delivery_enabled() ? \
    he_delivery_cetta_owned_execution_cancel : cetta_owned_execution_cancel)
#else
#define HE_DELIVERY_SEQUENCE cetta_owned_execution_sequence
#define HE_DELIVERY_CANCEL cetta_owned_execution_cancel
#endif
"""


def adapter(text):
    # Only the owned prepared producer uses the separate loop. Residual and
    # native helper executions keep their unobserved, distinct roles.
    point = "    answers->execution.final_is_current = eval_owned_answers_final_is_current;\n"
    text = insert(text, point, point + guarded(
        "    if (answers->adapter.language == CETTA_LANGUAGE_HE)\n"
        "        he_prepared_delivery_bind(&answers->execution, cursor);\n"))
    text = text.replace("cetta_owned_execution_sequence(\n        &answers.execution,",
                        "HE_DELIVERY_SEQUENCE(\n        &answers.execution,")
    text = text.replace("cetta_owned_execution_sequence(&answers.execution,",
                        "HE_DELIVERY_SEQUENCE(&answers.execution,")
    if text.count("HE_DELIVERY_SEQUENCE") != 3:
        raise ValueError("review the lexical prepared consumer sites")
    return insert(text, "cetta_owned_execution_cancel(&answers->execution);",
                  "HE_DELIVERY_CANCEL(&answers->execution);")


def evaluator(text, original):
    point = "            execution.final_is_current = eval_owned_answers_final_is_current;\n"
    resume = original.count("\n", 0, original.index(point) + len(point)) + 1
    text = insert(text, point, point + guarded(
        "            if (plan.language_id == CETTA_LANGUAGE_HE)\n"
        "                he_prepared_delivery_bind(&execution, cursor);\n") +
        f'#line {resume} "src/eval.c"\n')
    start = """            CettaOwnedExecutionStep step = cetta_owned_execution_sequence(&execution,
                1u, prepared_pure_answer_buffer_return, &buffer);"""
    text = insert(text, start, start.replace("cetta_owned_execution_sequence", "HE_DELIVERY_SEQUENCE"))
    stop = """        tail_call_count = cetta_prepared_pure_answer_cursor_tail_call_count(cursor);
        cetta_owned_execution_cancel(&execution);"""
    return insert(text, stop, stop.replace("cetta_owned_execution_cancel", "HE_DELIVERY_CANCEL"))
