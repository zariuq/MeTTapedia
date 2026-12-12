"""Specialize the original admitted-rule visit only when selected to check."""

from build_he_checked_visit import append_rows, before
from build_petta_open_origin_observer import insert


EVAL_PIN = "b7fb70a9e647b48cd454265bbef31fb944ba1fc9751b801d6634b9cd9b5dd427"


def points(text):
    return append_rows(text, "(Row 33 HE_EQUATION_PLANNED_OFFER",
        '      (Row 34 HE_ADMITTED_COMPLETE EVALUATOR_HE_EQUATION_VISIT "admitted-complete" '
        '"complete ordered offers from the captured mixed-policy lease")\n'
        '      (Row 35 HE_ADMITTED_STOPPED EVALUATOR_HE_EQUATION_VISIT "admitted-stopped" '
        '"actual stopped prefix of an ordered captured lease")\n'
        '      (Row 36 HE_ADMITTED_RIGID_OFFER EVALUATOR_HE_EQUATION_VISIT "admitted-rigid-offer" '
        '"checked directional offer with protected caller variables")\n'
        '      (Row 37 HE_ADMITTED_NO_OBSERVATION EVALUATOR_HE_EQUATION_VISIT '
        '"admitted-no-observation" "reference recorder was unavailable")')


def space_ports(text):
    first = text.index("CettaTermMatchStatus query_rule_visit(")
    split = text.index("CettaCount query_equation_visit(", first)
    last = text.index("CettaCount query_equations_visit_singleton(", split)
    rigid = insert(text[first:split], "CettaTermMatchStatus query_rule_visit(",
                   "CettaTermMatchStatus cetta_observed_rule_visit(")
    rigid = insert(rigid, "    CettaCount *emitted) {",
                   "    CettaCount *emitted, CettaFrameIdentity *observed) {")
    rigid = before(rigid, "    Bindings environment;", "    *observed = epoch;\n")
    ordinary = insert(text[split:last], "CettaCount query_equation_visit(",
                      "CettaCount he_admitted_equation_visit(")
    ordinary = insert(ordinary, "QueryResultVisitor visitor, void *ctx) {",
                      "QueryResultVisitor visitor, void *ctx, CettaFrameIdentity *observed) {")
    ordinary = before(ordinary, "    (void)query_equation_emit_decoded_epoch(",
                      "    *observed = cetta_frame_identity_scope_fresh(&frame_identity_scope);\n")
    ordinary = insert(ordinary, "cetta_frame_identity_scope_fresh(&frame_identity_scope), NULL, &sink);",
                      "*observed, NULL, &sink);")
    return (text[:last] + '#ifndef CETTA_CHECKED_EXECUTION_OFF\n#include "he-admitted-check.h"\n'
            + rigid + ordinary + "#endif\n\n" + text[last:]
            + '\n#include "he-admitted-check.inc"\n')


def eval_port(text):
    start = "static CettaCount eval_admitted_rules_visit(Space *space, Atom *query, Arena *arena,"
    end = "static __attribute__((noinline, cold)) CettaCount eval_alias_equations_visit("
    original = text[text.index(start):text.index(end)]
    checked = insert(original, start,
        "static __attribute__((noinline, cold)) CettaCount eval_he_admitted_observed(Space *space,\n"
        "    Atom *query, Arena *arena,")
    checked = before(checked, "    PettaCandidateSnapshotLease lease = {0};",
        """    HeAdmittedCheck *check = he_admitted_begin();
    if (!check)
        return eval_admitted_rules_visit(space, query, arena, forms, visitor, context);
""")
    checked = insert(checked,
        "        captured = petta_rule_snapshot_lease(space, atom_head_symbol_id(query), forms, &lease);",
        "        captured = petta_rule_snapshot_lease(space, atom_head_symbol_id(query), forms, &lease);\n"
        "        he_admitted_snapshot(check, space, query, forms, captured);")
    checked = insert(checked, "    RuleResultForward forward = {visitor, context, false};",
        "    HeAdmittedForward port = {.forward = {visitor, context, false}, .check = check};")
    checked = insert(checked, "captured && !forward.stopped && i < lease.len",
        "captured && !port.forward.stopped && i < lease.len")
    checked = before(checked, "        if (rule.binding == CETTA_RULE_BIND_UNIFY) {",
        """        port.source = lease.items[i].occurrence;
        port.rigid = rule.binding == CETTA_RULE_BIND_HEAD;
        port.frame = (CettaFrameIdentity){0};
""")
    checked = insert(checked, """            count += query_equation_visit(rule.source, query, arena,
                                           eval_rule_result_forward, &forward);""",
        """            count += he_admitted_equation_visit(rule.source, query, arena,
                                           eval_he_admitted_forward, &port, &port.frame);""")
    checked = insert(checked, """            status = query_rule_visit(&rule, query, arena,
                eval_rule_result_forward, &forward, &emitted);""",
        """            status = cetta_observed_rule_visit(&rule, query, arena,
                eval_he_admitted_forward, &port, &emitted, &port.frame);""")
    checked = before(checked, "    return count;",
        "    he_admitted_end(check, port.forward.stopped, count, status);\n")
    splice = """#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "checked.h"
#include "he-admitted-check.h"

typedef struct {
    RuleResultForward forward;
    HeAdmittedCheck *check;
    SpaceEquationOccurrenceId source;
    CettaFrameIdentity frame;
    bool rigid;
} HeAdmittedForward;

static bool eval_he_admitted_forward(Atom *body, const Bindings *bindings, void *raw) {
    HeAdmittedForward *port = raw;
    he_admitted_offer(port->check, port->source, port->rigid, port->frame, body, bindings);
    return eval_rule_result_forward(body, bindings, &port->forward);
}

""" + checked + """
static inline CettaCount he_admitted_entry(Space *space, Atom *query, Arena *arena,
    unsigned forms, QueryResultVisitor visitor, void *context) {
    if (CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_EQUATION_VISIT))
        return eval_he_admitted_observed(space, query, arena, forms, visitor, context);
    return eval_admitted_rules_visit(space, query, arena, forms, visitor, context);
}

#ifdef HE_ADMITTED_LINK_FIXTURE
CettaCount he_admitted_link_fixture(Space *space, Atom *query, Arena *arena,
    unsigned forms, QueryResultVisitor visitor, void *context) {
    return he_admitted_entry(space, query, arena, forms, visitor, context);
}
#endif
#else
#define he_admitted_entry eval_admitted_rules_visit
#endif

"""
    target = "        return eval_admitted_rules_visit(space, query, arena, forms, visitor, context);"
    text = insert(text, target,
        "        return he_admitted_entry(space, query, arena, forms, visitor, context);")
    # Keep authored assertion locations and compile-out source tokens exact.
    resumes = text.count("\n", 0, text.index(end)) + 1
    return '#line 1 "src/eval.c"\n' + before(
        text, end, splice + f'#line {resumes} "src/eval.c"\n')
