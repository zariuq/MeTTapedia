/* The producer can be destroyed by a terminal transfer before the host
 * has installed its continuation. Retain only scalar receipt evidence. */
enum { PE_LOAN_SLOTS = 128 };
typedef struct {
    uint64_t cursor, branch, ticket;
    CettaOpenEquationStep step;
    bool terminal, consumed;
} PeCheckedLoan;

static _Thread_local PeCheckedLoan pe_checked_loans[PE_LOAN_SLOTS];

static uint64_t pe_checked_loan_issue(const CettaOpenEquationCursor *cursor,
                                      CettaOpenEquationStep step, Atom *value) {
    if (!CETTA_CHECK_ACTIVE(PE_CHECK_ROUTE) || !cetta_check_sample(PE_CHECK_ROUTE))
        return 0u;
    if (!cursor->port_loan_branch || !cursor->port_loan ||
        (step == CETTA_OPEN_EQUATION_ANSWER && !value) ||
        (step == CETTA_OPEN_EQUATION_HOST && !cursor->host_goal)) {
        pe_checked_count(CETTA_CHECK_POINT_PETTA_COMPILED_LOAN, PE_SHAPE);
        return 0u;
    }
    uint64_t ticket = cursor->port_loan;
    pe_checked_loans[ticket % PE_LOAN_SLOTS] = (PeCheckedLoan){
        .cursor = cursor->port_id, .branch = cursor->port_loan_branch,
        .ticket = ticket, .step = step, .terminal = cursor->host_terminal,
    };
    return ticket;
}

static void pe_checked_loan_accept(const uint64_t ids[4], const char *mode,
                                    bool owned_top) {
    if (!ids[3])
        return;
    PeCheckedLoan *issued = &pe_checked_loans[ids[3] % PE_LOAN_SLOTS];
    if (issued->ticket != ids[3]) {
        pe_checked_count(CETTA_CHECK_POINT_PETTA_COMPILED_LOAN, PE_RESOURCE);
        return;
    }
    bool completed = strcmp(mode, "unify") == 0 || strcmp(mode, "queued") == 0;
    const char *host_kind = issued->terminal && owned_top ? "transfer" : "host";
    bool kind = issued->step == CETTA_OPEN_EQUATION_ANSWER
        ? completed
        : issued->step == CETTA_OPEN_EQUATION_HOST && strcmp(mode, host_kind) == 0;
    PeCheckStatus verdict = !issued->consumed && kind &&
        issued->cursor == ids[0] && issued->branch == ids[1] && issued->ticket == ids[2]
        ? PE_EXACT : PE_WRONG;
    issued->consumed = true;
    pe_checked_count(CETTA_CHECK_POINT_PETTA_COMPILED_LOAN, verdict);
}

static void pe_checked_delivered(const uint64_t ids[4], const char *mode,
                                 bool owned_top) {
    if (pe_checked_fault("evicted-loan") && ids[3]) {
        pe_checked_loans[ids[3] % PE_LOAN_SLOTS].ticket += PE_LOAN_SLOTS;
        pe_checked_loan_accept(ids, mode, owned_top);
    } else if (pe_checked_fault("wrong-loan") || pe_checked_fault("wrong-branch")) {
        uint64_t wrong[4] = {ids[0], ids[1], ids[2], ids[3]};
        wrong[pe_checked_fault("wrong-loan") ? 2 : 1]++;
        pe_checked_loan_accept(wrong, mode, owned_top);
    } else if (pe_checked_fault("wrong-kind")) {
        pe_checked_loan_accept(ids, strcmp(mode, "transfer") == 0 ? "host" : "transfer", owned_top);
    } else {
        pe_checked_loan_accept(ids, mode, owned_top);
        if (pe_checked_fault("repeated-loan"))
            pe_checked_loan_accept(ids, mode, owned_top);
    }
}
