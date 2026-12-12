#ifndef HE_PREPARED_DELIVERY_PORT_H
#define HE_PREPARED_DELIVERY_PORT_H

#include "checked.h"
#include "owned_execution.h"
#include "prepared_pure_machine.h"

static inline bool he_prepared_delivery_enabled(void) {
    return CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_DELIVERY);
}

void he_prepared_delivery_bind(CettaOwnedExecution *, CettaPreparedPureAnswerCursor *);
void he_prepared_delivery_issue(const CettaPreparedPureAnswerCursor *,
    const CettaOwnedReturn *, CettaOwnedExecutionStep, CettaEvalCompletion);

CettaOwnedExecutionStep he_delivery_cetta_owned_execution_loan(
    CettaOwnedExecution *, const CettaOwnedReturn **);
bool he_delivery_cetta_owned_execution_accept(CettaOwnedExecution *);
CettaOwnedExecutionStep he_delivery_cetta_owned_execution_sequence(
    CettaOwnedExecution *, uint64_t, CettaOwnedReturnConsumer, void *);
void he_delivery_cetta_owned_execution_cancel(CettaOwnedExecution *);

#endif
