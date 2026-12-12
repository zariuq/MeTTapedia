#ifndef CETTA_HE_ADMITTED_CHECK_H
#define CETTA_HE_ADMITTED_CHECK_H

#include "observed-rule-visit.h"

#ifndef CETTA_CHECKED_EXECUTION_OFF
typedef struct HeAdmittedCheck HeAdmittedCheck;

HeAdmittedCheck *he_admitted_begin(void);
void he_admitted_snapshot(HeAdmittedCheck *, Space *, const Atom *, unsigned, bool);
void he_admitted_offer(HeAdmittedCheck *, SpaceEquationOccurrenceId, bool,
                       CettaFrameIdentity, const Atom *, const Bindings *);
void he_admitted_end(HeAdmittedCheck *, bool, CettaCount, CettaTermMatchStatus);
CettaCount he_admitted_equation_visit(Atom *, Atom *, Arena *, QueryResultVisitor,
                                      void *, CettaFrameIdentity *);
#endif

#endif
