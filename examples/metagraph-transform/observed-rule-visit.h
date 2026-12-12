#ifndef CETTA_OBSERVED_RULE_VISIT_H
#define CETTA_OBSERVED_RULE_VISIT_H

#include "space.h"
#include "rule_binding.h"

#ifndef CETTA_CHECKED_EXECUTION_OFF
/* The selected native visit supplies its own rule frame before offering
 * the body. The caller observes that frame; it does not allocate another. */
CettaTermMatchStatus cetta_observed_rule_visit(const CettaRuleDescriptor *, Atom *,
    Arena *, QueryResultVisitor, void *, CettaCount *, CettaFrameIdentity *);
#endif

#endif
