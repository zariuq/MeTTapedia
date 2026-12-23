% A relation used with both signs, and a constant that does not occur in an equation.
cnf(cover, axiom, r(X) | r(s(X))).
cnf(apart, axiom, ~ r(X) | ~ r(s(X))).
cnf(goal, negated_conjecture, r(c)).
