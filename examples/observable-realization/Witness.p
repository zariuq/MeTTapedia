fof(first,axiom, valid(f(f(f(a))))).
fof(base,axiom, entry(b)).
fof(rule,axiom, ! [X]: (entry(X) => valid(X))).
fof(distinct,axiom, f(f(f(a))) != b).
fof(any,question, ? [X] : valid(X)).
