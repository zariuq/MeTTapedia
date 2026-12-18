fof(individual,axiom,valid(f(f(f(a))))).
fof(others,axiom,(valid(b) | valid(a))).
fof(distinct,axiom,(f(f(f(a))) != b & f(f(f(a))) != a & b != a)).
fof(any,question,? [X]:valid(X)).
