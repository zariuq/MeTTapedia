% Different names may denote the same element; repeated variables must be joined.
cnf(same, axiom, a = b).
cnf(diag, axiom, f(X,X) = a).
cnf(off, axiom, X = Y | f(X,Y) != b).
cnf(rel, axiom, ~ q(X,X) | q(X,f(X,Y))).
cnf(some, axiom, q(a,b)).
cnf(goal, negated_conjecture, f(b,c) != a).
