% clocked runs of a deterministic machine; h0,h1 = halted with output 0 / 1
cnf(run0, axiom, run(z,C) = C).
cnf(runs, axiom, run(s(T),C) = run(T,step(C))).
cnf(runh0, axiom, run(T,h0) = h0).
cnf(runh1, axiom, run(T,h1) = h1).
cnf(st0, axiom, step(h0) = h0).
cnf(st1, axiom, step(h1) = h1).
% a two-counter machine fragment that grows and shrinks (never needed by the argument)
cnf(m1, axiom, step(qa(X,Y)) = qb(c(X),Y)).
cnf(m2, axiom, step(qb(c(X),Y)) = qc(X,c(Y))).
cnf(m3, axiom, step(qb(o,Y)) = h0).
cnf(m4, axiom, step(qc(X,c(Y))) = qa(X,Y)).
cnf(m5, axiom, step(qc(X,o)) = h1).
cnf(dist, axiom, h0 != h1).
cnf(c1, axiom, run(T,C) != h0 | sep(C)).
cnf(c2, axiom, run(T,C) != h1 | ~sep(C)).
