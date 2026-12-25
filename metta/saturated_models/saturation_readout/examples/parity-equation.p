% The parity template with the transported equality s(z) = z: fire is forced.
cnf(collapse, axiom, s(z) = z).
cnf(even_zero, axiom, even(z)).
cnf(even_step, axiom, ( even(s(s(X))) | ~even(X) )).
cnf(odd_step, axiom, ( odd(s(X)) | ~even(X) )).
cnf(fire, axiom, ( fire | ~even(Y) | ~odd(Y) )).
cnf(pair_zero, axiom, ( pair(z,z) | ~fire )).
cnf(pair_step, axiom, ( pair(s(X),s(Y)) | ~pair(X,Y) )).
cnf(query_not_fire, negated_conjecture, ~fire).
