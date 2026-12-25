% The parity template: even and odd are infinite, fire is absent.
cnf(even_zero, axiom, even(z)).
cnf(even_step, axiom, ( even(s(s(X))) | ~even(X) )).
cnf(odd_step, axiom, ( odd(s(X)) | ~even(X) )).
cnf(fire, axiom, ( fire | ~even(Y) | ~odd(Y) )).
cnf(pair_zero, axiom, ( pair(z,z) | ~fire )).
cnf(pair_step, axiom, ( pair(s(X),s(Y)) | ~pair(X,Y) )).
