% The revision of the parity template: odd(z) is added, so fire holds and pair is the diagonal.
cnf(odd_zero, axiom, odd(z)).
cnf(even_zero, axiom, even(z)).
cnf(even_step, axiom, ( even(s(s(X))) | ~even(X) )).
cnf(odd_step, axiom, ( odd(s(X)) | ~even(X) )).
cnf(fire, axiom, ( fire | ~even(Y) | ~odd(Y) )).
cnf(pair_zero, axiom, ( pair(z,z) | ~fire )).
cnf(pair_step, axiom, ( pair(s(X),s(Y)) | ~pair(X,Y) )).
