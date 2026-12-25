% Exactly one of two routes is authorized. Route a adds odd(z), route b adds even(s(z)).
% fire holds on both routes, by different derivations; odd(z) holds only on route a.
cnf(route, axiom, ( route_a | route_b )).
cnf(one_route, axiom, ( ~route_a | ~route_b )).
cnf(route_a_odd, axiom, ( odd(z) | ~route_a )).
cnf(route_b_even, axiom, ( even(s(z)) | ~route_b )).
cnf(even_zero, axiom, even(z)).
cnf(even_step, axiom, ( even(s(s(X))) | ~even(X) )).
cnf(odd_step, axiom, ( odd(s(X)) | ~even(X) )).
cnf(fire, axiom, ( fire | ~even(Y) | ~odd(Y) )).
cnf(pair_zero, axiom, ( pair(z,z) | ~fire )).
cnf(pair_step, axiom, ( pair(s(X),s(Y)) | ~pair(X,Y) )).
