% Inspect actual clause references across the guest's catalogue edit.
% This never calls an old body again to manufacture the retry.
:- initialization(main, main).

installed(Refs) :- findall(Ref, clause('outer-recipe'(_), _, Ref), Refs).

main :-
    current_prolog_flag(argv, [Source,'--silent']),
    ensure_loaded(Source),
    once(process_metta_string("(= (outer-recipe) (quote editor)) (= (outer-recipe) (flag a))", _)),
    installed([_,Before]),
    clause('outer-recipe'(Old), OldBody, Before),
    findall(X, ('outer-recipe'(X), (X == editor ->
        once(process_metta_string("!(add-atom &self (= (flag $x) (active $x)))",_)) ; true)), During),
    installed([_,After]),
    clause('outer-recipe'(New), NewBody, After),
    findall(X, 'outer-recipe'(X), Fresh),
    ( Before \== After, During == [editor,[flag,a]], Fresh == [editor,[active,a]],
      \+ ((Old,OldBody) =@= (New,NewBody))
    -> write_term(old_clause(Old,OldBody),[quoted(true)]), nl,
       write_term(new_clause(New,NewBody),[quoted(true)]), nl,
       writeln('the pending choice used the earlier clause; the fresh call used its replacement')
    ; throw(error(unexpected_clause_replacement(During,Fresh),_)) ).

