module

public import Mettapedia.Logic.Prolog.ReaderProgram

/-!
# The PeTTa type-clause source profile

Load the clause order and control of the mainline type predicates into
the source interpreter. The small prelude is the single-pattern space
match, relational append, and the recursive specialization of `maplist`
to `get-type`. Nothing here executes a type query on a separate evaluator.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeLibrary

open Mettapedia.Logic.Prolog

def source : String := r#"
match(Space, [Rel|Args], Output, Result) :-
    Term =.. [Space,Rel|Args], call(Term), \+ cyclic_term(Output), Result = Output.

append([], Ys, Ys).
append([X|Xs], Ys, [X|Zs]) :- append(Xs, Ys, Zs).

petta_type_pairs([], []).
petta_type_pairs([X|Xs], [T|Ts]) :- 'get-type'(X,T), petta_type_pairs(Xs,Ts).

get_function_type([F|Args], T) :- nonvar(F), match('&self', [':',F,['->'|Ts]], _, _),
    append(As,[T0],Ts), checked_args(As, Args, As1, Args1),
    T = T0, petta_type_pairs(Args1, As1).

checked_args([], [], [], []).
checked_args([A|As], [X|Xs], Bs, Ys) :-
    ( A == '%Undefined%' -> Bs = Bs1, Ys = Ys1 ; Bs = [A|Bs1], Ys = [X|Ys1] ),
    checked_args(As, Xs, Bs1, Ys1).

'get-type'(X, T) :-
    ( var(T) -> ( get_type_candidate(X, T0) *-> T = T0 ; T = '%Undefined%' )
    ; T == '%Undefined%' -> ( \+ get_type_candidate(X, _) -> true ; get_type_candidate(X, T) )
    ; get_type_candidate(X, T) ).

get_type_candidate(X, T) :- number(X), !, T = 'Number'.
get_type_candidate(X, _) :- var(X), !.
get_type_candidate(X, T) :- string(X), !, T = 'String'.
get_type_candidate(true, T) :- !, T = 'Bool'.
get_type_candidate(false, T) :- !, T = 'Bool'.
get_type_candidate(X, T) :- get_function_type(X,T).
get_type_candidate(X, T) :- \+ get_function_type(X, _), is_list(X), petta_type_pairs(X,T).
get_type_candidate(X, T) :- match('&self', [':',X,T], T, _).

'get-metatype'(X, 'Variable') :- var(X), !.
'get-metatype'(X, 'Grounded') :- number(X), !.
'get-metatype'(X, 'Grounded') :- string(X), !.
'get-metatype'(true, 'Grounded') :- !.
'get-metatype'(false, 'Grounded') :- !.
'get-metatype'(X, 'Grounded') :- atom(X), fun(X), !.
'get-metatype'(X, 'Expression') :- is_list(X), !.
'get-metatype'(X, 'Symbol') :- atom(X), !.
"#

def load : Except (ReaderProgram.Error (ReaderDirective.Error Unit)) SourceSignature.Program :=
  (ReaderProgram.loadSourceWith (ReaderDirective.effectWith (fun _ => .ok [])) ReaderOperator.defaults source).map
    ReaderProgram.Result.program

end Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeLibrary
