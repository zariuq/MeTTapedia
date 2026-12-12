% Observe an original, compiled PeTTa call in an isolated SWI process.
% Run once per demand and input mode in a fresh guest space.
:- use_module(library(readutil)).
:- use_module(library(http/json)).
:- multifile user:prolog_trace_interception/4.
:- dynamic recorded_port/1.

% The hook never calls a guest goal, changes a frame, or saves a frame
% reference. Only ground events are copied out of the debugger.
user:prolog_trace_interception(Port, Frame, _, continue) :-
    ( observed_port(Port, Frame, Event) -> assertz(recorded_port(Event)) ; true ).

observed_port(Port, Frame, Event) :-
    prolog_frame_attribute(Frame, predicate_indicator, PI),
    strip_module(PI, _, Indicator),
    ( Indicator == 'head-choice'/1 -> head_port(Port, Frame, Event)
    ; Indicator == 'add-atom'/3, Port == exit,
      prolog_frame_attribute(Frame, argument(2), Value),
      member(Name, [first,published,resumed,failed]), Value == [Name],
      Event = write(Name)
    ).

head_port(call, _, call).
head_port(exit, Frame, yield(ClauseNumber, Input)) :-
    prolog_frame_attribute(Frame, clause, Ref),
    % SWI's physical clause reference and its predicate-local ordinal;
    % this ordinal is not an index into a MeTTa space containing facts.
    nth_clause('head-choice'(_), ClauseNumber, Ref),
    translated_from(Ref, [=,['head-choice'],_]),
    prolog_frame_attribute(Frame, argument(1), Actual),
    ( ground(Actual) -> copy_term(Actual, Input) ; Input = open ).
head_port(redo(_), _, redo).
head_port(fail, _, fail).

expected(all, [yes,yes],
    [call,write(first),yield(1,cooked),write(published),redo,write(resumed),yield(2,cooked),
     write(published),redo,write(failed),fail]).
expected(first, [yes], [call,write(first),yield(1,cooked),write(published)]).

ask(all, Input, Answers) :- findall(Input-A, 'run-head'(Input, A), Answers).
ask(first, Input, [Input-A]) :- once('run-head'(Input, A)).

common(write(S), E) :- atom_concat('write:', S, E).
common(yield(_,S), E) :- atom_concat('yield:', S, E).
common(S,S) :- atom(S).
input(ground, cooked).
input(open, _).

check(Source, Fixture, Mode, InputMode) :-
    ensure_loaded(Source),
    read_file_to_string(Fixture, Text, []),
    % Use the fixture's own declarations and space allocation. Its later
    % printed queries are separate observers; they are not called here.
    once(sub_string(Text, Prefix, _, _, "!(collapse (run-head cooked))")),
    sub_string(Text, 0, Prefix, _, Declarations),
    process_metta_string(Declarations, _),
    leash(-all), visible(+all),
    input(InputMode, Input),
    setup_call_cleanup(trace, ask(Mode, Input, Pairs), notrace),
    pairs_keys_values(Pairs, Bindings, Answers),
    findall(Event, recorded_port(Event), Events),
    expected(Mode, WantedAnswers, WantedEvents),
    ( Answers == WantedAnswers, Events == WantedEvents ->
      maplist(common, Events, Common),
      json_write_dict(current_output, _{demand:Mode,input:InputMode,answers:Answers,bindings:Bindings,events:Common}, [width(0)]), nl
    ; throw(error(unexpected_head_trace(Mode,Answers,Events,WantedAnswers,WantedEvents),_)) ).

:- initialization(main, main).
main :- current_prolog_flag(argv, [Source, Fixture, Mode, Input, '--silent']), check(Source, Fixture, Mode, Input).

