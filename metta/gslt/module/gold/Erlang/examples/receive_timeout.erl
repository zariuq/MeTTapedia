%% Timelines of `receive M when M is accepted -> ... after T -> ... end`, for a machine with one scheduler.
%% A timeline is a limit and a list of batches. What a batch holds happens while the process cannot run: the
%% driver has high priority and stays busy. Then the driver sleeps, and the process gets time to run. The first
%% batch comes before the receive begins. A limit of N units ends between N - 1 and N units of time.
-module(receive_timeout).
-export([main/1]).

limit(_, 0) -> 0;
limit(Unit, N) -> N * Unit - Unit div 2.

now_ms() -> erlang:monotonic_time(millisecond).

busy(Until) ->
    case now_ms() >= Until of true -> ok; false -> busy(Until) end.

rest() -> receive Message -> [Message | rest()] after 0 -> [] end.

receiver(Parent, After) ->
    receive go -> ok end,
    Answer = receive {a, N} -> {received, {a, N}} after After -> timeout end,
    Parent ! {self(), Answer, rest()}.

happen(Unit, _, tick) -> busy(now_ms() + Unit);
happen(_, Pid, Message) -> Pid ! Message.

timeline(Unit, {Limit, [First | Later]}) ->
    Self = self(),
    Pid = spawn(fun() -> receiver(Self, limit(Unit, Limit)) end),
    [happen(Unit, Pid, Event) || Event <- First],
    Pid ! go,
    timer:sleep(2),
    [begin [happen(Unit, Pid, Event) || Event <- Batch], timer:sleep(2) end || Batch <- Later],
    receive {Pid, Answer, Rest} -> {Answer, Rest}
    after 0 -> exit(Pid, kill), asleep end.

main([Unit, In, Out]) ->
    1 = erlang:system_info(schedulers_online),
    process_flag(priority, high),
    {ok, Lines} = file:consult(In),
    {ok, File} = file:open(Out, [write]),
    [io:format(File, "~0p.~n", [{Line, timeline(list_to_integer(Unit), Line)}]) || Line <- Lines],
    ok = file:close(File),
    halt(0).
