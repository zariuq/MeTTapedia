module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.CollectionsOfAnswers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PartsOfLanguages

/-!
# Goals whose answers are known, and what a collection of them comes to

Some goals only look things up: a call of a procedure that has nothing but facts, and one such call
after the other. Which answers they give, and in which order, is known without a search
(`Gives`): those of one goal after the other are the answers of the second for each answer of the
first.

**Then a collection of these answers need not be made by a search either** (`In.folds`). The collector
is run over the answers in their order, and the program goes on with the end of the collection. What is
seen is the same, and at least two steps are saved for each answer. How many steps the search would have
made does not matter, nor does how the answers were found. If the collector finds an error in one of the
answers, it is raised there, and what comes after it does not matter (`In.raises_known`).

## What is proved

* `Gives.nil`, `Gives.of_split`, `Gives.append`: how the answers of goals are put together.
* `EndsWith.shows`, `EndsWith.reaches`: goals that end by themselves show just their answers when they
  are asked by themselves, and each of them comes first once, when those before it have been shown.
* `KnownAnswers.of_part`: the goals may belong to a small language, which is a part of the one in which
  the collection is made. What they give is found out in the small language alone, for the program that
  is in force when the collection is opened.
* `In.gathers_known`: the search with a collection of such goals comes to the end of the collection with
  just these answers.
* **`In.folds`**: it may go on there at once.

## What is assumed

The goals show nothing, and do the same after the collection has got some answers. So a call that
writes, or adds a clause, is not such a goal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation
open Mettapedia.Algebra.Collections (Collector)

section Known

variable {G : Type → Type} [Scoped G] {σ ω ε : Type} {L : GoalLanguage G σ ω ε} {u v : List ℕ}
  {found : List ω} {n n' : ℕ} {c c' d : Waiting (Agenda G σ) ω}
  {answers answers' : List (List ℕ × σ)}

/-! ## Searches that end, put together -/

/-- What ends in one part of the search ends there beside other branches, and then these are left. -/
theorem EndsWith.beside (above : u <+: v) (first : EndsWith L v found n c answers)
    (second : EndsWith L u found n' d answers') (outside : ∀ e ∈ d, ¬ v <+: e.1) :
    ∃ k, EndsWith L u found k (c ++ d) (answers ++ answers') := by
  induction first with
  | nil => exact ⟨n', second⟩
  | answer _ ih =>
      obtain ⟨k, ends⟩ := ih
      exact ⟨0, .answer ends⟩
  | step inner _ ih =>
      obtain ⟨k, ends⟩ := ih
      have one := inner.within above [] outside
      rw [continued_nil, continued_nil] at one
      exact ⟨k + 1, .step one ends⟩

/-- **Goals after others**: `K` is done for each answer of the goals before, in their order. -/
theorem EndsWith.behind {K : List (G (List ℕ))} {more : List ℕ × σ → List (List ℕ × σ)}
    (ends : EndsWith L u found n c answers) (separate : Separate c) (inside : ∀ e ∈ c, u <+: e.1)
    (later : ∀ r ∈ answers, ∃ k, EndsWith L r.1 found k [(r.1, .inr ⟨K, r.2⟩)] (more r)) :
    ∃ k, EndsWith L u found k (c.map (continuedBy K)) (answers.flatMap more) := by
  induction ends with
  | nil => exact ⟨0, .nil⟩
  | @answer n w τ c answers _ ih =>
      obtain ⟨apart, others⟩ := List.pairwise_cons.mp separate
      obtain ⟨k, first⟩ := later (w, τ) (List.mem_cons_self ..)
      obtain ⟨k', rest⟩ := ih others (fun e member => inside e (List.mem_cons_of_mem _ member))
        fun r member => later r (List.mem_cons_of_mem _ member)
      refine first.beside (inside _ (List.mem_cons_self ..)) rest fun e member => ?_
      obtain ⟨e', there, rfl⟩ := List.mem_map.mp member
      exact (apart e' there).1
  | @step n c c' answers inner _ ih =>
      obtain ⟨k, rest⟩ := ih (inner.separate separate)
        (fun e member =>
          let ⟨e₀, there, above⟩ := inner.descends e member
          (inside e₀ there).trans above) later
      have one := inner.within List.prefix_rfl K (others := []) (by simp)
      rw [List.append_nil, List.append_nil] at one
      exact ⟨k + 1, .step one rest⟩

/-! ## The answers of some goals -/

/-- **The goals give the answers `xs`, in this order**, after `found` has been shown: wherever they are
searched by themselves, the search ends, shows nothing and raises no error, and leaves these answers. -/
def Gives (L : GoalLanguage G σ ω ε) (found : List ω) (goals : List (G (List ℕ))) (τ : σ)
    (xs : List σ) : Prop :=
  ∀ u : List ℕ, ∃ n answers, EndsWith L u found n [(u, .inr ⟨goals, τ⟩)] answers ∧
    answers.map Prod.snd = xs

variable {goals K : List (G (List ℕ))} {τ : σ} {xs : List σ}

/-- No goals give one answer. -/
theorem Gives.nil : Gives L found [] τ [τ] := fun u => ⟨0, [(u, τ)], .answer .nil, rfl⟩

/-- **One goal after the other**: the answers of the second for each answer of the first. -/
theorem Gives.append {ys : σ → List σ} (first : Gives L found goals τ xs)
    (later : ∀ x ∈ xs, Gives L found K x (ys x)) :
    Gives L found (goals ++ K) τ (xs.flatMap ys) := by
  intro u
  obtain ⟨n, answers, ends, rfl⟩ := first u
  have each : ∀ r : List ℕ × σ, ∃ rs : List (List ℕ × σ), r ∈ answers →
      (∃ k, EndsWith L r.1 found k [(r.1, .inr ⟨K, r.2⟩)] rs) ∧ rs.map Prod.snd = ys r.2 := by
    intro r
    by_cases member : r ∈ answers
    · obtain ⟨k, rs, ends, same⟩ := later r.2 (List.mem_map.mpr ⟨r, member, rfl⟩) r.1
      exact ⟨rs, fun _ => ⟨⟨k, ends⟩, same⟩⟩
    · exact ⟨[], fun there => absurd there member⟩
  choose more right using each
  obtain ⟨k, whole⟩ := ends.behind (K := K) (more := more) (List.pairwise_singleton ..)
    (by simp) fun r member => (right r member).1
  refine ⟨k, answers.flatMap more, whole, ?_⟩
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun r member => (right r member).2

/-- **A goal that divides the search gives the answers of its branches**, one branch after the other.
None of the branches names a scope of its own. -/
theorem Gives.of_split {ι : Type*} {a : G (List ℕ)} {branches : List ι}
    {goals : ι → List (G (List ℕ))} {store : ι → σ} {gives : ι → List σ}
    (act : L.act found (List ℕ) a τ =
      .split (branches.map fun i => .inr ⟨(goals i).map (rename some), store i⟩))
    (each : ∀ i ∈ branches, Gives L found (goals i) (store i) (gives i)) :
    Gives L found [a] τ (branches.flatMap gives) := by
  intro u
  have placed : ∀ i, ∃ n answers, EndsWith L u found n
      (addresses.place u i (branches.map fun i =>
        (.inr ⟨(goals i).map (rename some), store i⟩ : ω ⊕ Agenda G σ (Option (List ℕ))))) answers ∧
          answers.map Prod.snd = branches.flatMap gives := by
    clear act
    induction branches with
    | nil => exact fun i => ⟨0, [], .nil, rfl⟩
    | cons b branches ih =>
        intro i
        obtain ⟨n, answers, first, same⟩ := each b (List.mem_cons_self ..) (u ++ [i])
        obtain ⟨n', answers', rest, same'⟩ :=
          ih (fun b member => each b (List.mem_cons_of_mem _ member)) (i + 1)
        have back : ((goals b).map (rename some)).map (rename (addresses.inSplit u)) = goals b := by
          rw [map_rename_rename]
          exact map_rename_id (goals b)
        obtain ⟨k, whole⟩ := first.beside (List.prefix_append u [i]) rest fun e member =>
          ((Beside.place u i _).apart e member).1
        refine ⟨k, answers ++ answers', ?_, by simp [same, same']⟩
        have shape : addresses.place u i ((b :: branches).map fun i =>
            (.inr ⟨(goals i).map (rename some), store i⟩ : ω ⊕ Agenda G σ (Option (List ℕ)))) =
              (u ++ [i], .inr ⟨goals b, store b⟩) :: addresses.place u (i + 1) (branches.map
                fun i => (.inr ⟨(goals i).map (rename some), store i⟩ :
                  ω ⊕ Agenda G σ (Option (List ℕ)))) := by
          change (u ++ [i], Sum.inr (⟨((goals b).map (rename some)).map
            (rename (addresses.inSplit u)), store b⟩ : Agenda G σ (List ℕ))) :: _ = _
          rw [back]
        rw [shape]
        exact whole
  obtain ⟨n, answers, ends, same⟩ := placed 0
  have rules : L.rules found (List ℕ) ⟨[a], τ⟩ =
      .split (branches.map fun i => .inr ⟨(goals i).map (rename some), store i⟩) := by
    change L.andThen [] (L.act found (List ℕ) a τ) = _
    rw [L.andThen_nil, act]
  refine ⟨n + 1, answers, .step (.intro (fun s b move => ?_) ?_) ends, same⟩
  · rw [rules] at move
    cases move
  · change addresses.act found none u [] (L.rules found (List ℕ) ⟨[a], τ⟩) = _
    rw [rules]
    simp [Naming.act]

/-- A goal that fails gives no answer. -/
theorem Gives.of_fail {a : G (List ℕ)} (act : L.act found (List ℕ) a τ = .split []) :
    Gives L found [a] τ [] :=
  Gives.of_split (branches := ([] : List Unit)) (goals := fun _ => []) (store := fun _ => τ)
    (gives := fun _ => []) act (by simp)

/-! ## What is shown of the answers -/

variable {asks : GoalQuestions G}

variable (asks) in
/-- The first goal of the branch that comes next asks nothing. -/
def Silent (c : Waiting (Agenda G σ) ω) : Prop :=
  ∀ w a goals τ others, c = (w, .inr ⟨a :: goals, τ⟩) :: others → asks.ask (List ℕ) a = none

/-- A step that goals make by themselves they make when they are asked for something else. -/
theorem InnerStep.asked {shows : σ → ω} (inner : InnerStep L u found c c') (silent : Silent asks c) :
    ((L.asking shows).search asks).next ⟨found, c, none⟩ = some ⟨found, c', none⟩ := by
  cases inner with
  | @intro w a goals τ others c' within did =>
      refine (GoalLanguage.search_move (silent _ _ _ _ _ rfl) ..).trans (congrArg some ?_)
      change addresses.act found none w others
        ((L.asking shows).rules found (List ℕ) ⟨a :: goals, τ⟩) = _
      rw [L.asking_rules]
      exact did

variable {G₀ : Type → Type} [Scoped G₀] {ω₀ : Type} {L₀ : GoalLanguage G₀ σ ω₀ ε}
  {found₀ : List ω₀} {c₀ : Waiting (Agenda G₀ σ) ω₀}
  {read : List ℕ × (ω₀ ⊕ Agenda G₀ σ (List ℕ)) → List ℕ × (ω ⊕ Agenda G σ (List ℕ))}

variable (L asks u found L₀ found₀ read) in
/-- **The steps that some goals make in the language `L₀`, by themselves, they make in `L`**, read there
by `read`, also after some answers have been shown by `shows`; and there they ask nothing. -/
structure StaysThere (shows : σ → ω) : Prop where
  finished : ∀ w τ, read (w, .inr ⟨[], τ⟩) = (w, .inr ⟨[], τ⟩)
  steps : ∀ (log : List σ) {c c'}, InnerStep L₀ u found₀ c c' →
    InnerStep L u (found ++ log.map shows) (c.map read) (c'.map read)
  silent : ∀ {c c'}, InnerStep L₀ u found₀ c c' → Silent asks (c.map read)

/-- **Goals that end by themselves show just their answers when they are asked by themselves.** -/
theorem EndsWith.shows {shows : σ → ω} (ends : EndsWith L₀ u found₀ n c₀ answers)
    (stays : StaysThere L u found asks L₀ found₀ read shows) (log : List σ) :
    ∃ m, 2 * answers.length ≤ m ∧
      ((L.asking shows).search asks).run m ⟨found ++ log.map shows, c₀.map read, none⟩ =
        some ⟨found ++ (log ++ answers.map Prod.snd).map shows, [], none⟩ := by
  induction ends generalizing log with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | @answer n w τ c answers _ ih =>
      obtain ⟨m, enough, ran⟩ := ih (log ++ [τ])
      refine ⟨m + 2, by simp only [List.length_cons]; omega, ?_⟩
      have two : ((L.asking shows).search asks).run 2
          ⟨found ++ log.map shows, ((w, .inr ⟨[], τ⟩) :: c).map read, none⟩ =
            some ⟨found ++ (log ++ [τ]).map shows, c.map read, none⟩ := by
        rw [List.map_append, ← List.append_assoc, List.map_cons, stays.finished]
        rfl
      rw [Nat.add_comm, Machine.run_add, two, Option.bind_some, ran, List.map_cons,
        List.append_assoc]
      rfl
  | @step n c c' answers inner _ ih =>
      obtain ⟨m, enough, ran⟩ := ih log
      refine ⟨m + 1, by omega, ?_⟩
      rw [Machine.run_succ, (stays.steps log inner).asked (stays.silent inner)]
      exact ran

/-- **Each answer comes first once**, when those before it have been shown. -/
theorem EndsWith.reaches {shows : σ → ω} {before later : List σ} {x : σ}
    (ends : EndsWith L₀ u found₀ n c₀ answers)
    (stays : StaysThere L u found asks L₀ found₀ read shows) (log : List σ)
    (order : answers.map Prod.snd = before ++ x :: later) :
    ∃ m w others, 2 * before.length ≤ m ∧
      ((L.asking shows).search asks).run m ⟨found ++ log.map shows, c₀.map read, none⟩ =
        some ⟨found ++ (log ++ before).map shows, (w, .inr ⟨[], x⟩) :: others, none⟩ := by
  induction ends generalizing log before with
  | nil => simp at order
  | @answer n w τ c answers _ ih =>
      cases before with
      | nil =>
          obtain ⟨here, -⟩ := List.cons.inj order
          obtain rfl : τ = x := here
          refine ⟨0, w, c.map read, le_rfl, ?_⟩
          rw [Machine.run_zero, List.map_cons, stays.finished, List.append_nil]
      | cons x' before =>
          obtain ⟨here, further⟩ := List.cons.inj order
          obtain rfl : τ = x' := here
          obtain ⟨m, w', others, enough, ran⟩ := ih (log ++ [τ]) further
          refine ⟨m + 2, w', others, by simp only [List.length_cons]; omega, ?_⟩
          have two : ((L.asking shows).search asks).run 2
              ⟨found ++ log.map shows, ((w, .inr ⟨[], τ⟩) :: c).map read, none⟩ =
                some ⟨found ++ (log ++ [τ]).map shows, c.map read, none⟩ := by
            rw [List.map_append, ← List.append_assoc, List.map_cons, stays.finished]
            rfl
          rw [Nat.add_comm, Machine.run_add, two, Option.bind_some, ran, List.append_assoc]
          rfl
  | @step n c c' answers inner _ ih =>
      obtain ⟨m, w, others, enough, ran⟩ := ih log order
      refine ⟨m + 1, w, others, by omega, ?_⟩
      rw [Machine.run_succ, (stays.steps log inner).asked (stays.silent inner)]
      exact ran

end Known

/-! ## A collection of known answers -/

namespace Collections

variable {G : Type → Type} [Scoped G] {Q T V W σ ω ε : Type} {C : Collections G Q T V W σ ω ε}
  {L : GoalLanguage G σ ω ε} {asks : GoalQuestions G} {found : List ω} {q : Q} {τ : σ} {u : List ℕ}
  {K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω} {raised : Option ε} {xs : List σ}

variable (C) in
/-- What is shown of the answers `xs` to the collection `q` with the number `n`. -/
def notes (n : ℕ) (q : Q) (xs : List σ) : List ω :=
  xs.map fun τ => C.shown (.answered n (C.value q τ))

theorem answersTo_notes (n : ℕ) (q : Q) (xs : List σ) :
    C.answersTo n (C.notes n q xs) = xs.map (C.value q) := by
  induction xs with
  | nil => rfl
  | cons τ xs ih =>
      have one : C.answersTo n [C.shown (.answered n (C.value q τ))] = [C.value q τ] :=
        answersTo_shown n _
      change C.answersTo n ([C.shown (.answered n (C.value q τ))] ++ C.notes n q xs) = _
      rw [answersTo_append, one, ih]
      rfl

variable (C L asks) in
/-- **The answers to the goals of a collection are known**: these are `xs`. Asked by themselves, at the
node `v`, after the collection has been opened, the goals show what is read of `xs` and nothing else,
and end without an error; and each answer comes first once, when those before it have been shown. -/
structure KnownAnswers (found : List ω) (q : Q) (τ : σ) (v : List ℕ) (xs : List σ) : Prop where
  ends : ∃ m, 2 * xs.length ≤ m ∧
    ((C.asked L q (C.records found).length).search asks).run m (C.question found q τ v) =
      some ⟨C.opening found q ++ C.notes (C.records found).length q xs, [], none⟩
  reaches : ∀ before x later, xs = before ++ x :: later → ∃ m w others, 2 * before.length ≤ m ∧
    ((C.asked L q (C.records found).length).search asks).run m (C.question found q τ v) =
      some ⟨C.opening found q ++ C.notes (C.records found).length q before,
        (w, .inr ⟨[], x⟩) :: others, none⟩

/-- **It is enough to know what the goals give in a small language** that is a part of `L`, for the
program that is in force when the collection is opened. `part`: the small language stays a part when the
collection gets answers. -/
theorem KnownAnswers.of_part {G₀ : Type → Type} [Scoped G₀] {ω₀ : Type}
    {L₀ : GoalLanguage G₀ σ ω₀ ε} {r : Reading G₀ G} {f : ω₀ → ω}
    {goals : List (G₀ (List ℕ))} {v : List ℕ} (gives : Gives L₀ [] goals τ xs)
    (body : C.body q τ (List ℕ) v = goals.map r.read)
    (part : ∀ log, L₀.Part L asks r f
      (C.opening found q ++ C.notes (C.records found).length q log)) :
    KnownAnswers C L asks found q τ v xs := by
  have stays : StaysThere L v (C.opening found q) asks L₀ [] (readIn σ r f)
      (fun τ => C.shown (.answered (C.records found).length (C.value q τ))) :=
    { finished := fun _ _ => rfl
      steps := fun log _ _ inner => inner.part (part log)
      silent := fun inner => by
        cases inner with
        | @intro w a goals τ others c' within did =>
            intro w' a' goals' τ' others' same
            have first := Sum.inr.inj (Prod.mk.inj (List.cons.inj same).1).2
            obtain rfl := (List.cons.inj (Agenda.mk.inj first).1).1
            exact (part []).silent _ _ }
  obtain ⟨n, answers, ends, same⟩ := gives v
  have start : [(v, .inr ⟨goals, τ⟩)].map (readIn σ r f) =
      [(v, .inr ⟨C.body q τ (List ℕ) v, τ⟩)] := by
    rw [body]
    rfl
  constructor
  · obtain ⟨m, enough, ran⟩ := ends.shows stays []
    rw [List.map_nil, List.append_nil, List.nil_append, same, start] at ran
    exact ⟨m, by rw [← same, List.length_map]; exact enough, ran⟩
  · intro before x later order
    obtain ⟨m, w, others, enough, ran⟩ := ends.reaches stays [] (same.trans order)
    rw [List.map_nil, List.append_nil, List.nil_append, start] at ran
    exact ⟨m, w, others, enough, ran⟩

/-- **A collection of goals whose answers are known.** The collector finds no error in what it reads of
the answers. Then the search comes to the end of the collection, which gets just these answers in this
order. -/
theorem In.gathers_known (collects : C.In L asks) (natural : L.Natural)
    (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (known : KnownAnswers C L asks found q τ (u ++ [1] ++ [0]) xs)
    (fine : (C.collector (C.kind q)).raises (xs.map (C.value q)) = none) :
    ∃ m, 3 + 2 * xs.length ≤ m ∧
      (L.search asks).run m ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ =
        some ⟨C.opening found q ++ C.notes (C.records found).length q xs,
          (u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩) :: rest, raised⟩ ∧
      (C.records (C.opening found q ++ C.notes (C.records found).length q xs))[
        (C.records found).length]? = some (C.kind q, xs.map (C.value q)) := by
  obtain ⟨m, enough, ran⟩ := known.ends
  have all := collects.gathers (K := K) (raised := raised) natural outside ran
    (by rw [answersTo_notes]; exact fine)
  rw [answersTo_notes] at all
  exact ⟨3 + m, by omega, all.1, all.2⟩

/-- **The answers may be folded at once.** Who knows the answers of the goals need not search for them,
but may run the collector over them, in their order, and go on with the end of the collection. Nobody
sees a difference who does not see the notes of collections (`hidden`), and at least two steps are saved
for each answer. -/
theorem In.folds {ω' : Type} {look : List ω × Option ε → ω'} (collects : C.In L asks)
    (natural : L.Natural) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (known : KnownAnswers C L asks found q τ (u ++ [1] ++ [0]) xs)
    (fine : (C.collector (C.kind q)).raises (xs.map (C.value q)) = none)
    (hidden : look (C.opening found q ++ C.notes (C.records found).length q xs, raised) =
      look (found, raised)) :
    ((L.search asks).watch look).Saves (3 + 2 * xs.length)
      ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩
      ⟨C.opening found q ++ C.notes (C.records found).length q xs,
        (u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩) :: rest,
          raised⟩ := by
  obtain ⟨m, enough, ran, -⟩ := collects.gathers_known (K := K) (raised := raised) natural outside
    known fine
  exact (Machine.Saves.of_run ((Machine.watch_run _ _ _ _).trans ran) hidden).fewer enough

/-- **If the collector finds an error in a known answer, it is raised at once.** `before` are the answers
in which it finds none, and `x` is the answer with the error. What comes after it does not matter. The
program goes on as after an error in the place of the collection. -/
theorem In.raises_known (collects : C.In L asks) (natural : L.Natural)
    (outside : ∀ e ∈ rest, ¬ u <+: e.1) {before later : List σ} {x : σ}
    (known : KnownAnswers C L asks found q τ (u ++ [1] ++ [0]) (before ++ x :: later)) {e : ε}
    (fine : (C.collector (C.kind q)).raises (before.map (C.value q)) = none)
    (finds : (C.collector (C.kind q)).raises (before.map (C.value q) ++ [C.value q x]) = some e)
    (holds : ∀ s b, L.unwind e K = some (s, b) → s <+: u) :
    ∃ m w, 3 + 2 * before.length < m ∧ u <+: w ∧
      (L.search asks).run m ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ =
        some (afterError L K (C.opening found q ++ C.notes (C.records found).length q before) w rest
          raised e) := by
  obtain ⟨m, w, others, enough, ran⟩ := known.reaches before x later rfl
  have within := question_run_within natural ran
  refine ⟨3 + m + 1, w, by omega,
    (List.append_assoc u [1] [0] ▸ List.prefix_append u [1, 0]).trans
      (within _ (List.mem_cons_self ..)).1, ?_⟩
  refine collects.answer_raises (K := K) (raised := raised) natural outside ran rfl
    (fun k less z ran' => ?_) rfl rfl (by rw [answersTo_notes]; exact finds) holds
  obtain ⟨log₁, shown, here⟩ := question_record ran'
  refine collects.reports here fun w' σ' others' first => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt less
  rw [Nat.add_assoc, Machine.run_add, ran'] at ran
  -- the answers before `x` have been shown when `x` comes, and the collector has found no error in them
  have earlier := answer_shown_before first ran (Nat.succ_pos d) (by simp)
  rw [shown, List.append_assoc] at earlier
  obtain ⟨log₂, whole⟩ := List.prefix_append_right_inj _ |>.mp earlier
  rw [← answersTo_notes (C.records found).length, ← whole, answersTo_append, answersTo_append,
    answersTo_shown] at fine
  exact Collector.raises_of_prefix (List.prefix_append _ _) fine

end Collections

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms EndsWith.beside
#print axioms EndsWith.behind
#print axioms Gives.append
#print axioms Gives.of_split
#print axioms EndsWith.shows
#print axioms EndsWith.reaches
#print axioms Collections.KnownAnswers.of_part
#print axioms Collections.In.gathers_known
#print axioms Collections.In.folds
#print axioms Collections.In.raises_known

end Axioms
