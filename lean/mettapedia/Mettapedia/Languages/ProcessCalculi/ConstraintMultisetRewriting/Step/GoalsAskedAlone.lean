module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PartsOfLanguages

/-!
# Goals that are asked by themselves, and the same goals inside a search

Somebody asks a question by itself: these goals, and nothing else waits. The search shows something of
each answer. Now the same goals stand inside a larger search, other branches wait, and after them comes
a goal that shows the same of each answer and then gives up, so that the next answer is looked for. So
it is when all answers of a goal are collected.

**The two searches make the same steps** (`asked_step`, `asked_run`), one for one, whatever the goals
do on the way: they may show something, change the program, commit to scopes of their own, ask whether
anything waits, as a cleanup does, and never end. Both show the same at the same moment. If the goals
raise an error that they don't catch, it goes on in the larger search as if a goal in their place had
raised it (`asked_raises`).

A question has the same answer in both. It is about a scope of the goals, and so about what waits in
their own part of the search; what waits elsewhere is not seen.

`WorthOfGoals` says what goals are worth that show nothing. Here they may show anything, but nothing is
said of what may be put in their place.

## What is assumed

Scopes are only names to the goals, and those that they name lie in their own part of the search
(`WithinNode`). This holds at the beginning if they name nothing but the scope that is made for them,
and every step keeps it (`WithinNode.step`, `WithinNode.asking_step`). The goal that comes after them asks
nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

/-! ## What lies in one part of the search -/

section Within

variable {B : Type → Type} [Scoped B] {α ε : Type} {rules : List α → Rules B α ε} {u : List ℕ}
  {asks : Questions B}

/-- **All that waits lies at the node `u` or below it, and names only scopes there.** -/
def WithinNode (u : List ℕ) (c : Waiting B α) : Prop :=
  ∀ e ∈ c, u <+: e.1 ∧ ∀ b, e.2 = .inr b → ∀ s, Mentions b s → u <+: s

/-- Every step keeps this. -/
theorem WithinNode.step (natural : ∀ found, (rules found).Natural)
    {x : Progress (List ℕ) α (B (List ℕ)) ε} (within : WithinNode u x.pending) :
    WithinNode u (step addresses rules x).pending := by
  obtain ⟨found, _ | ⟨⟨w, a | b⟩, rest⟩, raised⟩ := x
  · exact within
  · exact fun e member => within e (List.mem_cons_of_mem _ member)
  · obtain ⟨below, names⟩ := within _ (List.mem_cons_self ..)
    have others : WithinNode u rest := fun e member => within e (List.mem_cons_of_mem _ member)
    replace names := names b rfl
    replace below : u <+: w := below
    change WithinNode u (addresses.act found raised w rest (rules found _ b)).pending
    cases move : rules found (List ℕ) b with
    | answer a => exact others
    | raise e => exact fun e member => by cases member
    | next b' =>
        intro e member
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨below, ?_⟩
          rintro _ ⟨rfl⟩ s mentioned
          exact names s ((natural found).mentions_next move mentioned)
        · exact others e member
    | split xs =>
        intro e member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨j, later, y, inside, -, -, rfl⟩ := mem_place member
          refine ⟨below.trans (List.prefix_append ..), ?_⟩
          rintro b' shape s mentioned
          cases y with
          | inl a => cases shape
          | inr d =>
              obtain rfl := Sum.inr.inj shape
              obtain ⟨o, named, rfl⟩ := Scoped.mentions_rename mentioned
              cases o with
              | none => exact below
              | some s => exact names s ((natural found).mentions_split move inside named)
        · exact others e member
    | fork b₁ b₂ =>
        intro e member
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨below.trans (List.prefix_append ..), ?_⟩
          rintro _ ⟨rfl⟩ s mentioned
          obtain ⟨o, named, rfl⟩ := Scoped.mentions_rename mentioned
          cases o with
          | outer s => exact names s ((natural found).mentions_fork_first move named)
          | whole => exact below
          | first => exact below.trans (List.prefix_append ..)
          | second => exact below.trans (List.prefix_append ..)
        · rcases List.mem_cons.mp member with rfl | member
          · refine ⟨below.trans (List.prefix_append ..), ?_⟩
            rintro _ ⟨rfl⟩ s mentioned
            exact names s ((natural found).mentions_fork_second move mentioned)
          · exact others e member
    | commit s b' =>
        intro e member
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨below, ?_⟩
          rintro _ ⟨rfl⟩ s' mentioned
          exact names s' (((natural found).mentions_commit move).2 s' mentioned)
        · exact others e (List.mem_filter.mp member).1

/-- So does every question: a branch asks about scopes that it names, and goes on with such. -/
theorem WithinNode.asking_step (natural : ∀ found, (rules found).Natural)
    {x : Progress (List ℕ) α (B (List ℕ)) ε} (within : WithinNode u x.pending) :
    WithinNode u (askingStep addresses asks rules x).pending := by
  have moved := within.step natural
  rcases x with ⟨found, _ | ⟨⟨w, a | b⟩, rest⟩, raised⟩
  · exact moved
  · exact moved
  · cases asked : asks.ask (List ℕ) b with
    | none =>
        simp only [askingStep, asked]
        exact moved
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        simp only [askingStep, asked]
        intro e member
        rcases List.mem_cons.mp member with rfl | member
        · obtain ⟨below, names⟩ := within _ (List.mem_cons_self ..)
          refine ⟨below, ?_⟩
          rintro _ ⟨rfl⟩ s' named
          exact names b rfl s' (asks.goes_on asked named)
        · exact within e (List.mem_cons_of_mem _ member)

theorem askingTree_within (natural : ∀ found, (rules found).Natural) :
    (askingTree asks rules).Keeps fun x => WithinNode u x.pending := by
  rintro ⟨found, _ | ⟨e, rest⟩, raised⟩ x' within one
  · cases one
  · obtain rfl := Option.some.inj one
    exact within.asking_step natural

theorem raised_move {x y : Progress (List ℕ) α (B (List ℕ)) ε}
    (one : (treeMachine rules).next x = some y) (fine : y.raised = none) : x.raised = none := by
  obtain rfl := progressMachine_next one
  obtain ⟨found, _ | ⟨⟨w, a | b⟩, rest⟩, raised⟩ := x
  · exact fine
  · exact fine
  · change (addresses.act found raised w rest (rules found _ b)).raised = none at fine
    cases move : rules found (List ℕ) b with
    | raise e =>
        rw [move] at fine
        cases fine
    | _ =>
        rw [move] at fine
        exact fine

/-- After an error the search has an error for ever. -/
theorem raised_next {x y : Progress (List ℕ) α (B (List ℕ)) ε}
    (one : (askingTree asks rules).next x = some y) (fine : y.raised = none) : x.raised = none := by
  rcases x with ⟨found, _ | ⟨⟨w, a | b⟩, rest⟩, raised⟩
  · cases one
  · exact raised_move (rules := rules) (x := ⟨found, (w, .inl a) :: rest, raised⟩) one fine
  · cases asked : asks.ask (List ℕ) b with
    | none => exact raised_move ((asking_move asked).symm.trans one) fine
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        obtain rfl := Option.some.inj ((asking_question asked).symm.trans one)
        exact fine

theorem raised_run {n : ℕ} {x y : Progress (List ℕ) α (B (List ℕ)) ε}
    (ran : (askingTree asks rules).run n x = some y) (fine : y.raised = none) : x.raised = none := by
  induction n generalizing x with
  | zero =>
      cases ran
      exact fine
  | succ n ih =>
      obtain ⟨x₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      exact raised_next one (ih rest)

end Within

/-! ## The same goals, asked by themselves -/

section Asked

variable {G : Type → Type} [Scoped G] {σ ω ε : Type} {L : GoalLanguage G σ ω ε}
  {asks : GoalQuestions G}

/-- **The search for goals of the language `L`**, over the tree, in which goals may ask whether anything
waits. -/
abbrev GoalLanguage.search (L : GoalLanguage G σ ω ε) (asks : GoalQuestions G) :
    Machine (Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε) (List ω × Option ε) :=
  askingTree (asks.agenda σ) L.rules

/-- A goal that asks nothing makes its move. -/
theorem GoalLanguage.search_move {c : G (List ℕ)} (silent : asks.ask (List ℕ) c = none) (found : List ω)
    (w : List ℕ) (goals : List (G (List ℕ))) (τ : σ) (others : Waiting (Agenda G σ) ω)
    (raised : Option ε) :
    (L.search asks).next ⟨found, (w, .inr ⟨c :: goals, τ⟩) :: others, raised⟩ =
      some (addresses.act found raised w others (L.andThen goals (L.act found (List ℕ) c τ))) := by
  refine (asking_move ?_).trans rfl
  simp only [GoalQuestions.agenda, silent, Option.map_none]

/-- **The same goals, asked for something else**: `shows τ` is what is shown of an answer `τ`. -/
def GoalLanguage.asking (L : GoalLanguage G σ ω ε) (shows : σ → ω) : GoalLanguage G σ ω ε :=
  { L with answer := shows }

theorem GoalLanguage.Natural.asking (natural : L.Natural) (shows : σ → ω) :
    (L.asking shows).Natural := ⟨natural.act, natural.catches⟩

/-- As long as a goal is left, it does not matter what is asked. -/
theorem GoalLanguage.asking_rules (shows : σ → ω) (found : List ω) {S : Type} (c : G S)
    (goals : List (G S)) (τ : σ) :
    (L.asking shows).rules found S ⟨c :: goals, τ⟩ = L.rules found S ⟨c :: goals, τ⟩ := by
  change (L.asking shows).andThen goals (L.act found S c τ) = L.andThen goals (L.act found S c τ)
  cases L.act found S c τ with
  | raise e =>
      simp only [GoalLanguage.andThen]
      rw [unwind_congr (L := L) (L' := L.asking shows) rfl]
  | _ => rfl

variable {shows : σ → ω} {u : List ℕ} {a : G (List ℕ)} {K : List (G (List ℕ))}
  {x y : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε} {rest : Waiting (Agenda G σ) ω}

variable (L shows a) in
/-- **The goal `a` does with an answer what is shown of it when the goals are asked by themselves**: it
shows this, and gives up. Said of the next answer in the state `x`, if there is one. -/
def Reports (x : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε) : Prop :=
  ∀ w τ others, x.pending = (w, .inr ⟨[], τ⟩) :: others →
    L.act x.found (List ℕ) a τ = .split [.inl (shows τ)]

variable (a K rest) in
/-- The state `x` of a search for some goals by themselves, seen in a larger search: the goal `a` and
the goals `K` come after each branch, and `rest` waits below. -/
def Progress.placed (raised : Option ε) (x : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε) :
    Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε :=
  ⟨x.found, x.pending.map (continuedBy (a :: K)) ++ rest, raised⟩

/-- One move of goals that are asked by themselves is one move where they stand in a larger search. -/
theorem asked_move (natural : L.Natural) (within : WithinNode u x.pending)
    (one : (treeMachine (L.asking shows).rules).next x = some y) (fine : y.raised = none)
    (reports : Reports L shows a x) (outside : ∀ e ∈ rest, ¬ u <+: e.1) (raised : Option ε) :
    (treeMachine L.rules).next (x.placed a K rest raised) = some (y.placed a K rest raised) := by
  obtain ⟨found, _ | ⟨⟨w, o | ⟨_ | ⟨c, goals⟩, τ⟩⟩, others⟩, before⟩ := x
  · cases one
  · obtain rfl := Option.some.inj one
    rfl
  · obtain rfl := Option.some.inj one
    refine congrArg some ?_
    change addresses.act found raised w (others.map (continuedBy (a :: K)) ++ rest)
      (L.andThen K (L.act found (List ℕ) a τ)) = _
    rw [reports w τ others rfl]
    rfl
  · obtain rfl := Option.some.inj one
    refine congrArg some ?_
    have stays : ∀ s, u <+: s → rest.filter (fun e => !addresses.covers s e.1) = rest := by
      refine fun s inside => List.filter_eq_self.mpr fun e member => ?_
      have apart : ¬ s <+: e.1 := fun above => outside e member (inside.trans above)
      simp [addresses, apart]
    change addresses.act found raised w (others.map (continuedBy (a :: K)) ++ rest)
      (L.rules found (List ℕ) ⟨c :: (goals ++ (a :: K)), τ⟩) =
        (addresses.act found before w others
          ((L.asking shows).rules found (List ℕ) ⟨c :: goals, τ⟩)).placed a K rest raised
    change (addresses.act found before w others
      ((L.asking shows).rules found (List ℕ) ⟨c :: goals, τ⟩)).raised = none at fine
    rw [L.asking_rules] at fine ⊢
    rw [L.rules_append found c goals (a :: K) τ]
    cases move : L.rules found (List ℕ) ⟨c :: goals, τ⟩ with
    | answer o => rfl
    | next b => rfl
    | raise e =>
        rw [move] at fine
        cases fine
    | split xs =>
        simp only [GoalLanguage.andThen, Naming.act, Progress.placed, place_continued,
          List.map_append, List.append_assoc]
    | fork b b' =>
        have back : ((a :: K).map (rename Inside.outer)).map (rename (addresses.inFork w)) =
            a :: K := by
          rw [map_rename_rename]
          exact map_rename_id (a :: K)
        change (⟨found, (addresses.child w 0 1, .inr (rename (addresses.inFork w)
          (b.andThen ((a :: K).map (rename Inside.outer))))) :: _, raised⟩ : Progress ..) = _
        rw [Agenda.rename_andThen, back]
        rfl
    | commit s b =>
        have inside : u <+: s := (within _ (List.mem_cons_self ..)).2 _ rfl s
          ((natural.rules found).mentions_commit move).1
        simp only [GoalLanguage.andThen, Naming.act, Progress.placed, List.filter_append,
          List.filter_map, stays s inside, List.map_cons, List.cons_append]
        rfl

omit [Scoped G] in
/-- What waits elsewhere is not in the scope of a question that the goals ask. -/
theorem same_answer {s : List ℕ} (inside : u <+: s) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (others : Waiting (Agenda G σ) ω) (K' : List (G (List ℕ))) :
    ((others.map (continuedBy K') ++ rest).any fun e => addresses.covers s e.1) =
      others.any fun e => addresses.covers s e.1 := by
  have none_ : (rest.any fun e => addresses.covers s e.1) = false :=
    List.any_eq_false.mpr fun e member => by
      have apart : ¬ s <+: e.1 := fun above => outside e member (inside.trans above)
      simp [addresses, apart]
  rw [List.any_append, none_, Bool.or_false, List.any_map]
  rfl

/-- **One step of goals that are asked by themselves is one step where they stand in a larger search**,
whether they make a move or ask whether anything waits. Both show the same. The goal `a` after them asks
nothing (`silent`). -/
theorem asked_step (natural : L.Natural) (within : WithinNode u x.pending)
    (one : ((L.asking shows).search asks).next x = some y)
    (fine : y.raised = none) (reports : Reports L shows a x)
    (silent : asks.ask (List ℕ) a = none) (outside : ∀ e ∈ rest, ¬ u <+: e.1) (raised : Option ε) :
    (L.search asks).next (x.placed a K rest raised) =
      some (y.placed a K rest raised) := by
  obtain ⟨found, _ | ⟨⟨w, o | ⟨_ | ⟨c, goals⟩, τ⟩⟩, others⟩, before⟩ := x
  · cases one
  · exact asked_move (x := ⟨found, (w, .inl o) :: others, before⟩) natural within one fine reports
      outside raised
  · have moved := asked_move natural within one fine reports outside raised (K := K)
    refine (asking_move (b := (⟨[] ++ a :: K, τ⟩ : Agenda G σ (List ℕ))) ?_).trans moved
    simp only [GoalQuestions.agenda, List.nil_append, silent, Option.map_none]
  · cases question : asks.ask (List ℕ) c with
    | none =>
        have mine : (asks.agenda σ).ask (List ℕ) ⟨c :: goals, τ⟩ = none := by
          simp only [GoalQuestions.agenda, question, Option.map_none]
        have moved := asked_move natural within ((asking_move mine).symm.trans one) fine reports
          outside raised (K := K)
        refine (asking_move (b := (⟨c :: (goals ++ a :: K), τ⟩ : Agenda G σ (List ℕ))) ?_).trans moved
        simp only [GoalQuestions.agenda, question, Option.map_none]
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        have mine : (asks.agenda σ).ask (List ℕ) ⟨c :: goals, τ⟩ =
            some (s, ⟨yes ++ goals, τ⟩, ⟨no ++ goals, τ⟩) := by
          simp only [GoalQuestions.agenda, question, Option.map_some]
        have theirs : (asks.agenda σ).ask (List ℕ) ⟨c :: (goals ++ a :: K), τ⟩ =
            some (s, ⟨yes ++ (goals ++ a :: K), τ⟩, ⟨no ++ (goals ++ a :: K), τ⟩) := by
          simp only [GoalQuestions.agenda, question, Option.map_some]
        obtain rfl := Option.some.inj ((asking_question mine).symm.trans one)
        refine (asking_question theirs).trans (congrArg some ?_)
        have inside : u <+: s := (within _ (List.mem_cons_self ..)).2 _ rfl s
          ((asks.agenda σ).names mine).1
        change (⟨found, (w, .inr (cond ((others.map (continuedBy (a :: K)) ++ rest).any fun e =>
          addresses.covers s e.1) (⟨yes ++ (goals ++ a :: K), τ⟩ : Agenda G σ (List ℕ))
            ⟨no ++ (goals ++ a :: K), τ⟩)) :: (others.map (continuedBy (a :: K)) ++ rest), raised⟩ :
              Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε) = _
        rw [same_answer inside outside others (a :: K)]
        cases others.any fun e => addresses.covers s e.1 with
        | true =>
            simp only [Bool.cond_true, Progress.placed, continuedBy, List.map_cons, List.cons_append,
              Sum.map_inr, Agenda.andThen, List.append_assoc]
        | false =>
            simp only [Bool.cond_false, Progress.placed, continuedBy, List.map_cons, List.cons_append,
              Sum.map_inr, Agenda.andThen, List.append_assoc]

/-- **Goals make the same steps by themselves and where they stand in a larger search**, and show the
same at every moment, as long as they raise no error and `a` reports each answer. -/
theorem asked_run (natural : L.Natural) {n : ℕ} (within : WithinNode u x.pending)
    (ran : ((L.asking shows).search asks).run n x = some y)
    (fine : y.raised = none)
    (reports : ∀ m < n, ∀ z, ((L.asking shows).search asks).run m x = some z →
      Reports L shows a z) (silent : asks.ask (List ℕ) a = none) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (raised : Option ε) :
    (L.search asks).run n (x.placed a K rest raised) =
      some (y.placed a K rest raised) := by
  induction n generalizing x with
  | zero =>
      cases ran
      rfl
  | succ n ih =>
      obtain ⟨x₁, one, later⟩ := Option.bind_eq_some_iff.mp ran
      have still : x₁.raised = none := raised_run later fine
      have inside : WithinNode u x₁.pending :=
        askingTree_within (natural.asking shows).rules within one
      rw [Machine.run_succ, asked_step natural within one still
        (reports 0 (Nat.succ_pos n) x rfl) silent outside raised]
      refine ih inside later fun m less z ran' => reports (m + 1) (Nat.succ_lt_succ less) z ?_
      rw [Machine.run_succ, one]
      exact ran'

/-- The case of a move that raises an error. -/
theorem raises_moving (one : (treeMachine (L.asking shows).rules).next x = some y) {e : ε}
    (fine : x.raised = none) (raises : y.raised = some e)
    (passes : L.catches (List ℕ) e a = none) (raised : Option ε) :
    ∃ w b others, x.pending = (w, b) :: others ∧ y.found = x.found ∧
      (treeMachine L.rules).next (x.placed a K rest raised) =
        some (addresses.act x.found raised w (others.map (continuedBy (a :: K)) ++ rest)
          (L.andThen K (.raise e))) := by
  obtain ⟨found, _ | ⟨⟨w, o | ⟨_ | ⟨c, goals⟩, τ⟩⟩, others⟩, before⟩ := x
  · cases one
  · obtain rfl := Option.some.inj one
    exact absurd (fine.symm.trans raises) (by simp)
  · obtain rfl := Option.some.inj one
    exact absurd (fine.symm.trans raises) (by simp)
  · obtain rfl := Option.some.inj one
    change (addresses.act found before w others
      ((L.asking shows).rules found (List ℕ) ⟨c :: goals, τ⟩)).raised = some e at raises
    rw [L.asking_rules] at raises
    replace fine : before = none := fine
    have moves : L.rules found (List ℕ) ⟨c :: goals, τ⟩ = .raise e := by
      cases move : L.rules found (List ℕ) ⟨c :: goals, τ⟩ with
      | raise e' =>
          rw [move] at raises
          exact congrArg Move.raise (Option.some.inj raises)
      | _ =>
          rw [move] at raises
          exact absurd (fine.symm.trans raises) (by simp)
    refine ⟨w, _, others, rfl, ?_, congrArg some ?_⟩
    · change (addresses.act found before w others
        ((L.asking shows).rules found (List ℕ) ⟨c :: goals, τ⟩)).found = found
      rw [L.asking_rules, moves]
      rfl
    · change addresses.act found raised w (others.map (continuedBy (a :: K)) ++ rest)
        (L.rules found (List ℕ) ⟨c :: (goals ++ (a :: K)), τ⟩) = _
      rw [L.rules_append found c goals (a :: K) τ, moves]
      simp only [GoalLanguage.andThen, GoalLanguage.unwind, passes]

/-- **An error goes on as if a goal in their place had raised it.** The goal `a` does not catch it, and
asks nothing. The goals `K` that come after may catch it: then the larger search commits and goes on as
`K` says; otherwise it ends with this error. -/
theorem asked_raises (one : ((L.asking shows).search asks).next x = some y)
    {e : ε} (fine : x.raised = none) (raises : y.raised = some e)
    (passes : L.catches (List ℕ) e a = none) (silent : asks.ask (List ℕ) a = none)
    (raised : Option ε) :
    ∃ w b others, x.pending = (w, b) :: others ∧ y.found = x.found ∧
      (L.search asks).next (x.placed a K rest raised) =
        some (addresses.act x.found raised w (others.map (continuedBy (a :: K)) ++ rest)
          (L.andThen K (.raise e))) := by
  obtain ⟨found, _ | ⟨⟨w, o | ⟨_ | ⟨c, goals⟩, τ⟩⟩, others⟩, before⟩ := x
  · cases one
  · exact raises_moving (shows := shows) (x := ⟨found, (w, .inl o) :: others, before⟩) one fine raises
      passes raised
  · obtain ⟨w', b, others', first, same, moved⟩ := raises_moving (K := K) (rest := rest)
      (shows := shows) (x := ⟨found, (w, .inr ⟨[], τ⟩) :: others, before⟩) one fine raises passes raised
    refine ⟨w', b, others', first, same,
      (asking_move (b := (⟨[] ++ a :: K, τ⟩ : Agenda G σ (List ℕ))) ?_).trans moved⟩
    simp only [GoalQuestions.agenda, List.nil_append, silent, Option.map_none]
  · cases question : asks.ask (List ℕ) c with
    | none =>
        have mine : (asks.agenda σ).ask (List ℕ) ⟨c :: goals, τ⟩ = none := by
          simp only [GoalQuestions.agenda, question, Option.map_none]
        obtain ⟨w', b, others', first, same, moved⟩ := raises_moving (K := K) (rest := rest)
          ((asking_move mine).symm.trans one) fine raises passes raised
        refine ⟨w', b, others', first, same,
          (asking_move (b := (⟨c :: (goals ++ a :: K), τ⟩ : Agenda G σ (List ℕ))) ?_).trans moved⟩
        simp only [GoalQuestions.agenda, question, Option.map_none]
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        have mine : (asks.agenda σ).ask (List ℕ) ⟨c :: goals, τ⟩ =
            some (s, ⟨yes ++ goals, τ⟩, ⟨no ++ goals, τ⟩) := by
          simp only [GoalQuestions.agenda, question, Option.map_some]
        obtain rfl := Option.some.inj ((asking_question mine).symm.trans one)
        exact absurd (fine.symm.trans raises) (by simp)

/-- What is shown of an answer has been shown when the search has gone on to a state in which nothing
waits to be shown. -/
theorem answer_shown_before {n : ℕ} {w : List ℕ} {τ : σ} {others : Waiting (Agenda G σ) ω}
    (first : x.pending = (w, .inr ⟨[], τ⟩) :: others)
    (ran : ((L.asking shows).search asks).run n x = some y) (moved : 0 < n)
    (settled : ∀ w o others, y.pending ≠ (w, .inl o) :: others) :
    x.found ++ [shows τ] <+: y.found := by
  obtain ⟨found, pending, raised⟩ := x
  obtain rfl : pending = _ := first
  rcases n with _ | _ | n
  · exact absurd moved (lt_irrefl 0)
  · obtain rfl := Option.some.inj ran
    exact absurd rfl (settled _ _ _)
  · exact (asking_run_shown (x := ⟨found ++ [shows τ], others, raised⟩) ran).1

/-- What is shown of an answer is shown, if the search goes on until nothing waits any more. -/
theorem answer_shown {n : ℕ} {w : List ℕ} {τ : σ} {others : Waiting (Agenda G σ) ω}
    (first : x.pending = (w, .inr ⟨[], τ⟩) :: others)
    (ran : ((L.asking shows).search asks).run n x = some y)
    (ended : y.pending = []) :
    x.found ++ [shows τ] <+: y.found := by
  obtain ⟨found, pending, raised⟩ := x
  obtain rfl : pending = _ := first
  rcases n with _ | _ | n
  · cases ran
    cases ended
  · obtain rfl := Option.some.inj ran
    cases ended
  · exact (asking_run_shown (x := ⟨found ++ [shows τ], others, raised⟩) ran).1

end Asked

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms WithinNode.step
#print axioms WithinNode.asking_step
#print axioms asked_step
#print axioms asked_run
#print axioms asked_raises
#print axioms answer_shown

end Axioms
