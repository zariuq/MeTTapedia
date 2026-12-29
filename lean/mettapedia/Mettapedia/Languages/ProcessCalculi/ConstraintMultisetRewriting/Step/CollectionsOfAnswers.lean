module

public import Mettapedia.Algebra.Collections.Collectors
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalsAskedAlone

/-!
# What all answers of a goal come to, inside a search

A program asks for all answers of a goal, in a list, or for their number, their sum, the greatest of
them. The goal is searched like any other, but it does not go on after an answer: something is done
with the answer, and the next one is looked for. When there is none left, the program goes on with what
the answers have come to.

## How this is said of a search

Nothing outlasts the end of a branch but what the search has shown. So the search shows, besides all
else, that a collection is opened, and of which kind, and what is read of each answer (`Note`). From
this everybody can tell which collections there have been, and which answers each of them got
(`Collections.records`). Four goals do the work (`Collections.In`). To `collect` opens a collection and
shows it. Then the search divides: first the goal is done, and after it an `item` shows what is read of
the answer, and gives up; the second branch waits below until nothing is left of the first, and then
`close` puts into the store what the answers have come to. The number of a collection is the number of
those opened before it.

What a collection is asked for belongs to the branch that asks: the goal, what is to be read of an
answer, and the place for the result are terms of its store. The four goals carry it, and it says what
is done with the answers. What is shown is the same for all branches, so only copies of values are
shown, and a kind. Of the search nothing depends on the kind that has been shown. It is what a machine
gets to know when a collection is opened, so that it may do something better with the answers than to
keep them.

What the answers come to is said by a `Collector`: a function of the list of the answers. An answer in
which the collector finds an error raises this error at once.

## What is proved

* **`In.gathers`: a collection comes to what its goal gives when it is asked by itself.** Take the
  goal as a question of its own, for what the collection reads of an answer. If this search ends,
  having shown `log`, the search with the collection comes to its `close` after as many steps and
  three more, having shown the same, and there the collector is run over just those answers, in their
  order. Whatever the goal shows or changes on the way, whatever other collections it makes, and
  whatever else waits and comes after.
* `In.raises`, `In.answer_raises`: if the goal raises an error, or the collector finds one in an answer,
  the error is raised at that moment, and goes on as if a goal in the place of the collection had raised
  it. Nothing is asked after it, and nothing is left of the collection.
* `In.endless`: if the search for the goal by itself never ends, the search with the collection never
  does.
* **`Service.past_finds_eq`, `Service.past_comes_eq`: the list of the answers need not be kept.** Of the
  past the four goals read only whether the next answer raises an error, and what store the answers come
  to (`Past`). Whoever runs collectors that serve the requests in these two respects (`Service`) knows
  this: one step for each answer. The collectors of the definition do (`Collections.itself`). If the
  requests of a kind want only a function of the list, so does a collector that computes the function
  (`Collections.serves_function`).

All of this holds in searches in which goals ask whether anything waits, as a cleanup does
(`SearchesThatAsk`). The goals of a collection ask only about their own part of the search. So a question
has the same answer when they are asked by themselves. The four goals ask nothing.

## What is assumed

That the goals of a collection name no scope but the one that is made for them
(`Collections.body_rename`), and that scopes are only names to all goals (`GoalLanguage.Natural`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation
open Mettapedia.Algebra.Collections (Collector)

/-! ## What is shown of collections -/

/-- **What the search shows of collections**: one of the kind `t` was opened; or the collection with the
number `n` got an answer, of which it reads `v`. -/
inductive Note (T V : Type) : Type where
  | opened (t : T)
  | answered (n : ℕ) (v : V)

/-- **The collections of a language** with the goals `G` and the stores `σ`. `Q` says what a collection
is asked for, in the terms of the store in which it is asked. `T` are the kinds of collections, `V` is
what is read of an answer, and `W` what the answers come to.

* `kind`: what is shown of the request when the collection is opened.
* `collector`: what is done with the answers. It may depend only on the kind.
* `value q τ`: what is read of the answer `τ`. This outlasts the branch, so it has to be a copy.
* `body q τ S s`: the goals whose answers are collected, if the collection is opened in the store `τ`.
  A cut in them commits to the scope `s`, which is made for them.
* `result q w τ`: the store in which the program goes on with the result `w`; or none if `w` does not
  fit with what `τ` says of it; or an error.
* `collect`, `gather`, `item`, `close`: the four goals.
* `shown`, `note`: how a `Note` is among the things that the search shows. -/
structure Collections (G : Type → Type) [Scoped G] (Q T V W σ ω ε : Type) where
  kind : Q → T
  collector : T → Collector V W ε
  value : Q → σ → V
  body : Q → σ → ∀ S : Type, S → List (G S)
  result : Q → W → σ → Except ε (Option σ)
  collect : Q → ∀ S : Type, G S
  gather : ℕ → Q → ∀ S : Type, G S
  item : ℕ → Q → ∀ S : Type, G S
  close : ℕ → Q → ∀ S : Type, G S
  shown : Note T V → ω
  note : ω → Option (Note T V)
  note_shown : ∀ o, note (shown o) = some o
  body_rename : ∀ (q : Q) (τ : σ) {S S' : Type} (f : S → S') (s : S),
    (body q τ S s).map (rename f) = body q τ S' (f s)
  gather_rename : ∀ (n : ℕ) (q : Q) {S S' : Type} (f : S → S'),
    rename f (gather n q S) = gather n q S'
  item_rename : ∀ (n : ℕ) (q : Q) {S S' : Type} (f : S → S'), rename f (item n q S) = item n q S'
  close_rename : ∀ (n : ℕ) (q : Q) {S S' : Type} (f : S → S'),
    rename f (close n q S) = close n q S'

/-- **What the four goals read of the past.**

* `opened`: how many collections have been opened;
* `finds n q v`: whether the collection with the number `n`, which was opened for `q`, finds an error in
  `v`, if this is read of the next answer; `none` if there is no such collection;
* `comes n q τ`: the store in which the program goes on after this collection, if it was opened in the
  store `τ`; or none, or an error. -/
@[ext] structure Past (Q V σ ε : Type) : Type where
  opened : ℕ
  finds : ℕ → Q → V → Option (Option ε)
  comes : ℕ → Q → σ → Except ε (Option σ)

/-- The end of a collection: the program goes on in the store to which the answers come; or there is no
result, or it does not fit, and the branch fails; or an error is raised. -/
def Past.ends {G : Type → Type} {Q V σ ω ε S : Type} (past : Past Q V σ ε) (n : ℕ) (q : Q) (τ : σ) :
    Move (Agenda G σ) ω ε S :=
  match past.comes n q τ with
  | .ok (some τ') => .next ⟨[], τ'⟩
  | .ok none => .split []
  | .error e => .raise e

/-- A result is put into a store. If there is none, there is no store. -/
def putResult {W σ ε : Type} (put : W → σ → Except ε (Option σ)) (result : Except ε (Option W))
    (τ : σ) : Except ε (Option σ) :=
  result >>= fun w =>
    match w with
    | none => .ok none
    | some w => put w τ

namespace Collections

variable {G : Type → Type} [Scoped G] {Q T V W σ ω ε : Type} (C : Collections G Q T V W σ ω ε)

/-! ### The records -/

/-- One thing more is shown. -/
def add (records : List (T × List V)) (o : ω) : List (T × List V) :=
  match C.note o with
  | some (.opened t) => records ++ [(t, [])]
  | some (.answered n v) => records.modify n fun r => (r.1, r.2 ++ [v])
  | none => records

/-- **All collections that have been opened, with the answers that they got**, after `found` has been
shown. -/
def records (found : List ω) : List (T × List V) := found.foldl C.add []

/-- What the collection with the number `n` reads of the answers in `log`. -/
def answersTo (n : ℕ) (log : List ω) : List V :=
  log.filterMap fun o =>
    match C.note o with
    | some (.answered m v) => if m = n then some v else none
    | _ => none

/-- **What the answers `xs` to the request `q` come to**: the store in which the program goes on, if the
collection was opened in the store `τ`. -/
def comesTo (q : Q) (xs : List V) (τ : σ) : Except ε (Option σ) :=
  putResult (C.result q) ((C.collector (C.kind q)).result xs) τ

/-- **What the four goals read of the past**, read off the records: the answers of the collection. What is
done with them is said by the request `q` of the goal, not by the kind that has been shown. -/
def past (records : List (T × List V)) : Past Q V σ ε where
  opened := records.length
  finds n q v := (records[n]?).map fun r => (C.collector (C.kind q)).raises (r.2 ++ [v])
  comes n q τ :=
    match records[n]? with
    | some r => C.comesTo q r.2 τ
    | none => .ok none

variable {C}

theorem records_append (found log : List ω) :
    C.records (found ++ log) = log.foldl C.add (C.records found) := List.foldl_append ..

theorem records_opened (found : List ω) (t : T) :
    C.records (found ++ [C.shown (.opened t)]) = C.records found ++ [(t, [])] := by
  rw [records_append]
  simp only [List.foldl_cons, List.foldl_nil, add, C.note_shown]

theorem answersTo_append (n : ℕ) (log log' : List ω) :
    C.answersTo n (log ++ log') = C.answersTo n log ++ C.answersTo n log' :=
  List.filterMap_append ..

theorem answersTo_shown (n : ℕ) (v : V) : C.answersTo n [C.shown (.answered n v)] = [v] := by
  simp only [answersTo, List.filterMap_cons, C.note_shown, ite_true, List.filterMap_nil]

theorem add_getElem {records : List (T × List V)} {n : ℕ} {t : T} {xs : List V}
    (here : records[n]? = some (t, xs)) (o : ω) :
    (C.add records o)[n]? = some (t, xs ++ C.answersTo n [o]) := by
  have inside : n < records.length := (List.getElem?_eq_some_iff.mp here).1
  simp only [add, answersTo, List.filterMap_cons, List.filterMap_nil]
  cases C.note o with
  | none => simpa using here
  | some what =>
      cases what with
      | opened t' => simpa [List.getElem?_append_left inside] using here
      | answered m v =>
          by_cases same : m = n
          · simp [here, same]
          · simp [here, same]

/-- **A collection stays, and gets just the answers with its number.** -/
theorem records_getElem {found : List ω} {n : ℕ} {t : T} {xs : List V}
    (here : (C.records found)[n]? = some (t, xs)) (log : List ω) :
    (C.records (found ++ log))[n]? = some (t, xs ++ C.answersTo n log) := by
  induction log using List.reverseRecOn with
  | nil => simpa [answersTo] using here
  | append_singleton log o ih =>
      rw [← List.append_assoc, records_append]
      change (C.add (C.records (found ++ log)) o)[n]? = _
      rw [add_getElem ih, answersTo_append, List.append_assoc]

/-- The collection that was just opened has no answers yet, and its number is new. -/
theorem records_new (found : List ω) (t : T) :
    (C.records (found ++ [C.shown (.opened t)]))[(C.records found).length]? = some (t, []) := by
  rw [records_opened]
  exact List.getElem?_concat_length

theorem past_finds {records : List (T × List V)} {n : ℕ} {t : T} {xs : List V}
    (here : records[n]? = some (t, xs)) (q : Q) (v : V) :
    (C.past records).finds n q v = some ((C.collector (C.kind q)).raises (xs ++ [v])) := by
  simp only [past, here, Option.map_some]

theorem past_comes {records : List (T × List V)} {n : ℕ} {t : T} {xs : List V}
    (here : records[n]? = some (t, xs)) (q : Q) (τ : σ) :
    (C.past records).comes n q τ = C.comesTo q xs τ := by
  simp only [past, here]

/-! ### What the four goals do -/

section Goals

variable (C) {S : Type}

/-- To open a collection: its kind is shown, and then its answers are gathered. -/
def opens (past : Past Q V σ ε) (q : Q) (τ : σ) : Move (Agenda G σ) ω ε S :=
  .split [.inl (C.shown (.opened (C.kind q))), .inr ⟨[C.gather past.opened q _], τ⟩]

/-- To gather the answers: first the goals are done, and an `item` after them; when nothing is left of
this, the collection is closed. A cut in the goals commits to the first part. -/
def searches (n : ℕ) (q : Q) (τ : σ) : Move (Agenda G σ) ω ε S :=
  .fork ⟨C.body q τ _ .first ++ [C.item n q _], τ⟩ ⟨[C.close n q S], τ⟩

/-- An answer: what is read of it is shown, and the branch gives up; or it raises an error. -/
def takes (past : Past Q V σ ε) (n : ℕ) (q : Q) (τ : σ) : Move (Agenda G σ) ω ε S :=
  match past.finds n q (C.value q τ) with
  | some none => .split [.inl (C.shown (.answered n (C.value q τ)))]
  | some (some e) => .raise e
  | none => .split []

end Goals

/-- **The four goals do in the language `L` what they are meant to do**. An `item` catches no error, and
none of the four asks whether anything waits. -/
structure In (C : Collections G Q T V W σ ω ε) (L : GoalLanguage G σ ω ε) (asks : GoalQuestions G) :
    Prop where
  collect : ∀ (found : List ω) (S : Type) (q : Q) (τ : σ),
    L.act found S (C.collect q S) τ = C.opens (C.past (C.records found)) q τ
  gather : ∀ (found : List ω) (S : Type) (n : ℕ) (q : Q) (τ : σ),
    L.act found S (C.gather n q S) τ = C.searches n q τ
  item : ∀ (found : List ω) (S : Type) (n : ℕ) (q : Q) (τ : σ),
    L.act found S (C.item n q S) τ = C.takes (C.past (C.records found)) n q τ
  close : ∀ (found : List ω) (S : Type) (n : ℕ) (q : Q) (τ : σ),
    L.act found S (C.close n q S) τ = (C.past (C.records found)).ends n q τ
  passes : ∀ (S : Type) (e : ε) (n : ℕ) (q : Q), L.catches S e (C.item n q S) = none
  collect_silent : ∀ (S : Type) (q : Q), asks.ask S (C.collect q S) = none
  gather_silent : ∀ (S : Type) (n : ℕ) (q : Q), asks.ask S (C.gather n q S) = none
  item_silent : ∀ (S : Type) (n : ℕ) (q : Q), asks.ask S (C.item n q S) = none
  close_silent : ∀ (S : Type) (n : ℕ) (q : Q), asks.ask S (C.close n q S) = none

/-! ## The goal of a collection, asked by itself -/

variable (C) in
/-- The goals of the collection `q` with the number `n`, asked by themselves: an answer shows what the
collection reads of it. -/
abbrev asked (L : GoalLanguage G σ ω ε) (q : Q) (n : ℕ) : GoalLanguage G σ ω ε :=
  L.asking fun τ => C.shown (.answered n (C.value q τ))

variable (C) in
/-- What has been shown when the collection `q` has been opened. -/
abbrev opening (found : List ω) (q : Q) : List ω := found ++ [C.shown (.opened (C.kind q))]

variable (C) in
/-- **The goal of a collection as a question of its own**, after the collection has been opened. Nothing
else waits. -/
abbrev question (found : List ω) (q : Q) (τ : σ) (v : List ℕ) :
    Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε :=
  ⟨C.opening found q, [(v, .inr ⟨C.body q τ (List ℕ) v, τ⟩)], none⟩

variable {L : GoalLanguage G σ ω ε} {asks : GoalQuestions G} {found : List ω} {q : Q} {τ : σ}
  {u v : List ℕ} {K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω} {raised : Option ε}
  {y z : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε} {m : ℕ}

/-- The goals of a collection name only the scope that is made for them. -/
theorem question_within : WithinNode v (C.question (ε := ε) found q τ v).pending := by
  intro e member
  obtain rfl := List.mem_singleton.mp member
  refine ⟨List.prefix_rfl, ?_⟩
  rintro _ ⟨rfl⟩ s ⟨a, inside, named⟩
  have same := C.body_rename q τ (fun _ : Unit => v) ()
  change a ∈ C.body q τ (List ℕ) v at inside
  rw [← same] at inside
  obtain ⟨a', -, rfl⟩ := List.mem_map.mp inside
  obtain ⟨-, -, rfl⟩ := Scoped.mentions_rename named
  exact List.prefix_rfl

/-- The search for the goals by themselves stays in the part that is made for them. -/
theorem question_run_within (natural : L.Natural) {n : ℕ}
    (ran : ((C.asked L q n).search asks).run m (C.question found q τ v) = some z) :
    WithinNode v z.pending :=
  (askingTree_within (natural.asking _).rules).run question_within ran

/-- In each state of this question the collection is there, with the answers that have been shown. -/
theorem question_record
    (ran : ((C.asked L q (C.records found).length).search asks).run m
      (C.question found q τ v) = some z) :
    ∃ log, z.found = C.opening found q ++ log ∧
      (C.records z.found)[(C.records found).length]? =
        some (C.kind q, C.answersTo (C.records found).length log) := by
  obtain ⟨log, shown⟩ := (asking_run_shown ran).1
  refine ⟨log, shown.symm, ?_⟩
  rw [← shown]
  simpa using records_getElem (records_new found (C.kind q)) log

/-- The first step of a collection: its opening waits to be shown, and then its answers are to be
gathered. -/
theorem In.opening_step (collects : C.In L asks) :
    (L.search asks).next ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ =
      some ⟨found, (u ++ [0], .inl (C.shown (.opened (C.kind q)))) ::
        (u ++ [1], .inr ⟨C.gather (C.records found).length q _ :: K, τ⟩) :: rest, raised⟩ := by
  refine (GoalLanguage.search_move (collects.collect_silent _ q) ..).trans (congrArg some ?_)
  have back : (K.map (rename some)).map (rename (addresses.inSplit u)) = K := by
    rw [map_rename_rename]
    exact map_rename_id K
  rw [collects.collect, opens]
  change (⟨found, (u ++ [0], .inl _) :: (u ++ [1], .inr ⟨rename (addresses.inSplit u)
    (C.gather (C.records found).length q _) :: (K.map (rename some)).map
      (rename (addresses.inSplit u)), τ⟩) :: rest, raised⟩ : Progress ..) = _
  rw [C.gather_rename, back]
  rfl

/-- When it has been shown, the goals come first, with an `item` after them, and the `close` waits
below. -/
theorem In.gathering_step (collects : C.In L asks) :
    (L.search asks).next ⟨C.opening found q,
        (u ++ [1], .inr ⟨C.gather (C.records found).length q _ :: K, τ⟩) :: rest, raised⟩ =
      some ((C.question found q τ (u ++ [1] ++ [0])).placed (C.item (C.records found).length q _) K
        ((u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩) :: rest)
          raised) := by
  refine (GoalLanguage.search_move (collects.gather_silent _ _ q) ..).trans (congrArg some ?_)
  have back : (K.map (rename Inside.outer)).map (rename (addresses.inFork (u ++ [1]))) = K := by
    rw [map_rename_rename]
    exact map_rename_id K
  rw [collects.gather, searches]
  change (⟨_, (u ++ [1] ++ [0], .inr ⟨((C.body q τ (Inside (List ℕ)) .first ++ [C.item _ q _]) ++
    K.map (rename Inside.outer)).map (rename (addresses.inFork (u ++ [1]))), τ⟩) :: _,
      raised⟩ : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε) = _
  rw [List.map_append, List.map_append, back, C.body_rename, List.map_singleton, C.item_rename,
    List.append_assoc (C.body q τ (List ℕ) _)]
  rfl

/-- **The three steps with which a collection begins.** -/
theorem In.begins (collects : C.In L asks) :
    (L.search asks).run 3 ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ =
      some ((C.question found q τ (u ++ [1] ++ [0])).placed (C.item (C.records found).length q _) K
        ((u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩) :: rest)
          raised) := by
  have second : (L.search asks).next ⟨found, (u ++ [0], .inl
      (C.shown (.opened (C.kind q)))) :: (u ++ [1], .inr ⟨C.gather (C.records found).length q _ :: K,
        τ⟩) :: rest, raised⟩ =
          some ⟨C.opening found q,
            (u ++ [1], .inr ⟨C.gather (C.records found).length q _ :: K, τ⟩) :: rest, raised⟩ := rfl
  rw [show 3 = 1 + (1 + 1) from rfl, Machine.run_add, Machine.run_one, collects.opening_step,
    Option.bind_some, Machine.run_add, Machine.run_one, second, Option.bind_some, Machine.run_one,
      collects.gathering_step]

/-- An `item` reports an answer in which the collector finds no error. -/
theorem In.reports (collects : C.In L asks) {n : ℕ} {t : T} {xs : List V}
    (here : (C.records z.found)[n]? = some (t, xs))
    (fine : ∀ w σ' others, z.pending = (w, .inr ⟨[], σ'⟩) :: others →
      (C.collector (C.kind q)).raises (xs ++ [C.value q σ']) = none) :
    Reports L (fun τ => C.shown (.answered n (C.value q τ))) (C.item n q _) z := by
  intro w σ' others first
  rw [collects.item, takes, past_finds here, fine w σ' others first]

omit [Scoped G] in
/-- What waits below the goals of a collection lies outside their part of the search. -/
theorem outside_question (outside : ∀ e ∈ rest, ¬ u <+: e.1) (b : ω ⊕ Agenda G σ (List ℕ)) :
    ∀ e ∈ (u ++ [1] ++ [1], b) :: rest, ¬ u ++ [1] ++ [0] <+: e.1 := by
  intro e member
  rcases List.mem_cons.mp member with rfl | member
  · intro above
    have same := above.eq_of_length (by simp)
    simp at same
  · exact fun above => outside e member
      ((List.append_assoc u [1] [0] ▸ List.prefix_append u [1, 0]).trans above)

/-- **The search with a collection is the search for its goals by themselves**, step for step, after the
three steps with which it begins, as long as there is no error. -/
theorem In.runs (collects : C.In L asks) (natural : L.Natural) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (ran : ((C.asked L q (C.records found).length).search asks).run m
      (C.question found q τ (u ++ [1] ++ [0])) = some y)
    (fine : y.raised = none)
    (reports : ∀ k < m, ∀ z, ((C.asked L q (C.records found).length).search asks).run k
      (C.question found q τ (u ++ [1] ++ [0])) = some z →
        Reports L (fun τ => C.shown (.answered (C.records found).length (C.value q τ)))
          (C.item (C.records found).length q _) z) :
    (L.search asks).run (3 + m)
        ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ =
      some (y.placed (C.item (C.records found).length q _) K
        ((u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩) :: rest) raised) :=
  Machine.run_trans collects.begins
    (asked_run natural question_within ran fine reports (collects.item_silent _ _ _)
      (outside_question outside _) raised)

/-- **A collection comes to what its goal gives when it is asked by itself.** The search for the goal by
itself has ended without an error, having shown `log`, and the collector finds no error in the answers.
Then the search with the collection has shown the same after three steps more; nothing is left of the
goal; and the collection is closed with just these answers, in this order. -/
theorem In.gathers (collects : C.In L asks) (natural : L.Natural) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    {log : List ω}
    (ran : ((C.asked L q (C.records found).length).search asks).run m
      (C.question found q τ (u ++ [1] ++ [0])) = some ⟨C.opening found q ++ log, [], none⟩)
    (fine : (C.collector (C.kind q)).raises (C.answersTo (C.records found).length log) = none) :
    (L.search asks).run (3 + m)
        ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ =
      some ⟨C.opening found q ++ log,
        (u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩) :: rest, raised⟩ ∧
      (C.records (C.opening found q ++ log))[(C.records found).length]? =
        some (C.kind q, C.answersTo (C.records found).length log) := by
  obtain ⟨log', same, record⟩ := question_record ran
  obtain rfl : log = log' := List.append_cancel_left same
  refine ⟨collects.runs natural outside ran rfl fun k less z ran' => ?_, record⟩
  obtain ⟨log₁, shown, here⟩ := question_record ran'
  refine collects.reports here fun w σ' others first => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt less
  rw [Nat.add_assoc, Machine.run_add, ran'] at ran
  have before := answer_shown first ran rfl
  rw [shown, List.append_assoc] at before
  obtain ⟨log₂, whole⟩ := List.prefix_append_right_inj _ |>.mp before
  rw [← whole, answersTo_append, answersTo_append, answersTo_shown] at fine
  exact Collector.raises_of_prefix (List.prefix_append _ _) fine

/-! ### Errors, and the end of a collection -/

variable (L K) in
/-- **The state after an error** `e` that a goal at the node `w` has raised when `found` has been shown.
The goals `K` come after it, and `rest` waits. If none of them catches the error, the search has ended
with it. Otherwise the search commits to the scope in which it is caught, and goes on. -/
def afterError (found : List ω) (w : List ℕ) (rest : Waiting (Agenda G σ) ω) (raised : Option ε)
    (e : ε) : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε :=
  addresses.act found raised w rest (L.andThen K (.raise e))

omit C in
/-- **Nothing is left of what waits inside the scope in which an error is caught.** So it does not matter
which branches wait inside the node `u`, if every goal in `K` that catches the error does it in a scope
that holds `u`. -/
theorem afterError_inside {w : List ℕ} {others : Waiting (Agenda G σ) ω} {e : ε}
    (inside : ∀ e' ∈ others, u <+: e'.1)
    (holds : ∀ s b, L.unwind e K = some (s, b) → s <+: u) :
    afterError L K found w (others ++ rest) raised e = afterError L K found w rest raised e := by
  unfold afterError
  simp only [GoalLanguage.andThen]
  cases caught : L.unwind e K with
  | none => rfl
  | some r =>
      obtain ⟨s, b⟩ := r
      have gone : others.filter (fun e' => !addresses.covers s e'.1) = [] :=
        List.filter_eq_nil_iff.mpr fun e' member => by
          simp [addresses, (holds s b caught).trans (inside e' member)]
      simp only [Naming.act, List.filter_append, gone, List.nil_append]

/-- **The end of a collection**: the answers have come to the store `τ'`, and the program goes on in
it. -/
theorem In.closes (collects : C.In L asks) {n : ℕ} {t : T} {xs : List V} {w : List ℕ} {τ' : σ}
    (here : (C.records found)[n]? = some (t, xs))
    (comes : C.comesTo q xs τ = .ok (some τ')) :
    (L.search asks).next ⟨found, (w, .inr ⟨C.close n q _ :: K, τ⟩) :: rest, raised⟩ =
      some ⟨found, (w, .inr ⟨K, τ'⟩) :: rest, raised⟩ := by
  refine (GoalLanguage.search_move (collects.close_silent _ n q) ..).trans (congrArg some ?_)
  rw [collects.close, Past.ends, past_comes here, comes]
  rfl

/-- If there is no result, as with the greatest of no answers, or if it does not fit, the branch
fails. -/
theorem In.closes_without (collects : C.In L asks) {n : ℕ} {t : T} {xs : List V} {w : List ℕ}
    (here : (C.records found)[n]? = some (t, xs)) (comes : C.comesTo q xs τ = .ok none) :
    (L.search asks).next ⟨found, (w, .inr ⟨C.close n q _ :: K, τ⟩) :: rest, raised⟩ =
      some ⟨found, rest, raised⟩ := by
  refine (GoalLanguage.search_move (collects.close_silent _ n q) ..).trans (congrArg some ?_)
  rw [collects.close, Past.ends, past_comes here, comes]
  rfl

/-- If an error is found at the end only, it is raised then. -/
theorem In.closes_raises (collects : C.In L asks) {n : ℕ} {t : T} {xs : List V} {w : List ℕ} {e : ε}
    (here : (C.records found)[n]? = some (t, xs)) (comes : C.comesTo q xs τ = .error e) :
    (L.search asks).next ⟨found, (w, .inr ⟨C.close n q _ :: K, τ⟩) :: rest, raised⟩ =
      some (afterError L K found w rest raised e) := by
  refine (GoalLanguage.search_move (collects.close_silent _ n q) ..).trans (congrArg some ?_)
  rw [collects.close, Past.ends, past_comes here, comes]
  rfl

/-- **An error of the goal is raised where it arises**, and goes on as if a goal in the place of the
collection had raised it. The search for the goal by itself has come to the state `z`, and its next step
raises the error `e`. Nothing is left of the collection then. `holds`: whoever catches the error does so
in a scope that holds the collection. -/
theorem In.raises (collects : C.In L asks) (natural : L.Natural) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (ran : ((C.asked L q (C.records found).length).search asks).run m
      (C.question found q τ (u ++ [1] ++ [0])) = some z) (still : z.raised = none)
    (reports : ∀ k < m, ∀ z, ((C.asked L q (C.records found).length).search asks).run k
      (C.question found q τ (u ++ [1] ++ [0])) = some z →
        Reports L (fun τ => C.shown (.answered (C.records found).length (C.value q τ)))
          (C.item (C.records found).length q _) z)
    (one : ((C.asked L q (C.records found).length).search asks).next z = some y) {e : ε}
    (raises : y.raised = some e) (holds : ∀ s b, L.unwind e K = some (s, b) → s <+: u) :
    ∃ w, u <+: w ∧ (L.search asks).run (3 + m + 1)
      ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ =
        some (afterError L K z.found w rest raised e) := by
  obtain ⟨w, b, others, first, -, next⟩ := asked_raises one still raises
    (collects.passes (List ℕ) e (C.records found).length q) (collects.item_silent _ _ _) (K := K)
      (rest := (u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩) :: rest)
        raised
  have within := question_run_within natural ran
  rw [first] at within
  have above : u <+: u ++ [1] ++ [0] := List.append_assoc u [1] [0] ▸ List.prefix_append u [1, 0]
  refine ⟨w, above.trans (within _ (List.mem_cons_self ..)).1,
    Machine.run_trans (collects.runs natural outside ran still reports) ?_⟩
  rw [Machine.run_one, next]
  refine congrArg some ?_
  rw [← afterError_inside (others := others.map (continuedBy (C.item (C.records found).length q _ ::
    K)) ++ [(u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩)]) ?_ holds,
      List.append_assoc (others.map _)]
  · rfl
  · intro e' member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨e₀, there, rfl⟩ := List.mem_map.mp member
      exact above.trans (within e₀ (List.mem_cons_of_mem _ there)).1
    · obtain rfl := List.mem_singleton.mp member
      exact List.append_assoc u [1] [1] ▸ List.prefix_append u [1, 1]

/-- **An answer in which the collector finds an error raises it at once.** In the state `z` of the search
for the goal by itself the first branch has an answer, `σ'`. -/
theorem In.answer_raises (collects : C.In L asks) (natural : L.Natural)
    (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (ran : ((C.asked L q (C.records found).length).search asks).run m
      (C.question found q τ (u ++ [1] ++ [0])) = some z) (still : z.raised = none)
    (reports : ∀ k < m, ∀ z, ((C.asked L q (C.records found).length).search asks).run k
      (C.question found q τ (u ++ [1] ++ [0])) = some z →
        Reports L (fun τ => C.shown (.answered (C.records found).length (C.value q τ)))
          (C.item (C.records found).length q _) z)
    {w : List ℕ} {σ' : σ} {others : Waiting (Agenda G σ) ω}
    (first : z.pending = (w, .inr ⟨[], σ'⟩) :: others) {log : List ω}
    (shown : z.found = C.opening found q ++ log) {e : ε}
    (finds : (C.collector (C.kind q)).raises
      (C.answersTo (C.records found).length log ++ [C.value q σ']) = some e)
    (holds : ∀ s b, L.unwind e K = some (s, b) → s <+: u) :
    (L.search asks).run (3 + m + 1)
      ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ =
        some (afterError L K z.found w rest raised e) := by
  obtain ⟨log', same, here⟩ := question_record ran
  obtain rfl : log = log' := List.append_cancel_left (shown.symm.trans same)
  have within := question_run_within natural ran
  refine Machine.run_trans (collects.runs natural outside ran still reports) ?_
  rw [Machine.run_one]
  obtain ⟨foundZ, pending, raisedZ⟩ := z
  obtain rfl : pending = _ := first
  have above : u <+: u ++ [1] ++ [0] := List.append_assoc u [1] [0] ▸ List.prefix_append u [1, 0]
  refine (GoalLanguage.search_move (collects.item_silent _ (C.records found).length q) ..).trans
    (congrArg some ?_)
  rw [← afterError_inside (others := others.map (continuedBy (C.item (C.records found).length q _ ::
    K)) ++ [(u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: K, τ⟩)]) ?_ holds,
      List.append_assoc (others.map _)]
  · change addresses.act foundZ raised w _
      (L.andThen K (L.act foundZ (List ℕ) (C.item (C.records found).length q _) σ')) = _
    rw [collects.item, takes, past_finds here, finds]
    rfl
  · intro e' member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨e₀, there, rfl⟩ := List.mem_map.mp member
      exact above.trans (within e₀ (List.mem_cons_of_mem _ there)).1
    · obtain rfl := List.mem_singleton.mp member
      exact List.append_assoc u [1] [1] ▸ List.prefix_append u [1, 1]

/-- **If the search for the goal by itself never ends, the search with the collection never does.** `calm`:
it makes any number of steps, raises no error, and the collector finds none in the answers. -/
theorem In.endless (collects : C.In L asks) (natural : L.Natural) (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (calm : ∀ m, ∃ z log, ((C.asked L q (C.records found).length).search asks).run m
      (C.question found q τ (u ++ [1] ++ [0])) = some z ∧ z.raised = none ∧
        z.found = C.opening found q ++ log ∧ (C.collector (C.kind q)).raises
          (C.answersTo (C.records found).length log) = none) (m : ℕ) :
    ∃ x, (L.search asks).run m
      ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ = some x := by
  suffices all : ∃ x, (L.search asks).run (3 + m)
      ⟨found, (u, .inr ⟨C.collect q _ :: K, τ⟩) :: rest, raised⟩ = some x by
    obtain ⟨x, ran⟩ := all
    rw [Nat.add_comm] at ran
    obtain ⟨y, first, -⟩ := Machine.run_split ran
    exact ⟨y, first⟩
  obtain ⟨y, -, ran, fine, -, -⟩ := calm m
  refine ⟨_, collects.runs natural outside ran fine fun k less z ran' => ?_⟩
  obtain ⟨log₁, shown, here⟩ := question_record ran'
  refine collects.reports here fun w σ' others first => ?_
  -- two steps later the answer has been shown
  obtain ⟨z₂, log₂, ran₂, -, shown₂, none₂⟩ := calm (k + 2)
  rw [Machine.run_add, ran'] at ran₂
  obtain ⟨foundZ, pending, raisedZ⟩ := z
  obtain rfl : pending = _ := first
  obtain rfl := Option.some.inj ran₂
  have whole : log₂ = log₁ ++ [C.shown (.answered (C.records found).length (C.value q σ'))] := by
    have both : C.opening found q ++ log₂ = foundZ ++
        [C.shown (.answered (C.records found).length (C.value q σ'))] := shown₂.symm
    rw [show foundZ = _ from shown, List.append_assoc (C.opening found q)] at both
    exact List.append_cancel_left both
  rwa [whole, answersTo_append, answersTo_shown] at none₂

/-! ## The list need not be kept -/

variable (C) in
/-- **A way to serve some requests.** For each kind of collection a collector, whose results may be of
another sort, `W'`, and what is done with them. For the requests that it `serves` it finds the same
errors at the same answers, and the answers come to the same store. -/
structure Service (W' : Type) where
  serves : Q → Prop
  collector : T → Collector V W' ε
  result : Q → W' → σ → Except ε (Option σ)
  raises : ∀ {q : Q}, serves q → ∀ xs : List V,
    (collector (C.kind q)).raises xs = (C.collector (C.kind q)).raises xs
  comes : ∀ {q : Q}, serves q → ∀ (xs : List V) (τ : σ),
    putResult (result q) ((collector (C.kind q)).result xs) τ = C.comesTo q xs τ

variable (C) in
/-- The collectors with which the collections are defined serve all requests. -/
def itself : C.Service W :=
  ⟨fun _ => True, C.collector, C.result, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **A list of which only a function is wanted need not be made.** The requests that are served make a
list of the answers (`raises`), and do with it what depends only on what the collector `wanted t` makes
of the list (`comes`). Then this collector serves them, if it keeps its errors until the end. -/
def serves_function {W' : Type} (serves : Q → Prop) (wanted : T → Collector V W' ε)
    (put : Q → W' → σ → Except ε (Option σ))
    (raises : ∀ {q}, serves q → ∀ xs, (C.collector (C.kind q)).raises xs = none)
    (comes : ∀ {q}, serves q → ∀ xs τ,
      C.comesTo q xs τ = putResult (put q) ((wanted (C.kind q)).result xs) τ) : C.Service W' where
  serves := serves
  collector t := (wanted t).late
  result := put
  raises served xs := by
    rw [raises served, Collector.raises, Collector.after_late]
    rfl
  comes served xs τ := by rw [Collector.result_late, comes served]

namespace Service

variable {W' : Type} (s : C.Service W')

/-- **What is kept of a collection in place of its answers**: its kind, and the state of its collector,
or the error that an answer has raised. -/
abbrev Running : Type := Σ t : T, Except ε (s.collector t).State

/-- One thing more is shown: a new collection begins with the first state, and an answer is one step of
the collector. -/
def keep (values : List s.Running) (o : ω) : List s.Running :=
  match C.note o with
  | some (.opened t) => values ++ [⟨t, .ok (s.collector t).start⟩]
  | some (.answered n v) =>
      values.modify n fun r => ⟨r.1, r.2 >>= fun state => (s.collector r.1).step state v⟩
  | none => values

/-- **What the four goals read of the past, read off the states of the collectors.** Here it is the kind
shown at the opening that says which collector has been run. -/
def past (values : List s.Running) : Past Q V σ ε where
  opened := values.length
  finds n _ v := (values[n]?).map fun r =>
    Collector.errorOf (r.2 >>= fun state => (s.collector r.1).step state v)
  comes n q τ :=
    match values[n]? with
    | some r => putResult (s.result q) (r.2 >>= (s.collector r.1).finish) τ
    | none => .ok none

/-- What is kept are the states after the answers. -/
theorem running_eq (found : List ω) : found.foldl s.keep [] =
    (C.records found).map fun r => ⟨r.1, (s.collector r.1).after r.2⟩ := by
  induction found using List.reverseRecOn with
  | nil => rfl
  | append_singleton found o ih =>
      rw [List.foldl_append, ih, records_append]
      change s.keep _ o = (C.add _ o).map _
      unfold keep add
      cases C.note o with
      | none => rfl
      | some what =>
          cases what with
          | opened t => simp
          | answered n v =>
              refine List.ext_getElem? fun i => ?_
              simp only [List.getElem?_modify, List.getElem?_map]
              cases (C.records found)[i]? with
              | none => rfl
              | some r =>
                  by_cases same : n = i
                  · simp [same, Collector.after_concat]
                  · simp [same]

/-- The number of collections is known. -/
theorem past_opened (found : List ω) :
    (s.past (found.foldl s.keep [])).opened = (C.past (C.records found)).opened := by
  rw [running_eq]
  exact List.length_map _

/-- **The list of the answers need not be kept.** Who keeps for each collection the state of a collector
that serves the request `q` knows whether the next answer raises an error, if the collection was opened
with the kind of `q`. -/
theorem past_finds_eq {found : List ω} {q : Q} (served : s.serves q) {n : ℕ} {xs : List V}
    (here : (C.records found)[n]? = some (C.kind q, xs)) (v : V) :
    (s.past (found.foldl s.keep [])).finds n q v = (C.past (C.records found)).finds n q v := by
  rw [past_finds here, running_eq]
  simp only [past, List.getElem?_map, here, Option.map_some]
  rw [← s.raises served, Collector.raises, Collector.after_concat]

/-- **And what the answers come to.** -/
theorem past_comes_eq {found : List ω} {q : Q} (served : s.serves q) {n : ℕ} {xs : List V}
    (here : (C.records found)[n]? = some (C.kind q, xs)) (τ : σ) :
    (s.past (found.foldl s.keep [])).comes n q τ = (C.past (C.records found)).comes n q τ := by
  rw [past_comes here, running_eq]
  simp only [past, List.getElem?_map, here, Option.map_some]
  exact s.comes served xs τ

end Service

end Collections

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms Collections.records_getElem
#print axioms Collections.In.begins
#print axioms Collections.In.runs
#print axioms Collections.In.gathers
#print axioms Collections.In.closes
#print axioms Collections.In.closes_without
#print axioms Collections.In.closes_raises
#print axioms Collections.In.raises
#print axioms Collections.In.answer_raises
#print axioms Collections.In.endless
#print axioms Collections.serves_function
#print axioms Collections.Service.running_eq
#print axioms Collections.Service.past_finds_eq
#print axioms Collections.Service.past_comes_eq

end Axioms
