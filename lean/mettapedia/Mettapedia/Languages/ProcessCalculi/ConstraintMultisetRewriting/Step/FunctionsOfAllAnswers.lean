module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.CollectionsOfAnswers

/-!
# A list of all answers, and then a function of the list

`findall(X, G, L), length(L, N)` makes a list, and all that is wanted of it is its length. If nobody else
reads the list, the program may as well ask for a collection that comes to the function of the list, and
then the list need not be made (`Collections.serves_function`).

**The two programs cannot be told apart** (`In.function_of_list`). The goal is searched as before, step
for step, whether it ends or not, and shows the same; its errors are raised at the same moments. At the
end the one program puts the list into its store and the next goal computes the function of it, and the
other puts the value of the function there at once.

An error in the function comes at the end in both. That is not how `aggregate_all/3` treats an answer
that is no number: there the error comes with the answer, and nothing is asked after it
(`In.answer_raises`). So a list and then its sum may be replaced by a sum that keeps its error until the
end, but not by one that raises it at the answer.

## What is assumed

* Both collections are of one kind, read the same of an answer, and have the same goals; and no answer
  raises an error, as when a list is made.
* The goal that computes the function is done in one step (`AtOnce`), catches no error, and asks nothing.
  The goals whose answers are collected may ask whether anything waits, as a cleanup does.
* What comes after cannot tell the two stores apart that differ in the list (`after`). For Prolog this is
  so if the variable of the list occurs nowhere else (`FunctionsOfListsInProlog`).

The law is about one state of the search. `switching_goes_on` says that a replacement of this sort may be
made at every step, as often as a run comes to a place for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CreditSimulation

universe u u' v

/-- **One step of the one machine for some of the other**: from there on it is known that it goes on. -/
theorem GoesOnFor.first_step {X : Type u} {Y : Type u'} {V : Type v} {F : Machine X V}
    {G : Machine Y V} {s k c : ℕ} {x x' : X} {y y' : Y} (same : F.seen x = G.seen y)
    (one : F.next x = some x') (ran : G.run c y = some y') (pays : 1 ≤ s * c)
    (goes : GoesOnFor F G s k x' y') : GoesOnFor F G s k x y := by
  refine .of_steps (R := fun k₁ x₁ y₁ => k₁ = k ∧ x₁ = x ∧ y₁ = y) ?_ ?_ ?_ ⟨rfl, rfl, rfl⟩
  · rintro _ _ _ ⟨-, rfl, rfl⟩
    exact same
  · rintro _ _ _ x₁ ⟨rfl, rfl, rfl⟩ one'
    obtain rfl := Option.some.inj (one.symm.trans one')
    exact ⟨c, y', _, ran, .inr goes, by omega⟩
  · rintro _ _ _ ⟨-, rfl, rfl⟩ stopped
    exact absurd (one.symm.trans stopped) (by simp)

/-- The machine that goes on from `better x` in the place of `x`, whatever state `x` it comes to. -/
def Machine.switching {X : Type u} {V : Type v} (F : Machine X V) (better : X → X) : Machine X V where
  next x := F.next (better x)
  seen := F.seen

/-- **What may be replaced once may be replaced at every step.** `right`: nobody can tell that the machine
goes on from `better x`. `Good` is a fact about states from which this follows, and which is kept. Then
nobody can tell that the machine does so every time. -/
theorem switching_goes_on {X : Type u} {V : Type v} {F : Machine X V} {better : X → X}
    {Good : X → Prop} (right : ∀ {x}, Good x → GoesOnFor F F 1 0 (better x) x)
    (kept : ∀ {x x'}, Good x → F.next (better x) = some x' → Good x') {x : X} (good : Good x) :
    GoesOnFor (F.switching better) F 1 0 x x := by
  have switched : ∀ {k : ℕ} {x y : X}, Good x → GoesOnFor F F 1 k x y →
      GoesOnFor F F 1 k (better x) y := fun good goes =>
    ((right good).trans goes).mono le_rfl (by omega)
  refine Simulates.goesOnFor (R := fun k x y => Good x ∧ GoesOnFor F F 1 k x y) ⟨?_, ?_, ?_⟩
    ⟨good, .refl F x⟩
  · rintro k x y ⟨-, goes⟩
    exact goes.seen
  · rintro k x y x' ⟨good, goes⟩ one
    obtain ⟨m, y', k', ran, later, paid⟩ :=
      (switched good goes).after (n := 1) ((F.run_one _).trans one)
    exact ⟨m, y', k', ran, ⟨kept good one, later⟩, by omega⟩
  · rintro k x y ⟨good, goes⟩ stopped
    exact (switched good goes).stop stopped

end Mettapedia.Machines.CreditSimulation

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation
open Mettapedia.Algebra.Collections (Collector)

namespace Collections

variable {G : Type → Type} [Scoped G] {Q T V W σ ω ω' ε : Type}
  {C : Collections G Q T V W σ ω ε} {L : GoalLanguage G σ ω ε} {asks : GoalQuestions G}
  {found : List ω} {q q' : Q} {τ : σ} {u : List ℕ} {b : G (List ℕ)} {K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω}
  {raised : Option ε} {look : List ω × Option ε → ω'}

/-- **What a goal does at once**: it goes on in a store, or fails, or raises an error. -/
inductive AtOnce {S : Type} : Move (Agenda G σ) ω ε S → Except ε (Option σ) → Prop
  | next (τ : σ) : AtOnce (.next ⟨[], τ⟩) (.ok (some τ))
  | split (τ : σ) : AtOnce (.split [.inr ⟨[], τ⟩]) (.ok (some τ))
  | fails : AtOnce (.split []) (.ok none)
  | raises (e : ε) : AtOnce (.raise e) (.error e)

omit [Scoped G] in
/-- A goal that catches no error lets errors pass to the goals after it. -/
theorem unwind_passes {e : ε} (passes : L.catches (List ℕ) e b = none) :
    L.unwind e (b :: K) = L.unwind e K := by
  simp only [GoalLanguage.unwind, passes]

variable (look) in
/-- **What comes after a collection may be replaced together with the collection.** Two collections are of
one kind, read the same of an answer and have the same goals; no answer raises an error; and `b` catches
none. `ends`: when nothing is left of the goals, the one that is closed, with `K` after it, goes on for
the other one, with `b` and `K` after it. Then so it is from the beginning. -/
theorem In.replace_after (collects : C.In L asks) (natural : L.Natural)
    (outside : ∀ e ∈ rest, ¬ u <+: e.1) (kind : C.kind q' = C.kind q) (value : C.value q' = C.value q)
    (body : C.body q' = C.body q) (calm : ∀ xs, (C.collector (C.kind q)).raises xs = none)
    (passes : ∀ e, L.catches (List ℕ) e b = none)
    (holds : ∀ e s b', L.unwind e K = some (s, b') → s <+: u)
    (ends : ∀ log, GoesOnFor ((L.search asks).watch look) ((L.search asks).watch look) 1 0
      ⟨C.opening found q ++ log,
        (u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q' _ :: K, τ⟩) :: rest, raised⟩
      ⟨C.opening found q ++ log,
        (u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: b :: K, τ⟩) :: rest,
          raised⟩) :
    GoesOnFor ((L.search asks).watch look) ((L.search asks).watch look) 1 0
      ⟨found, (u, .inr ⟨C.collect q' _ :: K, τ⟩) :: rest, raised⟩
      ⟨found, (u, .inr ⟨C.collect q _ :: b :: K, τ⟩) :: rest, raised⟩ := by
  have openings : C.opening found q' = C.opening found q := by
    change found ++ [C.shown (.opened (C.kind q'))] = _
    rw [kind]
  have questions : C.question (ε := ε) found q' τ (u ++ [1] ++ [0]) =
      C.question found q τ (u ++ [1] ++ [0]) := by
    change (⟨C.opening found q', [(_, .inr ⟨C.body q' τ (List ℕ) _, τ⟩)], none⟩ :
      Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε) = _
    rw [openings, body]
  have above : u <+: u ++ [1] ++ [0] := List.append_assoc u [1] [0] ▸ List.prefix_append u [1, 0]
  -- while the goals are searched
  have inside : ∀ m z, ((C.asked L q (C.records found).length).search asks).run m
      (C.question found q τ (u ++ [1] ++ [0])) = some z → z.raised = none →
        GoesOnFor ((L.search asks).watch look) ((L.search asks).watch look) 1 0
          (z.placed (C.item (C.records found).length q' _) K
            ((u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q' _ :: K, τ⟩) :: rest) raised)
          (z.placed (C.item (C.records found).length q _) (b :: K)
            ((u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: b :: K, τ⟩) :: rest)
              raised) := by
    intro m z ran fine
    by_cases left : z.pending = []
    · obtain ⟨log, shown, -⟩ := question_record ran
      have here := ends log
      rw [← shown] at here
      obtain ⟨foundZ, pending, raisedZ⟩ := z
      obtain rfl : pending = [] := left
      exact here
    refine .of_steps (R := fun k x y => k = 0 ∧ ∃ m z,
      ((C.asked L q (C.records found).length).search asks).run m
        (C.question found q τ (u ++ [1] ++ [0])) = some z ∧ z.raised = none ∧ z.pending ≠ [] ∧
      x = z.placed (C.item (C.records found).length q' _) K
        ((u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q' _ :: K, τ⟩) :: rest) raised ∧
      y = z.placed (C.item (C.records found).length q _) (b :: K)
        ((u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q _ :: b :: K, τ⟩) :: rest)
          raised) ?_ ?_ ?_ ⟨rfl, m, z, ran, fine, left, rfl, rfl⟩
    · rintro _ _ _ ⟨-, m, z, -, -, -, rfl, rfl⟩
      rfl
    · rintro _ _ _ x' ⟨rfl, m, z, ran, fine, left, rfl, rfl⟩ one
      have within := question_run_within natural ran
      obtain ⟨z₁, next⟩ : ∃ z₁,
          ((C.asked L q (C.records found).length).search asks).next z = some z₁ := by
        obtain ⟨foundZ, _ | ⟨e, pending⟩, raisedZ⟩ := z
        · exact absurd rfl left
        · exact ⟨_, rfl⟩
      have ran₁ := Machine.run_trans ran ((Machine.run_one _ _).trans next)
      cases error : z₁.raised with
      | none =>
          obtain ⟨log, -, here⟩ := question_record ran
          have reports : Reports L (fun τ => C.shown (.answered (C.records found).length
              (C.value q τ))) (C.item (C.records found).length q _) z :=
            collects.reports here fun _ _ _ _ => calm _
          have reports' : Reports L (fun τ => C.shown (.answered (C.records found).length
              (C.value q τ))) (C.item (C.records found).length q' _) z := by
            have all := collects.reports (q := q') (kind ▸ here) fun _ _ _ _ => kind ▸ calm _
            rwa [value] at all
          have first := asked_step (K := K) natural within next error reports'
            (collects.item_silent _ _ _)
              (outside_question outside (.inr ⟨C.close (C.records found).length q' _ :: K, τ⟩)) raised
          have second := asked_step (K := b :: K) natural within next error reports
            (collects.item_silent _ _ _)
              (outside_question outside (.inr ⟨C.close (C.records found).length q _ :: b :: K, τ⟩))
                raised
          obtain rfl := Option.some.inj (first.symm.trans one)
          refine ⟨1, _, 0, (Machine.run_one _ _).trans second, ?_, by omega⟩
          by_cases done : z₁.pending = []
          · refine .inr ?_
            obtain ⟨log, shown, -⟩ := question_record ran₁
            have here := ends log
            rw [← shown] at here
            obtain ⟨foundZ, pending, raisedZ⟩ := z₁
            obtain rfl : pending = [] := done
            exact here
          · exact .inl ⟨rfl, _, z₁, ran₁, error, done, rfl, rfl⟩
      | some e =>
          obtain ⟨w, x₀, others, first, -, next₁⟩ := asked_raises next fine error
            (collects.passes (List ℕ) e (C.records found).length q') (collects.item_silent _ _ _) (K := K)
              (rest := (u ++ [1] ++ [1], .inr ⟨C.close (C.records found).length q' _ :: K, τ⟩) ::
                rest) raised
          obtain ⟨w', x₀', others', first', -, next₂⟩ := asked_raises next fine error
            (collects.passes (List ℕ) e (C.records found).length q) (collects.item_silent _ _ _)
              (K := b :: K)
              (rest := (u ++ [1] ++ [1],
                .inr ⟨C.close (C.records found).length q _ :: b :: K, τ⟩) :: rest) raised
          obtain ⟨here, rfl⟩ := List.cons.inj (first.symm.trans first')
          obtain ⟨rfl, -⟩ := Prod.mk.inj here
          rw [first] at within
          have gone : ∀ (a : G (List ℕ)) (K' : List (G (List ℕ)))
              (x : List ℕ × (ω ⊕ Agenda G σ (List ℕ))), u <+: x.1 → (∀ s b', L.unwind e K' =
                some (s, b') → s <+: u) → addresses.act z.found raised w
                  (others.map (continuedBy (a :: K')) ++ x :: rest) (L.andThen K' (.raise e)) =
                    afterError L K' z.found w rest raised e := by
            intro a K' x below holds'
            rw [← afterError_inside (u := u) (others := others.map (continuedBy (a :: K')) ++ [x]) ?_
              holds', List.append_assoc]
            · rfl
            · intro e' member
              rcases List.mem_append.mp member with member | member
              · obtain ⟨e₀, there, rfl⟩ := List.mem_map.mp member
                exact above.trans (within e₀ (List.mem_cons_of_mem _ there)).1
              · obtain rfl := List.mem_singleton.mp member
                exact below
          have below : u <+: u ++ [1] ++ [1] :=
            List.append_assoc u [1] [1] ▸ List.prefix_append u [1, 1]
          rw [gone _ K _ below (holds e)] at next₁
          rw [gone _ (b :: K) _ below (by rw [unwind_passes (passes e)]; exact holds e)] at next₂
          have same : afterError L (b :: K) z.found w rest raised e =
              afterError L K z.found w rest raised e := by
            unfold afterError
            simp only [GoalLanguage.andThen, unwind_passes (passes e)]
          rw [same] at next₂
          obtain rfl := Option.some.inj (next₁.symm.trans one)
          exact ⟨1, _, 0, (Machine.run_one _ _).trans next₂, .inr (.refl _ _), by omega⟩
    · rintro _ _ _ ⟨-, m, z, -, -, left, rfl, rfl⟩ stopped
      obtain ⟨foundZ, _ | ⟨e, pending⟩, raisedZ⟩ := z
      · exact absurd rfl left
      · cases stopped
  -- the three steps before
  have start := inside 0 _ rfl rfl
  have first := collects.opening_step (found := found) (q := q') (τ := τ) (u := u) (K := K)
    (rest := rest) (raised := raised)
  have second := collects.opening_step (found := found) (q := q) (τ := τ) (u := u) (K := b :: K)
    (rest := rest) (raised := raised)
  have third := collects.gathering_step (found := found) (q := q') (τ := τ) (u := u) (K := K)
    (rest := rest) (raised := raised)
  have fourth := collects.gathering_step (found := found) (q := q) (τ := τ) (u := u) (K := b :: K)
    (rest := rest) (raised := raised)
  rw [questions, openings] at third
  rw [kind] at first
  refine .first_step (c := 1) rfl first ((Machine.run_one _ _).trans second) le_rfl ?_
  refine .first_step (c := 1) rfl (x' := ⟨C.opening found q, _, raised⟩)
    (y' := ⟨C.opening found q, _, raised⟩) rfl ((Machine.run_one _ _).trans rfl) le_rfl ?_
  exact .first_step (c := 1) rfl third ((Machine.run_one _ _).trans fourth) le_rfl start

variable (look) in
/-- **A list of all answers and then a function of the list**: `q` asks for the list, and `b` computes the
function; `q'` asks for the value of the function. For each list `xs` of answers: the list fits
(`list`), in the store `τ₁ xs`, and what `b` does there at once is what the collection `q'` comes to
(`function`), but for the store in which the program goes on; and with this, what comes after goes on
alike (`after`). Then nobody can tell the two programs apart. -/
theorem In.function_of_list (collects : C.In L asks) (natural : L.Natural)
    (outside : ∀ e ∈ rest, ¬ u <+: e.1) (kind : C.kind q' = C.kind q) (value : C.value q' = C.value q)
    (body : C.body q' = C.body q) (calm : ∀ xs, (C.collector (C.kind q)).raises xs = none)
    (passes : ∀ e, L.catches (List ℕ) e b = none) (silent : asks.ask (List ℕ) b = none)
    (holds : ∀ e s b', L.unwind e K = some (s, b') → s <+: u) {τ₁ : List V → σ}
    {outcome : List V → Except ε (Option σ)}
    (list : ∀ xs, C.comesTo q xs τ = .ok (some (τ₁ xs)))
    (function : ∀ found' xs, AtOnce (L.act found' (List ℕ) b (τ₁ xs)) (outcome xs))
    (after : ∀ log xs, match outcome xs, C.comesTo q' xs τ with
      | .ok (some τ₂), .ok (some τ₂') => ∀ w, u ++ [1] ++ [1] <+: w →
          GoesOnFor ((L.search asks).watch look) ((L.search asks).watch look) 1 0
            ⟨C.opening found q ++ log, (u ++ [1] ++ [1], .inr ⟨K, τ₂'⟩) :: rest, raised⟩
            ⟨C.opening found q ++ log, (w, .inr ⟨K, τ₂⟩) :: rest, raised⟩
      | .ok none, .ok none => True
      | .error e, .error e' => e = e'
      | _, _ => False) :
    GoesOnFor ((L.search asks).watch look) ((L.search asks).watch look) 1 0
      ⟨found, (u, .inr ⟨C.collect q' _ :: K, τ⟩) :: rest, raised⟩
      ⟨found, (u, .inr ⟨C.collect q _ :: b :: K, τ⟩) :: rest, raised⟩ := by
  refine collects.replace_after look natural outside kind value body calm passes holds fun log => ?_
  obtain ⟨xs, here⟩ : ∃ xs, (C.records (C.opening found q ++ log))[(C.records found).length]? =
      some (C.kind q, xs) :=
    ⟨_, records_getElem (records_new found (C.kind q)) log⟩
  have closes := collects.closes (K := b :: K) (rest := rest) (raised := raised)
    (w := u ++ [1] ++ [1]) here (list xs)
  have does := function (C.opening found q ++ log) xs
  have next : ∀ move, L.act (C.opening found q ++ log) (List ℕ) b (τ₁ xs) = move →
      (L.search asks).next ⟨C.opening found q ++ log,
        (u ++ [1] ++ [1], .inr ⟨b :: K, τ₁ xs⟩) :: rest, raised⟩ =
          some (addresses.act (C.opening found q ++ log) raised (u ++ [1] ++ [1]) rest
            (L.andThen K move)) := by
    rintro _ rfl
    exact GoalLanguage.search_move silent ..
  have both := after log xs
  have here' : (C.records (C.opening found q ++ log))[(C.records found).length]? =
      some (C.kind q', xs) := kind ▸ here
  generalize L.act (C.opening found q ++ log) (List ℕ) b (τ₁ xs) = move at does next
  generalize outcome xs = done at does both
  have two : ∀ {x}, (L.search asks).next ⟨C.opening found q ++ log,
      (u ++ [1] ++ [1], .inr ⟨b :: K, τ₁ xs⟩) :: rest, raised⟩ = some x →
        ((L.search asks).watch look).run 2 ⟨C.opening found q ++ log, (u ++ [1] ++ [1],
          .inr ⟨C.close (C.records found).length q _ :: b :: K, τ⟩) :: rest, raised⟩ = some x := by
    intro x more
    rw [Machine.watch_run]
    exact Machine.run_trans ((Machine.run_one _ _).trans closes) ((Machine.run_one _ _).trans more)
  cases does with
  | next τ₂ =>
      cases comes : C.comesTo q' xs τ with
      | error e =>
          rw [comes] at both
          exact both.elim
      | ok w =>
          cases w with
          | none =>
              rw [comes] at both
              exact both.elim
          | some τ₂' =>
              rw [comes] at both
              exact .first_step (c := 2) rfl (collects.closes here' comes) (two (next _ rfl))
                (by omega) (both _ List.prefix_rfl)
  | split τ₂ =>
      cases comes : C.comesTo q' xs τ with
      | error e =>
          rw [comes] at both
          exact both.elim
      | ok w =>
          cases w with
          | none =>
              rw [comes] at both
              exact both.elim
          | some τ₂' =>
              rw [comes] at both
              have back : (K.map (rename some)).map
                  (rename (addresses.inSplit (u ++ [1] ++ [1]))) = K := by
                rw [map_rename_rename]
                exact map_rename_id K
              have moved := next _ rfl
              have shape : addresses.act (C.opening found q ++ log) raised (u ++ [1] ++ [1]) rest
                  (L.andThen K (.split [.inr ⟨[], τ₂⟩])) =
                    ⟨C.opening found q ++ log, (u ++ [1] ++ [1] ++ [0], .inr ⟨K, τ₂⟩) :: rest,
                      raised⟩ := by
                change (⟨_, (u ++ [1] ++ [1] ++ [0], Sum.inr (⟨(K.map (rename some)).map
                  (rename (addresses.inSplit (u ++ [1] ++ [1]))), τ₂⟩ : Agenda G σ (List ℕ))) ::
                    rest, raised⟩ : Progress ..) = _
                rw [back]
              rw [shape] at moved
              exact .first_step (c := 2) rfl (collects.closes here' comes) (two moved)
                (by omega) (both _ (List.prefix_append _ _))
  | fails =>
      cases comes : C.comesTo q' xs τ with
      | error e =>
          rw [comes] at both
          exact both.elim
      | ok w =>
          cases w with
          | some τ₂' =>
              rw [comes] at both
              exact both.elim
          | none =>
              exact .first_step (c := 2) rfl (collects.closes_without here' comes)
                (two (next _ rfl)) (by omega) (.refl _ _)
  | raises e =>
      cases comes : C.comesTo q' xs τ with
      | ok w =>
          rw [comes] at both
          cases w <;> exact both.elim
      | error e' =>
          rw [comes] at both
          obtain rfl : e = e' := both
          exact .first_step (c := 2) rfl (collects.closes_raises here' comes)
            (two (next _ rfl)) (by omega) (.refl _ _)

end Collections

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms Mettapedia.Machines.CreditSimulation.GoesOnFor.first_step
#print axioms Mettapedia.Machines.CreditSimulation.switching_goes_on
#print axioms Collections.In.replace_after
#print axioms Collections.In.function_of_list

end Axioms
