module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Machine

/-!
# Every firing the machine can commit to

The machine commits to the first firing it finds. Passing a found firing over, and resuming the newest
choice point instead, lets it reach every firing: the moves of the machine are its transitions and,
at a found firing, the pass (`Move`). One firing of the machine at a store (`Fires`) is a firing its
moves find from the search with an allowance of one, published by its transitions
(`fires_publication`).

* `fires_iff`: **the machine fires exactly the evaluator's firings**: one firing of the machine leads
  from a store to the publication of one of `firings`, and every firing of `firings` is one firing of
  the machine.

The proof reads every configuration of the search as the list of matches it still hands to the run's
success continuation (`Config.pending`): transitions keep the list, a pass drops its head, and every
member of the list is reached (`reaches_pending`, by a logical relation on continuation data like the
totality proof), while nothing outside the list is (`pending_of_moves`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)

universe uF u v w

variable {F : Type uF} {T : Type u} {V : Type v} {B : Type w} [DecidableEq V] (M : Matcher T V B)
  (A : Answers F T V B) (P : List (RuleWithCondition F T))

/-- **The moves of the machine**: its transitions, and passing a found firing to resume the newest
choice point. -/
inductive Move : Config F T V B → Config F T V B → Prop
  | step {c c' : Config F T V B} : step M A P c = some c' → Move c c'
  | pass {a : ℕ} {s : Store V} {m : PointedMatch V B} {fk : Failure F T V B} :
      Move (.succeed a s .fire m fk) (.fail a s fk)

/-- **One firing of the machine**: from the search at a store with an allowance of one, its moves find
a firing, and the store becomes the firing's publication. -/
def Fires (s s' : Store V) : Prop :=
  ∃ (m : PointedMatch V B) (fk : Failure F T V B),
    Relation.ReflTransGen (Move M A P) (.run 1 s) (.succeed 1 s .fire m fk) ∧ s' = publish s m.base

/-- **The publication is the machine's**: from a found firing, its transitions commit and publish,
reaching the next search at the published store. -/
theorem fires_publication (s : Store V) (m : PointedMatch V B) (fk : Failure F T V B) :
    Steps M A P (.succeed 1 s .fire m fk) (.run 0 (publish s m.base)) := by
  have making : ∀ (s : Store V) (ws : List V), Steps M A P (.making 0 s ws) (.run 0 (s.makeAll ws)) := by
    intro s ws
    induction ws generalizing s with
    | nil => exact .single rfl
    | cons w ws ih => exact .head rfl (ih (s.add w))
  have taking : ∀ (s : Store V) (os : List ℕ) (ws : List V),
      Steps M A P (.taking 0 s os ws) (.run 0 ((s.takeAll os).makeAll ws)) := by
    intro s os ws
    induction os generalizing s with
    | nil => exact .head rfl (making s ws)
    | cons o os ih => exact .head rfl (ih (s.remove o))
  exact .head rfl (taking s m.base.taken m.base.made)

/-! ## What a configuration of the search still hands on -/

/-- The matches a success continuation hands to the run's success continuation, from one match. -/
def Success.all (s : Store V) : Success F T → PointedMatch V B → List (PointedMatch V B)
  | .goals gs next, m => (solve M A s gs m).flatMap (Success.all s next)
  | .fire, m => [m]

/-- The matches a choice point hands to the run's success continuation when resumed. -/
def Failure.all (s : Store V) : Failure F T V B → List (PointedMatch V B)
  | .scan role pattern next rest m older =>
      (rest.flatMap fun x =>
        match attempt M role pattern m.base x with
        | some m' => Success.all M A s next ⟨m', m.points⟩
        | none => []) ++ Failure.all s older
  | .ask c next rest m older =>
      (rest.flatMap fun point =>
        match answer M A c m point with
        | some m' => Success.all M A s next m'
        | none => []) ++ Failure.all s older
  | .rules rest older => (firings M A rest s).map Prod.snd ++ Failure.all s older
  | .quiescent => []

/-- **The matches a configuration of the search still hands to the run's success continuation**, in
order. -/
def Config.pending : Config F T V B → List (PointedMatch V B)
  | .run _ s => (firings M A P s).map Prod.snd
  | .rules _ s ρs fk => (firings M A ρs s).map Prod.snd ++ Failure.all M A s fk
  | .solve _ s gs m sk fk =>
      (Conditions.solve M A s gs m).flatMap (Success.all M A s sk) ++ Failure.all M A s fk
  | .scan _ s role pattern next cands m fk =>
      (cands.flatMap fun x =>
        match attempt M role pattern m.base x with
        | some m' => Success.all M A s next ⟨m', m.points⟩
        | none => []) ++ Failure.all M A s fk
  | .ask _ s c next cands m fk =>
      (cands.flatMap fun point =>
        match answer M A c m point with
        | some m' => Success.all M A s next m'
        | none => []) ++ Failure.all M A s fk
  | .succeed _ s sk m fk => Success.all M A s sk m ++ Failure.all M A s fk
  | .fail _ s fk => Failure.all M A s fk
  | _ => []

theorem firings_cons_snd (s : Store V) (ρ : RuleWithCondition F T) (ρs : List (RuleWithCondition F T)) :
    (firings M A (ρ :: ρs) s).map Prod.snd =
      solve M A s (goals ρ) (PointedMatch.start M) ++ (firings M A ρs s).map Prod.snd := by
  simp [firings, List.map_flatMap, Function.comp_def]

theorem pending_premise (a : ℕ) (s : Store V) (role : Role) (pattern : T) (gs : List (Goal F T))
    (m₀ : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B) :
    (Config.solve a s (.premise role pattern :: gs) m₀ sk fk).pending M A P =
      (Config.scan a s role pattern (.goals gs sk) s.occurrences m₀ fk).pending M A P := by
  simp only [Config.pending, solve, Success.all, List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  intro x _
  cases attempt M role pattern m₀.base x <;> rfl

theorem pending_condition (a : ℕ) (s : Store V) (c : Condition F T) (gs : List (Goal F T))
    (m₀ : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B) :
    (Config.solve a s (.condition c :: gs) m₀ sk fk).pending M A P =
      (Config.ask a s c (.goals gs sk) (A.list c m₀.base.bindings) m₀ fk).pending M A P := by
  simp only [Config.pending, solve, Success.all, List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  intro point _
  cases answer M A c m₀ point <;> rfl

theorem pending_rules_cons (a : ℕ) (s : Store V) (ρ : RuleWithCondition F T)
    (ρs : List (RuleWithCondition F T)) (fk : Failure F T V B) :
    (Config.rules a s (ρ :: ρs) fk).pending M A P =
      (Config.solve a s (goals ρ) (PointedMatch.start M) .fire (.rules ρs fk)).pending M A P := by
  simp only [Config.pending, Success.all, List.flatMap_singleton', Failure.all]
  rw [firings_cons_snd, List.append_assoc]

/-! ## Every pending match is reached -/

section Reach

variable (a : ℕ) (s : Store V)

/-- A choice point whose pending matches are all reached. -/
def ReachesFailure (fk : Failure F T V B) : Prop :=
  ∀ m ∈ Failure.all M A s fk, ∃ fk', Relation.ReflTransGen (Move M A P) (.fail a s fk) (.succeed a s .fire m fk')

/-- A success continuation that, with any choice point whose matches are reached, reaches all its
pending matches. -/
def ReachesSuccess (sk : Success F T) : Prop :=
  ∀ (m₀ : PointedMatch V B) (fk : Failure F T V B), ReachesFailure M A P a s fk →
    ∀ m ∈ Success.all M A s sk m₀ ++ Failure.all M A s fk,
      ∃ fk', Relation.ReflTransGen (Move M A P) (.succeed a s sk m₀ fk) (.succeed a s .fire m fk')

theorem scan_reaches (role : Role) (pattern : T) (next : Success F T)
    (good : ReachesSuccess M A P a s next) :
    ∀ (cands : List (ℕ × V)) (m₀ : PointedMatch V B) (fk : Failure F T V B),
      ReachesFailure M A P a s fk →
      ∀ m ∈ (Config.scan a s role pattern next cands m₀ fk).pending M A P,
        ∃ fk', Relation.ReflTransGen (Move M A P) (.scan a s role pattern next cands m₀ fk)
          (.succeed a s .fire m fk')
  | [], m₀, fk, failing, m, inside => by
      obtain ⟨fk', reached⟩ := failing m (by simpa [Config.pending] using inside)
      exact ⟨fk', .head (.step rfl) reached⟩
  | x :: rest, m₀, fk, failing, m, inside => by
      have restReached := scan_reaches role pattern next good rest m₀ fk failing
      cases attempted : attempt M role pattern m₀.base x with
      | none =>
          have stepped : step M A P (.scan a s role pattern next (x :: rest) m₀ fk) =
              some (.scan a s role pattern next rest m₀ fk) := by simp [step, attempted]
          have later : m ∈ (Config.scan a s role pattern next rest m₀ fk).pending M A P := by
            simpa [Config.pending, attempted] using inside
          obtain ⟨fk', reached⟩ := restReached m later
          exact ⟨fk', .head (.step stepped) reached⟩
      | some m' =>
          have stepped : step M A P (.scan a s role pattern next (x :: rest) m₀ fk) =
              some (.succeed a s next ⟨m', m₀.points⟩ (.scan role pattern next rest m₀ fk)) := by
            simp [step, attempted]
          have resumed : ReachesFailure M A P a s (.scan role pattern next rest m₀ fk) := by
            intro m'' member
            obtain ⟨fk', reached⟩ := restReached m'' (by simpa [Config.pending, Failure.all] using member)
            exact ⟨fk', .head (.step rfl) reached⟩
          have split : m ∈ Success.all M A s next ⟨m', m₀.points⟩ ++
              Failure.all M A s (.scan role pattern next rest m₀ fk) := by
            simpa [Config.pending, Failure.all, attempted, List.append_assoc] using inside
          obtain ⟨fk', reached⟩ := good ⟨m', m₀.points⟩ _ resumed m split
          exact ⟨fk', .head (.step stepped) reached⟩

theorem ask_reaches (c : Condition F T) (next : Success F T) (good : ReachesSuccess M A P a s next) :
    ∀ (cands : List V) (m₀ : PointedMatch V B) (fk : Failure F T V B),
      ReachesFailure M A P a s fk →
      ∀ m ∈ (Config.ask a s c next cands m₀ fk).pending M A P,
        ∃ fk', Relation.ReflTransGen (Move M A P) (.ask a s c next cands m₀ fk) (.succeed a s .fire m fk')
  | [], m₀, fk, failing, m, inside => by
      obtain ⟨fk', reached⟩ := failing m (by simpa [Config.pending] using inside)
      exact ⟨fk', .head (.step rfl) reached⟩
  | point :: rest, m₀, fk, failing, m, inside => by
      have restReached := ask_reaches c next good rest m₀ fk failing
      cases answered : answer M A c m₀ point with
      | none =>
          have stepped : step M A P (.ask a s c next (point :: rest) m₀ fk) =
              some (.ask a s c next rest m₀ fk) := by simp [step, answered]
          have later : m ∈ (Config.ask a s c next rest m₀ fk).pending M A P := by
            simpa [Config.pending, answered] using inside
          obtain ⟨fk', reached⟩ := restReached m later
          exact ⟨fk', .head (.step stepped) reached⟩
      | some m' =>
          have stepped : step M A P (.ask a s c next (point :: rest) m₀ fk) =
              some (.succeed a s next m' (.ask c next rest m₀ fk)) := by simp [step, answered]
          have resumed : ReachesFailure M A P a s (.ask c next rest m₀ fk) := by
            intro m'' member
            obtain ⟨fk', reached⟩ := restReached m'' (by simpa [Config.pending, Failure.all] using member)
            exact ⟨fk', .head (.step rfl) reached⟩
          have split : m ∈ Success.all M A s next m' ++ Failure.all M A s (.ask c next rest m₀ fk) := by
            simpa [Config.pending, Failure.all, answered, List.append_assoc] using inside
          obtain ⟨fk', reached⟩ := good m' _ resumed m split
          exact ⟨fk', .head (.step stepped) reached⟩

theorem solve_reaches :
    ∀ (gs : List (Goal F T)) (m₀ : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B),
      ReachesSuccess M A P a s sk → ReachesFailure M A P a s fk →
      ∀ m ∈ (Config.solve a s gs m₀ sk fk).pending M A P,
        ∃ fk', Relation.ReflTransGen (Move M A P) (.solve a s gs m₀ sk fk) (.succeed a s .fire m fk')
  | [], m₀, sk, fk, good, failing, m, inside => by
      obtain ⟨fk', reached⟩ := good m₀ fk failing m (by simpa [Config.pending, solve] using inside)
      exact ⟨fk', .head (.step rfl) reached⟩
  | .premise role pattern :: gs, m₀, sk, fk, good, failing, m, inside => by
      have next : ReachesSuccess M A P a s (.goals gs sk) := by
        intro m₁ fk₁ failing₁ m' member
        obtain ⟨fk', reached⟩ := solve_reaches gs m₁ sk fk₁ good failing₁ m'
          (by simpa [Config.pending, Success.all] using member)
        exact ⟨fk', .head (.step rfl) reached⟩
      have here : m ∈ (Config.scan a s role pattern (.goals gs sk) s.occurrences m₀ fk).pending M A P := by
        rw [← pending_premise]
        exact inside
      obtain ⟨fk', reached⟩ := scan_reaches M A P a s role pattern _ next s.occurrences m₀ fk failing m here
      exact ⟨fk', .head (.step rfl) reached⟩
  | .condition c :: gs, m₀, sk, fk, good, failing, m, inside => by
      have next : ReachesSuccess M A P a s (.goals gs sk) := by
        intro m₁ fk₁ failing₁ m' member
        obtain ⟨fk', reached⟩ := solve_reaches gs m₁ sk fk₁ good failing₁ m'
          (by simpa [Config.pending, Success.all] using member)
        exact ⟨fk', .head (.step rfl) reached⟩
      have here : m ∈ (Config.ask a s c (.goals gs sk) (A.list c m₀.base.bindings) m₀ fk).pending M A P := by
        rw [← pending_condition]
        exact inside
      obtain ⟨fk', reached⟩ := ask_reaches M A P a s c _ next _ m₀ fk failing m here
      exact ⟨fk', .head (.step rfl) reached⟩
  | .determinate d :: gs, m₀, sk, fk, good, failing, m, inside => by
      cases applied : d.apply M s m₀.base with
      | none =>
          have stepped : step M A P (.solve a s (.determinate d :: gs) m₀ sk fk) = some (.fail a s fk) := by
            simp [step, applied]
          obtain ⟨fk', reached⟩ := failing m (by simpa [Config.pending, solve, applied] using inside)
          exact ⟨fk', .head (.step stepped) reached⟩
      | some m' =>
          have stepped : step M A P (.solve a s (.determinate d :: gs) m₀ sk fk) =
              some (.solve a s gs ⟨m', m₀.points⟩ sk fk) := by simp [step, applied]
          obtain ⟨fk', reached⟩ := solve_reaches gs ⟨m', m₀.points⟩ sk fk good failing m
            (by simpa [Config.pending, solve, applied] using inside)
          exact ⟨fk', .head (.step stepped) reached⟩

theorem fire_reaches : ReachesSuccess M A P a s .fire := by
  intro m₀ fk failing m inside
  simp only [Success.all, List.singleton_append, List.mem_cons] at inside
  rcases inside with rfl | older
  · exact ⟨fk, .refl⟩
  · obtain ⟨fk', reached⟩ := failing m older
    exact ⟨fk', .head .pass reached⟩

theorem success_reaches : ∀ sk : Success F T, ReachesSuccess M A P a s sk
  | .fire => fire_reaches M A P a s
  | .goals gs next => by
      intro m₀ fk failing m inside
      obtain ⟨fk', reached⟩ := solve_reaches M A P a s gs m₀ next fk (success_reaches next) failing m
        (by simpa [Config.pending, Success.all] using inside)
      exact ⟨fk', .head (.step rfl) reached⟩

theorem rules_reaches :
    ∀ (ρs : List (RuleWithCondition F T)) (fk : Failure F T V B), ReachesFailure M A P a s fk →
      ∀ m ∈ (Config.rules a s ρs fk).pending M A P,
        ∃ fk', Relation.ReflTransGen (Move M A P) (.rules a s ρs fk) (.succeed a s .fire m fk')
  | [], fk, failing, m, inside => by
      obtain ⟨fk', reached⟩ := failing m (by simpa [Config.pending, firings] using inside)
      exact ⟨fk', .head (.step rfl) reached⟩
  | ρ :: ρs, fk, failing, m, inside => by
      have resumed : ReachesFailure M A P a s (.rules ρs fk) := by
        intro m' member
        obtain ⟨fk', reached⟩ := rules_reaches ρs fk failing m' (by simpa [Config.pending, Failure.all] using member)
        exact ⟨fk', .head (.step rfl) reached⟩
      have here : m ∈ (Config.solve a s (goals ρ) (PointedMatch.start M) .fire (.rules ρs fk)).pending M A P := by
        rw [← pending_rules_cons]
        exact inside
      obtain ⟨fk', reached⟩ := solve_reaches M A P a s (goals ρ) (PointedMatch.start M) .fire (.rules ρs fk)
        (fire_reaches M A P a s) resumed m here
      exact ⟨fk', .head (.step rfl) reached⟩

theorem failure_reaches : ∀ fk : Failure F T V B, ReachesFailure M A P a s fk
  | .quiescent => by
      intro m inside
      simp [Failure.all] at inside
  | .scan role pattern next rest m₀ older => by
      intro m inside
      obtain ⟨fk', reached⟩ := scan_reaches M A P a s role pattern next (success_reaches M A P a s next) rest m₀
        older (failure_reaches older) m (by simpa [Config.pending, Failure.all] using inside)
      exact ⟨fk', .head (.step rfl) reached⟩
  | .ask c next rest m₀ older => by
      intro m inside
      obtain ⟨fk', reached⟩ := ask_reaches M A P a s c next (success_reaches M A P a s next) rest m₀
        older (failure_reaches older) m (by simpa [Config.pending, Failure.all] using inside)
      exact ⟨fk', .head (.step rfl) reached⟩
  | .rules rest older => by
      intro m inside
      obtain ⟨fk', reached⟩ := rules_reaches M A P a s rest older (failure_reaches older) m
        (by simpa [Config.pending, Failure.all] using inside)
      exact ⟨fk', .head (.step rfl) reached⟩

/-- **Every firing is found**: from the search at a store, the machine's moves reach every match of
`firings` at the run's success continuation. -/
theorem reaches_pending (m : PointedMatch V B) (inside : m ∈ (firings M A P s).map Prod.snd) :
    ∃ fk, Relation.ReflTransGen (Move M A P) (.run a s) (.succeed a s .fire m fk) := by
  obtain ⟨fk, reached⟩ := rules_reaches M A P a s P .quiescent (failure_reaches M A P a s .quiescent) m
    (by simpa [Config.pending, Failure.all] using inside)
  exact ⟨fk, .head (.step rfl) reached⟩

end Reach

/-! ## Nothing else is found -/

/-- The store and the allowance of a configuration of the search. -/
def Config.searching : Config F T V B → Option (ℕ × Store V)
  | .run a s | .rules a s .. | .solve a s .. | .scan a s .. | .ask a s .. | .succeed a s .. | .fail a s _ =>
      some (a, s)
  | _ => none

/-- The allowance of a configuration. -/
def Config.allowance : Config F T V B → Option ℕ
  | .run a _ | .rules a .. | .solve a .. | .scan a .. | .ask a .. | .succeed a .. | .fail a .. | .taking a ..
  | .making a .. => some a
  | .halt _ => none

/-- A transition of the search that does not commit keeps the store, the allowance and the pending
matches. -/
theorem pending_of_step {c c' : Config F T V B} {a : ℕ} {s : Store V} (searching : c.searching = some (a, s))
    (stepped : step M A P c = some c') :
    (c'.searching = some (a, s) ∧ ∀ m ∈ c'.pending M A P, m ∈ c.pending M A P) ∨
      c'.allowance = some (a - 1) ∧ 0 < a ∨ c'.allowance = none := by
  cases c with
  | run a' s' =>
      cases searching
      cases stepped
      left
      exact ⟨rfl, fun m inside => by simpa [Config.pending, Failure.all] using inside⟩
  | rules a' s' ρs fk =>
      cases searching
      cases ρs with
      | nil =>
          cases stepped
          left
          exact ⟨rfl, fun m inside => by simpa [Config.pending, firings] using inside⟩
      | cons ρ ρs =>
          cases stepped
          left
          refine ⟨rfl, fun m inside => ?_⟩
          rw [pending_rules_cons]
          exact inside
  | solve a' s' gs m₀ sk fk =>
      cases searching
      cases gs with
      | nil =>
          cases stepped
          left
          exact ⟨rfl, fun m inside => by simpa [Config.pending, solve] using inside⟩
      | cons g gs =>
          cases g with
          | premise role pattern =>
              cases stepped
              left
              refine ⟨rfl, fun m inside => ?_⟩
              rw [pending_premise]
              exact inside
          | condition c =>
              cases stepped
              left
              refine ⟨rfl, fun m inside => ?_⟩
              rw [pending_condition]
              exact inside
          | determinate d =>
              simp only [step] at stepped
              cases applied : d.apply M s m₀.base with
              | none =>
                  rw [applied] at stepped
                  cases stepped
                  left
                  exact ⟨rfl, fun m inside => by simpa [Config.pending, solve, applied] using inside⟩
              | some m' =>
                  rw [applied] at stepped
                  cases stepped
                  left
                  exact ⟨rfl, fun m inside => by simpa [Config.pending, solve, applied] using inside⟩
  | scan a' s' role pattern next cands m₀ fk =>
      cases searching
      cases cands with
      | nil =>
          cases stepped
          left
          exact ⟨rfl, fun m inside => by simpa [Config.pending] using inside⟩
      | cons x rest =>
          simp only [step] at stepped
          cases attempted : attempt M role pattern m₀.base x with
          | none =>
              rw [attempted] at stepped
              cases stepped
              left
              refine ⟨rfl, fun m inside => ?_⟩
              simp only [Config.pending, List.flatMap_cons, attempted, List.nil_append] at inside ⊢
              exact inside
          | some m' =>
              rw [attempted] at stepped
              cases stepped
              left
              refine ⟨rfl, fun m inside => ?_⟩
              simpa [Config.pending, Failure.all, attempted, List.append_assoc] using inside
  | ask a' s' c next cands m₀ fk =>
      cases searching
      cases cands with
      | nil =>
          cases stepped
          left
          exact ⟨rfl, fun m inside => by simpa [Config.pending] using inside⟩
      | cons point rest =>
          simp only [step] at stepped
          cases answered : answer M A c m₀ point with
          | none =>
              rw [answered] at stepped
              cases stepped
              left
              refine ⟨rfl, fun m inside => ?_⟩
              simp only [Config.pending, List.flatMap_cons, answered, List.nil_append] at inside ⊢
              exact inside
          | some m' =>
              rw [answered] at stepped
              cases stepped
              left
              refine ⟨rfl, fun m inside => ?_⟩
              simpa [Config.pending, Failure.all, answered, List.append_assoc] using inside
  | succeed a' s' sk m₀ fk =>
      cases searching
      cases sk with
      | goals gs next =>
          cases stepped
          left
          exact ⟨rfl, fun m inside => by simpa [Config.pending, Success.all] using inside⟩
      | fire =>
          cases a with
          | zero =>
              cases stepped
              exact Or.inr (Or.inr rfl)
          | succ a'' =>
              cases stepped
              exact Or.inr (Or.inl ⟨rfl, Nat.succ_pos a''⟩)
  | fail a' s' fk =>
      cases searching
      cases fk with
      | scan role pattern next rest m₀ fk =>
          cases stepped
          left
          exact ⟨rfl, fun m inside => by simpa [Config.pending, Failure.all] using inside⟩
      | ask c next rest m₀ fk =>
          cases stepped
          left
          exact ⟨rfl, fun m inside => by simpa [Config.pending, Failure.all] using inside⟩
      | rules ρs fk =>
          cases stepped
          left
          exact ⟨rfl, fun m inside => by simpa [Config.pending, Failure.all] using inside⟩
      | quiescent =>
          cases stepped
          exact Or.inr (Or.inr rfl)
  | taking _ _ _ _ => cases searching
  | making _ _ _ => cases searching
  | halt _ => cases searching

/-- Transitions never raise the allowance. -/
theorem allowance_of_step {c c' : Config F T V B} {a : ℕ} (allowed : c.allowance = some a)
    (stepped : step M A P c = some c') : (∃ a', c'.allowance = some a' ∧ a' ≤ a) ∨ c'.allowance = none := by
  cases c with
  | run a' s => cases allowed; cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩
  | rules a' s ρs fk => cases allowed; cases ρs <;> (cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩)
  | solve a' s gs m sk fk =>
      cases allowed
      cases gs with
      | nil => cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩
      | cons g gs =>
          cases g with
          | premise => cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩
          | condition => cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩
          | determinate d =>
              simp only [step] at stepped
              split at stepped <;> (cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩)
  | scan a' s role pattern next cands m fk =>
      cases allowed
      cases cands with
      | nil => cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩
      | cons x rest =>
          simp only [step] at stepped
          split at stepped <;> (cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩)
  | ask a' s c next cands m fk =>
      cases allowed
      cases cands with
      | nil => cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩
      | cons point rest =>
          simp only [step] at stepped
          split at stepped <;> (cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩)
  | succeed a' s sk m fk =>
      cases allowed
      cases sk with
      | goals => cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩
      | fire =>
          cases a with
          | zero => cases stepped; exact Or.inr rfl
          | succ a'' => cases stepped; exact Or.inl ⟨a'', rfl, Nat.le_succ a''⟩
  | fail a' s fk =>
      cases allowed
      cases fk with
      | quiescent => cases stepped; exact Or.inr rfl
      | _ => cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩
  | taking a' s os ws => cases allowed; cases os <;> (cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩)
  | making a' s ws => cases allowed; cases ws <;> (cases stepped; exact Or.inl ⟨_, rfl, le_rfl⟩)
  | halt o => cases allowed

/-- **Nothing outside the pending matches is found**: along the moves from a configuration of the
search, every configuration is either still searching the same store at the same allowance, with
pending matches among the original ones, or has a smaller allowance, or has halted. -/
theorem pending_of_moves {c₀ c : Config F T V B} {a : ℕ} {s : Store V}
    (searching : c₀.searching = some (a, s)) (moved : Relation.ReflTransGen (Move M A P) c₀ c) :
    (c.searching = some (a, s) ∧ ∀ m ∈ c.pending M A P, m ∈ c₀.pending M A P) ∨
      (∃ a', c.allowance = some a' ∧ a' < a) ∨ c.allowance = none := by
  induction moved with
  | refl => exact Or.inl ⟨searching, fun _ inside => inside⟩
  | @tail c₁ c₂ _ last ih =>
      rcases ih with ⟨still, within⟩ | ⟨a', lower, smaller⟩ | halted
      · cases last with
        | step stepped =>
            rcases pending_of_step M A P still stepped with ⟨same, kept⟩ | ⟨lower, positive⟩ | halted
            · exact Or.inl ⟨same, fun m inside => within m (kept m inside)⟩
            · exact Or.inr (Or.inl ⟨a - 1, lower, Nat.sub_lt positive Nat.one_pos⟩)
            · exact Or.inr (Or.inr halted)
        | pass =>
            simp only [Config.searching, Option.some.injEq, Prod.mk.injEq] at still
            obtain ⟨rfl, rfl⟩ := still
            refine Or.inl ⟨rfl, fun m inside => within m ?_⟩
            simp only [Config.pending, Success.all, List.singleton_append]
            exact List.mem_cons_of_mem _ inside
      · cases last with
        | step stepped =>
            rcases allowance_of_step M A P lower stepped with ⟨a'', lower', le⟩ | halted
            · exact Or.inr (Or.inl ⟨a'', lower', lt_of_le_of_lt le smaller⟩)
            · exact Or.inr (Or.inr halted)
        | pass =>
            simp only [Config.allowance, Option.some.injEq] at lower
            subst lower
            exact Or.inr (Or.inl ⟨_, rfl, smaller⟩)
      · cases c₁ with
        | halt o =>
            cases last with
            | step stepped => cases stepped
        | _ => simp [Config.allowance] at halted

/-- **The machine fires exactly the evaluator's firings.** -/
theorem fires_iff (s s' : Store V) : Fires M A P s s' ↔ ∃ f ∈ firings M A P s, s' = publish s f.2.base := by
  constructor
  · rintro ⟨m, fk, moved, rfl⟩
    rcases pending_of_moves M A P (c₀ := .run 1 s) rfl moved with ⟨_, within⟩ | ⟨a', lower, smaller⟩ | halted
    · have found := within m (by simp [Config.pending, Success.all])
      obtain ⟨f, inside, same⟩ := List.mem_map.mp found
      exact ⟨f, inside, by rw [same]⟩
    · simp only [Config.allowance, Option.some.injEq] at lower
      omega
    · simp [Config.allowance] at halted
  · rintro ⟨f, inside, rfl⟩
    obtain ⟨fk, reached⟩ := reaches_pending M A P 1 s f.2 (List.mem_map_of_mem inside)
    exact ⟨f.2, fk, reached, rfl⟩

end Mettapedia.Machines.TIsa.Derivation.Conditions
