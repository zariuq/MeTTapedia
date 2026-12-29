module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalLanguages
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchCongruence

/-!
# A goal is worth its answers

A depth-first search has a goal `a` to do, then the goals `K`, and other branches wait. Suppose the
search of `a` by itself is known: which answers it gives, in which order. Then `a` need not be
searched again. The search may go on with one branch for each answer, followed by `K`.

## When this is true

It is not enough that the search of `a` by itself ends, shows nothing and raises no error. What
comes after `a` may change what `a` still has to read: if `K`, run after the first answer, adds a
clause, the second answer may be another one. So the exact condition (`Leaves`) is about each part
of the search at the time when it runs:

* up to the first answer, the search has to do now what is said of it;
* **what is left after an answer has to be worth the answers that are left at every later moment**,
  whatever has been shown in between.

The other conditions are that the goal commits only to scopes of its own, and that its steps show
nothing. In a world that does not change, the search of the goal by itself is enough
(`EndsWith.leaves`).

Nothing has to be a finished answer. The list may end in a branch that is not searched any further:
the rest of a search that is not known yet, or a branch that raises an error. A list of answers
then ends with an error, or with a search that still has to be made.

## What is proved

* `Worth`: what it means that some goals may be replaced, **whatever comes after them, whatever
  else waits, and with the number of steps that this saves**. The search then gives the same
  answers in the same order and number, and has the same end, also if it never ends
  (`GoesOnFor.sees_iff`, `GoesOnFor.ends_iff`). The steps that are saved may be spent on finding the
  answers in another way (`Machine.Saves`).
* `Worth.refl`, `Worth.trans`, `Worth.of_step`, `Worth.behind`: how such replacements are put
  together, one after the other and one inside the other.
* `Leaves.worth`: what the search of some goals by itself leaves is what they are worth.
* `EndsWith.leaves`: if the search of a goal by itself ends with some answers, and what it does is
  the same at every later moment, the goal is worth these answers.
* `Worth.in_place`: at any moment of a search the next goal may be replaced by what it is worth.
* `Worth.within`: what some goals are worth, they are worth inside a longer branch and beside
  others.
* `InnerSteps`: the steps of some goals by themselves are the steps that they make in every search
  (`InnerSteps.run`), inside a longer branch and beside others (`InnerSteps.within`), and in every
  language in which the goals do the same (`InnerSteps.of_same`).
* `Comes`: goals of which only one answer is asked, the only one there is or the first. It says which
  steps the search makes to this answer, **what it leaves waiting**, and that nothing comes of this
  whenever its turn comes. `Comes.behind`, `Comes.alone`, `Comes.close` put such goals together.

One answer and no answer are cases of this. So is a condition, of which only the first answer
counts: the goal `(C -> A ; B)` is worth the one branch that goes on with `A` or with `B`, because
the commitment after `C` is one of its own steps, and takes the other answers of `C` away before
anybody asks for them.

## What is not covered

Goals that commit to a scope from outside, as a cut in a disjunction does, are worth the branch that
still has to commit, not more. How the list of answers is found, and whether finding it ends, is no
part of this.

## Related work

For searches whose answers are a multiset, without commitments and in a world that does not change,
this is the monad law of `Search.Outcome`, and `SearchTabling` uses recorded answers in place of a
search. Here the answers are in order, some may be cut away, and between two answers the world may
change.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

section Worth

variable {G : Type → Type} [Scoped G] {σ ω ε : Type}

/-! ## Goals that come after a search -/

omit [Scoped G] in
/-- What waits, if the goals `K` come after it. -/
def continuedBy (K : List (G (List ℕ))) (e : List ℕ × (ω ⊕ Agenda G σ (List ℕ))) :
    List ℕ × (ω ⊕ Agenda G σ (List ℕ)) :=
  (e.1, e.2.map id fun b => b.andThen K)

theorem place_continued (w : List ℕ) (K : List (G (List ℕ)))
    (xs : List (ω ⊕ Agenda G σ (Option (List ℕ)))) (i : ℕ) :
    addresses.place w i (xs.map (Sum.map id fun b => b.andThen (K.map (rename some)))) =
      (addresses.place w i xs).map (continuedBy K) := by
  have back : (K.map (rename some)).map (rename (addresses.inSplit w)) = K := by
    rw [map_rename_rename]
    exact map_rename_id K
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | inl o =>
          simp only [List.map_cons, Naming.place, ih, List.length_map, continuedBy, Sum.map_inl,
            renameItem_inl, id]
      | inr b =>
          simp only [List.map_cons, Naming.place, ih, List.length_map, continuedBy, Sum.map_inr,
            renameItem_inr, Agenda.rename_andThen, back]

omit [Scoped G] in
theorem continued_nil (c : Waiting (Agenda G σ) ω) : c.map (continuedBy []) = c := by
  have same : ∀ e : List ℕ × (ω ⊕ Agenda G σ (List ℕ)), continuedBy [] e = e := by
    rintro ⟨w, o | b⟩
    · rfl
    · exact congrArg (fun b => (w, Sum.inr b)) (Agenda.andThen_nil b)
  rw [funext same, List.map_id']

/-- The goals `K` name no scope inside the node `u`. They may name `u` itself. -/
def Outer (u : List ℕ) (K : List (G (List ℕ))) : Prop :=
  ∀ a ∈ K, ∀ s, Mentions a s → u <+: s → s = u

/-- **What some goals are worth.** After `found` has been shown, the branches `c`, which wait at the
node `u` or below, may be replaced by `d`, whatever goals `K` come after them, and whatever other
branches wait. And `n` steps are saved. -/
def Worth (L : GoalLanguage G σ ω ε) (u : List ℕ) (found : List ω) (n : ℕ)
    (c d : Waiting (Agenda G σ) ω) : Prop :=
  ∀ K : List (G (List ℕ)), Outer u K → ∀ rest : Waiting (Agenda G σ) ω, (∀ e ∈ rest, ¬ u <+: e.1) →
    ∀ raised : Option ε, (treeMachine L.rules).Saves n
      ⟨found, c.map (continuedBy K) ++ rest, raised⟩ ⟨found, d.map (continuedBy K) ++ rest, raised⟩

variable {L : GoalLanguage G σ ω ε} {u : List ℕ} {found : List ω} {n n' : ℕ}
  {c c' d d' : Waiting (Agenda G σ) ω}

variable (L u found c) in
theorem Worth.refl : Worth L u found 0 c c := fun _ _ _ _ _ => Machine.Saves.refl _ _

theorem Worth.trans (first : Worth L u found n c d) (second : Worth L u found n' d d') :
    Worth L u found (n + n') c d' := fun K outer rest outside raised =>
  (first K outer rest outside raised).trans (second K outer rest outside raised)

theorem Worth.fewer (worth : Worth L u found n c d) (le : n' ≤ n) : Worth L u found n' c d :=
  fun K outer rest outside raised => (worth K outer rest outside raised).fewer le

/-- **What some goals are worth, they are worth inside a longer branch and beside others.** The
goals `goals` come after them, and `others` wait outside the node `v`; all of it is at the node `u`,
which is `v` or lies above it. -/
theorem Worth.within {v : List ℕ} (above : u <+: v) (worth : Worth L v found n c d)
    {goals : List (G (List ℕ))} (outer : Outer v goals) {others : Waiting (Agenda G σ) ω}
    (outside : ∀ e ∈ others, ¬ v <+: e.1) :
    Worth L u found n (c.map (continuedBy goals) ++ others)
      (d.map (continuedBy goals) ++ others) := by
  intro K outerK rest outsideRest raised
  have both : Outer v (goals ++ K) := by
    intro a member s mentioned inside
    rcases List.mem_append.mp member with member | member
    · exact outer a member s mentioned inside
    · obtain rfl := outerK a member s mentioned (above.trans inside)
      exact above.eq_of_length (le_antisymm above.length_le inside.length_le)
  have used := worth (goals ++ K) both (others.map (continuedBy K) ++ rest) (fun e member => ?_)
    raised
  · have join : ∀ c : Waiting (Agenda G σ) ω, (c.map (continuedBy goals) ++ others).map
        (continuedBy K) ++ rest = c.map (continuedBy (goals ++ K)) ++
          (others.map (continuedBy K) ++ rest) := by
      intro c
      rw [List.map_append, List.append_assoc, List.map_map]
      refine congrArg (· ++ _) (List.map_congr_left fun e _ => ?_)
      obtain ⟨w, o | b⟩ := e
      · rfl
      · exact congrArg (fun b => (w, Sum.inr b)) (b.andThen_andThen goals K)
    rw [join, join]
    exact used
  · rcases List.mem_append.mp member with member | member
    · obtain ⟨e', there, rfl⟩ := List.mem_map.mp member
      exact outside e' there
    · exact fun inside => outsideRest e member (above.trans inside)

/-! ## The steps of some goals by themselves -/

/-- **A step of some goals by themselves**, at the node `u`. The first branch has a goal left; its
move shows nothing and raises no error; and if it commits to a scope, this lies at `u` or below. -/
inductive InnerStep (L : GoalLanguage G σ ω ε) (u : List ℕ) (found : List ω) :
    Waiting (Agenda G σ) ω → Waiting (Agenda G σ) ω → Prop
  | intro {w : List ℕ} {a : G (List ℕ)} {goals : List (G (List ℕ))} {τ : σ}
      {others next : Waiting (Agenda G σ) ω} :
      (∀ s b, L.rules found (List ℕ) ⟨a :: goals, τ⟩ = .commit s b → u <+: s) →
      step addresses L.rules ⟨found, (w, .inr ⟨a :: goals, τ⟩) :: others, none⟩ =
        ⟨found, next, none⟩ →
      InnerStep L u found ((w, .inr ⟨a :: goals, τ⟩) :: others) next

/-- **Goals run by themselves as they run in any search**: the goals that come after them, and the
branches that wait, only wait. -/
theorem InnerStep.next (inner : InnerStep L u found c c') (K : List (G (List ℕ)))
    {rest : Waiting (Agenda G σ) ω} (outside : ∀ e ∈ rest, ¬ u <+: e.1) (raised : Option ε) :
    (treeMachine L.rules).next ⟨found, c.map (continuedBy K) ++ rest, raised⟩ =
      some ⟨found, c'.map (continuedBy K) ++ rest, raised⟩ := by
  cases inner with
  | @intro w a goals τ others c' within one =>
      refine congrArg some ?_
      change addresses.act found raised w (others.map (continuedBy K) ++ rest)
        (L.rules found (List ℕ) ⟨a :: (goals ++ K), τ⟩) = _
      change addresses.act found none w others (L.rules found (List ℕ) ⟨a :: goals, τ⟩) = _ at one
      rw [L.rules_append found a goals K τ]
      cases move : L.rules found (List ℕ) ⟨a :: goals, τ⟩ with
      | answer o =>
          rw [move] at one
          simp [Naming.act] at one
      | raise e =>
          rw [move] at one
          simp [Naming.act] at one
      | next b =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          rfl
      | split xs =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          simp only [GoalLanguage.andThen, Naming.act, place_continued, List.map_append,
            List.append_assoc]
      | fork b b' =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          have back : (K.map (rename Inside.outer)).map (rename (addresses.inFork w)) = K := by
            rw [map_rename_rename]
            exact map_rename_id K
          simp only [GoalLanguage.andThen, Naming.act, Agenda.rename_andThen, back, List.map_cons,
            List.cons_append, continuedBy, Sum.map_inr]
      | commit s b =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          have stays : rest.filter (fun e => !addresses.covers s e.1) = rest := by
            refine List.filter_eq_self.mpr fun e member => ?_
            have apart : ¬ s <+: e.1 := fun above =>
              outside e member ((within s b move).trans above)
            simp [addresses, apart]
          simp only [GoalLanguage.andThen, Naming.act, List.filter_append, List.filter_map, stays,
            List.map_cons, List.cons_append]
          rfl

/-- A step of the goals by themselves is saved by going on with what it leaves. -/
theorem Worth.of_step (inner : InnerStep L u found c c') : Worth L u found 1 c c' :=
  fun K _ _ outside raised =>
    .of_run ((Machine.run_one _ _).trans (inner.next K outside raised)) rfl

/-- What is left are the branches there were, or branches that they made. -/
theorem InnerStep.descends (inner : InnerStep L u found c c') :
    ∀ e' ∈ c', ∃ e ∈ c, e.1 <+: e'.1 := by
  cases inner with
  | @intro w a goals τ others c' within one =>
      change addresses.act found none w others (L.rules found (List ℕ) ⟨a :: goals, τ⟩) = _ at one
      have old : ∀ e' ∈ others, ∃ e ∈ (w, .inr ⟨a :: goals, τ⟩) :: others, e.1 <+: e'.1 :=
        fun e' member => ⟨e', List.mem_cons_of_mem _ member, List.prefix_rfl⟩
      have new : ∀ v, ∃ e ∈ (w, (.inr ⟨a :: goals, τ⟩ : ω ⊕ Agenda G σ (List ℕ))) :: others,
          e.1 <+: w ++ v := fun v => ⟨_, List.mem_cons_self .., List.prefix_append w v⟩
      intro e member
      cases move : L.rules found (List ℕ) ⟨a :: goals, τ⟩ with
      | answer o =>
          rw [move] at one
          simp [Naming.act] at one
      | raise e =>
          rw [move] at one
          simp [Naming.act] at one
      | next b =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          rcases List.mem_cons.mp member with rfl | member
          · simp
          · exact old e member
      | split xs =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          rcases List.mem_append.mp member with member | member
          · obtain ⟨j, later, x, -, -, -, rfl⟩ := mem_place member
            exact new [j]
          · exact old e member
      | fork b b' =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          rcases List.mem_cons.mp member with rfl | member
          · exact new [0]
          · rcases List.mem_cons.mp member with rfl | member
            · exact new [1]
            · exact old e member
      | commit s b =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          rcases List.mem_cons.mp member with rfl | member
          · simp [addresses]
          · exact old e (List.mem_filter.mp member).1

/-- **Goals run by themselves as they run inside a longer branch and beside others.** The goals `K`
come after them, and `others` wait outside the node `v`; all of it is at the node `u`, which is `v`
or lies above it. -/
theorem InnerStep.within {v : List ℕ} (above : u <+: v) (inner : InnerStep L v found c c')
    (K : List (G (List ℕ))) {others : Waiting (Agenda G σ) ω} (outside : ∀ e ∈ others, ¬ v <+: e.1) :
    InnerStep L u found (c.map (continuedBy K) ++ others) (c'.map (continuedBy K) ++ others) := by
  have one := inner.next K outside none
  cases inner with
  | @intro w a goals τ rest c' within did =>
      change InnerStep L u found ((w, .inr ⟨a :: (goals ++ K), τ⟩) ::
        (rest.map (continuedBy K) ++ others)) _
      refine .intro (fun s b move => ?_) (Option.some.inj one)
      change addresses.act found none w rest (L.rules found (List ℕ) ⟨a :: goals, τ⟩) = _ at did
      rw [L.rules_append found a goals K τ] at move
      cases shape : L.rules found (List ℕ) ⟨a :: goals, τ⟩ with
      | commit s' b' =>
          rw [shape] at move
          obtain ⟨rfl, -⟩ := Move.commit.inj move
          exact above.trans (within _ _ shape)
      | raise e =>
          rw [shape] at did
          simp [Naming.act] at did
      | answer o =>
          rw [shape] at move
          cases move
      | next b' =>
          rw [shape] at move
          cases move
      | split xs =>
          rw [shape] at move
          cases move
      | fork b₁ b₂ =>
          rw [shape] at move
          cases move

omit [Scoped G] in
theorem unwind_congr {L' : GoalLanguage G σ ω ε} (catches : L'.catches = L.catches) {S : Type}
    (e : ε) (K : List (G S)) : L'.unwind e K = L.unwind e K := by
  induction K with
  | nil => rfl
  | cons a K ih => simp only [GoalLanguage.unwind, catches, ih]

/-- **The steps depend on nothing but what the goals do.** In another language, or after something
else has been shown, they are the same, if the goals do the same there. -/
theorem InnerStep.of_same {L' : GoalLanguage G σ ω ε} {found' : List ω}
    (act : L'.act found' = L.act found) (catches : L'.catches = L.catches)
    (inner : InnerStep L u found c c') : InnerStep L' u found' c c' := by
  cases inner with
  | @intro w a goals τ others c' within one =>
      have same : L'.rules found' (List ℕ) ⟨a :: goals, τ⟩ =
          L.rules found (List ℕ) ⟨a :: goals, τ⟩ := by
        change L'.andThen goals (L'.act found' (List ℕ) a τ) =
          L.andThen goals (L.act found (List ℕ) a τ)
        rw [act]
        cases L.act found (List ℕ) a τ with
        | raise e => simp only [GoalLanguage.andThen, unwind_congr catches]
        | _ => rfl
      refine .intro (fun s b move => within s b (same ▸ move)) ?_
      change addresses.act found none w others (L.rules found (List ℕ) ⟨a :: goals, τ⟩) = _ at one
      change addresses.act found' none w others (L'.rules found' (List ℕ) ⟨a :: goals, τ⟩) = _
      rw [same]
      cases move : L.rules found (List ℕ) ⟨a :: goals, τ⟩ with
      | answer o =>
          rw [move] at one
          simp [Naming.act] at one
      | raise e =>
          rw [move] at one
          simp [Naming.act] at one
      | _ =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          rfl

/-! ## Goals behind others -/

/-- **What waits behind other branches may be replaced as well**, if it is worth the same at every
later moment, and if the branches before it see it as one. `c` and `d` are at the node `v`, which is
`u` or a node inside `u`; `later` waits outside `v`. -/
theorem Worth.behind (natural : L.Natural) {v : List ℕ} (below : u <+: v)
    {top later : Waiting (Agenda G σ) ω} (insideC : ∀ e ∈ c, v <+: e.1)
    (insideD : ∀ e ∈ d, v <+: e.1) (one : SeesAsOne (c ++ d) top) (apart : ∀ e ∈ later, ¬ v <+: e.1)
    (worth : ∀ found', found <+: found' → Worth L v found' 0 c d) :
    Worth L u found 0 (top ++ (c ++ later)) (top ++ (d ++ later)) := by
  intro K outer rest outside raised
  have outer' : Outer v K := fun a member s mentioned inside => by
    have same := outer a member s mentioned (below.trans inside)
    subst same
    exact below.eq_of_length (le_antisymm below.length_le inside.length_le)
  have tags : ∀ e' ∈ c.map (continuedBy K) ++ d.map (continuedBy K),
      ∃ e'' ∈ c ++ d, e''.1 = e'.1 ∧ v <+: e'.1 := by
    intro e' member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨e'', there, rfl⟩ := List.mem_map.mp member
      exact ⟨e'', List.mem_append_left _ there, rfl, insideC e'' there⟩
    · obtain ⟨e'', there, rfl⟩ := List.mem_map.mp member
      exact ⟨e'', List.mem_append_right _ there, rfl, insideD e'' there⟩
  simp only [List.map_append, List.append_assoc]
  refine .of_goesOnFor (replace_waiting natural.rules (top := top.map (continuedBy K))
    (fun found' rest' more fewer => (worth found' more K outer' rest' (fun e member => ?_)
      raised).goesOnFor) ?_)
  · rcases List.mem_append.mp (fewer.subset member) with member | member
    · obtain ⟨e', there, rfl⟩ := List.mem_map.mp member
      exact apart e' there
    · exact fun inside => outside e member (below.trans inside)
  · intro x member
    obtain ⟨e, there, rfl⟩ := List.mem_map.mp member
    obtain ⟨separate, covers⟩ := one e there
    refine ⟨fun e' member above => ?_, fun b shape s mentioned => ?_⟩
    · obtain ⟨e'', there', same, -⟩ := tags e' member
      exact separate e'' there' (same ▸ above)
    · obtain ⟨w, o | b₀⟩ := e
      · simp [continuedBy] at shape
      · obtain rfl : b₀.andThen K = b := Sum.inr.inj shape
        obtain ⟨a, there', named⟩ := mentioned
        rcases List.mem_append.mp there' with there' | there'
        · refine (covers b₀ rfl s ⟨a, there', named⟩).imp (fun all e' member => ?_)
            fun none e' member above => ?_
          · obtain ⟨e'', here, same, -⟩ := tags e' member
            exact same ▸ all e'' here
          · obtain ⟨e'', here, same, -⟩ := tags e' member
            exact none e'' here (same ▸ above)
        · by_cases above : s <+: v
          · exact .inl fun e' member =>
              let ⟨_, _, _, inside⟩ := tags e' member
              above.trans inside
          · refine .inr fun e' member covered => above ?_
            obtain ⟨_, _, _, inside⟩ := tags e' member
            rcases List.prefix_or_prefix_of_prefix covered inside with here | here
            · exact here
            · exact (outer' a there' s named here).symm ▸ List.prefix_rfl

/-! ## What the search of some goals leaves -/

/-- **What the search of some goals by itself leaves.** `Leaves L u found n c d`: after `found` has
been shown, the search of the branches `c` leaves `d`, after `n` steps. The branches may be left as
they are. They may make a step now. And a branch that is first may be kept, if what comes after it
leaves what is said **at every later moment**. The branch that is kept has to see what comes after
it as one; a finished branch does. -/
inductive Leaves (L : GoalLanguage G σ ω ε) (u : List ℕ) :
    List ω → ℕ → Waiting (Agenda G σ) ω → Waiting (Agenda G σ) ω → Prop
  | same (found : List ω) (c : Waiting (Agenda G σ) ω) : Leaves L u found 0 c c
  | step {found : List ω} {n : ℕ} {c c' d : Waiting (Agenda G σ) ω} :
      InnerStep L u found c c' → Leaves L u found n c' d → Leaves L u found (n + 1) c d
  | keep {found : List ω} {e : List ℕ × (ω ⊕ Agenda G σ (List ℕ))} {c d : Waiting (Agenda G σ) ω}
      (steps : List ω → ℕ) : SeesAsOne (c ++ d) [e] →
      (∀ found', found <+: found' → Leaves L u found' (steps found') c d) →
        Leaves L u found 0 (e :: c) (e :: d)

theorem Leaves.descends (leaves : Leaves L u found n c d) : ∀ e' ∈ d, ∃ e ∈ c, e.1 <+: e'.1 := by
  induction leaves with
  | same found c => exact fun e member => ⟨e, member, List.prefix_rfl⟩
  | step inner _ ih =>
      intro e' member
      obtain ⟨e, inside, above⟩ := ih e' member
      obtain ⟨e₀, inside₀, above₀⟩ := inner.descends e inside
      exact ⟨e₀, inside₀, above₀.trans above⟩
  | @keep found e c d _ _ _ ih =>
      intro e' member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨e', List.mem_cons_self .., List.prefix_rfl⟩
      · obtain ⟨e₀, inside, above⟩ := ih found List.prefix_rfl e' member
        exact ⟨e₀, List.mem_cons_of_mem _ inside, above⟩

/-- **Some goals are worth what their search by itself leaves.** -/
theorem Leaves.worth (natural : L.Natural) (leaves : Leaves L u found n c d)
    (inside : ∀ e ∈ c, u <+: e.1) : Worth L u found n c d := by
  induction leaves with
  | same found c => exact .refl L u found c
  | @step found n c c' d inner _ ih =>
      have stay : ∀ e' ∈ c', u <+: e'.1 := fun e' member =>
        let ⟨e, there, above⟩ := inner.descends e' member
        (inside e there).trans above
      exact ((Worth.of_step inner).trans (ih stay)).fewer (by omega)
  | @keep found e c d steps one leaves ih =>
      have insideC : ∀ e' ∈ c, u <+: e'.1 := fun e' member =>
        inside e' (List.mem_cons_of_mem _ member)
      have insideD : ∀ e' ∈ d, u <+: e'.1 := fun e' member =>
        let ⟨e, there, above⟩ := (leaves found List.prefix_rfl).descends e' member
        (insideC e there).trans above
      have behind := Worth.behind natural (top := [e]) (later := []) List.prefix_rfl insideC insideD
        one (by simp) fun found' more => (ih found' more insideC).fewer (Nat.zero_le _)
      simpa only [List.append_nil, List.singleton_append] using behind

/-- **At any moment of a search the next goal may be replaced by what it is worth.** -/
theorem Worth.in_place {a : G (List ℕ)} {K : List (G (List ℕ))} {τ : σ}
    {rest : Waiting (Agenda G σ) ω} (apart : Apart ((u, .inr ⟨a :: K, τ⟩) :: rest))
    (worth : Worth L u found n [(u, .inr ⟨[a], τ⟩)] d) (raised : Option ε) :
    (treeMachine L.rules).Saves n ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩
      ⟨found, d.map (continuedBy K) ++ rest, raised⟩ := by
  obtain ⟨outside, above, -⟩ := apart_cons.mp apart
  exact worth K (fun a' there s named below =>
    above _ rfl s ⟨a', List.mem_cons_of_mem _ there, named⟩ below) rest outside raised

/-! ## Goals whose search ends -/

/-- No branch waits at a node above another one. -/
def Separate {B : Type → Type} {α : Type} (c : Waiting B α) : Prop :=
  c.Pairwise fun e e' => ¬ e.1 <+: e'.1 ∧ ¬ e'.1 <+: e.1

/-- What is beside a node is beside all that is below it. -/
theorem below_separate {w w' v : List ℕ} (below : w <+: w') (apart : ¬ w <+: v ∧ ¬ v <+: w) :
    ¬ w' <+: v ∧ ¬ v <+: w' :=
  ⟨fun above => apart.1 (below.trans above), fun above =>
    (List.prefix_or_prefix_of_prefix above below).elim apart.2 apart.1⟩

theorem child_separate {w v : List ℕ} (apart : ¬ w <+: v ∧ ¬ v <+: w) (i : ℕ) :
    ¬ w ++ [i] <+: v ∧ ¬ v <+: w ++ [i] :=
  below_separate (List.prefix_append w [i]) apart

theorem children_separate (w : List ℕ) {i j : ℕ} (different : i ≠ j) :
    ¬ w ++ [i] <+: w ++ [j] ∧ ¬ w ++ [j] <+: w ++ [i] := by
  constructor <;> intro above
  · have same := above.eq_of_length (by simp)
    simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at same
    exact different same
  · have same := above.eq_of_length (by simp)
    simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at same
    exact different same.symm

theorem separate_place {B : Type → Type} [Scoped B] {α : Type} {w : List ℕ} {rest : Waiting B α}
    (separate : Separate rest) (apart : ∀ e ∈ rest, ¬ w <+: e.1 ∧ ¬ e.1 <+: w)
    (xs : List (α ⊕ B (Option (List ℕ)))) (i : ℕ) :
    Separate (addresses.place w i xs ++ rest) := by
  induction xs generalizing i with
  | nil => exact separate
  | cons x xs ih =>
      refine List.pairwise_cons.mpr ⟨fun e member => ?_, ih (i + 1)⟩
      rcases List.mem_append.mp member with member | member
      · obtain ⟨j, later, y, -, le, -, rfl⟩ := mem_place member
        exact children_separate w (by omega)
      · exact child_separate (apart e member) i

/-- The steps keep the branches apart. -/
theorem InnerStep.separate (inner : InnerStep L u found c c') (separate : Separate c) :
    Separate c' := by
  cases inner with
  | @intro w a goals τ others c' within one =>
      change addresses.act found none w others (L.rules found (List ℕ) ⟨a :: goals, τ⟩) = _ at one
      obtain ⟨apart, rest⟩ := List.pairwise_cons.mp separate
      cases move : L.rules found (List ℕ) ⟨a :: goals, τ⟩ with
      | answer o =>
          rw [move] at one
          simp [Naming.act] at one
      | raise e =>
          rw [move] at one
          simp [Naming.act] at one
      | next b =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          exact List.pairwise_cons.mpr ⟨apart, rest⟩
      | split xs =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          exact separate_place rest apart xs 0
      | fork b b' =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          refine List.pairwise_cons.mpr ⟨fun e member => ?_, List.pairwise_cons.mpr
            ⟨fun e member => child_separate (apart e member) 1, rest⟩⟩
          rcases List.mem_cons.mp member with rfl | member
          · exact children_separate w (by decide)
          · exact child_separate (apart e member) 0
      | commit s b =>
          rw [move] at one
          obtain ⟨-, rfl, -⟩ := Progress.mk.inj one
          exact List.pairwise_cons.mpr
            ⟨fun e member => apart e (List.mem_filter.mp member).1, rest.filter _⟩

/-! ### Several steps -/

/-- **Steps of some goals by themselves**, one after the other. -/
inductive InnerSteps (L : GoalLanguage G σ ω ε) (u : List ℕ) (found : List ω) :
    ℕ → Waiting (Agenda G σ) ω → Waiting (Agenda G σ) ω → Prop
  | same (c : Waiting (Agenda G σ) ω) : InnerSteps L u found 0 c c
  | step {n : ℕ} {c c' d : Waiting (Agenda G σ) ω} :
      InnerStep L u found c c' → InnerSteps L u found n c' d → InnerSteps L u found (n + 1) c d

namespace InnerSteps

theorem one (inner : InnerStep L u found c c') : InnerSteps L u found 1 c c' :=
  .step inner (.same c')

theorem trans (first : InnerSteps L u found n c d) (second : InnerSteps L u found n' d d') :
    InnerSteps L u found (n + n') c d' := by
  induction first with
  | same c => rwa [Nat.zero_add]
  | @step n c c' d inner _ ih =>
      rw [show n + 1 + n' = n + n' + 1 by omega]
      exact .step inner (ih second)

theorem of_same {L' : GoalLanguage G σ ω ε} {found' : List ω} (act : L'.act found' = L.act found)
    (catches : L'.catches = L.catches) (steps : InnerSteps L u found n c d) :
    InnerSteps L' u found' n c d := by
  induction steps with
  | same c => exact .same c
  | step inner _ ih => exact .step (inner.of_same act catches) ih

/-- **Goals run by themselves as they run inside a longer branch and beside others.** -/
theorem within {v : List ℕ} (above : u <+: v) (steps : InnerSteps L v found n c d)
    (K : List (G (List ℕ))) {others : Waiting (Agenda G σ) ω} (outside : ∀ e ∈ others, ¬ v <+: e.1) :
    InnerSteps L u found n (c.map (continuedBy K) ++ others) (d.map (continuedBy K) ++ others) := by
  induction steps with
  | same c => exact .same _
  | step inner _ ih => exact .step (inner.within above K outside) ih

/-- **Goals run by themselves as they run in every search.** -/
theorem run (steps : InnerSteps L u found n c d) (K : List (G (List ℕ)))
    {rest : Waiting (Agenda G σ) ω} (outside : ∀ e ∈ rest, ¬ u <+: e.1) (raised : Option ε) :
    (treeMachine L.rules).run n ⟨found, c.map (continuedBy K) ++ rest, raised⟩ =
      some ⟨found, d.map (continuedBy K) ++ rest, raised⟩ := by
  induction steps with
  | same c => rfl
  | step inner _ ih => rw [Machine.run_succ, inner.next K outside raised, Option.bind_some, ih]

/-- Steps of the goals by themselves are saved by going on with what they leave. -/
theorem worth (steps : InnerSteps L u found n c d) (le : n' ≤ n) : Worth L u found n' c d :=
  fun K _ _ outside raised =>
    (Machine.Saves.of_run (steps.run K outside raised) rfl).fewer le

theorem descends (steps : InnerSteps L u found n c d) : ∀ e' ∈ d, ∃ e ∈ c, e.1 <+: e'.1 := by
  induction steps with
  | same c => exact fun e member => ⟨e, member, List.prefix_rfl⟩
  | step inner _ ih =>
      intro e' member
      obtain ⟨e, there, above⟩ := ih e' member
      obtain ⟨e₀, there₀, above₀⟩ := inner.descends e there
      exact ⟨e₀, there₀, above₀.trans above⟩

theorem separate (steps : InnerSteps L u found n c d) (separate : Separate c) : Separate d := by
  induction steps with
  | same c => exact separate
  | step inner _ ih => exact ih (inner.separate separate)

end InnerSteps

omit [Scoped G] in
/-- Finished branches, each at its node. -/
def answersAt (answers : List (List ℕ × σ)) : Waiting (Agenda G σ) ω :=
  answers.map fun r => (r.1, .inr ⟨[], r.2⟩)

omit [Scoped G] in
theorem continued_answersAt (K : List (G (List ℕ))) (answers : List (List ℕ × σ)) :
    (answersAt (ω := ω) answers).map (continuedBy K) =
      answers.map fun r => (r.1, .inr ⟨K, r.2⟩) := by
  rw [answersAt, List.map_map]
  rfl

/-- **The search of some goals by themselves ends.** It has shown nothing and raised no error, and
it leaves these answers, in this order: the stores in which no goal is left, each at its node. It
makes `n` steps up to the first of them, or to the end if there is none. -/
inductive EndsWith (L : GoalLanguage G σ ω ε) (u : List ℕ) (found : List ω) :
    ℕ → Waiting (Agenda G σ) ω → List (List ℕ × σ) → Prop
  | nil : EndsWith L u found 0 [] []
  | answer {n : ℕ} {w : List ℕ} {τ : σ} {c : Waiting (Agenda G σ) ω}
      {answers : List (List ℕ × σ)} : EndsWith L u found n c answers →
        EndsWith L u found 0 ((w, .inr ⟨[], τ⟩) :: c) ((w, τ) :: answers)
  | step {n : ℕ} {c c' : Waiting (Agenda G σ) ω} {answers : List (List ℕ × σ)} :
      InnerStep L u found c c' → EndsWith L u found n c' answers →
        EndsWith L u found (n + 1) c answers

variable {answers : List (List ℕ × σ)}

theorem EndsWith.descends (ends : EndsWith L u found n c answers) :
    ∀ r ∈ answers, ∃ e ∈ c, e.1 <+: r.1 := by
  induction ends with
  | nil => simp
  | @answer n w τ c answers _ ih =>
      intro r member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, List.mem_cons_self .., List.prefix_rfl⟩
      · obtain ⟨e, there, above⟩ := ih r member
        exact ⟨e, List.mem_cons_of_mem _ there, above⟩
  | step inner _ ih =>
      intro r member
      obtain ⟨e, there, above⟩ := ih r member
      obtain ⟨e₀, there₀, above₀⟩ := inner.descends e there
      exact ⟨e₀, there₀, above₀.trans above⟩

/-- **A search that ends leaves its answers, in a world that does not change for it**: each of its
steps is made in the same way at every later moment. -/
theorem EndsWith.leaves
    (steady : ∀ {found' c c'}, found <+: found' →
      InnerStep L u found c c' → InnerStep L u found' c c')
    (ends : EndsWith L u found n c answers) (separate : Separate c) :
    Leaves L u found n c (answersAt answers) := by
  suffices later : ∀ found', found <+: found' → Leaves L u found' n c (answersAt answers) from
    later found List.prefix_rfl
  induction ends with
  | nil => exact fun found' _ => .same found' []
  | @answer n w τ c answers ends ih =>
      obtain ⟨apart, others⟩ := List.pairwise_cons.mp separate
      refine fun found' before => .keep (fun _ => n) (fun x member => ?_) fun found'' after =>
        ih others found'' (before.trans after)
      obtain rfl := List.mem_singleton.mp member
      refine ⟨fun e there => ?_, ?_⟩
      · rcases List.mem_append.mp there with there | there
        · exact (apart e there).1
        · obtain ⟨r, inside, rfl⟩ := List.mem_map.mp there
          obtain ⟨e₀, there₀, above₀⟩ := ends.descends r inside
          intro above
          rcases List.prefix_or_prefix_of_prefix above above₀ with here | here
          · exact (apart e₀ there₀).1 here
          · exact (apart e₀ there₀).2 here
      · rintro _ ⟨rfl⟩ s ⟨a, none, -⟩
        simp at none
  | step inner _ ih =>
      exact fun found' before =>
        .step (steady before inner) (ih (inner.separate separate) found' before)

/-- If the goals of the language never read what has been shown, the world does not change. -/
theorem InnerStep.steady (still : ∀ found found' : List ω, L.act found = L.act found')
    {found' : List ω} (inner : InnerStep L u found c c') : InnerStep L u found' c c' :=
  inner.of_same (still found' found) rfl

/-! ## One answer -/

/-- **The branches `others` wait beside the node `w`**, inside the node `u`: none of them is above
or below `w` or another one. -/
structure Beside {B : Type → Type} {α : Type} (u w : List ℕ) (others : Waiting B α) : Prop where
  above : u <+: w
  inside : ∀ e ∈ others, u <+: e.1
  apart : ∀ e ∈ others, ¬ w <+: e.1 ∧ ¬ e.1 <+: w
  separate : Separate others

namespace Beside

variable {B : Type → Type} {α : Type} {v w w' : List ℕ} {others others' : Waiting B α}

theorem nil (above : u <+: w) : Beside u w ([] : Waiting B α) :=
  ⟨above, by simp, by simp, List.Pairwise.nil⟩

theorem fewer (beside : Beside u w others) (less : others'.Sublist others) : Beside u w others' :=
  ⟨beside.above, fun e member => beside.inside e (less.subset member),
    fun e member => beside.apart e (less.subset member), beside.separate.sublist less⟩

/-- What waits below a node, and what waits beside this node. -/
theorem join (inner : Beside w w' others) (outer : Beside u w others') :
    Beside u w' (others ++ others') where
  above := outer.above.trans inner.above
  inside e member := (List.mem_append.mp member).elim
    (fun member => outer.above.trans (inner.inside e member)) (outer.inside e)
  apart e member := (List.mem_append.mp member).elim (inner.apart e)
    fun member => below_separate inner.above (outer.apart e member)
  separate := List.pairwise_append.mpr ⟨inner.separate, outer.separate, fun e member e' member' =>
    below_separate (inner.inside e member) (outer.apart e' member')⟩

/-- What waits beside a node waits beside all nodes below it. -/
theorem down (outer : Beside u w others) (below : w <+: w') : Beside u w' others :=
  (Beside.nil below).join outer

omit [Scoped G] in
theorem continued {others : Waiting (Agenda G σ) ω} (beside : Beside u w others)
    (K : List (G (List ℕ))) : Beside u w (others.map (continuedBy K)) where
  above := beside.above
  inside e member := by
    obtain ⟨e', there, rfl⟩ := List.mem_map.mp member
    exact beside.inside e' there
  apart e member := by
    obtain ⟨e', there, rfl⟩ := List.mem_map.mp member
    exact beside.apart e' there
  separate := List.pairwise_map.mpr beside.separate

/-- The branches of a split that come after the branch `i`. -/
theorem place [Scoped B] (w : List ℕ) (i : ℕ) (xs : List (α ⊕ B (Option (List ℕ)))) :
    Beside w (w ++ [i]) (addresses.place w (i + 1) xs) where
  above := List.prefix_append ..
  inside e member := by
    obtain ⟨j, later, x, -, -, -, rfl⟩ := mem_place member
    exact List.prefix_append ..
  apart e member := by
    obtain ⟨j, later, x, -, le, -, rfl⟩ := mem_place member
    exact children_separate w (by omega)
  separate := by
    have all := separate_place (w := w) (rest := ([] : Waiting B α)) List.Pairwise.nil (by simp) xs
      (i + 1)
    rwa [List.append_nil] at all

end Beside

/-- **What is asked of some goals**: their only answer, so that it must be certain that there is no
other; or their first answer, because nobody will ask for another. -/
inductive Demand : Type where
  | only
  | first
  deriving DecidableEq

/-! ### What some goals come to -/

/-- **Whenever the turn comes to the branches `c`, they come to `d`**, by steps of their own.
`moments` are the languages that may be in force then: what goals do may have changed. -/
def Whenever {ι : Type*} (moments : ι → GoalLanguage G σ ω ε) (u : List ℕ)
    (c d : Waiting (Agenda G σ) ω) : Prop :=
  ∀ i, ∃ n, InnerSteps (moments i) u [] n c d

/-- **Some goals have succeeded.** The branches `c` wait at the node `u` or below. The first of them,
at the node `w`, is in question, and `others` wait besides. By at least `n` steps of their own they
have come to a branch in which no goal is left, at the node `w'`, in the store `τ`. `left` is what
the goals in question have left waiting. The `others` are still there, or `gone`: then a cut was
passed.

If the only answer was asked for, more is known.

* `later`: whenever the turn comes to what waits, nothing comes of it, and the `others` are left; or
  nothing at all is left, if a cut is passed, before the goals have succeeded or then (`cut`).
* `waits` says whether the goals have left anything waiting. If they have, it is true (`seen`). If
  the evaluation tries exactly the clauses for which the search makes a branch (`precise`), it is
  true only then (`truly`). -/
structure Succeeds {ι : Type*} (now : GoalLanguage G σ ω ε) (moments : ι → GoalLanguage G σ ω ε)
    (precise : Prop) (u : List ℕ) (n : ℕ) (c : Waiting (Agenda G σ) ω) (demand : Demand)
    (w : List ℕ) (others : Waiting (Agenda G σ) ω) (cut waits : Bool) (P : σ → Prop) (w' : List ℕ)
    (τ : σ) (left : Waiting (Agenda G σ) ω) (gone : Bool) : Prop where
  steps : ∃ m, n ≤ m ∧
    InnerSteps now u [] m c ((w', .inr ⟨[], τ⟩) :: (left ++ cond gone [] others))
  holds : P τ
  below : w <+: w'
  inside : ∀ e ∈ left, w <+: e.1
  beside : Beside u w' (left ++ others)
  cuts : gone = true → cut = true
  later : demand = .only →
    Whenever moments u (left ++ cond gone [] others) (cond cut [] others)
  kept : demand = .only → cut = true → gone = true ∨ left ≠ []
  seen : demand = .only → left ≠ [] → waits = true
  truly : demand = .only → precise → waits = true → left ≠ []

/-- **What some goals come to**: they fail (`none`), and then `others` are left, or nothing if a cut
was passed; or they succeed, and then their store has the property `P` (`Succeeds`). -/
def Comes {ι : Type*} (now : GoalLanguage G σ ω ε) (moments : ι → GoalLanguage G σ ω ε)
    (precise : Prop) (u : List ℕ) (n : ℕ) (c : Waiting (Agenda G σ) ω) (demand : Demand)
    (w : List ℕ) (others : Waiting (Agenda G σ) ω) (cut waits : Bool) : Option (σ → Prop) → Prop
  | none => ∃ m, n ≤ m ∧ InnerSteps now u [] m c (cond cut [] others)
  | some P => ∃ w' τ left gone,
      Succeeds now moments precise u n c demand w others cut waits P w' τ left gone

section Comes

variable {ι : Type*} {now : GoalLanguage G σ ω ε} {moments : ι → GoalLanguage G σ ω ε}
  {precise : Prop} {demand asked : Demand} {v w w₁ : List ℕ}
  {others mine : Waiting (Agenda G σ) ω} {cut waits waits₁ : Bool} {result : Option (σ → Prop)}
  {P P' : σ → Prop}

theorem Whenever.trans (first : Whenever moments u c d) (second : Whenever moments u d d') :
    Whenever moments u c d' := fun i =>
  let ⟨n, steps⟩ := first i
  let ⟨n', more⟩ := second i
  ⟨n + n', steps.trans more⟩

theorem Whenever.within (above : u <+: v) (first : Whenever moments v c d) (K : List (G (List ℕ)))
    (outside : ∀ e ∈ others, ¬ v <+: e.1) :
    Whenever moments u (c.map (continuedBy K) ++ others) (d.map (continuedBy K) ++ others) :=
  fun i =>
    let ⟨n, steps⟩ := first i
    ⟨n, steps.within above K outside⟩

theorem Comes.after {m : ℕ} (first : InnerSteps now u [] n c c')
    (comes : Comes now moments precise u n' c' demand w others cut waits result)
    (total : m ≤ n + n') : Comes now moments precise u m c demand w others cut waits result := by
  cases result with
  | none =>
      obtain ⟨k, enough, steps⟩ := comes
      exact ⟨n + k, by omega, first.trans steps⟩
  | some P =>
      obtain ⟨w', τ, left, gone, come⟩ := comes
      obtain ⟨k, enough, steps⟩ := come.steps
      exact ⟨w', τ, left, gone, { come with steps := ⟨n + k, by omega, first.trans steps⟩ }⟩

theorem Comes.imp (more : ∀ τ, P τ → P' τ)
    (comes : Comes now moments precise u n c demand w others cut waits (some P)) :
    Comes now moments precise u n c demand w others cut waits (some P') :=
  let ⟨w', τ, left, gone, come⟩ := comes
  ⟨w', τ, left, gone, { come with holds := more τ come.holds }⟩

omit [Scoped G] in
theorem mem_of_mem_cond {X : Type*} {gone : Bool} {l : List X} {x : X}
    (member : x ∈ cond gone [] l) : x ∈ l := by
  cases gone with
  | true => cases member
  | false => exact member

/-- **Goals that come after others.** The goals before them have left `mine` waiting. The branch goes
on at the node `w₁`, and what it comes to there, the goals together come to: `mine` is counted to
what they leave. If the only answer was `asked` of the goals before, `mine` comes to nothing,
whenever its turn comes; otherwise it has to be cut away, or nobody may ask for it. -/
theorem Comes.behind (here : ∃ i, moments i = now) (below : w <+: w₁)
    (inside : ∀ e ∈ mine, w <+: e.1)
    (later : asked = .only → Whenever moments u (mine ++ others) others)
    (seen : asked = .only → mine ≠ [] → waits₁ = true)
    (truly : asked = .only → precise → waits₁ = true → mine ≠ [])
    (why : asked = .only ∨ cut = true ∨ demand = .first ∧ result.isSome = true)
    (comes : Comes now moments precise u n c demand w₁ (mine ++ others) cut waits result) :
    Comes now moments precise u n c demand w others cut (waits || (!cut && waits₁)) result := by
  cases result with
  | none =>
      obtain ⟨m, enough, steps⟩ := comes
      cases cut with
      | true => exact ⟨m, enough, steps⟩
      | false =>
          obtain ⟨i, rfl⟩ := here
          obtain ⟨m', more⟩ := later (by simpa using why) i
          exact ⟨m + m', by omega, steps.trans more⟩
  | some P =>
      obtain ⟨w', τ, left, gone, come⟩ := comes
      have split : left ++ cond gone [] (mine ++ others) =
          (left ++ cond gone [] mine) ++ cond gone [] others := by
        cases gone <;> simp
      have asks : demand = .only → cut = false → asked = .only := by
        rintro rfl rfl
        simpa using why
      have fewer : ((left ++ cond gone [] mine) ++ others).Sublist (left ++ (mine ++ others)) := by
        rw [List.append_assoc]
        refine (List.append_sublist_append_left left).mpr ?_
        cases gone with
        | true => exact List.sublist_append_right _ _
        | false => exact List.Sublist.refl _
      refine ⟨w', τ, left ++ cond gone [] mine, gone, ⟨split ▸ come.steps, come.holds,
        below.trans come.below, fun e member => ?_, come.beside.fewer fewer, come.cuts,
          fun only_ => ?_, fun only_ passed => ?_, fun only_ some_ => ?_,
            fun only_ sharp marked => ?_⟩⟩
      · exact (List.mem_append.mp member).elim (fun member => below.trans (come.inside e member))
          fun member => inside e (mem_of_mem_cond member)
      · have after := come.later only_
        rw [split] at after
        cases cut with
        | true => exact after
        | false => exact after.trans (later (asks only_ rfl))
      · exact (come.kept only_ passed).imp_right fun some_ none_ =>
          some_ (List.append_eq_nil_iff.mp none_).1
      · by_cases own : left = []
        · subst own
          rw [List.nil_append] at some_
          cases gone with
          | true => exact absurd rfl some_
          | false =>
              cases cut with
              | true => exact ((come.kept only_ rfl).elim nofun fun some_ => some_ rfl).elim
              | false => simp [seen (asks only_ rfl) some_]
        · simp [come.seen only_ own]
      · intro none_
        obtain ⟨none₁, none₂⟩ := List.append_eq_nil_iff.mp none_
        cases marks : waits with
        | true => exact come.truly only_ sharp marks none₁
        | false =>
            rw [marks, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at marked
            cases gone with
            | true => exact absurd (come.cuts rfl) (by simp [marked.1])
            | false => exact truly (asks only_ marked.1) sharp marked.2 none₂

/-- **The answer is the only one**, if whenever the turn comes to what else the goals have made
(`mine`), nothing comes of it. This may pass a cut (`cut`). -/
theorem Comes.alone (below : w <+: w₁) (inside : ∀ e ∈ mine, w <+: e.1)
    (comes : Comes now moments precise u n c .only w₁ (mine ++ others) false waits (some P))
    (refuted : Whenever moments u (mine ++ others) (cond cut [] others))
    (kept : cut = true → mine ≠ []) (seen : mine ≠ [] → waits₁ = true)
    (truly : precise → waits₁ = true → mine ≠ []) :
    Comes now moments precise u n c .only w others cut (waits || waits₁) (some P) := by
  obtain ⟨w', τ, left, gone, come⟩ := comes
  obtain rfl : gone = false := by
    cases gone with
    | true => exact (Bool.false_ne_true (come.cuts rfl)).elim
    | false => rfl
  refine ⟨w', τ, left ++ mine, false, ⟨?_, come.holds, below.trans come.below, fun e member => ?_,
    ?_, nofun, fun only_ => ?_, fun _ passed => .inr fun none_ =>
      kept passed (List.append_eq_nil_iff.mp none_).2, fun only_ some_ => ?_,
        fun only_ sharp marked none_ => ?_⟩⟩
  · rw [Bool.cond_false, List.append_assoc]
    exact come.steps
  · exact (List.mem_append.mp member).elim (fun member => below.trans (come.inside e member))
      (inside e)
  · rw [List.append_assoc]
    exact come.beside
  · rw [Bool.cond_false, List.append_assoc]
    exact Whenever.trans (come.later only_) refuted
  · by_cases own : left = []
    · subst own
      simp [seen some_]
    · simp [come.seen only_ own]
  · obtain ⟨none₁, none₂⟩ := List.append_eq_nil_iff.mp none_
    rcases Bool.or_eq_true _ _ ▸ marked with marks | marks
    · exact come.truly only_ sharp marks none₁
    · exact truly sharp marks none₂

/-- **Everything that waits is counted to what the goals leave**, if a cut takes it away, or if only
the first answer is asked for and there is one. -/
theorem Comes.close (below : w <+: w₁) (inside : ∀ e ∈ others, w <+: e.1)
    (why : cut = true ∨ demand = .first ∧ result.isSome = true)
    (comes : Comes now moments precise u n c demand w₁ others cut waits result) :
    Comes now moments precise u n c demand w [] false waits result := by
  cases result with
  | none =>
      obtain rfl : cut = true := by simpa using why
      exact comes
  | some P =>
      obtain ⟨w', τ, left, gone, come⟩ := comes
      have passes : demand = .only → cut = true := by
        rintro rfl
        simpa using why
      refine ⟨w', τ, left ++ cond gone [] others, false, ⟨?_, come.holds, below.trans come.below,
        fun e member => ?_, ?_, nofun, fun only_ => ?_, nofun, fun only_ some_ => ?_,
          fun only_ sharp marked none_ =>
            come.truly only_ sharp marked (List.append_eq_nil_iff.mp none_).1⟩⟩
      · rw [Bool.cond_false, List.append_nil]
        exact come.steps
      · exact (List.mem_append.mp member).elim (fun member => below.trans (come.inside e member))
          fun member => inside e (mem_of_mem_cond member)
      · rw [List.append_nil]
        refine come.beside.fewer ((List.append_sublist_append_left left).mpr ?_)
        cases gone with
        | true => exact List.nil_sublist _
        | false => exact List.Sublist.refl _
      · have after := come.later only_
        rw [passes only_] at after
        rw [Bool.cond_false, List.append_nil]
        exact after
      · refine come.seen only_ fun own => ?_
        subst own
        rcases come.kept only_ (passes only_) with rfl | some₁
        · exact some_ rfl
        · exact some₁ rfl

/-- **Goals that fail, inside a longer branch and beside others.** -/
theorem Comes.fails_within (above : u <+: v)
    (comes : Comes now moments precise v n c demand w [] cut waits none) (K : List (G (List ℕ)))
    (outside : ∀ e ∈ others, ¬ v <+: e.1) :
    ∃ m, n ≤ m ∧ InnerSteps now u [] m (c.map (continuedBy K) ++ others) others := by
  obtain ⟨m, enough, steps⟩ := comes
  rw [Bool.cond_self] at steps
  exact ⟨m, enough, steps.within above K outside⟩

/-- **What a cut has taken away is no longer there**, and plays no part in what the goals come to. -/
theorem Comes.passed (beside : Beside u w others)
    (comes : Comes now moments precise u n c demand w [] cut waits result) :
    Comes now moments precise u n c demand w others true waits result := by
  cases result with
  | none =>
      obtain ⟨m, enough, steps⟩ := comes
      rw [Bool.cond_self] at steps
      exact ⟨m, enough, steps⟩
  | some P =>
      obtain ⟨w', τ, left, gone, come⟩ := comes
      have own := come.beside
      rw [List.append_nil] at own
      refine ⟨w', τ, left, true, ⟨?_, come.holds, come.below, come.inside,
        Beside.join ⟨come.below, come.inside, own.apart, own.separate⟩ beside, fun _ => rfl,
          fun only_ => ?_, fun _ _ => .inl rfl, come.seen, come.truly⟩⟩
      · have steps := come.steps
        rwa [Bool.cond_self] at steps
      · have after := come.later only_
        rwa [Bool.cond_self, Bool.cond_self] at after

/-- **Goals that succeed, inside a longer branch and beside others.** The goals `K` after them go
on. If the only answer was asked for, nothing comes of what they have left, whatever else waits
(`more`) when the turn comes to it. -/
theorem Comes.succeeds_within (above : u <+: v)
    (comes : Comes now moments precise v n c demand w [] cut waits (some P)) (K : List (G (List ℕ)))
    (outside : ∀ e ∈ others, ¬ v <+: e.1) :
    ∃ m w' τ left, n ≤ m ∧ P τ ∧ w <+: w' ∧ Beside v w' left ∧
      InnerSteps now u [] m (c.map (continuedBy K) ++ others)
          ((w', .inr ⟨K, τ⟩) :: (left ++ others)) ∧
        (demand = .only → ∀ more : Waiting (Agenda G σ) ω, (∀ e ∈ more, ¬ v <+: e.1) →
          Whenever moments u (left ++ more) more) ∧
          (demand = .only → left ≠ [] → waits = true) ∧
            (demand = .only → precise → waits = true → left ≠ []) := by
  obtain ⟨w', τ, left, gone, come⟩ := comes
  obtain ⟨m, enough, steps⟩ := come.steps
  have beside := come.beside
  rw [Bool.cond_self, List.append_nil] at steps
  rw [List.append_nil] at beside
  refine ⟨m, w', τ, left.map (continuedBy K), enough, come.holds, come.below, beside.continued K,
    steps.within above K outside, fun only_ more apart => ?_, fun only_ some_ => ?_,
      fun only_ sharp marked none_ => ?_⟩
  · have after := come.later only_
    rw [Bool.cond_self, Bool.cond_self, List.append_nil] at after
    exact after.within above K apart
  · exact come.seen only_ fun none_ => some_ (by rw [none_]; rfl)
  · exact come.truly only_ sharp marked (List.map_eq_nil_iff.mp none_)

/-- **If the goals come to one answer now, and what they leave comes to nothing whenever its turn
comes, they are worth this answer.** -/
theorem InnerSteps.worth_answer (natural : L.Natural) {w' : List ℕ} {τ : σ}
    {left : Waiting (Agenda G σ) ω} (le : n' ≤ n)
    (steps : InnerSteps L u found n c ((w', .inr ⟨[], τ⟩) :: left)) (beside : Beside u w' left)
    (later : ∀ found', found <+: found' → ∃ m, InnerSteps L u found' m left []) :
    Worth L u found n' c [(w', .inr ⟨[], τ⟩)] := by
  have one : SeesAsOne (left ++ []) [(w', (.inr ⟨[], τ⟩ : ω ⊕ Agenda G σ (List ℕ)))] := by
    intro x member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨fun e there => ?_, ?_⟩
    · rw [List.append_nil] at there
      exact (beside.apart e there).1
    · rintro _ ⟨rfl⟩ s ⟨a, none, -⟩
      simp at none
  have behind := Worth.behind (later := []) natural List.prefix_rfl beside.inside (by simp) one
    (by simp) fun found' more =>
      let ⟨_, nothing⟩ := later found' more
      nothing.worth (Nat.zero_le _)
  simp only [List.append_nil, List.singleton_append] at behind
  exact ((steps.worth le).trans behind).fewer le_rfl

end Comes

end Worth

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.InnerStep.next
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.Worth.behind
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.Leaves.worth
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.Worth.in_place
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.EndsWith.leaves
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.InnerSteps.within
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.Comes.behind
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.Comes.alone
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.Comes.close
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.InnerSteps.worth_answer
