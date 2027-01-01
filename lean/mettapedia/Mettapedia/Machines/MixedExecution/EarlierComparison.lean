module

public import Mettapedia.Machines.MixedExecution.LetPatterns

/-!
# Comparing earlier

A list that is built by a function, `(cons $z ())`, meets the result that the caller wants only when its turn
comes, after all goals before it (`LetPatterns.Examples.cons_comes_last`). It would often be cheaper to
compare the two at the beginning, and to do nothing if they cannot be the same. When may this be done?

## What is proved

* **`earlier_comparison`**: a meeting may be moved before goals that are harmless (`Harmless`): they show no
  effect, raise no error, come to an end, and give the same answers if something more is known from the
  beginning, but for those to which this cannot be added. Then nobody who watches can tell the difference.
  `earlier_list` says it for a function that builds a list.
* Harmless are: meetings (`harmless_meet`), calls of functions whose bodies consist of harmless goals
  (`harmless_call`), and lists whose head is known already, if it is no function (`harmless_data`) or if
  the function is harmless (`harmless_apply`).
* `Controls`: **none of the four conditions can be left out.** If the two cannot be the same, the earlier
  comparison hides an effect (`effect_is_hidden`), an error (`error_is_hidden`), or a goal that never comes
  to an end (`endless_goal_is_hidden`). And a list whose head is not known yet becomes a call by the earlier
  comparison (`head_becomes_known`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.LetPatterns

open AnswerRecipes (Tm)
open Mettapedia.Machines.CreditSimulation

/-! ## Adding an equation to answers -/

section Narrow

variable {V : Type}

open Classical in
/-- The answers to which the equation can be added, with the equation added. -/
noncomputable def narrow (s t : Tm (Names V)) (as : List (Known V)) : List (Known V) :=
  as.filterMap fun σ => if (equal s t σ).Nonempty then some (equal s t σ) else none

theorem equal_subset (s t : Tm (Names V)) (σ : Known V) : equal s t σ ⊆ σ := fun _ inside => inside.1

theorem equal_comm (s t s' t' : Tm (Names V)) (σ : Known V) :
    equal s t (equal s' t' σ) = equal s' t' (equal s t σ) := by
  ext θ
  exact ⟨fun ⟨⟨known, met⟩, met'⟩ => ⟨⟨known, met'⟩, met⟩,
    fun ⟨⟨known, met'⟩, met⟩ => ⟨⟨known, met⟩, met'⟩⟩

theorem equal_mono (s t : Tm (Names V)) {σ σ' : Known V} (sub : σ ⊆ σ') :
    equal s t σ ⊆ equal s t σ' := fun _ inside => ⟨sub inside.1, inside.2⟩

theorem narrow_cons_some {s t : Tm (Names V)} {σ : Known V} (more : (equal s t σ).Nonempty)
    (as : List (Known V)) : narrow s t (σ :: as) = equal s t σ :: narrow s t as :=
  List.filterMap_cons_some (ite_eq_left more)

theorem narrow_cons_none {s t : Tm (Names V)} {σ : Known V} (none : ¬ (equal s t σ).Nonempty)
    (as : List (Known V)) : narrow s t (σ :: as) = narrow s t as :=
  List.filterMap_cons_none (ite_eq_right none)

/-- If the equation cannot be added to what is known, it can be added to no answer. -/
theorem narrow_nothing {s t : Tm (Names V)} {σ : Known V} {as : List (Known V)}
    (inside : ∀ σ' ∈ as, σ' ⊆ σ) (nothing : ¬ (equal s t σ).Nonempty) : narrow s t as = [] := by
  rw [narrow, List.filterMap_eq_nil_iff]
  exact fun σ' member => ite_eq_right fun ⟨θ, there⟩ =>
    nothing ⟨θ, equal_mono s t (inside σ' member) there⟩

end Narrow

variable {V : Type} {B S E X : Type*} {isFun : List E → ℕ → Bool}
  {fn : List E → ℕ → Tm (Names V) → Tm (Names V) → Known V → Row V B S E X}
  {P : Program (Goal V × Known V) (List (Goal V)) B S (Known V) E X}

/-! ## Harmless goals -/

/-- **Answers that only depend on what is known**: `m` says which. Each adds something to what is known. If
an equation is known from the beginning, they are the same answers, with the equation added where this is
possible. -/
structure Narrows (known : Known V) (m : Known V → List (Known V)) : Prop where
  inside : ∀ {σ}, σ ⊆ known → σ.Nonempty → ∀ σ' ∈ m σ, σ' ⊆ σ ∧ σ'.Nonempty
  equal : ∀ {σ}, σ ⊆ known → ∀ {s t}, (equal s t σ).Nonempty → m (equal s t σ) = narrow s t (m σ)

variable (isFun) (fn) (P) in
/-- **A goal is harmless**, as long as at least `known` is known: it gives just its answers (`Gives`), so it
shows no effect, raises no error and comes to an end; and they only depend on what is known. -/
def Harmless (known : Known V) (g : Goal V) : Prop :=
  ∃ m, Narrows known m ∧ ∀ past {σ : Known V}, σ ⊆ known → σ.Nonempty →
    Gives (inRows isFun fn P).handingOver past (.call (g, σ)) (m σ)

variable (isFun) (fn) (P) in
/-- The same for goals one after the other. -/
def HarmlessRow (known : Known V) (gs : List (Goal V)) : Prop :=
  ∃ m, Narrows known m ∧ ∀ past {σ : Known V}, σ ⊆ known → σ.Nonempty →
    Gives (inRows isFun fn P).handingOver past (row gs σ) (m σ)

/-- To add an equation to the answers of goals one after the other, add it to those of the first. -/
theorem narrow_flatMap {known : Known V} {m : Known V → List (Known V)} (narrows : Narrows known m)
    (s t : Tm (Names V)) {as : List (Known V)} (inside : ∀ σ ∈ as, σ ⊆ known ∧ σ.Nonempty) :
    (narrow s t as).flatMap m = narrow s t (as.flatMap m) := by
  induction as with
  | nil => rfl
  | cons σ as ih =>
      obtain ⟨sub, some⟩ := inside σ (List.mem_cons_self ..)
      have others := ih fun σ' member => inside σ' (List.mem_cons_of_mem _ member)
      have parts : narrow s t (m σ ++ as.flatMap m) = narrow s t (m σ) ++ narrow s t (as.flatMap m) :=
        List.filterMap_append
      rw [List.flatMap_cons, parts]
      by_cases more : (LetPatterns.equal s t σ).Nonempty
      · rw [narrow_cons_some more, List.flatMap_cons, others, narrows.equal sub more]
      · rw [narrow_cons_none more, others,
          narrow_nothing (fun σ' member => (narrows.inside sub some σ' member).1) more, List.nil_append]

/-- **Harmless goals one after the other are harmless together.** -/
theorem harmless_row {known : Known V} {gs : List (Goal V)}
    (harmless : ∀ g ∈ gs, Harmless isFun fn P known g) : HarmlessRow isFun fn P known gs := by
  induction gs with
  | nil =>
      refine ⟨fun σ => [σ], ⟨fun sub some σ' member => ?_, fun sub s t more => ?_⟩,
        fun past σ _ _ => ?_⟩
      · obtain rfl := List.mem_singleton.mp member
        exact ⟨subset_rfl, some⟩
      · rw [narrow_cons_some more]
        rfl
      · exact .answers (.stay _) rfl fun later _ => .ends (.stay _) rfl
  | cons g gs ih =>
      obtain ⟨m, narrows, gives⟩ := harmless g (List.mem_cons_self ..)
      obtain ⟨m', narrows', gives'⟩ := ih fun g' member => harmless g' (List.mem_cons_of_mem _ member)
      refine ⟨fun σ => (m σ).flatMap m', ⟨fun sub some σ' member => ?_, fun {σ} sub s t more => ?_⟩,
        fun past σ sub some => ?_⟩
      · obtain ⟨σ₁, first, second⟩ := List.mem_flatMap.mp member
        obtain ⟨sub₁, some₁⟩ := narrows.inside sub some σ₁ first
        obtain ⟨sub₂, some₂⟩ := narrows'.inside (sub₁.trans sub) some₁ σ' second
        exact ⟨sub₂.trans sub₁, some₂⟩
      · have some : σ.Nonempty := more.mono (equal_subset s t σ)
        rw [narrows.equal sub more]
        exact narrow_flatMap narrows' s t fun σ' member =>
          ⟨(narrows.inside sub some σ' member).1.trans sub, (narrows.inside sub some σ' member).2⟩
      · exact (gives past sub some).flatMap (k := gs) fun σ' member later =>
          gives' later ((narrows.inside sub some σ' member).1.trans sub)
            (narrows.inside sub some σ' member).2

/-! ### Which goals are harmless -/

/-- What is begun gives the answers of the goal. -/
theorem gives_begun {past : List E} {g : Goal V} {σ : Known V} {as : List (Known V)}
    (gives : Gives (inRows isFun fn P).handingOver past (begun isFun fn past (g, σ)) as) :
    Gives (inRows isFun fn P).handingOver past (.call (g, σ)) as := by
  cases gives with
  | ends ran stopped => exact .ends (.step rfl ran) stopped
  | answers ran next later => exact .answers (.step rfl ran) next later

/-- A goal that comes to one equation. -/
theorem harmless_equation {known : Known V} {g : Goal V} (s t : Tm (Names V))
    (begins : ∀ past {σ : Known V}, σ ⊆ known → σ.Nonempty →
      begun isFun fn past (g, σ) = answerIf (equal s t σ)) : Harmless isFun fn P known g := by
  refine ⟨fun σ => narrow s t [σ], ⟨fun {σ} _ _ σ' member => ?_, fun {σ} _ s' t' more => ?_⟩,
    fun past σ sub some => gives_begun ?_⟩
  · by_cases there : (equal s t σ).Nonempty
    · rw [narrow_cons_some there] at member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨equal_subset s t σ, there⟩
    · rw [narrow_cons_none there] at member
      cases member
  · by_cases there : (equal s t (equal s' t' σ)).Nonempty
    · have first : (equal s t σ).Nonempty := there.mono (equal_mono s t (equal_subset s' t' σ))
      have second : (equal s' t' (equal s t σ)).Nonempty := by rwa [equal_comm] at there
      rw [narrow_cons_some there, narrow_cons_some first, narrow, List.filterMap_nil,
        narrow_cons_some second, equal_comm]
      rfl
    · rw [narrow_cons_none there]
      by_cases first : (equal s t σ).Nonempty
      · rw [narrow_cons_some first, narrow_cons_none (by rwa [equal_comm])]
        rfl
      · rw [narrow_cons_none first]
        rfl
  · beta_reduce
    rw [begins past sub some]
    by_cases there : (equal s t σ).Nonempty
    · rw [answerIf, ite_eq_left there, narrow_cons_some there]
      exact .answers (.stay _) rfl fun later _ => .ends (.stay _) rfl
    · rw [answerIf, ite_eq_right there, narrow_cons_none there]
      exact .ends (.stay _) rfl

/-- **A meeting is harmless.** -/
theorem harmless_meet (known : Known V) (s t : Tm (Names V)) :
    Harmless isFun fn P known (.meet s t) :=
  harmless_equation s t fun _ _ _ _ => rfl

/-- **The call of a function that builds a list is harmless**, and so is that of every function that only says
what its result is. -/
theorem harmless_builds {known : Known V} {f : ℕ} {args result built : Tm (Names V)}
    (builds : ∀ past (σ : Known V), fn past f args result σ = answerIf (equal result built σ)) :
    Harmless isFun fn P known (.call f args result) :=
  harmless_equation result built fun past σ _ _ => builds past σ

/-- **The call of a function is harmless if its body consists of harmless goals.** -/
theorem harmless_call {known : Known V} {f : ℕ} {args result : Tm (Names V)} {body : List (Goal V)}
    (is : ∀ past (σ : Known V), fn past f args result σ = row body σ)
    (harmless : ∀ g ∈ body, Harmless isFun fn P known g) :
    Harmless isFun fn P known (.call f args result) := by
  obtain ⟨m, narrows, gives⟩ := harmless_row harmless
  refine ⟨m, narrows, fun past σ sub some => gives_begun ?_⟩
  rw [begun, is]
  exact gives past sub some

/-- **A list whose head is known, and is no function, is harmless.** -/
theorem harmless_data {known : Known V} {y : Names V} {args result : Tm (Names V)}
    (none : ∀ past, ∀ θ ∈ known, ∀ f, θ y = .sym f → isFun past f = false) :
    Harmless isFun fn P known (.apply y args result) :=
  harmless_equation result (.app (.var y) args) fun past σ sub ⟨θ, inside⟩ =>
    dite_eq_right fun ⟨f, is, bound⟩ => by
      rw [none past θ (sub inside) f (bound θ inside)] at is
      cases is

/-- **A list whose head is known, and is a function, is as harmless as a call of it.** -/
theorem harmless_apply {known : Known V} {y : Names V} {f : ℕ} {args result : Tm (Names V)}
    (bound : ∀ θ ∈ known, θ y = .sym f) (is : ∀ past, isFun past f = true)
    (harmless : Harmless isFun fn P known (.call f args result)) :
    Harmless isFun fn P known (.apply y args result) := by
  obtain ⟨m, narrows, gives⟩ := harmless
  refine ⟨m, narrows, fun past σ sub some => ?_⟩
  have now : FunctionNow (isFun past) y σ := ⟨f, is past, fun θ inside => bound θ (sub inside)⟩
  have same : begun isFun fn past (.apply y args result, σ) =
      begun isFun fn past (.call f args result, σ) := by
    obtain ⟨θ, inside⟩ := some
    have which : now.choose = f := by
      have := (now.choose_spec.2 θ inside).symm.trans (bound θ (sub inside))
      exact Tm.sym.inj this
    have begins : begun isFun fn past (.apply y args result, σ) = fn past now.choose args result σ :=
      dite_eq_left now
    rw [begins, which]
    rfl
  have given := gives past sub some
  generalize m σ = as at given ⊢
  cases given with
  | ends ran stopped =>
      cases ran with
      | stay _ => cases stopped
      | step first rest => exact .ends (.step ((congrArg Does.works same).trans first) rest) stopped
  | answers ran next later =>
      cases ran with
      | stay _ => cases next
      | step first rest =>
          exact .answers (.step ((congrArg Does.works same).trans first) rest) next later

/-! ## The comparison may come earlier -/

/-- A meeting that is possible comes to the goals after it. -/
theorem meeting_some {past : List E} {s t : Tm (Names V)} {gs : List (Goal V)} {σ : Known V}
    (more : (equal s t σ).Nonempty) :
    Interchangeable (inRows isFun fn P).handingOver past (row (.meet s t :: gs) σ)
      (row gs (equal s t σ)) :=
  have answers : begun isFun fn past (.meet s t, σ) = .answer (equal s t σ) := ite_eq_left more
  (Interchangeable.of_quietly (row_answers (P := P) (gs := gs) answers)).trans
    (Interchangeable.of_standsFor (k := 0)
      (StandsFor.leftover (v := .andThen .ends gs) (fun _ => rfl) past _)).symm

/-- And one that is not possible comes to the end. -/
theorem meeting_none {past : List E} {s t : Tm (Names V)} {gs : List (Goal V)} {σ : Known V}
    (none : ¬ (equal s t σ).Nonempty) :
    Interchangeable (inRows isFun fn P).handingOver past (row (.meet s t :: gs) σ) .ends :=
  have fails : begun isFun fn past (.meet s t, σ) = .ends := ite_eq_right none
  (Interchangeable.of_quietly (row_fails (P := P) (gs := gs) fails)).trans
    ⟨.of_step (.ends (.stay _) rfl), .of_step (.ends (.stay _) rfl)⟩

/-- The goals after some that give known answers are done for each of these. -/
theorem after_answers {past : List E} {g : Goal V} {σ : Known V} {as : List (Known V)}
    (gives : Gives (inRows isFun fn P).handingOver past (.call (g, σ)) as) (gs : List (Goal V)) :
    Interchangeable (inRows isFun fn P).handingOver past (row (g :: gs) σ) (eachOf (row gs) as) :=
  gives.andThen gs

theorem eachOf_congr {f f' : Known V → Row V B S E X} {as : List (Known V)}
    (same : ∀ σ ∈ as, ∀ past, Interchangeable (inRows isFun fn P).handingOver past (f σ) (f' σ))
    (past : List E) :
    Interchangeable (inRows isFun fn P).handingOver past (eachOf f as) (eachOf f' as) := by
  induction as generalizing past with
  | nil => exact .refl _ past _
  | cons σ as ih =>
      exact (same σ (List.mem_cons_self ..) past).either fun later _ =>
        ih (fun σ' member => same σ' (List.mem_cons_of_mem _ member)) later

/-- For each of some answers a meeting, and then other goals: that is the other goals for each of the answers
to which the equation can be added. -/
theorem eachOf_meeting (s t : Tm (Names V)) (gs : List (Goal V)) (as : List (Known V)) (past : List E) :
    Interchangeable (inRows isFun fn P).handingOver past (eachOf (row (.meet s t :: gs)) as)
      (eachOf (row gs) (narrow s t as)) := by
  induction as generalizing past with
  | nil => exact .refl _ past _
  | cons σ as ih =>
      by_cases more : (equal s t σ).Nonempty
      · rw [narrow_cons_some more]
        exact (meeting_some more).either fun later _ => ih later
      · rw [narrow_cons_none more]
        exact ((meeting_none more).either fun later _ => ih later).trans (ended_first past _)

/-- One harmless goal and a meeting may change places. -/
theorem change_places {known : Known V} {g : Goal V} (harmless : Harmless isFun fn P known g)
    (s t : Tm (Names V)) (gs : List (Goal V)) {σ : Known V} (sub : σ ⊆ known) (some : σ.Nonempty)
    (past : List E) :
    Interchangeable (inRows isFun fn P).handingOver past (row (g :: .meet s t :: gs) σ)
      (row (.meet s t :: g :: gs) σ) := by
  obtain ⟨m, narrows, gives⟩ := harmless
  have late : Interchangeable (inRows isFun fn P).handingOver past (row (g :: .meet s t :: gs) σ)
      (eachOf (row gs) (narrow s t (m σ))) :=
    (after_answers (gives past sub some) _).trans (eachOf_meeting s t gs (m σ) past)
  refine late.trans ?_
  by_cases more : (equal s t σ).Nonempty
  · have early : Interchangeable (inRows isFun fn P).handingOver past (row (.meet s t :: g :: gs) σ)
        (eachOf (row gs) (m (equal s t σ))) :=
      (meeting_some more).trans (after_answers (gives past ((equal_subset s t σ).trans sub) more) _)
    rw [narrows.equal sub more] at early
    exact early.symm
  · rw [narrow_nothing (fun σ' member => (narrows.inside sub some σ' member).1) more]
    exact (meeting_none more).symm

/-- **A comparison may come before harmless goals.** Nobody who watches can tell whether two terms meet after
them or before: the effects, the answers and their order, the errors and the end are the same, whatever
comes afterwards (`Interchangeable.sameToWhoeverWatches`). -/
theorem earlier_comparison {known : Known V} {gs : List (Goal V)}
    (harmless : ∀ g ∈ gs, Harmless isFun fn P known g) (s t : Tm (Names V)) (rest : List (Goal V))
    {σ : Known V} (sub : σ ⊆ known) (some : σ.Nonempty) (past : List E) :
    Interchangeable (inRows isFun fn P).handingOver past (row (gs ++ .meet s t :: rest) σ)
      (row (.meet s t :: (gs ++ rest)) σ) := by
  induction gs generalizing σ past with
  | nil => exact .refl _ past _
  | cons g gs ih =>
      have first := harmless g (List.mem_cons_self ..)
      obtain ⟨m, narrows, gives⟩ := first
      have moved : Interchangeable (inRows isFun fn P).handingOver past
          (row (g :: (gs ++ .meet s t :: rest)) σ) (row (g :: .meet s t :: (gs ++ rest)) σ) :=
        (after_answers (gives past sub some) _).trans
          ((eachOf_congr (fun σ' member past' => ih
            (fun g' member' => harmless g' (List.mem_cons_of_mem _ member'))
              ((narrows.inside sub some σ' member).1.trans sub)
                (narrows.inside sub some σ' member).2 past') past).trans
            (after_answers (gives past sub some) _).symm)
      exact moved.trans
        (change_places (harmless g (List.mem_cons_self ..)) s t (gs ++ rest) sub some past)

/-- **A list that is built by a function may be compared before the goals that come before it**, if these are
harmless. `result` is the variable that has met the wanted result. -/
theorem earlier_list {known : Known V} {gs : List (Goal V)}
    (harmless : ∀ g ∈ gs, Harmless isFun fn P known g) {f : ℕ} {args result built : Tm (Names V)}
    (builds : ∀ past (σ : Known V), fn past f args result σ = answerIf (equal result built σ))
    (rest : List (Goal V)) {σ : Known V} (sub : σ ⊆ known) (some : σ.Nonempty) (past : List E) :
    Interchangeable (inRows isFun fn P).handingOver past (row (gs ++ .call f args result :: rest) σ)
      (row (.meet result built :: (gs ++ rest)) σ) := by
  have same : ∀ (hs : List (Goal V)) {σ : Known V} (past : List E),
      (∀ g ∈ hs, g ∈ gs) → σ ⊆ known → σ.Nonempty →
      Interchangeable (inRows isFun fn P).handingOver past (row (hs ++ .call f args result :: rest) σ)
        (row (hs ++ .meet result built :: rest) σ) := by
    intro hs
    induction hs with
    | nil =>
        intro σ past _ _ _
        have begins : begun isFun fn past (.call f args result, σ) =
            begun isFun fn past (.meet result built, σ) := builds past σ
        have one := Interchangeable.of_quietly (step := (inRows isFun fn P).handingOver)
          (.step (row_begins past (.call f args result) rest σ) (.stay _))
        rw [begins] at one
        exact one.trans (Interchangeable.of_quietly
          (.step (row_begins past (.meet result built) rest σ) (.stay _))).symm
    | cons g hs ih =>
        intro σ past inside sub some
        obtain ⟨m, narrows, gives⟩ := harmless g (inside g (List.mem_cons_self ..))
        exact (after_answers (gives past sub some) _).trans
          ((eachOf_congr (fun σ' member past' => ih past'
            (fun g' member' => inside g' (List.mem_cons_of_mem _ member'))
              ((narrows.inside sub some σ' member).1.trans sub)
                (narrows.inside sub some σ' member).2) past).trans
            (after_answers (gives past sub some) _).symm)
  exact (same gs past (fun _ member => member) sub some).trans
    (earlier_comparison harmless result built rest sub some past)

/-! ## None of the conditions can be left out -/

namespace Controls

/-- A program without evaluators and boxes. Effects are numbers, and there is one error. -/
def plain : Program (Goal ℕ × Known ℕ) (List (Goal ℕ)) Empty Empty (Known ℕ) ℕ Unit where
  ask _ s := s.elim
  after _ _ := .ends
  answered b _ := b.elim
  ended b := b.elim
  raised b _ := b.elim
  general _ _ := .ends
  native _ _ := none

/-- What functions do in these programs. -/
abbrev Meaning := List ℕ → ℕ → Tm (Names ℕ) → Tm (Names ℕ) → Known ℕ → Row ℕ Empty Empty ℕ Unit

/-- The one that is a function: `same`. -/
def isSame (_ : List ℕ) (c : ℕ) : Bool := c == 5

/-- The program with this meaning. -/
noncomputable abbrev with_ (fn : Meaning) := (inRows isSame fn plain).machine (inRows isSame fn plain).general

/-- Something is known: that there are variables. -/
theorem some_values : (Set.univ : Known ℕ).Nonempty := ⟨fun _ => .sym 0, trivial⟩

/-- The symbols 1 and 2, which never are the same. -/
theorem never : ¬ (equal (.sym 1) (.sym 2) (Set.univ : Known ℕ)).Nonempty := by
  rintro ⟨θ, -, met⟩
  simp [value] at met

/-- First a call, and then a comparison that fails. -/
def late : Row ℕ Empty Empty ℕ Unit := row [.call 5 nil nil, .meet (.sym 1) (.sym 2)] Set.univ

/-- First the comparison. -/
def early : Row ℕ Empty Empty ℕ Unit := row [.meet (.sym 1) (.sym 2), .call 5 nil nil] Set.univ

/-- If the comparison comes first, nothing is seen, whatever the function does. -/
theorem early_gives (fn : Meaning) (past : List ℕ) :
    Gives (inRows isSame fn plain).handingOver past early [] :=
  .ends (row_fails (ite_eq_right never)) rfl

theorem early_ends (fn : Meaning) : (with_ fn).Ends early.start (· = ([], none)) :=
  (early_gives fn []).comes_to_end (shown := []) rfl none

/-- **An effect is hidden.** The function prints. -/
theorem effect_is_hidden : ¬ SameToWhoeverWatches (with_ fun _ _ _ _ _ => .shows 1 .ends) late.start
    (with_ fun _ _ _ _ _ => .shows 1 .ends) early.start := by
  intro same
  have seen := (same.shown [.effect 1]).mp ⟨2, ⟨[.effect 1], _, none⟩, rfl, List.prefix_rfl⟩
  obtain ⟨n, c, ran, first⟩ := seen
  obtain ⟨-, as, none, shown⟩ := (early_gives _ []).shows_only (shown := []) ran
  obtain rfl := List.prefix_nil.mp none
  change [Shown.effect 1] <+: c.shown at first
  rw [shown] at first
  simp at first

/-- **An error is hidden.** -/
theorem error_is_hidden : ¬ SameToWhoeverWatches (with_ fun _ _ _ _ _ => .raises ()) late.start
    (with_ fun _ _ _ _ _ => .raises ()) early.start := by
  intro same
  obtain ⟨n, c, ran, stopped, seen⟩ :=
    (same.ended ([], some ())).mp ⟨2, ⟨[], .ends, some ()⟩, rfl, rfl, rfl⟩
  obtain ⟨m, c', ran', stopped', seen'⟩ := early_ends fun _ _ _ _ _ => .raises ()
  obtain ⟨-, rfl⟩ := Machine.stopped_unique ran stopped ran' stopped'
  cases seen.symm.trans seen'

/-- **A goal that never comes to an end is hidden.** The function calls itself. -/
theorem endless_goal_is_hidden :
    ¬ SameToWhoeverWatches (with_ fun _ f args result σ => .call (.call f args result, σ)) late.start
      (with_ fun _ f args result σ => .call (.call f args result, σ)) early.start := by
  intro same
  have ever : RunsForEver (with_ fun _ f args result σ => .call (.call f args result, σ)) late.start := by
    intro n
    refine ⟨late.start, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Machine.run_succ]
        exact ih
  have never_ends := (runsForEver_iff _ _).mp (same.forEver.mp ever)
  obtain ⟨m, c, ran, stopped, -⟩ := early_ends fun _ f args result σ => .call (.call f args result, σ)
  exact never_ends ⟨m, c, ran, stopped, trivial⟩

/-- A goal that gives one answer, and then others. -/
theorem gives_then {fn : Meaning} {g : Goal ℕ} {gs : List (Goal ℕ)} {σ σ' : Known ℕ}
    {as : List (Known ℕ)} (answers : ∀ past, begun isSame fn past (g, σ) = .answer σ')
    (then_ : ∀ past, Gives (inRows isSame fn plain).handingOver past (row gs σ') as) (past : List ℕ) :
    Gives (inRows isSame fn plain).handingOver past (row (g :: gs) σ) as := by
  have one : Gives (inRows isSame fn plain).handingOver past (.call (g, σ)) [σ'] :=
    gives_begun (by
      rw [answers]
      exact .answers (.stay _) rfl fun later _ => .ends (.stay _) rfl)
  have both := one.flatMap (k := gs) (f := fun _ => as) fun σ₁ member later => by
    obtain rfl := List.mem_singleton.mp member
    exact then_ later
  have all : [σ'].flatMap (fun _ => as) = as := by simp
  rw [all] at both
  exact both

/-- The function gives back 3. -/
noncomputable def gives3 : Meaning := fun _ _ _ result σ => answerIf (equal result (.sym 3) σ)

/-- The variable `$f`. -/
abbrev f : Names ℕ := .inl 0
/-- The variable for `($f 3)`. -/
abbrev T : Names ℕ := .inr 0

/-- `($f 3)`, whose head is not known. -/
def list : Goal ℕ := .apply f (.app (.sym 3) nil) (.var T)
/-- `$f` is compared with `same`. -/
def comparison : Goal ℕ := .meet (.var f) (.sym 5)

/-- What is known if `($f 3)` is done first: it is the list `(same 3)`. -/
def lateKnown : Known ℕ :=
  equal (.var f) (.sym 5) (equal (.var T) (.app (.var f) (.app (.sym 3) nil)) Set.univ)
/-- What is known if the comparison comes first: it is 3, the result of the call. -/
def earlyKnown : Known ℕ := equal (.var T) (.sym 3) (equal (.var f) (.sym 5) Set.univ)

theorem lateKnown_some : lateKnown.Nonempty := by
  refine ⟨fun y => ?_, ⟨trivial, ?_⟩, ?_⟩
  · exact match y with
      | .inr 0 => .app (.sym 5) (.app (.sym 3) nil)
      | _ => .sym 5
  · rfl
  · rfl

theorem earlyKnown_some : earlyKnown.Nonempty := by
  refine ⟨fun y => ?_, ⟨trivial, ?_⟩, ?_⟩
  · exact match y with
      | .inr 0 => .sym 3
      | _ => .sym 5
  · rfl
  · rfl

theorem late_answer (past : List ℕ) :
    Gives (inRows isSame gives3 plain).handingOver past (row [list, comparison] Set.univ) [lateKnown] := by
  have second : ∀ past, begun isSame gives3 past (comparison,
      equal (.var T) (.app (.var f) (.app (.sym 3) nil)) Set.univ) = .answer lateKnown :=
    fun _ => (show answerIf lateKnown = _ from ite_eq_left lateKnown_some)
  refine gives_then (σ' := equal (.var T) (.app (.var f) (.app (.sym 3) nil)) Set.univ) (fun past => ?_)
    (gives_then second fun past => .answers (.stay _) rfl fun later _ => .ends (.stay _) rfl) past
  have unknown : ¬ FunctionNow (isSame past) f (Set.univ : Known ℕ) := by
    rintro ⟨c, -, bound⟩
    have one := bound (fun _ => .sym c) trivial
    have two := bound (fun _ => .sym (c + 1)) trivial
    simp at two
  exact (dite_eq_right unknown).trans
    (ite_eq_left (lateKnown_some.mono (equal_subset (.var f) (.sym 5) _)))

theorem early_answer (past : List ℕ) :
    Gives (inRows isSame gives3 plain).handingOver past (row [comparison, list] Set.univ) [earlyKnown] := by
  have there : (equal (.var f) (.sym 5) (Set.univ : Known ℕ)).Nonempty :=
    earlyKnown_some.mono (equal_subset (.var T) (.sym 3) _)
  have first : ∀ past, begun isSame gives3 past (comparison, Set.univ) =
      .answer (equal (.var f) (.sym 5) Set.univ) :=
    fun _ => (show answerIf (equal (.var f) (.sym 5) Set.univ) = _ from ite_eq_left there)
  refine gives_then first (gives_then (σ' := earlyKnown) (fun past => ?_)
    fun past => .answers (.stay _) rfl fun later _ => .ends (.stay _) rfl) past
  have now : FunctionNow (isSame past) f (equal (.var f) (.sym 5) (Set.univ : Known ℕ)) :=
    ⟨5, rfl, fun θ inside => inside.2⟩
  exact (dite_eq_left now).trans (ite_eq_left earlyKnown_some)

/-- **A head becomes known.** In `($f 3)` the head is not known, so this is a list. If `$f` is compared with
`same` before, it is a call. The two programs give different answers. -/
theorem head_becomes_known :
    ¬ SameToWhoeverWatches (with_ gives3) (row [list, comparison] Set.univ).start (with_ gives3)
      (row [comparison, list] Set.univ).start := by
  intro same
  have one := (late_answer []).comes_to_end (shown := []) rfl none
  obtain ⟨n, c, ran, stopped, seen⟩ := (same.ended _).mp one
  obtain ⟨m, c', ran', stopped', seen'⟩ := (early_answer []).comes_to_end (shown := []) rfl none
  obtain ⟨-, rfl⟩ := Machine.stopped_unique ran stopped ran' stopped'
  have equal := seen.symm.trans seen'
  simp only [List.nil_append, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq,
    Shown.answer.injEq, and_true] at equal
  obtain ⟨θ, inside⟩ := earlyKnown_some
  have three : θ T = .sym 3 := inside.2
  rw [← equal] at inside
  have wrong : θ T = .app (θ f) (.app (.sym 3) nil) := inside.1.2
  rw [three] at wrong
  cases wrong

end Controls

end Mettapedia.Machines.MixedExecution.LetPatterns
