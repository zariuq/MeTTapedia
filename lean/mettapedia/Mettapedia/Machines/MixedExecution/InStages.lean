module

public import Mettapedia.Machines.RegisteredArity
public import Mettapedia.Machines.MixedExecution.Grouping

/-!
# An application that is written in stages

In `(((f a) b) c)` a function gets its operands one after the other. Written out, this is done as follows. Whether
`f` has enough operands with `a` is decided first. If it has too few, `a` is run, and the value is `f` with this
operand (a *partial application*). Then `b` is run, and it is decided again, **in the program as it is then**. If `f`
still has too few, the value is `f` with two operands. If they are enough, `f` is called, and `c` is an operand of its
answer. And so on.

The direct way asks once, at the entry, whether `f` has too few operands after each stage but the last. Then it runs
all operands in their order and decides once, at the end. No partial application is made on the way.

## When the two are the same

* **`direct`**: if the operands of all stages but the last give their answers only while `f` still has too few
  operands at the widths at which it is decided on the way (`StillIncomplete`). The first of these decisions is made
  before any operand runs. So **two stages need no condition at all** (`direct_two_stages`).
* This is known if nobody can change these widths (`answers_if_nobody_changes`), or if each of these operands has at
  most one answer and does not change them itself (`answers_if_one`).
* **`direct_values`**: if every operand is a value or data, so that nothing runs, the last decision may be made at
  the entry, too. This is a test on the text.
* **`asking_again`**: whoever asks again after each stage needs no condition. As soon as `f` has enough operands, he
  goes on as it is written out, with the values that he has.
* `agrees`: so a program may do its applications in this way, wherever it likes and at any depth, and nobody who
  watches can tell (`AnyChoice`).

`InStagesControls` has a small program for each condition that breaks without it.

An operand may depend on the values before it, since these may have given values to variables (`Operand`). How `f` is
read with a number of operands is `RegisteredArity.Kind`. What happens if `f` gets more operands than it takes, or is
not known any more, is left open, and so is what is done with the answer of a call that is applied to the other
operands: this is the same in both.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.InStages

open Mettapedia.Machines.RegisteredArity (Kind)
open Mettapedia.Machines.CreditSimulation

attribute [local enat_to_nat_top] add_top

universe u

/-! ## Goals -/

/-- **What there is to do**: applications of functions `F` to values `V` in stages, and other goals `O`. -/
inductive Goal (O F V : Type u) : Type u where
  /-- Anything else. -/
  | other (o : O)
  /-- `f` gets the operands `first`; what this gives gets the next ones; and so on. -/
  | inStages (f : F) (first : List (List V → Goal O F V)) (later : List (List (List V → Goal O F V)))
  /-- The operands so far have these values. Are they enough? -/
  | decided (f : F) (values : List V)
  /-- The same, and what comes `later` is not written out if they are too few. -/
  | asked (f : F) (values : List V) (later : List (List (List V → Goal O F V)))
  /-- `f` is called with these values. -/
  | called (f : F) (values : List V)

/-- **An operand**: a goal, which may depend on the values before it. -/
abbrev Operand (O F V : Type u) := List V → Goal O F V

/-- What is done when some operands have their values. -/
inductive Then (O F V : Type u) where
  /-- It is known that they are too few. -/
  | closes
  /-- It is known that they are enough. -/
  | calls
  /-- It is decided now. -/
  | decides
  /-- It is decided now, and if they are too few, the operands of the next stage are run. -/
  | asks (later : List (List (Operand O F V)))

/-- What waits for an answer. -/
inductive Waits (C O F V : Type u) where
  | other (c : C)
  /-- The other operands wait for the value of this one. -/
  | operand (f : F) (values : List V) (others : List (Operand O F V)) (then_ : Then O F V)
  /-- A stage waits for what it is applied to. -/
  | stage (operands : List (Operand O F V))

/-- **How functions are read, and what their partial applications are.** -/
structure Functions (F V : Type u) (E : Type*) where
  /-- How `f` with `n` operands is read after these effects. -/
  reading : List E → F → ℕ → Kind
  /-- `f` with too few operands is a value. -/
  partialOf : F → List V → V
  /-- Which partial application this is, if it is one. -/
  parts : V → Option (F × List V)
  parts_partialOf : ∀ f values, parts (partialOf f values) = some (f, values)

section Programs

variable {C O F V : Type u} {B S E X : Type*}

/-- The work of these programs. -/
abbrev Task (C O F V : Type u) (B S E X : Type*) := Work (Goal O F V) (Waits C O F V) B S V E X

/-- Two ways not to write an application out. -/
inductive Shortcut where
  /-- Ask once, at the entry. -/
  | once
  /-- Ask again after each stage. -/
  | again

variable (M : Functions F V E)

/-- **Operands are run one after the other**, and then `t` is done with all values. -/
def row (f : F) : List V → List (Operand O F V) → Then O F V → Task C O F V B S E X
  | values, [], .closes => .answer (M.partialOf f values)
  | values, [], .calls => .call (.called f values)
  | values, [], .decides => .call (.decided f values)
  | values, [], .asks later => .call (.asked f values later)
  | values, g :: others, t => .andThen (.call (g values)) (.operand f values others t)

/-- The stages that come later, written out. -/
def written (w : Task C O F V B S E X) (later : List (List (Operand O F V))) : Task C O F V B S E X :=
  thenAll w (later.map .stage)

/-- **The widths at which it is decided although more stages follow**, if there are `n` operands now. -/
def widths : ℕ → List (List (Operand O F V)) → List ℕ
  | _, [] => []
  | n, next :: later => n :: widths (n + next.length) later

variable (base : Program (Goal O F V) (Waits C O F V) B S V E X)

/-- What the decision comes to: the value, the call, or anything else. -/
def decision (past : List E) (f : F) (values : List V) : Task C O F V B S E X :=
  match M.reading past f values.length with
  | .partialApp => .answer (M.partialOf f values)
  | .call => .call (.called f values)
  | _ => base.general past (.decided f values)

/-- The direct way, if it is allowed at the entry. -/
def shortcut (past : List E) (f : F) (first : List (Operand O F V)) :
    List (List (Operand O F V)) → Shortcut → Option (Task C O F V B S E X)
  | [], _ => none
  | next :: later, .once =>
      if ∀ n ∈ widths first.length (next :: later), M.reading past f n = .partialApp then
        some (row M f [] (first ++ (next :: later).flatten) .decides) else none
  | next :: later, .again =>
      if M.reading past f first.length = .partialApp then
        some (row M f [] (first ++ next) (.asks later)) else none

/-- **A program with applications in stages.** The rest is as in `base`. `use` says which of them are not written
out. -/
def program (use : F → List (Operand O F V) → List (List (Operand O F V)) → Option Shortcut) :
    Program (Goal O F V) (Waits C O F V) B S V E X where
  ask := base.ask
  answered := base.answered
  ended := base.ended
  raised := base.raised
  after
    | .other c, a => base.after (.other c) a
    | .operand f values others t, a => row M f (values ++ [a]) others t
    | .stage operands, a => match M.parts a with
        | some (f, values) => row M f values operands .decides
        | none => base.after (.stage operands) a
  general past
    | .inStages f first later => match M.reading past f first.length with
        | .partialApp => written (row M f [] first .closes) later
        | .call => written (row M f [] first .calls) later
        | _ => base.general past (.inStages f first later)
    | .decided f values => decision M base past f values
    | .asked f values later => match later with
        | [] => decision M base past f values
        | next :: rest =>
            if M.reading past f values.length = .partialApp then row M f values next (.asks rest)
            else written (decision M base past f values) (next :: rest)
    | g => base.general past g
  native past
    | .inStages f first later => (use f first later).bind (shortcut M past f first later)
    | g => base.native past g

end Programs

/-! ## The direct way stands for the written one -/

section Laws

variable {C O F V : Type u} {B S E X : Type*} {M : Functions F V E}
  {base : Program (Goal O F V) (Waits C O F V) B S V E X}
  {use : F → List (Operand O F V) → List (List (Operand O F V)) → Option Shortcut} {past : List E} {f : F}
  {values : List V}

/-- What has nothing more to give may be left over. -/
theorem leftover {v w : Task C O F V B S E X} (k : Waits C O F V) (ks : List (Waits C O F V))
    (stands : StandsFor (program M base use).handingOver (program M base use).handingOver 0 past v
      (thenAll w ks)) :
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past v
      (thenAll (.either w (.andThen .ends k)) ks) := by
  have nothing : ∀ past, (program M base use).handingOver past (thenAll (.andThen .ends k) ks) = .ends :=
    fun past => does_thenAll (P := program M base use) (past := past) (w := .andThen .ends k) ks
  have both := stands.trans (StandsFor.leftover nothing past _)
  rw [zero_add] at both
  exact both.regrouped (alternatives_thenAll_either _ _ _).symm

/-- `f` has too few operands, and the next stage begins. -/
theorem next_stage {v : Task C O F V B S E X} (next : List (Operand O F V))
    (later : List (List (Operand O F V)))
    (stands : StandsFor (program M base use).handingOver (program M base use).handingOver 0 past v
      (written (row M f values next .decides) later)) :
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past v
      (written (.answer (M.partialOf f values)) (next :: later)) := by
  have given : (program M base use).after (.stage next) (M.partialOf f values) =
      row M f values next .decides := by simp only [program, M.parts_partialOf]
  have through := does_thenAll (P := program M base use) (enter := (program M base use).general) (past := past)
    (w := .andThen (.answer (M.partialOf f values)) (.stage next)) (later.map .stage)
  have one : (program M base use).does (program M base use).general past
      (.andThen (.answer (M.partialOf f values)) (.stage next)) =
        .works (.either (row M f values next .decides) (.andThen .ends (.stage next))) := by
    rw [← given]; rfl
  rw [one] at through
  exact .before (.step through (.stay _)) ((leftover (.stage next) _ stands).mono zero_le)

/-- **Decisions on the way may be left out**, if it is known what they will be: `f` has too few operands at each of
these widths while `Good` holds, and the operands of all stages but the last give answers only while `Good`
holds. -/
theorem decided_at_the_end {Good : List E → Prop} {later : List (List (Operand O F V))} :
    ∀ {operands : List (Operand O F V)} {values : List V} {past : List E},
    (∀ past, Good past → ∀ n ∈ widths (values.length + operands.length) later,
      M.reading past f n = .partialApp) →
    (∀ g ∈ (operands :: later).dropLast.flatten, ∀ past values, Good past →
      AnswersWhile (program M base use).handingOver Good past (.call (g values))) → Good past →
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
      (row M f values (operands ++ later.flatten) .decides)
      (written (row M f values operands .decides) later) := by
  induction later with
  | nil =>
      intro operands values past _ _ _
      rw [List.flatten_nil, List.append_nil]
      exact .refl _ past _
  | cons next later stages =>
      intro operands
      induction operands with
      | nil =>
          intro values past few answers good
          have here : M.reading past f values.length = .partialApp :=
            few past good _ (by simp [widths])
          have decides : (program M base use).handingOver past (written (.call (.decided f values)) (next :: later)) =
              .works (written (.answer (M.partialOf f values)) (next :: later)) := by
            have through := does_thenAll (P := program M base use) (enter := (program M base use).general)
              (past := past) (w := .call (.decided f values)) ((next :: later).map .stage)
            have one : (program M base use).does (program M base use).general past (.call (.decided f values)) =
                .works (.answer (M.partialOf f values)) := by
              simp only [Program.does, program, decision, here]
            rw [one] at through
            exact through
          refine .before (.step decides (.stay _)) (.mono (next_stage next later ?_) zero_le)
          refine stages (fun past good n member => few past good n ?_)
            (fun g member => answers g (by simpa using member)) good
          simp only [widths, List.length_nil, Nat.add_zero, List.mem_cons]
          exact .inr member
      | cons g operands others =>
          intro values past few answers good
          refine .afterEach (k := .operand f values operands .decides)
            (answers g (by simp) past values good) fun past a good => ?_
          refine others (fun past good n member => few past good n ?_) (fun g member => answers g ?_) good
          · simpa [Nat.add_assoc, Nat.add_comm 1] using member
          · simp only [List.dropLast_cons_cons, List.flatten_cons, List.cons_append] at member ⊢
            exact List.mem_cons_of_mem _ member

/-- **The direct way stands for the written one**, for any condition `Good` that holds at the entry: `f` has too few
operands with those of the first stage, and as long as `Good` holds also at the widths of the later decisions on the
way; and the operands of all stages but the last give answers only while `Good` holds. -/
theorem direct_while {Good : List E → Prop} {first next : List (Operand O F V)}
    {later : List (List (Operand O F V))} (now : M.reading past f first.length = .partialApp)
    (few : ∀ past, Good past → ∀ n ∈ (widths first.length (next :: later)).tail, M.reading past f n = .partialApp)
    (answers : ∀ g ∈ (first :: next :: later).dropLast.flatten, ∀ past values, Good past →
      AnswersWhile (program M base use).handingOver Good past (.call (g values))) (good : Good past) :
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
      (row M f [] (first ++ (next :: later).flatten) .decides)
      ((program M base use).general past (.inStages f first (next :: later))) := by
  have begun : (program M base use).general past (.inStages f first (next :: later)) =
      written (row M f [] first .closes) (next :: later) := by simp only [program, now]
  rw [begun]
  have all : ∀ {operands : List (Operand O F V)} {values : List V} {past : List E},
      values.length + operands.length = first.length →
      (∀ g ∈ operands, ∀ past values, Good past →
        AnswersWhile (program M base use).handingOver Good past (.call (g values))) → Good past →
      StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
        (row M f values (operands ++ (next :: later).flatten) .decides)
        (written (row M f values operands .closes) (next :: later)) := by
    intro operands
    induction operands with
    | nil =>
        intro values past length _ good
        have rest := decided_at_the_end (M := M) (base := base) (use := use) (f := f) (operands := next)
          (values := values) (later := later) (Good := Good) (past := past)
          (fun past good n member => few past good n (by simpa [widths, ← length] using member))
          (fun g member => answers g (by
            simp only [List.dropLast_cons_cons, List.flatten_cons]
            exact List.mem_append_right _ member)) good
        exact next_stage next later rest
    | cons g operands others =>
        intro values past length mine good
        refine .afterEach (k := .operand f values operands .closes)
          (mine g (List.mem_cons_self ..) past values good) fun past a good => ?_
        refine others ?_ (fun g member => mine g (List.mem_cons_of_mem _ member)) good
        simpa [Nat.add_assoc, Nat.add_comm 1] using length
  refine all (by simp) (fun g member => answers g ?_) good
  simp only [List.dropLast_cons_cons, List.flatten_cons]
  exact List.mem_append_left _ member

/-- **`f` still has too few operands at the widths at which it is decided on the way.** The first decision is made
before any operand runs, so its width is not among them, and neither is that of the last one. -/
def StillIncomplete (M : Functions F V E) (f : F) (first : List (Operand O F V))
    (later : List (List (Operand O F V))) (past : List E) : Prop :=
  ∀ n ∈ (widths first.length later).tail, M.reading past f n = .partialApp

/-- **The direct way stands for the written one**, if `f` has too few operands at the entry at all widths but the last,
and the operands of all stages but the last give answers only while this is so for the widths after the first. -/
theorem direct {first next : List (Operand O F V)} {later : List (List (Operand O F V))}
    (now : ∀ n ∈ widths first.length (next :: later), M.reading past f n = .partialApp)
    (answers : ∀ g ∈ (first :: next :: later).dropLast.flatten, ∀ past values,
      StillIncomplete M f first (next :: later) past →
        AnswersWhile (program M base use).handingOver (StillIncomplete M f first (next :: later)) past
          (.call (g values))) :
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
      (row M f [] (first ++ (next :: later).flatten) .decides)
      ((program M base use).general past (.inStages f first (next :: later))) :=
  direct_while (now _ (by simp [widths])) (fun _ still => still) answers
    fun n member => now n (List.mem_of_mem_tail member)

/-- **Two stages need no condition.** The operands may do anything, also to `f`. -/
theorem direct_two_stages {first next : List (Operand O F V)}
    (now : M.reading past f first.length = .partialApp) :
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
      (row M f [] (first ++ next) .decides)
      ((program M base use).general past (.inStages f first [next])) := by
  have stands := direct_while (M := M) (base := base) (use := use) (f := f) (first := first) (next := next)
    (later := []) (past := past) (Good := fun _ => True) now (by simp [widths])
    (fun g _ past values _ => .always (fun _ => trivial) past _) trivial
  simpa using stands

/-! ### When the operands give their answers in time -/

/-- If no effect of anybody can give `f` enough operands at these widths, any operand will do. -/
theorem answers_if_nobody_changes {first : List (Operand O F V)} {later : List (List (Operand O F V))}
    (nobody : ∀ past e, StillIncomplete M f first later past → StillIncomplete M f first later (past ++ [e]))
    (g : Operand O F V) (past : List E) (values : List V) (still : StillIncomplete M f first later past) :
    AnswersWhile (program M base use).handingOver (StillIncomplete M f first later) past (.call (g values)) :=
  .of_kept nobody still _

/-- **An operand with at most one answer, that does not change these widths itself**, will do, whatever everybody
else does. -/
theorem answers_if_one {first : List (Operand O F V)} {later : List (List (Operand O F V))} {g : Operand O F V}
    {past : List E} {values : List V} (still : StillIncomplete M f first later past)
    (one : OneAnswer (program M base use).handingOver (StillIncomplete M f first later) past (.call (g values))) :
    AnswersWhile (program M base use).handingOver (StillIncomplete M f first later) past (.call (g values)) :=
  .of_oneAnswer still one

/-! ### Operands that are values -/

/-- The last decision may be made at the entry, if every operand gives one value and nothing else happens. -/
theorem decided_at_the_entry {t : Then O F V} :
    ∀ {operands : List (Operand O F V)} {values : List V},
    (match M.reading past f (values.length + operands.length) with
      | .partialApp => t = .closes
      | .call => t = .calls
      | _ => t = .decides) →
    (∀ g ∈ operands, ∀ values, ∃ v, Gives (program M base use).handingOver past (.call (g values)) [v]) →
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
      (row M f values operands t) (row M f values operands .decides) := by
  intro operands
  induction operands with
  | nil =>
      intro values reads _
      have decides : (program M base use).handingOver past (.call (.decided f values)) =
          .works (decision M base past f values) := rfl
      simp only [List.length_nil, Nat.add_zero] at reads
      cases kind : M.reading past f values.length <;> rw [kind] at reads <;> subst reads
      · exact .refl _ past _
      · refine .before (.step decides (.stay _)) (.mono ?_ zero_le)
        rw [decision, kind]
        exact .refl _ past _
      · refine .before (.step decides (.stay _)) (.mono ?_ zero_le)
        rw [decision, kind]
        exact .refl _ past _
      · exact .refl _ past _
  | cons g operands ih =>
      intro values reads each
      obtain ⟨v, gives⟩ := each g (List.mem_cons_self ..) values
      refine .afterEach (ks := []) gives.answersAtOnce fun past' a same => ?_
      subst same
      refine ih ?_ fun g member => each g (List.mem_cons_of_mem _ member)
      simpa [Nat.add_assoc, Nat.add_comm 1] using reads

/-- **If every operand is a value**, or data in which nothing can be called now, the whole application may be decided
at the entry, however many stages it has: `f` is called, or it is one partial application. -/
theorem direct_values {first next : List (Operand O F V)} {later : List (List (Operand O F V))}
    (now : ∀ n ∈ widths first.length (next :: later), M.reading past f n = .partialApp)
    (each : ∀ g ∈ (first :: next :: later).flatten, ∀ values,
      ∃ v, Gives (program M base use).handingOver past (.call (g values)) [v]) {t : Then O F V}
    (last : match M.reading past f (first :: next :: later).flatten.length with
      | .partialApp => t = .closes
      | .call => t = .calls
      | _ => t = .decides) :
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
      (row M f [] (first :: next :: later).flatten t)
      ((program M base use).general past (.inStages f first (next :: later))) := by
  have one := decided_at_the_entry (M := M) (base := base) (use := use) (f := f) (past := past) (values := [])
    (operands := (first :: next :: later).flatten) (t := t) (by simpa using last) each
  have two := direct_while (M := M) (base := base) (use := use) (f := f) (first := first) (next := next)
    (later := later) (past := past) (Good := (· = past)) (now _ (by simp [widths]))
    (by rintro _ rfl n member; exact now n (List.mem_of_mem_tail member))
    (fun g member past' values same => by
      subst same
      obtain ⟨v, gives⟩ := each g (List.mem_flatten.mpr (by
        obtain ⟨gs, inside, here⟩ := List.mem_flatten.mp member
        exact ⟨gs, List.mem_of_mem_dropLast inside, here⟩)) values
      exact gives.answersAtOnce) rfl
  have both := one.trans two
  rwa [zero_add] at both

/-! ### Asking again -/

theorem asked_later {later : List (List (Operand O F V))} :
    ∀ {operands : List (Operand O F V)} {values : List V} {past : List E},
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
      (row M f values operands (.asks later)) (written (row M f values operands .decides) later) := by
  induction later with
  | nil =>
      intro operands
      induction operands with
      | nil =>
          intro values past
          refine .of_step (.works (n := 1) (k' := 0) (.step rfl (.stay _)) (.refl _ past _) ?_)
          simp
      | cons g operands others =>
          intro values past
          exact .afterEach (ks := []) (Good := fun _ => True) (.always (fun _ => trivial) past _)
            fun past a _ => others
  | cons next later stages =>
      intro operands
      induction operands with
      | nil =>
          intro values past
          have through := does_thenAll (P := program M base use) (enter := (program M base use).general)
            (past := past) (w := .call (.decided f values)) ((next :: later).map .stage)
          have one : (program M base use).does (program M base use).general past (.call (.decided f values)) =
              .works (decision M base past f values) := rfl
          rw [one] at through
          refine .of_step (.works (n := 1) (k' := 0) (.step through (.stay _)) ?_ (by simp))
          change StandsFor _ _ 0 past
            (if M.reading past f values.length = .partialApp then row M f values next (.asks later)
              else written (decision M base past f values) (next :: later)) _
          by_cases few : M.reading past f values.length = .partialApp
          · rw [ite_eq_left few]
            have value : decision M base past f values = .answer (M.partialOf f values) := by
              simp only [decision, few]
            rw [value]
            exact next_stage next later stages
          · rw [ite_eq_right few]
            exact .refl _ past _
      | cons g operands others =>
          intro values past
          exact .afterEach (Good := fun _ => True) (.always (fun _ => trivial) past _) fun past a _ => others

/-- **Whoever asks again after each stage needs no condition.** If `f` has enough operands earlier than was thought,
he goes on as it is written, with the values that he has. -/
theorem asking_again {first next : List (Operand O F V)} {later : List (List (Operand O F V))}
    (now : M.reading past f first.length = .partialApp) :
    StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
      (row M f [] (first ++ next) (.asks later))
      ((program M base use).general past (.inStages f first (next :: later))) := by
  have begun : (program M base use).general past (.inStages f first (next :: later)) =
      written (row M f [] first .closes) (next :: later) := by simp only [program, now]
  rw [begun]
  have all : ∀ {operands : List (Operand O F V)} {values : List V} {past : List E},
      StandsFor (program M base use).handingOver (program M base use).handingOver 0 past
        (row M f values (operands ++ next) (.asks later))
        (written (row M f values operands .closes) (next :: later)) := by
    intro operands
    induction operands with
    | nil => intro values past; exact next_stage next later asked_later
    | cons g operands others =>
        intro values past
        exact .afterEach (Good := fun _ => True) (.always (fun _ => trivial) past _) fun past a _ => others
  exact all

/-! ## Whole programs -/

/-- **A program may do its applications in this way wherever it likes.** For those that ask only once, the operands of
all stages but the last give answers only while `f` still has too few. For the other goals that are done natively
nothing changes. -/
theorem agrees
    (others : ∀ past g w, (∀ f first later, g ≠ .inStages f first later) → base.native past g = some w →
      StandsFor (program M base use).handingOver (program M base use).handingOver 0 past w
        ((program M base use).general past g))
    (once : ∀ f first later, use f first later = some .once → ∀ g ∈ (first :: later).dropLast.flatten,
      ∀ past values, StillIncomplete M f first later past →
        AnswersWhile (program M base use).handingOver (StillIncomplete M f first later) past
          (.call (g values))) : (program M base use).Agrees := by
  intro past g w known
  cases g with
  | inStages f first later =>
      obtain ⟨how, chosen, way⟩ := Option.bind_eq_some_iff.mp known
      cases later with
      | nil => cases how <;> cases way
      | cons next later =>
          cases how with
          | once =>
              simp only [shortcut] at way
              split at way
              · next now =>
                  obtain rfl := Option.some.inj way
                  exact direct now (once f first (next :: later) chosen)
              · cases way
          | again =>
              simp only [shortcut] at way
              split at way
              · next now =>
                  obtain rfl := Option.some.inj way
                  exact asking_again now
              · cases way
  | _ => exact others past _ w (by simp) known

end Laws

end Mettapedia.Machines.MixedExecution.InStages
