module

public import Mettapedia.Machines.MixedExecution.WorkOnStacks
public import Mettapedia.Machines.MixedExecution.Scripts

/-!
# What the two evaluators have to agree on

The general evaluator runs the same definitions as the fast machine, but on data of its own: its own variables,
its own goals and boxes, its own way to hold an answer. This module says what the two have to agree on, and
that nothing else matters.

* At the beginning of a goal: the general evaluator makes its own copy of it (`given`). In variables: the
  values that the variables of the caller have.
* At an answer: the caller sees of it what `look` shows. In variables: the values that the variables of the
  caller have now.
* In between: the same definitions (`SameDefinitions`), and **what comes after an answer may depend only on
  what the caller sees of it**. If a goal further right asks for something that the caller does not see, a
  variable that has been forgotten for instance, the two are not the same
  (`Machines.MixedExecution.Controls.binding_forgotten`).

Then the native way of each goal agrees with the general one (**`own_data_agrees`**), and so all theorems about
goals that are handed over apply (`own_data_on_two_stacks`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

variable {G K B A E X G₀ K₀ B₀ A₀ : Type*}

/-- What the general evaluator holds: a whole program that it has still to do, in its own data. -/
abbrev Own (G₀ K₀ B₀ A₀ E X : Type*) := Work G₀ K₀ B₀ Empty A₀ E X

/-- The same, as the caller sees the answers. -/
def Does.look {P A A' E X : Type*} (look : A → A') : Does P A E X → Does P A' E X
  | .works w => .works w
  | .shows e w => .shows e w
  | .answers a w => .answers (look a) w
  | .cuts w => .cuts w
  | .raises x => .raises x
  | .ends => .ends

/-- **A general evaluator with data of its own.** -/
structure GeneralEvaluator (G A E X G₀ K₀ B₀ A₀ : Type*) where
  /-- What its goals and boxes do with an answer. -/
  runs : Program G₀ K₀ B₀ Empty A₀ E X
  /-- Its definitions. They may change with the effects. -/
  defines : List E → G₀ → Own G₀ K₀ B₀ A₀ E X
  /-- What it makes of a goal that is handed over. -/
  given : G → G₀
  /-- What the caller sees of its answers. -/
  look : A₀ → A

/-- **The fast machine**: what its goals and boxes do with an answer, and its definitions, where it has one. -/
structure FastMachine (G K B S A E X : Type*) where
  after : K → A → Work G K B S A E X
  answered : B → A → Work G K B S A E X × Option B
  ended : B → Work G K B S A E X
  raised : B → X → Work G K B S A E X
  defines : List E → G → Option (Work G K B S A E X)

/-- The two together. -/
def FastMachine.with (F : FastMachine G K B (Own G₀ K₀ B₀ A₀ E X) A E X)
    (V : GeneralEvaluator G A E X G₀ K₀ B₀ A₀) : Program G K B (Own G₀ K₀ B₀ A₀ E X) A E X where
  ask past s := (V.runs.does V.defines past s).look V.look
  after := F.after
  answered := F.answered
  ended := F.ended
  raised := F.raised
  general past g := .asked (V.defines past (V.given g))
  native := F.defines

variable (V : GeneralEvaluator G A E X G₀ K₀ B₀ A₀) (goals : K → K₀ → Prop) (boxes : B → B₀ → Prop)

/-- **The same work, held by each in its own way.** `goals` says which goals after an answer are the same, and
`boxes` which boxes are. -/
inductive Holds.Same : Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X → Own G₀ K₀ B₀ A₀ E X → Prop
  | asked (s : Own G₀ K₀ B₀ A₀ E X) : Holds.Same (.asked s) s
  | call (g : G) : Holds.Same (.call g) (.call (V.given g))
  | andThen {w : Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X} {s : Own G₀ K₀ B₀ A₀ E X} {k : K} {k₀ : K₀} :
      Holds.Same w s → goals k k₀ → Holds.Same (.andThen w k) (.andThen s k₀)
  | within {w : Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X} {s : Own G₀ K₀ B₀ A₀ E X} {b : B} {b₀ : B₀} :
      Holds.Same w s → boxes b b₀ → Holds.Same (.within w b) (.within s b₀)
  | either {w v : Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X} {s t : Own G₀ K₀ B₀ A₀ E X} :
      Holds.Same w s → Holds.Same v t → Holds.Same (.either w v) (.either s t)
  | answer (a : A₀) : Holds.Same (.answer (V.look a)) (.answer a)
  | ends : Holds.Same .ends .ends
  | shows {w : Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X} {s : Own G₀ K₀ B₀ A₀ E X} (e : E) :
      Holds.Same w s → Holds.Same (.shows e w) (.shows e s)
  | cut {w : Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X} {s : Own G₀ K₀ B₀ A₀ E X} :
      Holds.Same w s → Holds.Same (.cut w) (.cut s)
  | raises (x : X) : Holds.Same (.raises x) (.raises x)

/-- **The same definitions.** What the fast machine makes of the visible part of an answer is what the general
evaluator makes of the whole answer. -/
structure SameDefinitions (F : FastMachine G K B (Own G₀ K₀ B₀ A₀ E X) A E X) : Prop where
  native : ∀ {past g w}, F.defines past g = some w → Holds.Same V goals boxes w (V.defines past (V.given g))
  after : ∀ {k k₀}, goals k k₀ → ∀ a, Holds.Same V goals boxes (F.after k (V.look a)) (V.runs.after k₀ a)
  answered : ∀ {b b₀}, boxes b b₀ → ∀ a,
    Holds.Same V goals boxes (F.answered b (V.look a)).1 (V.runs.answered b₀ a).1 ∧
      Option.Rel boxes (F.answered b (V.look a)).2 (V.runs.answered b₀ a).2
  ended : ∀ {b b₀}, boxes b b₀ → Holds.Same V goals boxes (F.ended b) (V.runs.ended b₀)
  raised : ∀ {b b₀}, boxes b b₀ → ∀ x, Holds.Same V goals boxes (F.raised b x) (V.runs.raised b₀ x)

/-- The two do the same next. -/
inductive DoesSame : Does (Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X) A E X →
    Does (Own G₀ K₀ B₀ A₀ E X) A₀ E X → Prop
  | works {w s} : Holds.Same V goals boxes w s → DoesSame (.works w) (.works s)
  | shows {w s} (e : E) : Holds.Same V goals boxes w s → DoesSame (.shows e w) (.shows e s)
  | answers {w s} (a : A₀) : Holds.Same V goals boxes w s → DoesSame (.answers (V.look a) w) (.answers a s)
  | cuts {w s} : Holds.Same V goals boxes w s → DoesSame (.cuts w) (.cuts s)
  | raises (x : X) : DoesSame (.raises x) (.raises x)
  | ends : DoesSame .ends .ends

variable {V goals boxes} {F : FastMachine G K B (Own G₀ K₀ B₀ A₀ E X) A E X}

/-- **If every goal inside is handed over, the two go in step.** -/
theorem SameDefinitions.step (same : SameDefinitions V goals boxes F) (past : List E)
    {w : Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X} {s : Own G₀ K₀ B₀ A₀ E X}
    (holds : Holds.Same V goals boxes w s) :
    DoesSame V goals boxes ((F.with V).handingOver past w) (V.runs.does V.defines past s) := by
  induction holds with
  | asked s =>
      change DoesSame V goals boxes (((V.runs.does V.defines past s).look V.look).map .asked) _
      cases V.runs.does V.defines past s with
      | works s => exact .works (.asked s)
      | shows e s => exact .shows e (.asked s)
      | answers a s => exact .answers a (.asked s)
      | cuts s => exact .cuts (.asked s)
      | raises x => exact .raises x
      | ends => exact .ends
  | call g => exact .works (.asked _)
  | @andThen w s k k₀ _ next ih =>
      simp only [Program.handingOver, Program.does] at ih ⊢
      generalize (F.with V).does (F.with V).general past w = d at ih
      generalize V.runs.does V.defines past s = d₀ at ih
      cases ih with
      | works h => exact .works (.andThen h next)
      | shows e h => exact .shows e (.andThen h next)
      | answers a h => exact .works (.either (same.after next a) (.andThen h next))
      | cuts h => exact .cuts (.andThen h next)
      | raises x => exact .raises x
      | ends => exact .ends
  | @within w s b b₀ _ box ih =>
      simp only [Program.handingOver, Program.does] at ih ⊢
      generalize (F.with V).does (F.with V).general past w = d at ih
      generalize V.runs.does V.defines past s = d₀ at ih
      cases ih with
      | works h => exact .works (.within h box)
      | shows e h => exact .shows e (.within h box)
      | answers a h =>
          obtain ⟨now, wants⟩ := same.answered box a
          refine .works ?_
          change Holds.Same V goals boxes ((F.answered b (V.look a)).2.elim (F.answered b (V.look a)).1
            fun b' => .either (F.answered b (V.look a)).1 (.within _ b')) _
          generalize (F.answered b (V.look a)).2 = o at wants
          generalize (V.runs.answered b₀ a).2 = o₀ at wants
          cases wants with
          | none => exact now
          | some box' => exact .either now (.within h box')
      | cuts h => exact .works (.within h box)
      | raises x => exact .works (same.raised box x)
      | ends => exact .works (same.ended box)
  | @either w v s t _ others ih _ =>
      simp only [Program.handingOver, Program.does] at ih ⊢
      generalize (F.with V).does (F.with V).general past w = d at ih
      generalize V.runs.does V.defines past s = d₀ at ih
      cases ih with
      | works h => exact .works (.either h others)
      | shows e h => exact .shows e (.either h others)
      | answers a h => exact .answers a (.either h others)
      | cuts h => exact .cuts h
      | raises x => exact .raises x
      | ends => exact .works others
  | answer a => exact .answers a .ends
  | ends => exact .ends
  | shows e h _ => exact .shows e h
  | cut h _ => exact .cuts h
  | raises x => exact .raises x

/-- **The native way of each goal agrees with the general evaluator**, whatever its own data are, if both have
the same definitions and what comes after an answer depends only on what the caller sees of it. -/
theorem own_data_agrees (same : SameDefinitions V goals boxes F) : (F.with V).Agrees := by
  intro past g w known
  refine ⟨fun k _ v w => k = 0 ∧ ∃ s, w = .asked s ∧ Holds.Same V goals boxes v s, ?_, rfl, _, rfl,
    same.native known⟩
  rintro _ past v _ ⟨rfl, s, rfl, holds⟩
  have step := same.step past holds
  have other : (F.with V).handingOver past (.asked s) =
      ((V.runs.does V.defines past s).look V.look).map .asked := rfl
  generalize (F.with V).handingOver past v = d at step
  generalize V.runs.does V.defines past s = d₀ at step other
  cases step with
  | works h => exact .works (.step other (.stay _)) ⟨rfl, _, rfl, h⟩ (by simp)
  | shows e h => exact .shows (.stay _) other ⟨rfl, _, rfl, h⟩ (by simp)
  | answers a h => exact .answers (.stay _) other (fun _ _ => ⟨rfl, _, rfl, h⟩) (by simp)
  | cuts h => exact .cuts (.stay _) other ⟨rfl, _, rfl, h⟩ (by simp)
  | raises x => exact .raises (.stay _) other
  | ends => exact .ends (.stay _) other

/-- **So the machine on two stacks does what the general evaluator alone does**: whoever does a goal, at any
depth, chosen anew at every step. -/
theorem own_data_on_two_stacks (same : SameDefinitions V goals boxes F) (sides : K → Side) {N : Type*}
    (use : N → Holding G K B (Own G₀ K₀ B₀ A₀ E X) A E X
      (TwoStacks (Waiting G K B (Own G₀ K₀ B₀ A₀ E X) A E X)) → Bool)
    (note : N → Holding G K B (Own G₀ K₀ B₀ A₀ E X) A E X
      (TwoStacks (Waiting G K B (Own G₀ K₀ B₀ A₀ E X) A E X)) → N) (n : N) (s : Side)
    (w : Work G K B (Own G₀ K₀ B₀ A₀ E X) A E X) :
    SameToWhoeverWatches ((F.with V).stackMachine (twoStacks _) sides use note)
      (n, w.startOn (twoStacks _) ⟨s, [], []⟩) ((F.with V).machine (F.with V).general) w.start :=
  same_on_two_stacks (own_data_agrees same) sides use note n s w

/-! ## An example -/

namespace OwnData.Example

/-- `(downTo n)` prints `n`, answers it, and goes on with `n - 1`; `(total n)` adds up all its answers;
`(times k n)` multiplies each of them by `k`; `(first n)` is the first one, by a cut. -/
inductive Goal where
  | downTo (n : ℕ)
  | total (n : ℕ)
  | times (k n : ℕ)
  | first (n : ℕ)

/-- A box collects, or it only stops cuts. -/
inductive Box (A : Type) where
  | collects (as : List A)
  | stops

/-- What the fast machine does. Its goals after an answer are numbers to multiply by. -/
def fast (S : Type) : FastMachine Goal ℕ (Box ℕ) S ℕ ℕ Empty where
  after k a := if k = 0 then .cut (.answer a) else .answer (k * a)
  answered
    | .collects as, a => (.ends, some (.collects (as ++ [a])))
    | .stops, a => (.answer a, some .stops)
  ended
    | .collects as => .answer as.sum
    | .stops => .ends
  raised _ x := x.elim
  defines _ g := some <| match g with
    | .downTo n => .either (.shows n (.answer n)) (match n with | 0 => .ends | n + 1 => .call (.downTo n))
    | .total n => .within (.call (.downTo n)) (.collects [])
    | .times k n => .andThen (.call (.downTo n)) (k + 1)
    | .first n => .within (.andThen (.call (.downTo n)) 0) .stops

/-- The general evaluator. With each answer it holds a note of its own, here where the answer comes from, and
with each goal after an answer how deep it is. The caller does not see them. -/
def general : GeneralEvaluator Goal ℕ ℕ Empty (Goal × Unit) (ℕ × ℕ) (Box (ℕ × ℕ)) (ℕ × ℕ) where
  runs := {
    ask := fun _ s => s.elim
    after := fun k a => if k.1 = 0 then .cut (.answer a) else .answer (k.1 * a.1, a.2 + k.2)
    answered := fun
      | .collects as, a => (.ends, some (.collects (as ++ [a])))
      | .stops, a => (.answer a, some .stops)
    ended := fun
      | .collects as => .answer ((as.map Prod.fst).sum, as.length)
      | .stops => .ends
    raised := fun _ x => x.elim
    general := fun _ _ => .ends
    native := fun _ _ => none }
  defines _ g := match g.1 with
    | .downTo n =>
        .either (.shows n (.answer (n, 7))) (match n with | 0 => .ends | n + 1 => .call (.downTo n, ()))
    | .total n => .within (.call (.downTo n, ())) (.collects [])
    | .times k n => .andThen (.call (.downTo n, ())) (k + 1, 3)
    | .first n => .within (.andThen (.call (.downTo n, ())) (0, 5)) .stops
  given g := (g, ())
  look a := a.1

/-- The boxes are the same if they have collected the same, as the caller sees it. -/
inductive SameBox : Box ℕ → Box (ℕ × ℕ) → Prop
  | collects (as : List (ℕ × ℕ)) : SameBox (.collects (as.map Prod.fst)) (.collects as)
  | stops : SameBox .stops .stops

/-- **The two have the same definitions**, though they hold different data. -/
theorem same_definitions : SameDefinitions general (fun k k₀ => k₀.1 = k) SameBox (fast _) where
  native := by
    rintro past g w known
    obtain rfl := Option.some.inj known
    cases g with
    | downTo n =>
        cases n with
        | zero => exact .either (.shows _ (.answer (V := general) (0, 7))) .ends
        | succ n => exact .either (.shows _ (.answer (V := general) (n + 1, 7))) (.call (V := general) (.downTo n))
    | total n => exact .within (.call (V := general) (.downTo n)) (.collects [])
    | times k n => exact .andThen (.call (V := general) (.downTo n)) rfl
    | first n => exact .within (.andThen (.call (V := general) (.downTo n)) rfl) .stops
  after := by
    rintro k ⟨k₀, m⟩ rfl a
    by_cases zero : k₀ = 0
    · simpa [fast, general, zero] using Holds.Same.cut (.answer (V := general) a)
    · simpa [fast, general, zero] using Holds.Same.answer (V := general) (k₀ * a.1, a.2 + m)
  answered := by
    rintro b b₀ (as | _) a
    · refine ⟨.ends, .some ?_⟩
      simpa [general] using SameBox.collects (as ++ [a])
    · exact ⟨.answer (V := general) a, .some .stops⟩
  ended := by
    rintro b b₀ (as | _)
    · exact .answer (V := general) ((as.map Prod.fst).sum, as.length)
    · exact .ends
  raised _ x := x.elim

/-- What the general evaluator holds here. -/
abbrev Mine := Own (Goal × Unit) (ℕ × ℕ) (Box (ℕ × ℕ)) (ℕ × ℕ) ℕ Empty

/-- What the program `w` shows on two stacks, if `use` says which goals are done natively. It may look at the
number of steps that have been made. -/
def shows (use : ℕ → Goal → Bool) (w : Work Goal ℕ (Box ℕ) Mine ℕ ℕ Empty) : List (Shown ℕ ℕ) :=
  let machine := ((fast _).with general).stackMachine (twoStacks _) (fun _ => .fast)
    (fun turn c => match c.todo with | .call g => use turn g | _ => false) (fun turn _ => turn + 1)
  (last machine 100 (0, w.startOn (twoStacks _) ⟨.fast, [], []⟩)).2.shown

/-- The sum of twice `2, 1, 0`, and then the first answer of `(downTo 3)`. -/
def program : Work Goal ℕ (Box ℕ) Mine ℕ ℕ Empty :=
  .either (.within (.call (.times 1 2)) (.collects [])) (.call (.first 3))

/-- **Four ways to divide the work, and one result**: all goals natively, all handed over, every other one, and
the goals `(times ..)` natively whose inner goals are handed over. -/
theorem four_divisions :
    let result := [Shown.effect 2, .effect 1, .effect 0, .answer 6, .effect 3, .answer 3]
    shows (fun _ _ => true) program = result ∧
    shows (fun _ _ => false) program = result ∧
    shows (fun turn _ => turn % 2 = 0) program = result ∧
    shows (fun _ g => match g with | .times _ _ => true | _ => false) program = result := by
  decide +kernel

end OwnData.Example

end Mettapedia.Machines.MixedExecution
