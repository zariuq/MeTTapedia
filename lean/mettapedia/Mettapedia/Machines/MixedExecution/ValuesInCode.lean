module

public import Mettapedia.Machines.MixedExecution.Grouping

/-!
# Code in which some variables have values already

A program evaluates a piece of code that it has written down, `(eval (f $x (g $y)))`. When this is reached, the
values of the variables are put into the text, and the text is run. So a value that is itself a call is run. A
compiler would like to translate the text once, with its variables as variables. Then the value of a variable is
taken as it is. When does nobody see the difference?

The text is some work in any program. Among its goals are *places* for values (`Places`). The direct way begins a
place by taking the value, the other one by running the value as code. Everything else is the same in both. This
says where a variable may stand: where an expression is run for its value. At the head of an application, or where a
form reads its text, it is no place, and nothing is claimed.

## What is proved

* **`values_may_stay`**: nobody sees the difference if, whenever a place is reached, its value as code gives itself
  and nothing else (`Gives`). Each place is decided when it is reached, and again when it is reached again.
* `ReachesWhile.always`, `ReachesWhile.of_kept`, **`ReachesWhile.of_settles`**: this is known for all time if it cannot
  change; and it is enough to know it at the beginning if the text does not change it itself before its answer, and
  **reaches no place after that**. To have one answer is not enough: what is left to run may still reach a place.
* **`gives_itself`**: a value gives itself if no expression inside it does anything (`Still`). This can be seen by
  walking through the value once, if it is known what the expressions do now.
* `Heads`: what an expression does depends on its head. **`still_now`**: it does nothing now if its head is no name that
  is known now, no variable, and no function value. **`still_ever`**: it never does anything if its head is a number,
  or an expression that is no function value.

A variable inside a value, or in the text, that has no value yet is itself a value, whatever it is bound to later. At
the head of an expression inside a value it is not harmless, since then it may be bound to a function.

`ValuesInCodeControls` has a program for each condition that breaks without it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

attribute [local enat_to_nat_top] add_top

/-- Sums and comparisons of credits, which are numbers or `⊤`. -/
local macro "credits" : tactic => `(tactic| (enat_to_nat <;> omega))

variable {G K B S A E X : Type*}

/-! ## The same work with other goals -/

/-- The same work, with goals, and what waits for answers, replaced. -/
def Work.map {G' K' B' S' : Type*} (goal : G → G') (then_ : K → K') (box : B → B') (state : S → S') :
    Work G K B S A E X → Work G' K' B' S' A E X
  | .call g => .call (goal g)
  | .asked s => .asked (state s)
  | .andThen w k => .andThen (w.map goal then_ box state) (then_ k)
  | .within w b => .within (w.map goal then_ box state) (box b)
  | .either w v => .either (w.map goal then_ box state) (v.map goal then_ box state)
  | .answer a => .answer a
  | .ends => .ends
  | .shows e w => .shows e (w.map goal then_ box state)
  | .cut w => .cut (w.map goal then_ box state)
  | .raises x => .raises x

/-- The goal that the next step of some work begins, if it begins one. -/
def Work.begins : Work G K B S A E X → Option G
  | .call g => some g
  | .andThen w _ => w.begins
  | .within w _ => w.begins
  | .either w _ => w.begins
  | _ => none

namespace ValuesInCode

/-! ## Places for values -/

/-- **A program with places for values.** `place` says which goals are places, and which value stands there. `code`
is the same text with the values put into it as code. The program treats both alike, but for the places. -/
structure Places (P : Program G K B S A E X) where
  /-- The value at this place, if it is one. -/
  place : G → Option A
  code : G → G
  codeThen : K → K
  codeBox : B → B
  codeState : S → S
  /-- A place is begun by taking the value. -/
  takes : ∀ past g a, place g = some a → P.general past g = .answer a
  /-- Every other goal is begun in the same way in both. -/
  other : ∀ past g, place g = none →
    P.general past (code g) = (P.general past g).map code codeThen codeBox codeState
  after : ∀ k a, P.after (codeThen k) a = (P.after k a).map code codeThen codeBox codeState
  answered : ∀ b a, P.answered (codeBox b) a =
    ((P.answered b a).1.map code codeThen codeBox codeState, (P.answered b a).2.map codeBox)
  ended : ∀ b, P.ended (codeBox b) = (P.ended b).map code codeThen codeBox codeState
  raised : ∀ b x, P.raised (codeBox b) x = (P.raised b x).map code codeThen codeBox codeState
  ask : ∀ past s, P.ask past (codeState s) = (P.ask past s).map codeState

namespace Places

variable {P : Program G K B S A E X} (L : Places P) {past : List E} {v w v' w' : Work G K B S A E X}

/-- **The text with the values as code.** -/
def asCode (w : Work G K B S A E X) : Work G K B S A E X := w.map L.code L.codeThen L.codeBox L.codeState

/-- **Some work reaches places only while `Good` holds** of the effects so far, also after others have shown effects
between two of its answers. -/
def ReachesWhile (Good : List E → Prop) (past : List E) (w : Work G K B S A E X) : Prop :=
  ∃ R : List E → Work G K B S A E X → Prop, (∀ ⦃past w⦄, R past w →
    (∀ g a, w.begins = some g → L.place g = some a → Good past) ∧ match P.handingOver past w with
      | .works w' => R past w'
      | .shows e w' => R (past ++ [e]) w'
      | .answers _ w' => ∀ later, past <+: later → R later w'
      | .cuts w' => R past w'
      | .raises _ => True
      | .ends => True) ∧ R past w

/-- Some work reaches no place any more. -/
abbrev ReachesNone (past : List E) (w : Work G K B S A E X) : Prop := L.ReachesWhile (fun _ => False) past w

/-- **A text settles**: before its answer it does not end `Good` itself, and after its first answer it reaches no
place any more. -/
def Settles (Good : List E → Prop) (past : List E) (w : Work G K B S A E X) : Prop :=
  ∃ R : List E → Work G K B S A E X → Prop, (∀ ⦃past w⦄, R past w → match P.handingOver past w with
    | .works w' => R past w'
    | .shows e w' => Good (past ++ [e]) ∧ R (past ++ [e]) w'
    | .answers _ w' => ∀ later, past <+: later → L.ReachesNone later w'
    | .cuts w' => R past w'
    | .raises _ => True
    | .ends => True) ∧ R past w

variable {L} {Good : List E → Prop}

theorem ReachesWhile.goes_on (reaches : L.ReachesWhile Good past w) :
    (∀ g a, w.begins = some g → L.place g = some a → Good past) ∧ match P.handingOver past w with
      | .works w' => L.ReachesWhile Good past w'
      | .shows e w' => L.ReachesWhile Good (past ++ [e]) w'
      | .answers _ w' => ∀ later, past <+: later → L.ReachesWhile Good later w'
      | .cuts w' => L.ReachesWhile Good past w'
      | .raises _ => True
      | .ends => True := by
  obtain ⟨R, kept, related⟩ := reaches
  obtain ⟨good, next⟩ := kept related
  refine ⟨good, ?_⟩
  cases one : P.handingOver past w <;> rw [one] at next
  · exact ⟨R, kept, next⟩
  · exact ⟨R, kept, next⟩
  · exact fun later h => ⟨R, kept, next later h⟩
  · exact ⟨R, kept, next⟩
  · trivial
  · trivial

/-- If no effect of anybody can end `Good`, every text will do. -/
theorem ReachesWhile.of_kept (kept : ∀ past e, Good past → Good (past ++ [e])) (good : Good past)
    (w : Work G K B S A E X) : L.ReachesWhile Good past w := by
  have stays : ∀ {past later : List E}, past <+: later → Good past → Good later := by
    rintro past _ ⟨es, rfl⟩ good
    induction es generalizing past with
    | nil => simpa using good
    | cons e es ih => simpa using ih (past := past ++ [e]) (kept past e good)
  refine ⟨fun past _ => Good past, fun past w good => ⟨fun _ _ _ _ => good, ?_⟩, good⟩
  cases P.handingOver past w with
  | works w' => exact good
  | shows e w' => exact kept _ _ good
  | answers a w' => exact fun later h => stays h good
  | cuts w' => exact good
  | raises x => trivial
  | ends => trivial

/-- What holds always holds when a place is reached. -/
theorem ReachesWhile.always (all : ∀ past, Good past) (past : List E) (w : Work G K B S A E X) :
    L.ReachesWhile Good past w := .of_kept (fun _ _ _ => all _) (all past) w

/-- **It is enough to look at the beginning**, if the text settles. Until its first answer nobody else runs, and
after it no place is reached. -/
theorem ReachesWhile.of_settles (good : Good past) (settles : L.Settles Good past w) :
    L.ReachesWhile Good past w := by
  obtain ⟨R, kept, related⟩ := settles
  refine ⟨fun past w => Good past ∧ R past w ∨ L.ReachesNone past w, ?_, .inl ⟨good, related⟩⟩
  rintro past w (⟨good, related⟩ | none)
  · refine ⟨fun _ _ _ _ => good, ?_⟩
    have next := kept related
    cases one : P.handingOver past w <;> rw [one] at next
    · exact .inl ⟨good, next⟩
    · exact .inl next
    · exact fun later h => .inr (next later h)
    · exact .inl ⟨good, next⟩
    · trivial
    · trivial
  · obtain ⟨never, next⟩ := none.goes_on
    refine ⟨fun g a begins place => (never g a begins place).elim, ?_⟩
    cases one : P.handingOver past w <;> rw [one] at next
    · exact .inr next
    · exact .inr next
    · exact fun later h => .inr (next later h)
    · exact .inr next
    · trivial
    · trivial

/-! ### The two texts side by side -/

variable (L) in
/-- The text with values, and the text with code. At a place the second one may be on its way through the value. -/
inductive Beside : List E → Work G K B S A E X → Work G K B S A E X → Prop
  | call {past : List E} (g : G) : Beside past (.call g) (.call (L.code g))
  | asked {past : List E} (s : S) : Beside past (.asked s) (.asked (L.codeState s))
  | value {past : List E} {a : A} {w : Work G K B S A E X} : Gives P.handingOver past w [a] →
      Beside past (.answer a) w
  | left {past : List E} {w : Work G K B S A E X} : Gives P.handingOver past w [] → Beside past .ends w
  | shows {past : List E} (e : E) (w : Work G K B S A E X) : Beside past (.shows e w) (.shows e (L.asCode w))
  | cut {past : List E} (w : Work G K B S A E X) : Beside past (.cut w) (.cut (L.asCode w))
  | raises {past : List E} (x : X) : Beside past (.raises x) (.raises x)
  | andThen {past : List E} {v w : Work G K B S A E X} (k : K) :
      Beside past v w → Beside past (.andThen v k) (.andThen w (L.codeThen k))
  | within {past : List E} {v w : Work G K B S A E X} (b : B) :
      Beside past v w → Beside past (.within v b) (.within w (L.codeBox b))
  | either {past : List E} {v w v' w' : Work G K B S A E X} : Beside past v w →
      (∀ later, past <+: later → Beside later v' w') → Beside past (.either v v') (.either w w')

theorem Beside.refl (past : List E) (w : Work G K B S A E X) : L.Beside past w (L.asCode w) := by
  induction w generalizing past with
  | call g => exact .call g
  | asked s => exact .asked s
  | andThen w k ih => exact .andThen k (ih past)
  | within w b ih => exact .within b (ih past)
  | either w v ih ih' => exact .either (ih past) fun later _ => ih' later
  | answer a => exact .value (.answers (.stay _) rfl fun later _ => .ends (.stay _) rfl)
  | ends => exact .left (.ends (.stay _) rfl)
  | shows e w _ => exact .shows e w
  | cut w _ => exact .cut w
  | raises x => exact .raises x

theorem Beside.follows
    (inert : ∀ past g a, L.place g = some a → Good past →
      Gives P.handingOver past (P.general past (L.code g)) [a])
    (beside : L.Beside past v w) (k : ℕ∞) :
    (∀ g a, v.begins = some g → L.place g = some a → Good past) →
      Follows P.handingOver (fun _ past v w => L.Beside past v w) k past (P.handingOver past v) w := by
  induction beside with
  | @call past g =>
      intro good
      refine .works (n := 1) (k' := 0) (.step rfl (.stay _)) ?_ (by simp)
      cases there : L.place g with
      | none => rw [L.other past g there]; exact .refl past _
      | some a =>
          rw [L.takes past g a there]
          exact .value (inert past g a there (good g a rfl there))
  | @asked past s =>
      intro _
      have same : P.handingOver past (.asked (L.codeState s)) =
          ((P.ask past s).map L.codeState).map .asked := congrArg (Does.map Work.asked) (L.ask past s)
      have here : P.handingOver past (.asked s) = (P.ask past s).map .asked := rfl
      rw [here]
      cases one : P.ask past s <;> rw [one] at same <;> simp only [Does.map] at same ⊢
      · exact .works (n := 1) (k' := 0) (.step same (.stay _)) (.asked _) (by simp)
      · exact .shows (k' := 0) (.stay _) same (.asked _) zero_le
      · exact .answers (k' := 0) (.stay _) same (fun _ _ => .asked _) zero_le
      · exact .cuts (k' := 0) (.stay _) same (.asked _) zero_le
      · exact .raises (.stay _) same
      · exact .ends (.stay _) same
  | value gives =>
      intro _
      cases gives with
      | answers ran next later =>
          exact .answers (k' := 0) ran next (fun past' h => .left (later past' h)) zero_le
  | left gives =>
      intro _
      cases gives with
      | ends ran stopped => exact .ends ran stopped
  | shows e w => exact fun _ => .shows (k' := 0) (.stay _) rfl (.refl _ w) zero_le
  | cut w => exact fun _ => .cuts (k' := 0) (.stay _) rfl (.refl _ w) zero_le
  | raises x => exact fun _ => .raises (.stay _) rfl
  | @andThen past v w c _ ih =>
      intro good
      have follows := ih good
      have here : P.handingOver past (.andThen v c) = P.thenGoals c (P.handingOver past v) := rfl
      have there (w : Work G K B S A E X) : P.handingOver past (.andThen w (L.codeThen c)) =
        P.thenGoals (L.codeThen c) (P.handingOver past w) := rfl
      rw [here]
      generalize P.handingOver past v = d at follows
      cases follows with
      | works ran related paid => exact .works (ran.andThen _) (.andThen c related) paid
      | shows ran one related paid =>
          exact .shows (ran.andThen _) (by rw [there, one]; rfl) (.andThen c related) paid
      | @answers n k' a v₁ _ w₁ w₂ ran one related paid =>
          have next : P.handingOver past (.andThen w₁ (L.codeThen c)) =
              .works (.either (L.asCode (P.after c a)) (.andThen w₂ (L.codeThen c))) := by
            rw [there, one]
            exact congrArg (fun u : Work G K B S A E X => Does.works (Work.either u (.andThen w₂ (L.codeThen c))))
              (L.after c a)
          exact .works (k' := k') ((ran.andThen _).last next)
            (.either (.refl past _) fun later h => .andThen c (related later h)) (by credits)
      | cuts ran one related paid =>
          exact .cuts (ran.andThen _) (by rw [there, one]; rfl) (.andThen c related) paid
      | raises ran one => exact .raises (ran.andThen _) (by rw [there, one]; rfl)
      | ends ran one => exact .ends (ran.andThen _) (by rw [there, one]; rfl)
  | @within past v w b _ ih =>
      intro good
      have follows := ih good
      have here : P.handingOver past (.within v b) = P.inBox b (P.handingOver past v) := rfl
      have there (w : Work G K B S A E X) : P.handingOver past (.within w (L.codeBox b)) =
        P.inBox (L.codeBox b) (P.handingOver past w) := rfl
      rw [here]
      generalize P.handingOver past v = d at follows
      cases follows with
      | works ran related paid => exact .works (ran.within _) (.within b related) paid
      | shows ran one related paid =>
          exact .shows (ran.within _) (by rw [there, one]; rfl) (.within b related) paid
      | @answers n k' a v₁ _ w₁ w₂ ran one related paid =>
          have next : P.handingOver past (.within w₁ (L.codeBox b)) =
              .works (((P.answered b a).2.map L.codeBox).elim (L.asCode (P.answered b a).1) fun b' =>
                .either (L.asCode (P.answered b a).1) (.within w₂ b')) := by
            rw [there, one]
            simp only [Program.inBox, L.answered]
            rfl
          refine .works (k' := k') ((ran.within _).last next) ?_ (by credits)
          cases (P.answered b a).2 with
          | none => exact .refl past _
          | some b' => exact .either (.refl past _) fun later h => .within b' (related later h)
      | @cuts n k' v₁ _ w₁ w₂ ran one related paid =>
          have next : P.handingOver past (.within w₁ (L.codeBox b)) = .works (.within w₂ (L.codeBox b)) := by
            rw [there, one]; rfl
          exact .works (k' := k') ((ran.within _).last next) (.within b related) (by credits)
      | @raises n x _ w₁ ran one =>
          have next : P.handingOver past (.within w₁ (L.codeBox b)) = .works (L.asCode (P.raised b x)) := by
            rw [there, one]; exact congrArg _ (L.raised b x)
          exact .works (k' := 0) ((ran.within _).last next) (.refl past _) (by credits)
      | @ends n _ w₁ ran one =>
          have next : P.handingOver past (.within w₁ (L.codeBox b)) = .works (L.asCode (P.ended b)) := by
            rw [there, one]; exact congrArg _ (L.ended b)
          exact .works (k' := 0) ((ran.within _).last next) (.refl past _) (by credits)
  | @either past v w v' w' _ waiting ih _ =>
      intro good
      have follows := ih good
      have here : P.handingOver past (.either v v') = orElse v' (P.handingOver past v) := rfl
      have there (w : Work G K B S A E X) : P.handingOver past (.either w w') =
        orElse w' (P.handingOver past w) := rfl
      rw [here]
      generalize P.handingOver past v = d at follows
      cases follows with
      | works ran related paid => exact .works (ran.either _) (.either related waiting) paid
      | shows ran one related paid =>
          exact .shows (ran.either _) (by rw [there, one]; rfl)
            (.either related fun later h => waiting later ((List.prefix_append ..).trans h)) paid
      | answers ran one related paid =>
          exact .answers (ran.either _) (by rw [there, one]; rfl)
            (fun later h => .either (related later h) fun later' h' => waiting later' (h.trans h')) paid
      | cuts ran one related paid => exact .cuts (ran.either _) (by rw [there, one]; rfl) related paid
      | raises ran one => exact .raises (ran.either _) (by rw [there, one]; rfl)
      | @ends n _ w₁ ran one =>
          have next : P.handingOver past (.either w₁ w') = .works w' := by rw [there, one]; rfl
          exact .works (k' := 0) ((ran.either _).last next) (waiting past List.prefix_rfl) (by credits)

/-- **Values may stay values.** If the text reaches its places only while `Good` holds, and while it holds each value
gives itself when it is run as code, and nothing else, then the text with the values stands for the text with the
code. -/
theorem values_may_stay
    (inert : ∀ past g a, L.place g = some a → Good past →
      Gives P.handingOver past (P.general past (L.code g)) [a])
    (reaches : L.ReachesWhile Good past w) :
    StandsFor P.handingOver P.handingOver 0 past w (L.asCode w) := by
  refine ⟨fun _ past v w => L.ReachesWhile Good past v ∧ L.Beside past v w, ?_, reaches, .refl past w⟩
  rintro k past v w ⟨reaches, beside⟩
  obtain ⟨good, next⟩ := reaches.goes_on
  have follows := beside.follows inert k good
  generalize P.handingOver past v = d at next follows
  cases follows with
  | works ran related paid => exact .works ran ⟨next, related⟩ paid
  | shows ran one related paid => exact .shows ran one ⟨next, related⟩ paid
  | answers ran one related paid => exact .answers ran one (fun later h => ⟨next later h, related later h⟩) paid
  | cuts ran one related paid => exact .cuts ran one ⟨next, related⟩ paid
  | raises ran one => exact .raises ran one
  | ends ran one => exact .ends ran one

end Places

end ValuesInCode

/-! ## Values that give themselves -/

section Known

variable {P : Program G K B S A E X} {enter : List E → G → Work G K B S A E X} {past : List E}
  {u v w w' : Work G K B S A E X}

/-- Quiet steps before do not matter. -/
theorem Gives.before {step : Way G K B S A E X} {n : ℕ} {as : List A} (ran : Quietly (step past) n w w')
    (gives : Gives step past w' as) : Gives step past w as := by
  cases gives with
  | ends ran' stopped => exact .ends (ran.trans ran') stopped
  | answers ran' next later => exact .answers (ran.trans ran') next later

/-- An alternative that gives nothing does not matter. -/
theorem Gives.either {as : List A} (gives : Gives (P.does enter) past u as)
    (nothing : ∀ later, past <+: later → Gives (P.does enter) later v []) :
    Gives (P.does enter) past (.either u v) as := by
  induction gives with
  | @ends past n u u' ran stopped =>
      exact .before ((ran.either v).last (by simp only [Program.does, stopped, orElse]))
        (nothing past List.prefix_rfl)
  | @answers past n a as u u' left ran next _ ih =>
      exact .answers (ran.either v) (by simp only [Program.does, next, orElse])
        fun later h => ih later h fun later' h' => nothing later' (h.trans h')

/-- **After work that just gives one answer**, the goals that come after it give theirs. -/
theorem Gives.then_one {a : A} {k : K} {as : List A} (gives : Gives (P.does enter) past w [a])
    (then_ : Gives (P.does enter) past (P.after k a) as) : Gives (P.does enter) past (.andThen w k) as := by
  cases gives with
  | @answers _ n _ _ _ w' left ran next later =>
      have step : P.does enter past (.andThen w' k) = .works (.either (P.after k a) (.andThen left k)) := by
        simp only [Program.does, next, Program.thenGoals]
      refine .before ((ran.andThen k).last step) (then_.either fun later' h => ?_)
      cases later later' h with
      | ends ran' stopped =>
          exact .ends (ran'.andThen k) (by simp only [Program.does, stopped, Program.thenGoals])

end Known

namespace ValuesInCode

/-- **Values as they are written**: an expression is a list of its parts, the head first. -/
inductive Tree (L : Type*) where
  | leaf (l : L)
  | node (parts : List (Tree L))

/-- **A program that runs values as code.** When an expression is reached, it does something (`acts`), or its parts are
run from left to right. Then it does something with their values (`applied`), or it is what they are. `acts` and
`applied` are asked of the program as it is at that moment. -/
structure RunsTrees (P : Program G K B S A E X) (L : Type*) where
  tree : Tree L → A
  run : Tree L → G
  /-- These values are there, and it is decided what is done with them. -/
  apply : List (Tree L) → G
  /-- The others wait for the value of this part. -/
  others : List (Tree L) → List (Tree L) → K
  acts : List E → List (Tree L) → Option (Work G K B S A E X)
  applied : List E → List (Tree L) → Option (Work G K B S A E X)
  /-- What is done with the parts, if these values are there. -/
  parts : List (Tree L) → List (Tree L) → Work G K B S A E X
  parts_nil : ∀ done, parts done [] = .call (apply done)
  parts_cons : ∀ done t ts, parts done (t :: ts) = .andThen (.call (run t)) (others done ts)
  after_others : ∀ done ts t, P.after (others done ts) (tree t) = parts (done ++ [t]) ts
  run_leaf : ∀ past l, P.general past (run (.leaf l)) = .answer (tree (.leaf l))
  run_node : ∀ past ts, P.general past (run (.node ts)) = (acts past ts).getD (parts [] ts)
  run_apply : ∀ past ts, P.general past (apply ts) = (applied past ts).getD (.answer (tree (.node ts)))

namespace RunsTrees

variable {L : Type*} {P : Program G K B S A E X} (R : RunsTrees P L) {past : List E}

mutual

/-- **No expression inside this value does anything**, if `quiet` says which ones do nothing. This is one walk through
the value. -/
def Still (quiet : List (Tree L) → Prop) : Tree L → Prop
  | .leaf _ => True
  | .node ts => quiet ts ∧ StillAll quiet ts

/-- The same for some values. -/
def StillAll (quiet : List (Tree L) → Prop) : List (Tree L) → Prop
  | [] => True
  | t :: ts => Still quiet t ∧ StillAll quiet ts

end

/-- An expression with these parts does nothing now: not when it is reached, nor when its parts have been run. -/
def Quiet (past : List E) (ts : List (Tree L)) : Prop := R.acts past ts = none ∧ R.applied past ts = none

mutual

/-- **A value gives itself** when it is run as code, if no expression inside it does anything now. -/
theorem gives_itself : (t : Tree L) → Still (R.Quiet past) t →
    Gives P.handingOver past (.call (R.run t)) [R.tree t]
  | .leaf l, _ => .answers (.step (congrArg Does.works (R.run_leaf past l)) (.stay _)) rfl
      fun later _ => .ends (.stay _) rfl
  | .node ts, ⟨quiet, all⟩ => by
      have begins : P.handingOver past (.call (R.run (.node ts))) = .works (R.parts [] ts) := by
        refine congrArg Does.works ?_
        rw [R.run_node, quiet.1]
        rfl
      exact .before (.step begins (.stay _)) (gives_parts ts all [] quiet.2)

theorem gives_parts : (ts : List (Tree L)) → StillAll (R.Quiet past) ts → (done : List (Tree L)) →
    R.applied past (done ++ ts) = none →
      Gives P.handingOver past (R.parts done ts) [R.tree (.node (done ++ ts))]
  | [], _, done, quiet => by
      rw [List.append_nil] at quiet ⊢
      have begins : P.handingOver past (R.parts done []) = .works (.answer (R.tree (.node done))) := by
        rw [R.parts_nil]
        refine congrArg Does.works ?_
        rw [R.run_apply, quiet]
        rfl
      exact .answers (.step begins (.stay _)) rfl fun later _ => .ends (.stay _) rfl
  | t :: ts, ⟨first, all⟩, done, quiet => by
      rw [R.parts_cons]
      refine .then_one (gives_itself t first) ?_
      rw [R.after_others]
      have others := gives_parts ts all (done ++ [t]) (by simpa using quiet)
      simpa using others

end

end RunsTrees

/-! ### What an expression does depends on its head -/

/-- What can stand at the leaves of a value. -/
inductive Leaf where
  /-- A number, a string, or anything else that can never be called. -/
  | constant (n : ℕ)
  /-- A name. Something may be defined for it. -/
  | name (c : ℕ)
  /-- A variable that had no value when the text was reached. -/
  | var (x : ℕ)
  /-- A value that can be applied by itself: a function with too few operands, or one without a name. -/
  | function (n : ℕ)
  deriving DecidableEq

/-- **What an expression does depends on its head.** It may do something only if its head is a name that is known then, a
variable, which may be bound to anything by then, or a function value, written as a leaf or as an expression. -/
structure Heads {P : Program G K B S A E X} (R : RunsTrees P Leaf) where
  known : List E → ℕ → Prop
  function : List (Tree Leaf) → Prop
  acts_only : ∀ past ts, ¬ R.Quiet past ts → match ts with
    | [] => False
    | .leaf (.constant _) :: _ => False
    | .leaf (.name c) :: _ => known past c
    | .leaf (.var _) :: _ => True
    | .leaf (.function _) :: _ => True
    | .node us :: _ => function us

namespace Heads

open RunsTrees

variable {P : Program G K B S A E X} {R : RunsTrees P Leaf} (H : Heads R)

/-- **The test for now**: the head is a constant, a name that is not known now, or an expression that is no function
value. -/
def quietNow (past : List E) : List (Tree Leaf) → Prop
  | [] => True
  | .leaf (.constant _) :: _ => True
  | .leaf (.name c) :: _ => ¬ H.known past c
  | .leaf (.var _) :: _ => False
  | .leaf (.function _) :: _ => False
  | .node us :: _ => ¬ H.function us

/-- **The test for all time**: the head is a constant, or an expression that is no function value. -/
def quietEver : List (Tree Leaf) → Prop
  | [] => True
  | .leaf (.constant _) :: _ => True
  | .node us :: _ => ¬ H.function us
  | _ => False

theorem quiet_now {past : List E} {ts : List (Tree Leaf)} (now : H.quietNow past ts) : R.Quiet past ts := by
  by_contra acts
  have only := H.acts_only past ts acts
  match ts with
  | [] => exact only
  | .leaf (.constant _) :: _ => exact only
  | .leaf (.name c) :: _ => exact now only
  | .leaf (.var _) :: _ => exact now
  | .leaf (.function _) :: _ => exact now
  | .node us :: _ => exact now only

theorem now_of_ever {ts : List (Tree Leaf)} (ever : H.quietEver ts) (past : List E) : H.quietNow past ts :=
  match ts, ever with
  | [], _ => trivial
  | .leaf (.constant _) :: _, _ => trivial
  | .node _ :: _, ever => ever

end Heads

namespace RunsTrees

mutual

theorem Still.mono {L : Type*} {quiet quiet' : List (Tree L) → Prop} (imp : ∀ ts, quiet ts → quiet' ts) :
    (t : Tree L) → Still quiet t → Still quiet' t
  | .leaf _, _ => trivial
  | .node ts, ⟨first, all⟩ => ⟨imp ts first, StillAll.mono imp ts all⟩

theorem StillAll.mono {L : Type*} {quiet quiet' : List (Tree L) → Prop} (imp : ∀ ts, quiet ts → quiet' ts) :
    (ts : List (Tree L)) → StillAll quiet ts → StillAll quiet' ts
  | [], _ => trivial
  | t :: ts, ⟨first, all⟩ => ⟨Still.mono imp t first, StillAll.mono imp ts all⟩

end

end RunsTrees

namespace Heads

open RunsTrees

variable {P : Program G K B S A E X} {R : RunsTrees P Leaf} (H : Heads R)

/-- **The walk through the value, now**: then it gives itself, as long as the program is as it is now. -/
theorem still_now {past : List E} {t : Tree Leaf} (now : Still (H.quietNow past) t) :
    Gives P.handingOver past (.call (R.run t)) [R.tree t] :=
  R.gives_itself t (Still.mono (fun _ => H.quiet_now) t now)

/-- **The walk through the value, for all time**: then it gives itself in every program and whatever is bound. -/
theorem still_ever {t : Tree Leaf} (ever : Still H.quietEver t) (past : List E) :
    Gives P.handingOver past (.call (R.run t)) [R.tree t] :=
  H.still_now (Still.mono (fun _ quiet => H.now_of_ever quiet past) t ever)

end Heads

end ValuesInCode

end Mettapedia.Machines.MixedExecution
