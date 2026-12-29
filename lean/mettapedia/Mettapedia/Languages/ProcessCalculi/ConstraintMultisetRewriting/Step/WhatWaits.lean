module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchCongruence

/-!
# What waits, and who can see it

While a branch of a search and all that comes from it run, other branches wait. They take no part in
what happens above them. All that can happen to them is that a commitment takes some of them away,
and which ones depends on their nodes alone.

So if two searches have the same first branches and differ in what waits, they make the same steps,
as long as anything is left of these first branches. **And after a commitment to a scope that covers
all of the difference they are in the same state.**

## What this is for

Whoever finds out in another way what a goal comes to leaves nothing waiting. The search may leave
alternatives of the goal, even if all of them fail later. The answers are the same, in the same
order and number (`WorthOfGoals`). But somebody may ask whether anything waits: a cleanup that acts
at once if its goal has left no alternative, and later otherwise; a prompt that says whether there
may be more answers. For them it matters which scope they ask about, and when. `waits_exactly` says
who gets another answer, and it is nobody else:

* whoever asks about a scope that covers something of the difference,
* before a commitment to a scope that covers it, too.

A scope that is opened after the goal covers nothing of what the goal has left. If some goal does ask,
one branch that fails at once is enough to give it the right answer: `SearchesThatAsk`.

## What is proved

* `run_above`: the steps above a line do not depend on what waits below it, and take away from it
  what `stays` says.
* **`same_after_commitment`**: after a commitment to a scope that covers all of the difference, two
  searches are in the same state.
* **`waits_exactly`**: what the answer to the question is in the one search, from the answer in the
  other.

## What is not covered

How many steps are made. Who counts them sees every difference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

/-! ## Steps above a line -/

section Lines

variable {B : Type → Type} [Scoped B] {α ε T S : Type}

/-- **A search with a line drawn between its branches**: `above` are the first ones, and `below` wait
after them. -/
structure Divided (T α β ε : Type) where
  found : List α
  above : List (T × (α ⊕ β))
  below : List (T × (α ⊕ β))
  raised : Option ε

omit [Scoped B] in
/-- The search without the line. -/
def Divided.whole (d : Divided T α (B S) ε) : Progress T α (B S) ε :=
  ⟨d.found, d.above ++ d.below, d.raised⟩

variable (N : Naming T S) (rules : List α → Rules B α ε)

/-- What a move of the first branch makes of the branches on both sides of the line. -/
def Naming.actAbove (found : List α) (raised : Option ε) (t : T) (above below : List (T × (α ⊕ B S))) :
    Move B α ε S → Divided T α (B S) ε
  | .answer a => ⟨found ++ [a], above, below, raised⟩
  | .next b => ⟨found, (t, .inr b) :: above, below, raised⟩
  | .split xs => ⟨found, N.place t 0 xs ++ above, below, raised⟩
  | .fork b b' =>
      ⟨found, (N.child t 0 1, .inr (rename (N.inFork t) b)) :: (N.child t 1 0, .inr b') :: above,
        below, raised⟩
  | .commit s b =>
      ⟨found, (N.kept t s, .inr b) :: above.filter (fun e => !N.covers s e.1),
        below.filter (fun e => !N.covers s e.1), raised⟩
  | .raise e => ⟨found, [], [], some e⟩

/-- **The steps above the line.** They end when nothing is left there. -/
def aboveMachine : Machine (Divided T α (B S) ε) (List α × Option ε) where
  next d :=
    match d.above with
    | [] => none
    | (_, .inl a) :: above => some ⟨d.found ++ [a], above, d.below, d.raised⟩
    | (t, .inr b) :: above =>
        some (N.actAbove d.found d.raised t above d.below (rules d.found S b))
  seen d := (d.found, d.raised)

/-- Whether a branch with the tag `t` that waits below the line is still there after the next step
above it. A commitment to a scope that covers `t` takes it away, and so does an error. -/
def staysNext (d : Divided T α (B S) ε) (t : T) : Bool :=
  match d.above with
  | (_, .inr b) :: _ =>
      match rules d.found S b with
      | .commit s _ => !N.covers s t
      | .raise _ => false
      | _ => true
  | _ => true

/-- **Whether it is still there after `n` steps above the line.** -/
def stays : ℕ → Divided T α (B S) ε → T → Bool
  | 0, _, _ => true
  | n + 1, d, t =>
      staysNext N rules d t && ((aboveMachine N rules).next d).all fun d' => stays n d' t

variable {N rules} {n : ℕ} {d d' : Divided T α (B S) ε}

/-- The steps above the line are steps of the search. -/
theorem aboveMachine_next (one : (aboveMachine N rules).next d = some d') :
    (progressMachine N rules).next d.whole = some d'.whole := by
  obtain ⟨found, above, below, raised⟩ := d
  rcases above with _ | ⟨⟨t, a | b⟩, above⟩
  · cases one
  · obtain rfl := Option.some.inj one
    rfl
  · obtain rfl := Option.some.inj one
    refine congrArg some ?_
    change N.act found raised t (above ++ below) (rules found S b) =
      (N.actAbove found raised t above below (rules found S b)).whole
    cases rules found S b with
    | split xs => simp only [Naming.act, Naming.actAbove, Divided.whole, List.append_assoc]
    | commit s b' =>
        simp only [Naming.act, Naming.actAbove, Divided.whole, List.filter_append, List.cons_append]
    | _ => rfl

theorem aboveMachine_run (ran : (aboveMachine N rules).run n d = some d') :
    (progressMachine N rules).run n d.whole = some d'.whole := by
  induction n generalizing d with
  | zero =>
      obtain rfl := Option.some.inj ran
      rfl
  | succ n ih =>
      obtain ⟨d₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      rw [Machine.run_succ, aboveMachine_next one]
      exact ih rest

theorem next_above (one : (aboveMachine N rules).next d = some d')
    (below : List (T × (α ⊕ B S))) :
    (aboveMachine N rules).next { d with below := below } =
      some { d' with below := below.filter fun e => staysNext N rules d e.1 } := by
  have all : below.filter (fun _ => true) = below := List.filter_eq_self.mpr fun _ _ => rfl
  obtain ⟨found, above, below₀, raised⟩ := d
  rcases above with _ | ⟨⟨t, a | b⟩, above⟩
  · cases one
  · obtain rfl := Option.some.inj one
    simp only [aboveMachine, staysNext, all]
  · obtain rfl := Option.some.inj one
    simp only [aboveMachine, staysNext]
    cases rules found S b with
    | commit s b' => rfl
    | raise e =>
        have none_ : below.filter (fun _ => false) = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ impossible => Bool.false_ne_true impossible
        simp only [Naming.actAbove, none_]
    | _ => simp only [Naming.actAbove, all]

/-- **What waits below a line takes no part in the steps above it.** They are the same whatever waits
there, and leave of it what `stays` says. -/
theorem run_above (ran : (aboveMachine N rules).run n d = some d') (below : List (T × (α ⊕ B S))) :
    (aboveMachine N rules).run n { d with below := below } =
      some { d' with below := below.filter fun e => stays N rules n d e.1 } := by
  induction n generalizing d below with
  | zero =>
      obtain rfl := Option.some.inj ran
      have all : below.filter (fun _ => true) = below := List.filter_eq_self.mpr fun _ _ => rfl
      simp only [Machine.run_zero, stays, all]
  | succ n ih =>
      obtain ⟨d₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      rw [Machine.run_succ, next_above one]
      refine (ih rest _).trans (congrArg some ?_)
      rw [List.filter_filter]
      refine congrArg (fun below => ({ d' with below := below } : Divided T α (B S) ε))
        (List.filter_congr fun e _ => ?_)
      simp only [stays, one, Option.all_some]
      exact Bool.and_comm _ _

/-- What is gone stays gone. -/
theorem stays_later {m : ℕ} {t : T} (gone : stays N rules m d t = false) (le : m ≤ n) :
    stays N rules n d t = false := by
  induction m generalizing n d with
  | zero => cases gone
  | succ m ih =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [stays, Bool.and_eq_false_iff] at gone ⊢
      refine gone.imp_right fun gone => ?_
      cases one : (aboveMachine N rules).next d with
      | none => rw [one] at gone; cases gone
      | some d₁ =>
          rw [one, Option.all_some] at gone
          exact ih gone (by omega)

/-- **A commitment takes away what its scope covers.** -/
theorem stays_commitment {t t' : T} {s : S} {b b' : B S} {above : List (T × (α ⊕ B S))}
    (ran : (aboveMachine N rules).run n d = some d') (first : d'.above = (t', .inr b) :: above)
    (commits : rules d'.found S b = .commit s b') (covered : N.covers s t = true) :
    stays N rules (n + 1) d t = false := by
  induction n generalizing d with
  | zero =>
      obtain rfl := Option.some.inj ran
      simp only [stays, staysNext, first, commits, covered, Bool.not_true, Bool.false_and]
  | succ n ih =>
      obtain ⟨d₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      have later := ih rest
      rw [stays, one, Option.all_some, later, Bool.and_false]

/-! ## Who can see the difference -/

variable {found : List α} {above below extra extra' : List (T × (α ⊕ B S))} {raised : Option ε}

omit [Scoped B] in
/-- What is left of the branches between the line and `below`, if all of them are gone. -/
theorem filter_gone {p : T → Bool} (gone : ∀ e ∈ extra, p e.1 = false) :
    (extra ++ below).filter (fun e => p e.1) = below.filter fun e => p e.1 := by
  have none_ : extra.filter (fun e => p e.1) = [] :=
    List.filter_eq_nil_iff.mpr fun e member => by simp [gone e member]
  rw [List.filter_append, none_, List.nil_append]

/-- **After a commitment to a scope that covers all of the difference, two searches are in the same
state.** They have the same branches `above`, then `extra` waits in the one and `extra'` in the
other, and then `below` in both. After `n` steps above the line the first branch commits to the
scope `s`, which covers all of `extra` and of `extra'`. From then on nobody can tell which of the two
searches it is, whatever he looks at. -/
theorem same_after_commitment
    (ran : (aboveMachine N rules).run n ⟨found, above, below, raised⟩ = some d) {t : T} {s : S}
    {b b' : B S} {waits : List (T × (α ⊕ B S))} (first : d.above = (t, .inr b) :: waits)
    (commits : rules d.found S b = .commit s b')
    (covered : ∀ e ∈ extra ++ extra', N.covers s e.1 = true) :
    ∃ y, (progressMachine N rules).run (n + 1) ⟨found, above ++ (extra ++ below), raised⟩ =
        some y ∧
      (progressMachine N rules).run (n + 1) ⟨found, above ++ (extra' ++ below), raised⟩ =
        some y := by
  obtain ⟨d₁, one⟩ : ∃ d₁, (aboveMachine N rules).next d = some d₁ := by
    simp only [aboveMachine, first]
    exact ⟨_, rfl⟩
  have whole := Machine.run_trans ran ((Machine.run_one ..).trans one)
  have gone : ∀ e ∈ extra ++ extra',
      stays N rules (n + 1) ⟨found, above, below, raised⟩ e.1 = false := fun e member =>
    stays_commitment ran first commits (covered e member)
  refine ⟨_, aboveMachine_run (run_above whole (extra ++ below)),
    (aboveMachine_run (run_above whole (extra' ++ below))).trans (congrArg some ?_)⟩
  rw [filter_gone fun e member => gone e (List.mem_append_left _ member),
    filter_gone fun e member => gone e (List.mem_append_right _ member)]

/-- **Does anything wait in the scope `s`**, besides the branch that runs? This is what a cleanup asks
about its goal, and a prompt about its query. -/
def Progress.waitsIn {β : Type} (N : Naming T S) (x : Progress T α β ε) (s : S) : Bool :=
  x.pending.tail.any fun e => N.covers s e.1

/-- **Who can see the difference, and nobody else.** Two searches have the same branches `above` and
`below`, and in the one `extra` waits between them. As long as something is left of `above`, they
show the same; and to the question whether anything waits in a scope they give the same answer, but
if something of `extra` is still there that this scope covers. -/
theorem waits_exactly
    (ran : (aboveMachine N rules).run n ⟨found, above, below, raised⟩ = some d) (left : d.above ≠ [])
    (extra : List (T × (α ⊕ B S))) :
    ∃ x y, (progressMachine N rules).run n ⟨found, above ++ (extra ++ below), raised⟩ = some x ∧
      (progressMachine N rules).run n ⟨found, above ++ below, raised⟩ = some y ∧
        x.found = y.found ∧ x.raised = y.raised ∧ ∀ s, x.waitsIn N s = (y.waitsIn N s ||
          extra.any fun e => stays N rules n ⟨found, above, below, raised⟩ e.1 && N.covers s e.1) := by
  refine ⟨_, _, aboveMachine_run (run_above ran (extra ++ below)),
    aboveMachine_run (run_above ran below), rfl, rfl, fun s => ?_⟩
  obtain ⟨found', above', below', raised'⟩ := d
  rcases above' with _ | ⟨e, above'⟩
  · exact absurd rfl left
  · simp only [Progress.waitsIn, Divided.whole, List.cons_append, List.tail_cons, List.any_append,
      List.filter_append, List.any_filter]
    rw [Bool.or_assoc]
    exact congrArg _ (Bool.or_comm _ _)

/-- So whoever asks about a scope that covers nothing of the difference gets the same answer at every
moment. -/
theorem waits_outside
    (ran : (aboveMachine N rules).run n ⟨found, above, below, raised⟩ = some d) (left : d.above ≠ [])
    {s : S} (outside : ∀ e ∈ extra, N.covers s e.1 = false) :
    ∃ x y, (progressMachine N rules).run n ⟨found, above ++ (extra ++ below), raised⟩ = some x ∧
      (progressMachine N rules).run n ⟨found, above ++ below, raised⟩ = some y ∧
        x.waitsIn N s = y.waitsIn N s := by
  obtain ⟨x, y, ranX, ranY, -, -, same⟩ := waits_exactly ran left extra
  refine ⟨x, y, ranX, ranY, (same s).trans ?_⟩
  have none_ : (extra.any fun e => stays N rules n ⟨found, above, below, raised⟩ e.1 &&
      N.covers s e.1) = false :=
    List.any_eq_false.mpr fun e member => by simp [outside e member]
  rw [none_, Bool.or_false]

end Lines

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms run_above
#print axioms same_after_commitment
#print axioms waits_exactly
#print axioms waits_outside

end Axioms
