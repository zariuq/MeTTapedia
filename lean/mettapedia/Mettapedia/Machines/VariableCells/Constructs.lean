module

public import Mettapedia.Machines.VariableCells.OneBranch
public import Mettapedia.Machines.VariableCells.SmallTerms

/-!
# Which goals keep all their variables in cells

A construct of a language does one of three things with a term that it gets (`Way`): it keeps the term
in the branch, it hands out a copy, or it hands out the term itself. Only the last moves variables out of
their cells (`Op.way_itself`, `InCells.step`).

**From the text of a program to its runs.** A program has definitions, whose bodies are lists of
constructs and calls (`Program`). A goal leads to its own steps and to those of every definition that
they call (`Program.Leads`). If no construct among them hands out a term itself, then in the whole run
of the goal every variable stays in its cell, and nothing is written into a shared version
(`all_in_cells`): with all clauses that are tried, all alternatives, cuts and failures, and also in the
alternatives that go on by themselves. For a program with finitely many definitions this is a test on its
text (`Program.quiet`, `quiet_all_in_cells`). A call of something that is known only at run time can come to
every definition (`Goal.anything`, `unknown_call`). A program that gets definitions while it runs has to be
tested with all of them.

The variables that the goal starts with have to be in cells. To bind a variable that has moved before
moves what the value reaches, although unification hands out nothing (`moved_before`).

**Instances** (`Construct`). The kinds say what happens to a term in a construct. That a construct of a
language is of one of these kinds is not proved here. It is found by running programs.
* *Unify, choose, commit, assign*: these stay in the branch. A place that is undone when somebody goes
  back is part of the environment, like a variable. So `b_setval/2` and `setarg/3` do not hand out
  anything: the term is the branch's own (`assigned_place`).
* *Store*: a copy goes out, as with `assertz/1`, `findall/3`, `nb_setval/2` and an atom added to a space.
* *Keep*: the term itself goes where nobody undoes it, as with a state that outlives its alternative, a
  linked global variable, or collected answers that keep the variables of their caller. If only the
  cells hold it, it is lost when the branch goes back (`kept_in_cells`).
* *All answers in hand*: each answer goes on with the rest of the program and with bindings of its own.

The program with two answers that share a variable is quiet if the answers are taken one after the
other, and it is not if all are in hand at once (`pick_one_after_the_other`, `pick_all_in_hand`). Both ways
give 1 and 2, and with the cells of one branch for both answers the first has a wrong value
(`Controls.forgotten_escape`).

**What comes back** (`takeIn`). A term was kept somewhere, with its environment, and the branch gets it back
after it went back or did something else. Some variables of the kept term are the branch's own. For the
others it makes new ones with the values that were kept (`takeIn_spec`). *Which* are its own is not the same
for all constructs (`Kept`, `three_ways_back`):
* *linked*: all that the branch still has, as with `nb_linkval/2`;
* *with its values*: those that it still has and that were free when the term was kept, as with `collapse` and
  states in HE;
* *copied*: none.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

universe u v w

/-! ## Three ways -/

/-- What happens to a term that a construct gets. -/
inductive Way where
  /-- It stays with the branch. -/
  | stays
  /-- A copy goes out, with variables of its own. -/
  | copied
  /-- It goes out itself, with its variables. -/
  | itself
  deriving DecidableEq

/-- What an operation does with terms. -/
def Op.way {X : Type u} {T : Type v} : Op X T → Way
  | .escape _ => .itself
  | .copy _ | .detach _ => .copied
  | _ => .stays

theorem Op.way_itself {X : Type u} {T : Type v} (op : Op X T) :
    op.way = .itself ↔ op.escapes = true := by
  cases op <;> simp [Op.way, Op.escapes]

/-! ## Programs -/

/-- One step of a body: a construct of the language, the call of a definition, or the call of whatever a
term names at run time. -/
inductive Goal (C D : Type*) where
  | use (c : C)
  | call (d : D)
  | anything
  deriving DecidableEq

/-- Can this step call the definition `d`? -/
def Goal.Calls {C D : Type*} (d : D) : Goal C D → Prop
  | .use _ => False
  | .call d' => d' = d
  | .anything => True

theorem Goal.calls_self {C D : Type*} (d : D) : (Goal.call d : Goal C D).Calls d := rfl

/-- A program: the bodies of each definition, one for each clause or equation, and for each construct what
a branch may do when it runs it. What it does can depend on the data, so this is a relation. If definitions
are added while the program runs, `bodies` has all that there are at any time. A name without a definition
has no body. -/
structure Program (C D : Type*) (X : Type u) (T : Type v) where
  bodies : D → List (List (Goal C D))
  does : C → Op X T → Prop

namespace Program

variable {C D : Type*} {X : Type u} {T : Type v}

/-- Can the construct hand out a term itself? -/
def Escapes (p : Program C D X T) (c : C) : Prop := ∃ op, p.does c op ∧ op.escapes = true

/-- The steps that a goal can come to: its own, and those in the bodies of what they call. -/
inductive Leads (p : Program C D X T) (goal : List (Goal C D)) : Goal C D → Prop
  | here {g : Goal C D} : g ∈ goal → p.Leads goal g
  | through {g h : Goal C D} {d : D} {body : List (Goal C D)} :
      p.Leads goal g → g.Calls d → body ∈ p.bodies d → h ∈ body → p.Leads goal h

end Program

/-! ## Runs of a goal -/

/-- A goal at work: what the branch has still to do, what each alternative has to do that was left since
the goal was called, the newest first, and the branch. -/
structure Work (C D : Type*) (X : Type u) (T : Type v) (S : Type w) where
  todo : List (Goal C D)
  saved : List (List (Goal C D))
  branch : Branch X T S

/-- What the alternatives have to do after an operation. `now` is what the branch itself has to do. -/
def saving {C D : Type*} {X : Type u} {T : Type v} (now : List (Goal C D))
    (saved : List (List (Goal C D))) : Op X T → List (List (Goal C D))
  | .leave => now :: saved
  | .cut n => saved.drop n
  | .detach n => saved.eraseIdx n
  | _ => saved

section Moves

variable {C D : Type*} {X : Type u} {T : Type v} {S : Type w} [DecidableEq X] (store : Versions X T S)
  (vars : T → List X)

/-- One move of a goal at work. An alternative that goes on by itself is followed like the goal
(`goesOn`), so whatever happens in any branch of the search is reached by some sequence of moves. -/
inductive Move (p : Program C D X T) : Work C D X T S → Work C D X T S → Prop
  /-- A call goes on with one body of the definition, and leaves an alternative for each of those that
  may be tried later. -/
  | call {g : Goal C D} {d : D} {body : List (Goal C D)} {others : List (List (Goal C D))}
      {rest : List (Goal C D)} {saved : List (List (Goal C D))} {b : Branch X T S} :
      g.Calls d → body ∈ p.bodies d → (∀ o ∈ others, o ∈ p.bodies d) →
      Move p ⟨g :: rest, saved, b⟩ ⟨body ++ rest, others.map (· ++ rest) ++ saved,
        (fun b => (Branch.step store vars b .leave).1)^[others.length] b⟩
  /-- A construct does one of the things that it may do. It can do several, one after the other. If it
  leaves an alternative, it goes on there itself. -/
  | work {c : C} {op : Op X T} {rest : List (Goal C D)} {saved : List (List (Goal C D))}
      {b : Branch X T S} :
      p.does c op → op ≠ .back →
      Move p ⟨.use c :: rest, saved, b⟩
        ⟨.use c :: rest, saving (.use c :: rest) saved op, (b.step store vars op).1⟩
  /-- A construct is done. -/
  | done {c : C} {rest : List (Goal C D)} {saved : List (List (Goal C D))} {b : Branch X T S} :
      Move p ⟨.use c :: rest, saved, b⟩ ⟨rest, saved, b⟩
  /-- Something fails, and the newest alternative goes on. -/
  | fail {todo first : List (Goal C D)} {saved : List (List (Goal C D))} {b : Branch X T S} :
      Move p ⟨todo, first :: saved, b⟩ ⟨first, saved, (b.step store vars .back).1⟩
  /-- An alternative that a construct takes off the stack goes on by itself, as a branch of its own. -/
  | goesOn {c : C} {n : ℕ} {first rest : List (Goal C D)} {saved : List (List (Goal C D))}
      {b made : Branch X T S} :
      p.does c (.detach n) → saved[n]? = some first → made ∈ (b.step store vars (.detach n)).2 →
      Move p ⟨.use c :: rest, saved, b⟩ ⟨first, [], made⟩

variable {store vars}

/-- What a goal at work has to do, now and in its alternatives, are steps that the goal leads to. -/
private def Within (p : Program C D X T) (goal : List (Goal C D)) (w : Work C D X T S) : Prop :=
  (∀ g ∈ w.todo, p.Leads goal g) ∧ ∀ l ∈ w.saved, ∀ g ∈ l, p.Leads goal g

private theorem within_move {p : Program C D X T} {goal : List (Goal C D)} {w w' : Work C D X T S}
    (within : Within p goal w) (move : Move store vars p w w') : Within p goal w' := by
  obtain ⟨now, later⟩ := within
  cases move with
  | @call g d body others rest saved b calls member all =>
    have lead := now g List.mem_cons_self
    have old : ∀ h ∈ rest, p.Leads goal h := fun h mem => now h (List.mem_cons_of_mem _ mem)
    have new : ∀ o ∈ p.bodies d, ∀ h ∈ o ++ rest, p.Leads goal h := fun o mem h occurs =>
      (List.mem_append.1 occurs).elim (.through lead calls mem) (old h)
    refine ⟨new body member, fun l mem => ?_⟩
    rcases List.mem_append.1 mem with other | saved
    · obtain ⟨o, isOther, rfl⟩ := List.mem_map.1 other
      exact new o (all o isOther)
    · exact later l saved
  | @work c op rest saved b does notBack =>
    refine ⟨now, fun l mem => ?_⟩
    cases op with
    | leave =>
      rcases List.mem_cons.1 mem with rfl | old
      · exact now
      · exact later l old
    | cut n => exact later l (List.mem_of_mem_drop mem)
    | detach n => exact later l (List.mem_of_mem_eraseIdx mem)
    | _ => exact later l mem
  | done => exact ⟨fun h mem => now h (List.mem_cons_of_mem _ mem), later⟩
  | fail =>
    exact ⟨later _ List.mem_cons_self, fun l mem => later l (List.mem_cons_of_mem _ mem)⟩
  | goesOn _ here _ => exact ⟨later _ (List.mem_of_getElem? here), nofun⟩

/-- **A goal that leads to no construct that hands out a term itself keeps all its variables in cells for
its whole run.** `b` is any branch whose variables are in cells, also one that has left alternatives. At
every moment of the run no variable has moved, for the branch and for its alternatives, and no
version has been written. The same holds in every alternative that goes on by itself. -/
theorem all_in_cells {p : Program C D X T} {goal : List (Goal C D)}
    (none : ∀ c, p.Leads goal (.use c) → ¬ p.Escapes c) {b : Branch X T S} (start : InCells store b)
    {w : Work C D X T S} (run : Relation.ReflTransGen (Move store vars p) ⟨goal, [], b⟩ w) :
    InCells store w.branch := by
  suffices Within p goal w ∧ InCells store w.branch from this.2
  induction run with
  | refl => exact ⟨⟨fun g mem => .here mem, nofun⟩, start⟩
  | @tail w w' _ move ih =>
    obtain ⟨within, cells⟩ := ih
    refine ⟨within_move within move, ?_⟩
    cases move with
    | @call g d body others rest saved b calls member all =>
      show InCells store ((fun b => (Branch.step store vars b .leave).1)^[others.length] b)
      generalize others.length = n
      induction n with
      | zero => exact cells
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (ih.step (vars := vars) (op := .leave) rfl).1
    | @work c op rest saved b does notBack =>
      have stays : op.escapes = false := by
        cases h : op.escapes
        · rfl
        · exact absurd ⟨op, does, h⟩ (none c (within.1 _ List.mem_cons_self))
      exact (cells.step (vars := vars) stays).1
    | done => exact cells
    | fail => exact (cells.step (vars := vars) (op := .back) rfl).1
    | @goesOn c n first rest saved b made _ _ mem =>
      exact (cells.step (vars := vars) (op := .detach n) rfl).2 made mem

end Moves

/-! ## A test on the text -/

namespace Program

variable {C D : Type*} [DecidableEq D] {X : Type u} {T : Type v}

/-- The definitions that a body calls, if `all` are the names that have one. -/
def called (all : List D) (body : List (Goal C D)) : List D :=
  body.flatMap fun
    | .use _ => []
    | .call d => if d ∈ all then [d] else []
    | .anything => all

/-- The definitions that a goal can come to. This is the walk that finds what a term reaches, with
definitions in place of variables and bodies in place of values. -/
def comesTo (p : Program C D X T) (all : List D) (goal : List (Goal C D)) : Finset D :=
  reached (called all) (fun d => if d ∈ all then some (some (p.bodies d).flatten) else none) all.length goal

/-- **The test**: no construct in the goal, and none in the bodies of the definitions that it can come to,
hands out a term itself. -/
def quiet (p : Program C D X T) (escapes : C → Bool) (all : List D) (goal : List (Goal C D)) : Bool :=
  (goal ++ (all.filter (· ∈ p.comesTo all goal)).flatMap fun d => (p.bodies d).flatten).all fun
    | .use c => !escapes c
    | _ => true

private theorem mem_called {all : List D} {body : List (Goal C D)} {d : D} (mem : d ∈ called all body) :
    d ∈ all := by
  obtain ⟨g, _, inside⟩ := List.mem_flatMap.1 mem
  cases g with
  | use c => cases inside
  | call d' =>
    simp only at inside
    split at inside
    · next there => rw [List.mem_singleton.1 inside]; exact there
    · cases inside
  | anything => exact inside

private theorem called_of_calls {all : List D} {body : List (Goal C D)} {g : Goal C D} {d : D}
    (mem : g ∈ body) (can : g.Calls d) (there : d ∈ all) : d ∈ called all body := by
  refine List.mem_flatMap.2 ⟨g, mem, ?_⟩
  cases g with
  | use c => cases can
  | call d' => cases can; simp [there]
  | anything => exact there

/-- **The test is right**: a quiet goal leads to no construct that hands out a term itself. `all` has every
name that has a definition. There can be infinitely many names that have none. -/
theorem quiet_leads {p : Program C D X T} {escapes : C → Bool} {all : List D} {goal : List (Goal C D)}
    (complete : ∀ d, p.bodies d ≠ [] → d ∈ all) (right : ∀ c, escapes c = false → ¬ p.Escapes c)
    (quiet : p.quiet escapes all goal = true) : ∀ c, p.Leads goal (.use c) → ¬ p.Escapes c := by
  have closed : Closed (called all)
      (fun d => if d ∈ all then some (some (p.bodies d).flatten) else none) (· ∈ all) :=
    fun _ _ _ _ _ mem => mem_called mem
  have starts : ∀ d ∈ called all goal, d ∈ all := fun _ => mem_called
  have more := closed_reached closed starts le_rfl
  have found : ∀ g, p.Leads goal g →
      g ∈ goal ∨ ∃ d ∈ p.comesTo all goal, g ∈ (p.bodies d).flatten := by
    intro g leads
    induction leads with
    | here mem => exact .inl mem
    | @through g h d body _ can member occurs ih =>
      have there : d ∈ all := complete d (List.ne_nil_of_mem member)
      refine .inr ⟨d, ?_, List.mem_flatten.2 ⟨body, member, occurs⟩⟩
      rcases ih with first | ⟨d', mem, inside⟩
      · exact vars_subset_reached goal _ d (called_of_calls first can there)
      · have there' : d' ∈ all := reached_subset closed starts _ d' mem
        exact more d' (p.bodies d').flatten (by simp [bindings, there']) mem d
          (called_of_calls inside can there)
  intro c leads
  refine right c ?_
  have every := List.all_eq_true.1 quiet (.use c) ?_
  · simpa using every
  · rcases found _ leads with first | ⟨d, mem, inside⟩
    · exact List.mem_append_left _ first
    · exact List.mem_append_right _ (List.mem_flatMap.2
        ⟨d, List.mem_filter.2 ⟨reached_subset closed starts _ d mem, by simpa using mem⟩, inside⟩)

/-- So a goal that passes the test keeps all its variables in cells for its whole run. -/
theorem quiet_all_in_cells {S : Type w} [DecidableEq X] {store : Versions X T S} {vars : T → List X}
    {p : Program C D X T} {escapes : C → Bool} {all : List D} {goal : List (Goal C D)}
    (complete : ∀ d, p.bodies d ≠ [] → d ∈ all) (right : ∀ c, escapes c = false → ¬ p.Escapes c)
    (quiet : p.quiet escapes all goal = true) {b : Branch X T S} (start : InCells store b)
    {w : Work C D X T S} (run : Relation.ReflTransGen (Move store vars p) ⟨goal, [], b⟩ w) :
    InCells store w.branch :=
  all_in_cells (quiet_leads complete right quiet) start run

end Program

/-! ## What comes back -/

section TakeIn

variable {X : Type u} {T : Type v} [DecidableEq X] {vars : T → List X}

/-- The name under which a variable of a kept term comes back: its own, if it is one of the branch's own
variables, and else a new one. -/
def nameBack (own : X → Bool) (fresh : X → X) (x : X) : X := if own x then x else fresh x

/-- **What a branch does to take in what was kept**, the environment `e`. `own` says which of the variables of
`e` are the branch's own. For each of the others it makes a new variable, `fresh x`, and binds it as `x` was
bound, with the new names in the value. The term that was kept comes back with the same new names. -/
def takeIn (rename : (X → X) → T → T) (own : X → Bool) (fresh : X → X) (e : Env X T) : List (Op X T) :=
  ((e.known.filter (!own ·)).map fresh).map .make ++
    (e.known.filter (!own ·)).filterMap fun x =>
      ((e.value x).map (rename (nameBack own fresh))).map (.bind (fresh x))

private theorem makes (new : List X) : ∀ s : Separate X T,
    let s' := (new.map Op.make).foldl (fun s op => (Separate.step vars s op).1) s
    s'.left = s.left ∧ (∀ x, x ∈ s'.now.known ↔ x ∈ s.now.known ∨ x ∈ new) ∧
      ∀ x, s'.now.value x = if x ∈ new ∧ x ∉ s.now.known then none else s.now.value x := by
  induction new with
  | nil => exact fun s => ⟨rfl, by simp, by simp⟩
  | cons y new ih =>
    intro s
    obtain ⟨left, known, value⟩ := ih (s.step vars (.make y)).1
    by_cases old : y ∈ s.now.known
    · have same : (s.step vars (.make y)).1 = s := by simp [Separate.step, old]
      simp only [List.map_cons, List.foldl_cons, same] at left known value ⊢
      refine ⟨left, fun x => ?_, fun x => ?_⟩
      · rw [known]
        by_cases eq : x = y <;> simp [eq, old]
      · rw [value]
        by_cases eq : x = y <;> simp [eq, old]
    · have step : (s.step vars (.make y)).1 = {s with now := s.now.make y} := by
        simp [Separate.step, old]
      simp only [List.map_cons, List.foldl_cons, step] at left known value ⊢
      refine ⟨left, fun x => ?_, fun x => ?_⟩
      · rw [known]
        simp only [Env.make, List.mem_cons]
        tauto
      · rw [value]
        by_cases eq : x = y
        · subst eq
          simp [Env.make, old]
        · simp [Env.make, eq]

private theorem binds (put : X → X) (value : X → Option T) (l : List X)
    (apart : ∀ x ∈ l, ∀ y ∈ l, put x = put y → x = y) : ∀ s : Separate X T,
    (∀ x ∈ l, put x ∈ s.now.known ∧ ∀ t, value x = some t → ∀ y ∈ vars t, y ∈ s.now.known) →
    let s' := (l.filterMap fun x => (value x).map (Op.bind (put x))).foldl
      (fun s op => (Separate.step vars s op).1) s
    s'.left = s.left ∧ s'.now.known = s.now.known ∧
      (∀ z, (∀ x ∈ l, put x ≠ z) → s'.now.value z = s.now.value z) ∧
      ∀ x ∈ l, s'.now.value (put x) = if (value x).isSome then value x else s.now.value (put x) := by
  induction l with
  | nil => exact fun s _ => ⟨rfl, rfl, fun _ _ => rfl, nofun⟩
  | cons y l ih =>
    intro s fits
    have here := fits y List.mem_cons_self
    have rest := fun x mem => fits x (List.mem_cons_of_mem y mem)
    have apart' := fun x mem z mem' => apart x (List.mem_cons_of_mem y mem) z (List.mem_cons_of_mem y mem')
    have other : ∀ x ∈ l, y ∉ l → put x ≠ put y := fun x mem absent same =>
      absent (apart x (List.mem_cons_of_mem y mem) y List.mem_cons_self same ▸ mem)
    cases bound : value y with
    | none =>
      obtain ⟨left, known, beyond, values⟩ := ih apart' s rest
      simp only [List.filterMap_cons, bound, Option.map_none] at left known beyond values ⊢
      refine ⟨left, known, fun z away => beyond z fun x mem => away x (List.mem_cons_of_mem y mem),
        fun x mem => ?_⟩
      by_cases later : x ∈ l
      · exact values x later
      · obtain rfl : x = y := (List.mem_cons.1 mem).resolve_right later
        rw [beyond _ fun z mem => other z mem later, bound]
        rfl
    | some t =>
      have step : (s.step vars (.bind (put y) t)).1 = {s with now := s.now.bind (put y) t} := by
        simp only [Separate.step]
        rw [ite_eq_left ⟨here.1, here.2 t bound⟩]
      obtain ⟨left, known, beyond, values⟩ := ih apart' (s.step vars (.bind (put y) t)).1
        (by rw [step]; exact rest)
      simp only [List.filterMap_cons, bound, Option.map_some, List.foldl_cons, step]
        at left known beyond values ⊢
      refine ⟨left, known, fun z away => ?_, fun x mem => ?_⟩
      · rw [beyond z fun x mem => away x (List.mem_cons_of_mem y mem)]
        exact Function.update_of_ne (away y List.mem_cons_self).symm _ _
      · by_cases later : x ∈ l
        · rw [values x later]
          cases kind : value x with
          | some u => rfl
          | none =>
            have : put x ≠ put y := fun same => by
              rw [apart x mem y List.mem_cons_self same, bound] at kind
              cases kind
            simpa [Env.bind] using Function.update_of_ne this (some t) s.now.value
        · obtain rfl : x = y := (List.mem_cons.1 mem).resolve_right later
          rw [beyond _ fun z mem => other z mem later, bound]
          simp [Env.bind]

/-- **Taking in.** `e` is what was kept, the variables for which `own` holds are the branch's own, and the names
`fresh x` of the others are new and different. Afterwards the branch has its own variables, with the
values that they had, and for every other variable of `e` a new one, with the value that was kept, and
nothing else. In these values and in the kept term the new names stand for the old ones. -/
theorem takeIn_spec (s : Separate X T) {e : Env X T} (closed : e.Closed vars)
    {rename : (X → X) → T → T} (names : ∀ ρ t, vars (rename ρ t) = (vars t).map ρ) {own : X → Bool}
    {fresh : X → X} (has : ∀ x ∈ e.known, own x = true → x ∈ s.now.known)
    (new : ∀ x ∈ e.known, own x = false → fresh x ∉ s.now.known)
    (apart : ∀ x ∈ e.known, ∀ y ∈ e.known, own x = false → own y = false → fresh x = fresh y → x = y) :
    let s' := (takeIn rename own fresh e).foldl (fun s op => (Separate.step vars s op).1) s
    s'.left = s.left ∧
      (∀ z, z ∈ s'.now.known ↔ z ∈ s.now.known ∨ ∃ x ∈ e.known, own x = false ∧ fresh x = z) ∧
      (∀ x ∈ s.now.known, s'.look x = s.look x) ∧
      ∀ x ∈ e.known, own x = false →
        s'.look (fresh x) = some ((e.value x).map (rename (nameBack own fresh))) := by
  set others := e.known.filter (!own ·) with hothers
  have mem_others : ∀ x, x ∈ others ↔ x ∈ e.known ∧ own x = false := by simp [hothers]
  obtain ⟨left, known, value⟩ := makes (vars := vars) (others.map fresh) s
  set mid := ((others.map fresh).map Op.make).foldl (fun s op => (Separate.step vars s op).1) s
  have there : ∀ x ∈ others, fresh x ∈ mid.now.known := fun x mem =>
    (known _).2 (.inr (List.mem_map_of_mem mem))
  have fits : ∀ x ∈ others, fresh x ∈ mid.now.known ∧ ∀ t,
      (e.value x).map (rename (nameBack own fresh)) = some t → ∀ y ∈ vars t, y ∈ mid.now.known := by
    intro x mem
    refine ⟨there x mem, fun t bound y occurs => ?_⟩
    obtain ⟨u, old, rfl⟩ := Option.map_eq_some_iff.1 bound
    rw [names] at occurs
    obtain ⟨z, inside, rfl⟩ := List.mem_map.1 occurs
    have kept := closed x ((mem_others x).1 mem).1 u old z inside
    unfold nameBack
    cases kind : own z with
    | true => exact (known z).2 (.inl (has z kept kind))
    | false => exact there z ((mem_others z).2 ⟨kept, kind⟩)
  obtain ⟨left', known', beyond, values⟩ := binds (vars := vars) fresh
    (fun x => (e.value x).map (rename (nameBack own fresh))) others
    (fun x mem y mem' => apart x ((mem_others x).1 mem).1 y ((mem_others y).1 mem').1 ((mem_others x).1 mem).2
      ((mem_others y).1 mem').2) mid fits
  intro s'
  have same : s' = (others.filterMap fun x =>
      ((e.value x).map (rename (nameBack own fresh))).map (Op.bind (fresh x))).foldl
        (fun s op => (Separate.step vars s op).1) mid := by
    simp only [s', takeIn, List.foldl_append]
    rfl
  rw [← same] at left' known' beyond values
  clear_value s'
  have all : ∀ z, z ∈ s'.now.known ↔ z ∈ s.now.known ∨ ∃ x ∈ e.known, own x = false ∧ fresh x = z := by
    intro z
    rw [known', known, List.mem_map]
    simp only [mem_others, and_assoc]
  refine ⟨left'.trans left, all, fun x old => ?_, fun x kept notOwn => ?_⟩
  · have away : ∀ z ∈ others, fresh z ≠ x := fun z inside same =>
      new z ((mem_others z).1 inside).1 ((mem_others z).1 inside).2 (same ▸ old)
    simp only [Separate.look, Env.look, (all x).2 (.inl old), old, ite_true, beyond x away, value,
      not_true_eq_false, and_false, ite_false]
  · have mem := (mem_others x).2 ⟨kept, notOwn⟩
    have inside : fresh x ∈ s'.now.known := by rw [known']; exact there x mem
    have free : mid.now.value (fresh x) = none := by
      rw [value, ite_eq_left ⟨List.mem_map_of_mem mem, new x kept notOwn⟩]
    simp only [Separate.look, Env.look, inside, ite_true, values x mem, free]
    cases (e.value x).map (rename (nameBack own fresh)) <;> rfl

/-- **What a construct keeps of a term that comes back later.** -/
inductive Kept where
  /-- A link to the term. Whatever its variables were bound to when it was kept, those that the branch still
  has when it comes back are the branch's own: `nb_linkval/2`, `nb_linkarg/3`. -/
  | linked
  /-- The term with its values. A variable that was bound when it was kept stands for its value. One that was
  free, and that the branch still has, is the branch's own: `collapse` and states in HE, `capture` in
  Relay and TMeTTa. -/
  | withValues
  /-- A copy, with variables of its own: `findall/3`, `nb_setval/2`, atoms in a space. -/
  | copied
  deriving DecidableEq

/-- Which variables of what was kept are the branch's own. `known` are the variables that the branch has when
the term comes back, and `e` is the environment that was kept with it. -/
def Kept.own (kept : Kept) (known : List X) (e : Env X T) (x : X) : Bool :=
  match kept with
  | .linked => decide (x ∈ known)
  | .withValues => decide (x ∈ known) && (e.value x).isNone
  | .copied => false

theorem Kept.own_known {kept : Kept} {known : List X} {e : Env X T} {x : X}
    (own : kept.own known e x = true) : x ∈ known := by
  cases kept with
  | linked => exact of_decide_eq_true own
  | withValues => exact of_decide_eq_true (Bool.and_eq_true_iff.1 own).1
  | copied => cases own

/-- **A term that went out and comes back.** After any run, branch `i` takes back what somebody else, `j`, has
now: a kept term, or the answer of a branch that has gone on by itself. The names for the new variables are
free in branch `i`, and different. Then the machine reads for each variable of branch `i` what it read
before. And for each other variable of `j` it reads, under the new name, the value that `j` has. -/
theorem taken_back {S : Type w} (store : Versions X T S) (vars : T → List X) (ops : List (ℕ × Op X T))
    {i j : ℕ} {s e : Separate X T} (here : (run (Separate.step vars) [{}] ops)[i]? = some s)
    (there : (run (Separate.step vars) [{}] ops)[j]? = some e) (kept : Kept)
    {rename : (X → X) → T → T} (names : ∀ ρ t, vars (rename ρ t) = (vars t).map ρ) {fresh : X → X}
    (new : ∀ x ∈ e.now.known, kept.own s.now.known e.now x = false → fresh x ∉ s.now.known)
    (apart : ∀ x ∈ e.now.known, ∀ y ∈ e.now.known, kept.own s.now.known e.now x = false →
      kept.own s.now.known e.now y = false → fresh x = fresh y → x = y) :
    let own := kept.own s.now.known e.now
    let after := run (Branch.step store vars) (begin store)
      (ops ++ (takeIn rename own fresh e.now).map fun op => (i, op))
    (∀ x ∈ s.now.known, ask (Branch.look store) after i x = s.look x) ∧
      ∀ x ∈ e.now.known, own x = false →
        ask (Branch.look store) after i (fresh x) = some ((e.now.value x).map (rename (nameBack own fresh))) := by
  have closed : e.now.Closed vars := by
    have all := run_represents store vars ops
    obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.1 there
    have := (List.forall₂_iff_get.1 all).2 j (all.length_eq ▸ lt) lt
    rw [List.get_eq_getElem, List.get_eq_getElem, get] at this
    exact this.closed.1
  obtain ⟨_, _, old, others⟩ := takeIn_spec s closed names
    (fun x _ own => Kept.own_known own) new apart
  intro own after
  have reads : ∀ x, ask (Branch.look store) after i x =
      ((takeIn rename own fresh e.now).foldl (fun s op => (Separate.step vars s op).1) s).look x := by
    intro x
    rw [every_branch_reads_its_own, run_append, ask, run_one _ here]
    rfl
  exact ⟨fun x mem => (reads x).trans (old x mem), fun x mem notOwn => (reads _).trans (others x mem notOwn)⟩

end TakeIn

/-! ## Instances -/

/-- Kinds of constructs that languages have, by what happens to a term. -/
inductive Construct where
  /-- Unify, compare, build a term or take it apart. -/
  | unify
  /-- Choose one of several and leave the others for later: clauses, `member/2`, answers that are taken one
  after the other. -/
  | choose
  /-- Commit to what was found: `!/0`, `once/1`. -/
  | commit
  /-- Put a term into a place that is undone when somebody goes back: `b_setval/2`, `setarg/3`, an attribute
  of a variable, a goal that waits for one. -/
  | assign
  /-- Store a copy: `assertz/1`, `findall/3`, `nb_setval/2`, a message, an atom in a space. -/
  | store
  /-- Put the term itself where going back does not undo it: a linked global variable, a state that
  outlives its alternative, collected answers that keep the variables of their caller. -/
  | keep
  /-- Go on with all answers in hand, each with bindings of its own. -/
  | allAnswers
  deriving DecidableEq

/-- What happens to the term. -/
def Construct.way : Construct → Way
  | .store => .copied
  | .keep | .allAnswers => .itself
  | _ => .stays

/-- A construct may do whatever stays in the branch, any number of times, and hand out terms in its own
way. -/
def Construct.does {X : Type u} {T : Type v} (c : Construct) (op : Op X T) : Prop :=
  op.way = .stays ∨ op.way = c.way

/-- Does the construct hand out terms themselves? -/
def Construct.escapes (c : Construct) : Bool := decide (c.way = .itself)

section

variable {D : Type*} {X : Type u} {T : Type v}

theorem Construct.escapes_right (bodies : D → List (List (Goal Construct D))) (c : Construct)
    (no : c.escapes = false) : ¬ (⟨bodies, Construct.does⟩ : Program Construct D X T).Escapes c := by
  rintro ⟨op, does, escapes⟩
  have itself := (Op.way_itself op).2 escapes
  have other : c.way ≠ .itself := by simpa [Construct.escapes] using no
  rcases does with stays | same
  · rw [itself] at stays
    cases stays
  · exact other (same.symm.trans itself)

end

section
open Controls

/-- The first answer of `pick`, with variable 0. -/
private abbrev left : Tiny := .pair (.num 1) (.var 0)

/-- The definitions of the examples. -/
inductive Name where
  | main
  | pick
  deriving DecidableEq

/-- `main :- b_setval(k, X), X = 1, b_getval(k, Y), write(Y).` -/
def globalVariable : Program Construct Name ℕ Tiny :=
  ⟨fun
    | .main => [[.use .assign, .use .unify, .use .assign, .use .unify]]
    | .pick => [], Construct.does⟩

/-- `(= (pick $x) (superpose ((left $x) (right $x))))` and
`(let $p (pick $v) (case $p (((left 1) $v) ((right 2) $v))))`. The answers of `pick` are taken in the
given way. -/
def pickProgram (answers : Construct) : Program Construct Name ℕ Tiny :=
  ⟨fun
    | .main => [[.call .pick, .use .unify]]
    | .pick => [[.use answers]], Construct.does⟩

/-- **A global variable that is undone keeps the program quiet**: all its variables stay in cells. -/
theorem globalVariable_quiet :
    globalVariable.quiet Construct.escapes [.main, .pick] [.call .main] = true := by decide

/-- So no run of it ever moves a variable. -/
theorem globalVariable_in_cells {w : Work Construct Name ℕ Tiny (List (ℕ × Option Tiny))}
    (run : Relation.ReflTransGen (Move Versions.lists Tiny.vars globalVariable)
      ⟨[.call .main], [], {shared := []}⟩ w) : InCells Versions.lists w.branch :=
  Program.quiet_all_in_cells (fun d _ => by cases d <;> decide) (Construct.escapes_right _)
    globalVariable_quiet (begin_in_cells _ (List.mem_singleton_self _)) run

/-- And there are runs that do something: in this one the variable `X` (0) is in the global variable (9) and is
bound to 1, and an alternative is left. -/
theorem globalVariable_runs :
    ∃ w, Relation.ReflTransGen (Move Versions.lists Tiny.vars globalVariable)
        ⟨[.call .main], [], {shared := []}⟩ w ∧
      w.branch.look Versions.lists 9 = some (some (.var 0)) ∧
      w.branch.look Versions.lists 0 = some (some (.num 1)) ∧ w.branch.left.length = 1 := by
  refine ⟨_, .tail (.tail (.tail (.tail (.tail (.tail
    (.single (.call (others := []) (Goal.calls_self _) (List.mem_singleton_self _) nofun))
    (.work (op := .make 9) (.inl rfl) nofun)) (.work (op := .make 0) (.inl rfl) nofun))
    (.work (op := .leave) (.inl rfl) nofun)) (.work (op := .bind 9 (.var 0)) (.inl rfl) nofun)) .done)
    (.work (op := .bind 0 (.num 1)) (.inl rfl) nofun), ?_⟩
  decide

/-- **Two answers that share a variable, one after the other: quiet.** -/
theorem pick_one_after_the_other :
    (pickProgram .choose).quiet Construct.escapes [.main, .pick] [.call .main] = true := by decide

/-- **The same two answers, both in hand at once: not quiet**, and it has a run in which a variable
moves. -/
theorem pick_all_in_hand :
    (pickProgram .allAnswers).quiet Construct.escapes [.main, .pick] [.call .main] = false ∧
      ∃ w, Relation.ReflTransGen (Move Versions.lists Tiny.vars (pickProgram .allAnswers))
        ⟨[.call .main], [], {shared := []}⟩ w ∧ ¬ InCells Versions.lists w.branch := by
  refine ⟨by decide, _, .tail (.tail (.tail
    (.single (.call (others := []) (Goal.calls_self _) (List.mem_singleton_self _) nofun))
    (.call (others := []) (Goal.calls_self _) (List.mem_singleton_self _) nofun))
    (.work (op := .make 0) (.inl rfl) nofun)) (.work (op := .escape left) (.inr rfl) nofun),
    fun cells => cells.cells 0 (by decide)⟩

/-- `main` calls something that is known only when it runs, and there is a definition `pick`. -/
def unknownCall (answers : Construct) : Program Construct Name ℕ Tiny :=
  ⟨fun
    | .main => [[.anything]]
    | .pick => [[.use answers]], Construct.does⟩

/-- **A call of something unknown can come to every definition.** So it is quiet only if all definitions
are. -/
theorem unknown_call :
    (unknownCall .choose).quiet Construct.escapes [.main, .pick] [.call .main] = true ∧
      (unknownCall .allAnswers).quiet Construct.escapes [.main, .pick] [.call .main] = false := by
  decide

/-- Definitions with numbers for names: 0 calls 1, and 7, which has no definition. -/
def undefinedCall : Program Construct ℕ ℕ Tiny :=
  ⟨fun
    | 0 => [[.call 1, .call 7]]
    | 1 => [[.use .choose]]
    | _ => [], Construct.does⟩

/-- **The names may be infinitely many**: the test looks at those that have a definition. -/
theorem undefined_call {w : Work Construct ℕ ℕ Tiny (List (ℕ × Option Tiny))}
    (run : Relation.ReflTransGen (Move Versions.lists Tiny.vars undefinedCall)
      ⟨[.call 0], [], {shared := []}⟩ w) : InCells Versions.lists w.branch :=
  Program.quiet_all_in_cells (all := [0, 1])
    (fun d some => by
      match d, some with
      | 0, _ => decide
      | 1, _ => decide
      | d + 2, some => exact absurd rfl some)
    (Construct.escapes_right _) (by decide) (begin_in_cells _ (List.mem_singleton_self _)) run

/-- The global variable is 9 and has the value 8. One alternative is left. The branch puts `X`, which is
variable 0, into the global variable and binds `X` to 1. -/
def assigned : Ops :=
  [(0, .make 9), (0, .bind 9 (.num 8)), (0, .make 0), (0, .leave), (0, .bind 9 (.var 0)),
    (0, .bind 0 (.num 1))]

/-- **A place that is undone is part of the environment of the branch.** What is read there is the term
itself, so its variable has the value that it got afterwards. Going back gives the old value of the
place. There is one branch, and nothing has moved. -/
theorem assigned_place :
    get assigned 0 9 = some (some (.var 0)) ∧ get assigned 0 0 = some (some (.num 1)) ∧
      get (assigned ++ [(0, .back)]) 0 9 = some (some (.num 8)) ∧
      get (assigned ++ [(0, .back)]) 0 0 = some none ∧
      (machine assigned).map (fun b => b.known.map fun x => (b.cells.store x).gone) = [[false, false]] := by
  decide

/-- A term with three variables, which is kept. -/
def keptTerm : Tiny := .pair (.var 0) (.pair (.var 1) (.var 2))

/-- Variables 0 and 2 are older than the alternative, variable 1 is younger. Variable 0 is bound to 7 and
variable 1 to 4, and variable 2 is free. The term with all three is kept, and the branch goes back. -/
def kept : Ops :=
  [(0, .make 0), (0, .make 2), (0, .leave), (0, .make 1), (0, .bind 1 (.num 4)), (0, .bind 0 (.num 7)),
    (0, .escape keptTerm), (0, .back)]

/-- **A term that is kept beyond going back has to go out.** Whoever keeps it finds all three variables. The
branch has only the older two, and they are free. So a term that lay in the cells alone would have lost a
variable and a value. -/
theorem kept_in_cells :
    get kept 1 0 = some (some (.num 7)) ∧ get kept 1 1 = some (some (.num 4)) ∧ get kept 1 2 = some none ∧
      get kept 0 0 = some none ∧ get kept 0 1 = none := by
  decide

/-- The kept term comes back to the branch. New variables get the names 10, 11 and 12. Then the branch binds
its variable 2 to 8. This is what the term reads. -/
def comesBack (how : Kept) : Option Tiny := do
  let known := (← (separate kept)[0]?).now.known
  let e := (← (separate kept)[1]?).now
  let own := how.own known e
  let ops := kept ++ ((takeIn Tiny.rename own (· + 10) e).map fun op => (0, op)) ++ [(0, .bind 2 (.num 8))]
  return Tiny.read (get ops 0) 3 (keptTerm.rename (nameBack own (· + 10)))

/-- **Three ways back.** The younger variable has the value that was kept in all three.
* Linked, both older variables are the branch's own: variable 0 is free again, and variable 2 is 8. So
  `X = 1, nb_linkval(k, T), fail` with an older `X` in `T` leaves a term in which `X` is free.
* With its values, variable 0 stands for the 7 that it had. Variable 2 was free, so it is the branch's own.
  So `(let $l (collapse (let $v 1 (l $v))) (pair $v $l))` gives `(pair $v ((l 1)))` in HE. If the term
  were linked, this answer would have lost its value.
* Copied, no variable is the branch's own, so nothing that the branch does reaches the term. -/
theorem three_ways_back :
    comesBack .linked = some (.pair (.var 0) (.pair (.num 4) (.num 8))) ∧
      comesBack .withValues = some (.pair (.num 7) (.pair (.num 4) (.num 8))) ∧
      comesBack .copied = some (.pair (.num 7) (.pair (.num 4) (.var 12))) := by
  decide

/-- Variable 1 is made after the alternative was left, and it is kept while it is free. The branch goes back
and gives its name to another variable, which it binds to 5. -/
def nameGivenAway : Ops :=
  [(0, .make 0), (0, .leave), (0, .make 1), (0, .escape (.var 1)), (0, .back), (0, .make 1),
    (0, .bind 1 (.num 5))]

/-- **A name may not be given to another variable while a term with the old one can come back.** The kept term is
a variable that is free, and whoever kept it reads it so. If the branch takes it back, it takes it for its
own variable of that name, and the term reads 5. -/
theorem name_given_away :
    get nameGivenAway 1 1 = some none ∧
      ((separate nameGivenAway)[0]?.bind fun s => (separate nameGivenAway)[1]?.map fun e =>
        let own := Kept.withValues.own s.now.known e.now
        (own 1, Tiny.read (get nameGivenAway 0) 2 ((Tiny.var 1).rename (nameBack own (· + 10))))) =
          some (true, .num 5) := by
  decide

/-- Variable 0 has moved before, and variable 1 is in a cell. -/
def handedBefore : Ops := [(0, .make 0), (0, .make 1), (0, .bind 1 (.num 5)), (0, .escape (.var 0))]

/-- **A goal must start with its variables in cells.** Unification hands out nothing, but if it binds a
variable that has moved, the variables of the value move too. -/
theorem moved_before :
    (machine handedBefore)[0]?.map (fun b => (b.cells.store 1).gone) = some false ∧
      (machine (handedBefore ++ [(0, .bind 0 (.var 1))]))[0]?.map (fun b => (b.cells.store 1).gone) =
        some true := by
  decide

end

end Mettapedia.Machines.VariableCells
