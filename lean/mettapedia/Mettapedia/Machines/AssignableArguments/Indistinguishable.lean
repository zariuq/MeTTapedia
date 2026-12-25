module

public import Mettapedia.Machines.AssignableArguments.JointMove
public import Mathlib.Data.Nat.Count

/-!
# What programs can tell apart

Take two states as they are between two programs: no register is in use and no alternative is open.
When does every program behave alike in both?

* **The variables that count** (`Counts`) are those that can be read and are free, and those that are
  arguments of a term that can be read. They are the ones that some program finds free or writes
  (`counts_iff`).
* **Exactly when these match, no program tells the states apart** (`indistinguishable_iff`), of all
  programs in which following variables ends. A matching (`Matching`) is one-to-one, it keeps the
  order, and under it the kept values and the contents correspond, as far as one can follow them. A
  bound variable that does not count is skipped: its value may stand in its stead, and two of them
  may become one. A constant may have locations or not.
* **The order says which variables correspond** (`Matching.moved_iff`): the third that counts in one
  state goes with the third in the other. So there is one candidate for a matching (`movesInOrder`),
  and the theorems name it. What is left is to compare the kept values and the contents under these
  pairs, as one compares cyclic terms, for they may lead back to themselves. `ComparedStates` does it.
* **Tests are enough to find a difference** (`untold_iff`): a program reads, compares and makes
  arguments free. It need not save anything or store anything for good.
* The same holds of two machines whose rule goes by the functor alone, with layers, with a log, or
  deciding at the retry (`layered_indistinguishable_iff`, `machine_indistinguishable_iff`,
  `late_indistinguishable_iff`). Under a rule that lets a term pass when no variable stands in it, a
  program can tell a bound variable from its value.

So a joint move is the most that can be done with the variables that count: they keep their order,
none may be lost, no two may become one, and no new one may come. Only the numbers are free.

The proof lets a program make two of these variables free and then read a third place. What it finds
there is the first of the two on the way, or what was there before. In this way it sees all the
variables that count on every way, one after the other.

For languages with references a statement of this kind is called full abstraction. The matching has
the part that the relations between locations have there (Meyer and Sieber, *Towards fully abstract
semantics for local variables*, POPL 1988, 191-203; Pitts and Stark, *Observable properties of
higher order functions that dynamically create local names*, MFCS 1993, LNCS 711, 122-141). These
languages have no order of the locations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F : Type u}

/-! ## States between two programs -/

/-- **A state between two programs.** No register is in use and no alternative is open. Whatever can
be read is allocated, and following it ends. -/
structure State.Idle (c : State F) : Prop where
  regs : c.regs = []
  live : c.live = []
  allocated : ∀ v, Reads c (.var v) → v < c.next
  ends : Ends c

/-- **The variables that count**: those that can be read and are free, and those that are arguments
of a term that can be read. -/
def Counts (c : State F) (v : ℕ) : Prop :=
  Reads c (.var v) ∧ c.heap.store v = none ∨ Assigns c v

/-- Some variables are made free. -/
def Freed (σ τ : ℕ → Option (Ref F)) : Prop := ∀ v, τ v = none ∨ τ v = σ v

/-- The store with `v` and `w` free. -/
def State.freeing (c : State F) (v w : ℕ) : ℕ → Option (Ref F) :=
  Function.update (Function.update c.heap.store v none) w none

section Idle

variable {c : State F} {r s t : Ref F} {v w : ℕ} {l : List ℕ} {σ τ : ℕ → Option (Ref F)}

theorem Counts.reads (counts : Counts c v) : Reads c (.var v) := counts.elim And.left Assigns.reads

theorem Freed.refl (σ : ℕ → Option (Ref F)) : Freed σ σ := fun _ => .inr rfl

theorem Freed.leads (freed : Freed σ τ) (path : Leads σ r l t) :
    ∃ l' t', Leads τ r l' t' ∧ l'.length ≤ l.length := by
  induction path with
  | @free v free => exact ⟨[], _, .free ((freed v).elim id (·.trans free)), Nat.le_refl _⟩
  | shared => exact ⟨[], _, .shared, Nat.le_refl _⟩
  | located => exact ⟨[], _, .located, Nat.le_refl _⟩
  | @bound v _ _ l bound _ ih =>
    rcases freed v with free | same
    · exact ⟨[], _, .free free, Nat.zero_le _⟩
    · obtain ⟨l', t', path, le⟩ := ih
      exact ⟨v :: l', t', .bound (same.trans bound) path, Nat.succ_le_succ le⟩

theorem State.freeing_left (c : State F) (v w : ℕ) : c.freeing v w v = none := by
  by_cases same : v = w
  · rw [State.freeing, same, Function.update_self]
  · rw [State.freeing, Function.update_of_ne same, Function.update_self]

theorem State.freeing_right (c : State F) (v w : ℕ) : c.freeing v w w = none :=
  Function.update_self ..

theorem State.freeing_of_ne (c : State F) {u : ℕ} (ne : u ≠ v) (ne' : u ≠ w) :
    c.freeing v w u = c.heap.store u := by
  rw [State.freeing, Function.update_of_ne ne', Function.update_of_ne ne]

theorem State.Idle.sound (idle : c.Idle) : Sound c := by
  have only : readers c = [(c, c.heap.log.length)] := by rw [readers, idle.live]; rfl
  refine ⟨fun a mem v read => ?_, fun e live => ?_, only ▸ List.pairwise_singleton _ _⟩
  · rw [only] at mem
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨idle.allocated v read, idle.ends _ read⟩
  · rw [idle.live] at live
    cases live

theorem State.Idle.length_le (idle : c.Idle) (read : Reads c r) (path : Leads c.heap.store r l t) :
    l.length ≤ c.next :=
  path.length_le fun v mem => idle.allocated v (read.trans (path.reaches_mem mem))

theorem State.Idle.deref_eq (idle : c.Idle) (read : Reads c r) (path : Leads c.heap.store r l t) :
    c.deref r = t :=
  path.chase_eq (idle.length_le read path)

/-- What is read after some variables were made free is a free variable or a term. -/
theorem State.Idle.ended (idle : c.Idle) (freed : Freed c.heap.store τ) (read : Reads c r) :
    Leads τ (chase τ c.next r) [] (chase τ c.next r) := by
  obtain ⟨l, t, path⟩ := idle.ends r read
  obtain ⟨l', t', path', le⟩ := freed.leads path
  rw [path'.chase_eq (Nat.le_trans le (idle.length_le read path))]
  exact path'.ends

theorem State.Idle.free_of_deref (idle : c.Idle) (read : Reads c r) (at_r : c.deref r = .var v) :
    c.heap.store v = none := by
  have ended : Leads c.heap.store (c.deref r) [] (c.deref r) := idle.ended (.refl _) read
  rw [at_r] at ended
  exact ended.free_end

/-- Where some variables are free, the way goes as far as the first of them. -/
theorem State.Idle.chase_passes (idle : c.Idle) (read : Reads c r)
    (way : Passes c.heap.store r l s) (same : ∀ u ∈ l, τ u = c.heap.store u)
    (ended : Leads τ s [] s) : chase τ c.next r = s := by
  obtain ⟨_, _, path⟩ := idle.ends r read
  obtain ⟨rest, rfl, _⟩ := way.split path
  have le := idle.length_le read path
  refine ((way.congr same).leads ended).chase_eq ?_
  rw [List.length_append] at le ⊢
  exact Nat.le_trans (Nat.add_le_add_left (Nat.zero_le _) _) le

theorem State.Idle.chase_freeing (idle : c.Idle) (read : Reads c r)
    (way : Passes c.heap.store r l s) (apart : ∀ u ∈ l, u ≠ v ∧ u ≠ w)
    (ended : Leads (c.freeing v w) s [] s) : chase (c.freeing v w) c.next r = s :=
  idle.chase_passes read way (fun u mem => c.freeing_of_ne (apart u mem).1 (apart u mem).2) ended

/-- **The first stop on the way**: the first variable that counts, or the term at the end when there
is none. -/
theorem State.Idle.first_stop (idle : c.Idle) (read : Reads c r) :
    ∃ l s, Passes c.heap.store r l s ∧ (∀ v ∈ l, ¬ Counts c v) ∧
      ((∃ v, s = .var v ∧ Counts c v) ∨ Leads c.heap.store s [] s ∧ ∀ v, s ≠ .var v) := by
  obtain ⟨l, t, path⟩ := idle.ends r read
  induction path with
  | @free v free => exact ⟨[], _, .here, nofun, .inl ⟨v, rfl, .inl ⟨read, free⟩⟩⟩
  | shared => exact ⟨[], _, .here, nofun, .inr ⟨.shared, nofun⟩⟩
  | located => exact ⟨[], _, .here, nofun, .inr ⟨.located, nofun⟩⟩
  | @bound v _ _ _ bound _ ih =>
    by_cases counts : Counts c v
    · exact ⟨[], _, .here, nofun, .inl ⟨v, rfl, counts⟩⟩
    · obtain ⟨l, s, first, static, stop⟩ := ih (read.trans (.bound bound .here))
      exact ⟨v :: l, s, .bound bound first, List.forall_mem_cons.2 ⟨counts, static⟩, stop⟩

end Idle

/-! ## Tests -/

/-- **What a test does**: it reads something, compares two things, or makes an argument free. It
saves nothing, and it stores nothing for good. -/
inductive Op.Tests : Op F → Prop
  | get (k : ℕ) : Op.Tests (.get k)
  | arg (x i : ℕ) : Op.Tests (.arg x i)
  | look (x : ℕ) : Op.Tests (.look x)
  | same (x y : ℕ) : Op.Tests (.same x y)
  | older (x y : ℕ) : Op.Tests (.older x y)
  | free (x i : ℕ) : Op.Tests (.assign true x i none)

theorem Op.Tests.stores {op : Op F} (test : op.Tests) : op.stores = none := by cases test <;> rfl

theorem Op.Tests.settled {ops : List (Op F)} (tests : ∀ op ∈ ops, op.Tests) (c : State F) :
    StoresSettled c ops := storesSettled_of_none (fun op mem => (tests op mem).stores) c

/-- No program of tests tells the two states apart. -/
def Untold (c c' : State F) : Prop :=
  ∀ ops : List (Op F), (∀ op ∈ ops, op.Tests) → outs c ops = outs c' ops

/-- Argument `i` of a term, as a reference. -/
def Ref.argument : Ref F → ℕ → Option (Ref F)
  | .var _, _ => none
  | .shared _ args, i => args[i]?
  | .located _ cells, i => (cells[i]?).map .var

section Tests

variable {d d' : State F} {r r' s s' t t' : Ref F} {x y i v w : ℕ} {op : Op F}

theorem Untold.symm (untold : Untold d d') : Untold d' d := fun ops tests =>
  (untold ops tests).symm

theorem Untold.after_step (untold : Untold d d') (test : op.Tests) :
    (step d op).2 = (step d' op).2 ∧ Untold (step d op).1 (step d' op).1 :=
  ⟨(List.cons.inj (untold [op] fun _ mem => List.mem_singleton.1 mem ▸ test)).1, fun ops tests =>
    (List.cons.inj (untold (op :: ops) (List.forall_mem_cons.2 ⟨test, tests⟩))).2⟩

theorem Ref.ended_of_argument (at_i : t.argument i = some r) (σ : ℕ → Option (Ref F)) :
    Leads σ t [] t := by
  cases t with
  | var => cases at_i
  | shared => exact .shared
  | located => exact .located

theorem Ref.reaches_argument (at_i : t.argument i = some r) (σ : ℕ → Option (Ref F)) :
    Reaches σ t r := by
  cases t with
  | var => cases at_i
  | shared => exact .part (List.mem_of_getElem? at_i) .here
  | located =>
    obtain ⟨w, at_w, rfl⟩ := Option.map_eq_some_iff.1 at_i
    exact .cell (List.mem_of_getElem? at_w) .here

theorem eq_var_of_shown (free : shown r = .free) : ∃ v, r = .var v := by
  cases r with
  | var v => exact ⟨v, rfl⟩
  | shared | located => cases free

/-- Two terms with the same number of arguments have them at the same places. -/
theorem argument_partner (same : shown t = shown t') (at_i : t.argument i = some r) :
    ∃ r', t'.argument i = some r' := by
  obtain ⟨f, n, eq, lt⟩ : ∃ f n, shown t = .term f n ∧ i < n := by
    cases t with
    | var => cases at_i
    | shared f args => exact ⟨f, _, rfl, (List.getElem?_eq_some_iff.1 at_i).1⟩
    | located f cells =>
      obtain ⟨w, at_w, _⟩ := Option.map_eq_some_iff.1 at_i
      exact ⟨f, _, rfl, (List.getElem?_eq_some_iff.1 at_w).1⟩
  rw [eq] at same
  cases t' with
  | var => cases same
  | shared =>
    obtain ⟨rfl, rfl⟩ := Out.term.inj same
    exact ⟨_, List.getElem?_eq_getElem lt⟩
  | located =>
    obtain ⟨rfl, rfl⟩ := Out.term.inj same
    exact ⟨_, congrArg (Option.map Ref.var) (List.getElem?_eq_getElem lt)⟩

theorem Ref.same_vars_iff : (Ref.var v : Ref F).same (.var w) = .ok ↔ v = w :=
  Ref.same_var_iff.trans ⟨fun eq => (Ref.var.inj eq).symm, fun eq => congrArg Ref.var eq.symm⟩

theorem Ref.older_vars_iff : (Ref.var v : Ref F).older (.var w) = .ok ↔ v < w := by
  simp only [Ref.older]
  split
  · next lt => exact iff_of_true rfl lt
  · next not_lt => exact iff_of_false nofun not_lt

/-- Only a constant with locations is like a term without them. -/
theorem empty_of_unnamed {f : F} {cells : List ℕ}
    (unnamed : (Ref.located f cells).same (.located f cells) = .unnamed) : cells = [] := by
  by_contra some
  simp [Ref.same, some] at unnamed

/-- A register that holds a free variable or a term has it as its value. -/
theorem value_of_ended (at_x : d.regs[x]? = some r) (ended : Leads d.heap.store r [] r) :
    d.value x = some r := by
  rw [State.value, at_x]
  exact congrArg some (ended.chase_eq (Nat.zero_le _))

theorem step_arg_of_argument (at_x : d.regs[x]? = some t) (at_i : t.argument i = some r) :
    step d (.arg x i) = (d.push (d.deref r), .ok) := by
  have value := value_of_ended at_x (Ref.ended_of_argument at_i _)
  cases t with
  | var => cases at_i
  | shared f args =>
    have at_i : args[i]? = some r := at_i
    simp only [step, value, at_i]
  | located f cells =>
    obtain ⟨w, at_w, rfl⟩ := Option.map_eq_some_iff.1 at_i
    simp only [step, value, at_w]

end Tests

/-! ## What a program of tests has in hand -/

/-- Some register holds `r` in the one state and `r'` in the other. -/
def Held (d d' : State F) (r r' : Ref F) : Prop :=
  ∃ x : ℕ, d.regs[x]? = some r ∧ d'.regs[x]? = some r'

/-- The same registers as before, and perhaps more. -/
def More (d d' e e' : State F) : Prop := d.regs <+: e.regs ∧ d'.regs <+: e'.regs

/-- `d` and `d'` come from `c` and `c'` by the same tests. They have the stores `τ` and `τ'`, in which
some variables were made free, and other registers. Nothing else has changed. -/
structure Stage (c c' : State F) (τ τ' : ℕ → Option (Ref F)) (d d' : State F) : Prop where
  untold : Untold d d'
  store : d.heap.store = τ
  store' : d'.heap.store = τ'
  next : d.next = c.next
  next' : d'.next = c'.next
  kept : d.kept = c.kept
  kept' : d'.kept = c'.kept
  len : d.regs.length = d'.regs.length
  freed : Freed c.heap.store τ
  freed' : Freed c'.heap.store τ'

/-- A program can read the two references from here on, whatever it makes free before: they are the
same kept value, or the argument with the same number of the terms in one register. -/
def Ready (c c' d d' : State F) (r r' : Ref F) : Prop :=
  (∃ k, c.kept k = some r ∧ c'.kept k = some r') ∨
    ∃ t t' i, Held d d' t t' ∧ t.argument i = some r ∧ t'.argument i = some r'

/-- A program can make the two variables free from here on and read them, whatever it makes free
before: they are free already, or they are the argument with the same number of the terms in one
register. -/
def Handle (c c' d d' : State F) (v p : ℕ) : Prop :=
  Held d d' (.var v) (.var p) ∧ c.heap.store v = none ∧ c'.heap.store p = none ∨
    ∃ (f f' : F) (cells cells' : List ℕ) (i : ℕ),
      Held d d' (.located f cells) (.located f' cells') ∧
        cells[i]? = some v ∧ cells'[i]? = some p

section Stage

variable {c c' d d' e e' g g' : State F} {τ τ' : ℕ → Option (Ref F)} {r r' s s' : Ref F}
  {v p : ℕ}

theorem More.refl (d d' : State F) : More d d' d d' := ⟨List.prefix_rfl, List.prefix_rfl⟩

theorem More.trans (more : More d d' e e') (more' : More e e' g g') : More d d' g g' :=
  ⟨more.1.trans more'.1, more.2.trans more'.2⟩

theorem Held.later (held : Held d d' r r') (more : More d d' e e') : Held e e' r r' := by
  obtain ⟨x, at_x, at_x'⟩ := held
  obtain ⟨⟨_, eq⟩, _, eq'⟩ := more
  refine ⟨x, ?_, ?_⟩
  · rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_x).1, at_x]
  · rw [← eq', List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_x').1, at_x']

theorem Ready.later (ready : Ready c c' d d' r r') (more : More d d' e e') :
    Ready c c' e e' r r' :=
  ready.imp id fun ⟨t, t', i, held, rest⟩ => ⟨t, t', i, held.later more, rest⟩

theorem Handle.later (handle : Handle c c' d d' v p) (more : More d d' e e') :
    Handle c c' e e' v p :=
  handle.imp (fun ⟨held, rest⟩ => ⟨held.later more, rest⟩)
    fun ⟨f, f', cells, cells', i, held, rest⟩ => ⟨f, f', cells, cells', i, held.later more, rest⟩

theorem Stage.look (stage : Stage c c' τ τ' d d') (held : Held d d' r r')
    (ended : Leads τ r [] r) (ended' : Leads τ' r' [] r') : shown r = shown r' := by
  obtain ⟨untold, rfl, rfl, _⟩ := stage
  obtain ⟨x, at_x, at_x'⟩ := held
  have out := (untold.after_step (.look x)).1
  have value := value_of_ended at_x ended
  have value' := value_of_ended at_x' ended'
  simp only [step, value, value'] at out
  cases r <;> cases r' <;> exact out

theorem Stage.same (stage : Stage c c' τ τ' d d') (first : Held d d' r r') (second : Held d d' s s')
    (ended : Leads τ r [] r) (ended' : Leads τ' r' [] r') (last : Leads τ s [] s)
    (last' : Leads τ' s' [] s') : r.same s = r'.same s' := by
  obtain ⟨untold, rfl, rfl, _⟩ := stage
  obtain ⟨x, at_x, at_x'⟩ := first
  obtain ⟨y, at_y, at_y'⟩ := second
  have out := (untold.after_step (.same x y)).1
  simpa only [step, value_of_ended at_x ended, value_of_ended at_x' ended',
    value_of_ended at_y last, value_of_ended at_y' last'] using out

theorem Stage.older (stage : Stage c c' τ τ' d d') (first : Held d d' r r')
    (second : Held d d' s s') (ended : Leads τ r [] r) (ended' : Leads τ' r' [] r')
    (last : Leads τ s [] s) (last' : Leads τ' s' [] s') : r.older s = r'.older s' := by
  obtain ⟨untold, rfl, rfl, _⟩ := stage
  obtain ⟨x, at_x, at_x'⟩ := first
  obtain ⟨y, at_y, at_y'⟩ := second
  have out := (untold.after_step (.older x y)).1
  simpa only [step, value_of_ended at_x ended, value_of_ended at_x' ended',
    value_of_ended at_y last, value_of_ended at_y' last'] using out

/-- The program reads the two references. -/
theorem Stage.read (stage : Stage c c' τ τ' d d') (ready : Ready c c' d d' r r') :
    ∃ e e', Stage c c' τ τ' e e' ∧ More d d' e e' ∧
      Held e e' (chase τ c.next r) (chase τ' c'.next r') := by
  obtain ⟨op, test, one, two⟩ : ∃ op : Op F, op.Tests ∧ step d op = (d.push (d.deref r), .ok) ∧
      step d' op = (d'.push (d'.deref r'), .ok) := by
    rcases ready with ⟨k, found, found'⟩ | ⟨t, t', i, ⟨x, at_x, at_x'⟩, at_i, at_i'⟩
    · exact ⟨.get k, .get k, by simp only [step, stage.kept, found],
        by simp only [step, stage.kept', found']⟩
    · exact ⟨.arg x i, .arg x i, step_arg_of_argument at_x at_i, step_arg_of_argument at_x' at_i'⟩
  have next := (stage.untold.after_step test).2
  rw [one, two] at next
  have here : d.deref r = chase τ c.next r := by rw [State.deref, stage.store, stage.next]
  have there : d'.deref r' = chase τ' c'.next r' := by rw [State.deref, stage.store', stage.next']
  refine ⟨_, _, ⟨next, stage.store, stage.store', stage.next, stage.next', stage.kept, stage.kept',
    ?_, stage.freed, stage.freed'⟩, ⟨List.prefix_append _ _, List.prefix_append _ _⟩,
    d.regs.length, ?_, ?_⟩
  · simp only [State.push, List.length_append, List.length_singleton, stage.len]
  · rw [← here]
    exact List.getElem?_concat_length
  · rw [← there, stage.len]
    exact List.getElem?_concat_length

/-- The program makes the two variables free and reads them. -/
theorem Stage.free (stage : Stage c c' τ τ' d d') (handle : Handle c c' d d' v p) :
    ∃ e e', Stage c c' (Function.update τ v none) (Function.update τ' p none) e e' ∧
      More d d' e e' ∧ Held e e' (.var v) (.var p) := by
  rcases handle with ⟨held, free, free'⟩ | ⟨f, f', cells, cells', i, held, at_i, at_i'⟩
  · have same : Function.update τ v none = τ := by
      rw [← (stage.freed v).elim id (·.trans free)]
      exact Function.update_eq_self v τ
    have same' : Function.update τ' p none = τ' := by
      rw [← (stage.freed' p).elim id (·.trans free')]
      exact Function.update_eq_self p τ'
    rw [same, same']
    exact ⟨d, d', stage, .refl d d', held⟩
  · obtain ⟨x, at_x, at_x'⟩ := held
    have next := (stage.untold.after_step (.free x i)).2
    obtain ⟨log, one⟩ :=
      State.ArgumentAt.assign_eq (c := d) ⟨f, cells, at_x, at_i⟩ true none
    obtain ⟨log', two⟩ :=
      State.ArgumentAt.assign_eq (c := d') ⟨f', cells', at_x', at_i'⟩ true none
    rw [one, two] at next
    have freed {σ τ : ℕ → Option (Ref F)} (freed : Freed σ τ) (v : ℕ) :
        Freed σ (Function.update τ v none) := fun u => by
      by_cases same : u = v
      · exact .inl (same ▸ Function.update_self ..)
      · rw [Function.update_of_ne same]
        exact freed u
    have stage' : Stage c c' (Function.update τ v none) (Function.update τ' p none) _ _ :=
      ⟨next, congrArg (Function.update · v none) stage.store,
        congrArg (Function.update · p none) stage.store', stage.next, stage.next', stage.kept,
        stage.kept', stage.len, freed stage.freed v, freed stage.freed' p⟩
    obtain ⟨e, e', stage'', more, held⟩ := stage'.read (r := .var v) (r' := .var p)
      (.inr ⟨.located f cells, .located f' cells', i, ⟨x, at_x, at_x'⟩,
        congrArg (Option.map Ref.var) at_i, congrArg (Option.map Ref.var) at_i'⟩)
    rw [(Leads.free (Function.update_self ..)).chase_eq (Nat.zero_le _),
      (Leads.free (Function.update_self ..)).chase_eq (Nat.zero_le _)] at held
    exact ⟨e, e', stage'', more, held⟩

end Stage

/-! ## The same places -/

/-- **Two references that a program reads at the same place**: the same kept value, or the argument
with the same number of the two terms that it has read at the same place. -/
inductive Spot (c c' : State F) : Ref F → Ref F → Prop
  | kept {k : ℕ} {r r' : Ref F} : c.kept k = some r → c'.kept k = some r' → Spot c c' r r'
  | part {r r' s s' : Ref F} {i : ℕ} : Spot c c' r r' → (c.deref r).argument i = some s →
      (c'.deref r').argument i = some s' → Spot c c' s s'

/-- **Two variables that count, found at the same place**: free ones, or two arguments. -/
inductive Paired (c c' : State F) (v p : ℕ) : Prop
  | free {r r' : Ref F} : Spot c c' r r' → c.deref r = .var v → c'.deref r' = .var p →
      Paired c c' v p
  | cell {r r' : Ref F} {f f' : F} {cells cells' : List ℕ} {i : ℕ} : Spot c c' r r' →
      c.deref r = .located f cells → c'.deref r' = .located f' cells' → cells[i]? = some v →
      cells'[i]? = some p → Paired c c' v p

/-- Two states between two programs that no test tells apart. -/
structure Twins (c c' : State F) : Prop where
  untold : Untold c c'
  idle : c.Idle
  idle' : c'.Idle

section Twins

variable {c c' : State F} {r r' s s' t t' : Ref F} {v w p q : ℕ} {l l' : List ℕ}

theorem Spot.reads (spot : Spot c c' r r') : Reads c r := by
  induction spot with
  | kept found => exact .inr ⟨_, _, found, .here⟩
  | part _ at_i _ ih =>
    exact (ih.trans (reaches_chase _ _ _)).trans (Ref.reaches_argument at_i _)

theorem Spot.symm (spot : Spot c c' r r') : Spot c' c r' r := by
  induction spot with
  | kept found found' => exact .kept found' found
  | part _ at_i at_i' ih => exact .part ih at_i' at_i

theorem Paired.symm (paired : Paired c c' v p) : Paired c' c p v := by
  cases paired with
  | free spot at_r at_r' => exact .free spot.symm at_r' at_r
  | cell spot at_r at_r' at_i at_i' => exact .cell spot.symm at_r' at_r at_i' at_i

theorem Twins.symm (twins : Twins c c') : Twins c' c := ⟨twins.untold.symm, twins.idle', twins.idle⟩

theorem Twins.stage (twins : Twins c c') : Stage c c' c.heap.store c'.heap.store c c' :=
  ⟨twins.untold, rfl, rfl, rfl, rfl, rfl, rfl, by rw [twins.idle.regs, twins.idle'.regs], .refl _,
    .refl _⟩

theorem Spot.ready (spot : Spot c c' r r') : ∀ {d d' : State F},
    Stage c c' c.heap.store c'.heap.store d d' → ∃ e e',
      Stage c c' c.heap.store c'.heap.store e e' ∧ More d d' e e' ∧ Ready c c' e e' r r' := by
  induction spot with
  | kept found found' =>
    exact fun stage => ⟨_, _, stage, .refl _ _, .inl ⟨_, found, found'⟩⟩
  | part _ at_i at_i' ih =>
    intro d d' stage
    obtain ⟨_, _, stage, more, ready⟩ := ih stage
    obtain ⟨e, e', stage, more', held⟩ := stage.read ready
    exact ⟨e, e', stage, more.trans more', .inr ⟨_, _, _, held, at_i, at_i'⟩⟩

theorem Twins.held (twins : Twins c c') (spot : Spot c c' r r') : ∃ e e',
    Stage c c' c.heap.store c'.heap.store e e' ∧ Held e e' (c.deref r) (c'.deref r') :=
  let ⟨_, _, stage, _, ready⟩ := spot.ready twins.stage
  let ⟨e, e', stage, _, held⟩ := stage.read ready
  ⟨e, e', stage, held⟩

/-- At the same place there is a free variable in both states or a term with the same functor. -/
theorem Twins.shown_eq (twins : Twins c c') (spot : Spot c c' r r') :
    shown (c.deref r) = shown (c'.deref r') :=
  let ⟨_, _, stage, held⟩ := twins.held spot
  stage.look held (twins.idle.ended (.refl _) spot.reads)
    (twins.idle'.ended (.refl _) spot.symm.reads)

/-- And the arguments have locations in both or in none. -/
theorem Twins.kind_eq (twins : Twins c c') (spot : Spot c c' r r') :
    (c.deref r).same (c.deref r) = (c'.deref r').same (c'.deref r') :=
  let ⟨_, _, stage, held⟩ := twins.held spot
  have ended := twins.idle.ended (.refl _) spot.reads
  have ended' := twins.idle'.ended (.refl _) spot.symm.reads
  stage.same held held ended ended' ended ended'

theorem Twins.kept_partner (twins : Twins c c') {k : ℕ} (found : c.kept k = some r) :
    ∃ r', c'.kept k = some r' := by
  have out := (twins.untold.after_step (.get k)).1
  cases found' : c'.kept k with
  | none =>
    simp only [step, found, found'] at out
    cases out
  | some r' => exact ⟨r', rfl⟩

/-- **Whatever is read lies on the way from a place that both states have.** -/
theorem Twins.spot_of_reads (twins : Twins c c') (read : Reads c t) :
    ∃ r r' l, Spot c c' r r' ∧ Passes c.heap.store r l t := by
  rcases read with ⟨r, mem, _⟩ | ⟨k, r, found, reaches⟩
  · rw [twins.idle.regs] at mem
    cases mem
  · obtain ⟨r', found'⟩ := twins.kept_partner found
    suffices ∀ s, Reaches c.heap.store s t →
        (∃ a a' l, Spot c c' a a' ∧ Passes c.heap.store a l s) →
          ∃ a a' l, Spot c c' a a' ∧ Passes c.heap.store a l t from
      this r reaches ⟨r, r', [], .kept found found', .here⟩
    clear reaches
    intro s reaches
    have part {a a' b : Ref F} {i : ℕ} (spot : Spot c c' a a')
        (at_i : (c.deref a).argument i = some b) :
        ∃ a a' l, Spot c c' a a' ∧ Passes c.heap.store a l b :=
      let ⟨b', at_i'⟩ := argument_partner (twins.shown_eq spot) at_i
      ⟨b, b', [], .part spot at_i at_i', .here⟩
    induction reaches with
    | here => exact id
    | bound bound _ ih =>
      exact fun ⟨a, a', _, spot, way⟩ => ih ⟨a, a', _, spot, way.trans (.bound bound .here)⟩
    | part mem _ ih =>
      rintro ⟨a, a', _, spot, way⟩
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
      refine ih (part spot (i := i) ?_)
      rw [twins.idle.deref_eq spot.reads (way.leads .shared)]
      exact at_i
    | cell mem _ ih =>
      rintro ⟨a, a', _, spot, way⟩
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
      refine ih (part spot (i := i) ?_)
      rw [twins.idle.deref_eq spot.reads (way.leads .located)]
      exact congrArg (Option.map Ref.var) at_i

theorem Paired.counts (paired : Paired c c' v p) (idle : c.Idle) : Counts c v := by
  cases paired with
  | free spot at_r =>
    have read : Reads c (c.deref _) := spot.reads.trans (reaches_chase _ _ _)
    exact .inl ⟨at_r ▸ read, idle.free_of_deref spot.reads at_r⟩
  | cell spot at_r _ at_i =>
    have read : Reads c (c.deref _) := spot.reads.trans (reaches_chase _ _ _)
    exact .inr ⟨_, _, List.mem_of_getElem? at_i, at_r ▸ read⟩

/-- **Every variable that counts has a partner.** -/
theorem Twins.paired_of_counts (twins : Twins c c') (counts : Counts c v) :
    ∃ p, Paired c c' v p := by
  rcases counts with ⟨read, free⟩ | ⟨f, cells, mem, read⟩
  · obtain ⟨r, r', _, spot, way⟩ := twins.spot_of_reads read
    have at_r := twins.idle.deref_eq spot.reads (way.leads (.free free))
    have shape := twins.shown_eq spot
    rw [at_r] at shape
    obtain ⟨p, at_r'⟩ := eq_var_of_shown shape.symm
    exact ⟨p, .free spot at_r at_r'⟩
  · obtain ⟨r, r', _, spot, way⟩ := twins.spot_of_reads read
    have at_r := twins.idle.deref_eq spot.reads (way.leads .located)
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
    have shape := twins.shown_eq spot
    have kind := twins.kind_eq spot
    rw [at_r] at shape kind
    cases at_r' : c'.deref r' with
    | var => rw [at_r'] at shape; cases shape
    | shared =>
      rw [at_r'] at kind
      cases empty_of_unnamed kind
      cases mem
    | located f' cells' =>
      rw [at_r'] at shape
      obtain ⟨p, at_i'⟩ := getElem?_partner (Out.term.inj shape).2 at_i
      exact ⟨p, .cell spot at_r at_r' at_i at_i'⟩

theorem Paired.spot (paired : Paired c c' v p) : ∃ r r', Spot c c' r r' := by
  cases paired with
  | free spot | cell spot => exact ⟨_, _, spot⟩

theorem Paired.handle (paired : Paired c c' v p) (twins : Twins c c') {d d' : State F}
    (stage : Stage c c' c.heap.store c'.heap.store d d') : ∃ e e',
      Stage c c' c.heap.store c'.heap.store e e' ∧ More d d' e e' ∧ Handle c c' e e' v p := by
  have read {r r' : Ref F} (spot : Spot c c' r r') : ∃ e e',
      Stage c c' c.heap.store c'.heap.store e e' ∧ More d d' e e' ∧
        Held e e' (c.deref r) (c'.deref r') :=
    let ⟨_, _, stage, more, ready⟩ := spot.ready stage
    let ⟨e, e', stage, more', held⟩ := stage.read ready
    ⟨e, e', stage, more.trans more', held⟩
  cases paired with
  | free spot at_r at_r' =>
    obtain ⟨e, e', stage, more, held⟩ := read spot
    rw [at_r, at_r'] at held
    exact ⟨e, e', stage, more, .inl ⟨held, twins.idle.free_of_deref spot.reads at_r,
      twins.idle'.free_of_deref spot.symm.reads at_r'⟩⟩
  | cell spot at_r at_r' at_i at_i' =>
    obtain ⟨e, e', stage, more, held⟩ := read spot
    rw [at_r, at_r'] at held
    exact ⟨e, e', stage, more, .inr ⟨_, _, _, _, _, held, at_i, at_i'⟩⟩

/-- **A program makes two pairs free and then reads a third place.** -/
theorem Twins.probe (twins : Twins c c') (one : Paired c c' v p) (two : Paired c c' w q)
    (spot : Spot c c' r r') : ∃ e e', Stage c c' (c.freeing v w) (c'.freeing p q) e e' ∧
      Held e e' (.var v) (.var p) ∧ Held e e' (.var w) (.var q) ∧
        Held e e' (chase (c.freeing v w) c.next r) (chase (c'.freeing p q) c'.next r') := by
  obtain ⟨_, _, stage, _, first⟩ := one.handle twins twins.stage
  obtain ⟨_, _, stage, more, second⟩ := two.handle twins stage
  have first := first.later more
  obtain ⟨_, _, stage, more, ready⟩ := spot.ready stage
  have first := first.later more
  have second := second.later more
  obtain ⟨_, _, stage, more, held⟩ := stage.free first
  have second := second.later more
  have ready := ready.later more
  obtain ⟨_, _, stage, more, held'⟩ := stage.free second
  have held := held.later more
  have ready := ready.later more
  obtain ⟨e, e', stage, more, last⟩ := stage.read ready
  exact ⟨e, e', stage, held.later more, held'.later more, last⟩

/-- **The pairs are one-to-one and keep the order.** -/
theorem Twins.order (twins : Twins c c') (one : Paired c c' v p) (two : Paired c c' w q) :
    (v = w ↔ p = q) ∧ (v < w ↔ p < q) := by
  obtain ⟨_, _, spot⟩ := one.spot
  obtain ⟨_, _, stage, held, held', _⟩ := twins.probe one two spot
  have same := stage.same held held' (.free (c.freeing_left v w)) (.free (c'.freeing_left p q))
    (.free (c.freeing_right v w)) (.free (c'.freeing_right p q))
  have older := stage.older held held' (.free (c.freeing_left v w)) (.free (c'.freeing_left p q))
    (.free (c.freeing_right v w)) (.free (c'.freeing_right p q))
  exact ⟨by rw [← Ref.same_vars_iff (F := F), same, Ref.same_vars_iff],
    by rw [← Ref.older_vars_iff (F := F), older, Ref.older_vars_iff]⟩

/-- Where the one way comes to a variable that counts, the other one does not end at a term. -/
theorem Twins.no_term (twins : Twins c c') (spot : Spot c c' r r')
    (way : Passes c.heap.store r l (.var v)) (counts : Counts c v)
    (way' : Passes c'.heap.store r' l' s') (apart' : ∀ p, Paired c c' v p → p ∉ l')
    (ended' : Leads c'.heap.store s' [] s') : ∃ p, s' = .var p := by
  by_contra term
  obtain ⟨p, one⟩ := twins.paired_of_counts counts
  obtain ⟨_, _, path⟩ := twins.idle.ends r spot.reads
  have not_mem := way.not_mem path
  have last : Leads (c'.freeing p p) s' [] s' :=
    ended'.congr nofun fun u eq => (term ⟨u, eq⟩).elim
  obtain ⟨_, _, stage, _, _, held⟩ := twins.probe one one spot
  rw [twins.idle.chase_freeing (v := v) (w := v) spot.reads way
      (fun u mem => ⟨fun eq => not_mem (eq ▸ mem), fun eq => not_mem (eq ▸ mem)⟩)
      (.free (c.freeing_left v v)),
    twins.idle'.chase_freeing (v := p) (w := p) spot.symm.reads way'
      (fun u mem => ⟨fun eq => apart' p one (eq ▸ mem), fun eq => apart' p one (eq ▸ mem)⟩)
      last] at held
  exact term (eq_var_of_shown (stage.look held (.free (c.freeing_left v v)) last).symm)

/-- Where both come to a variable that counts, the two are a pair. -/
theorem Twins.same_stop (twins : Twins c c') (spot : Spot c c' r r')
    (way : Passes c.heap.store r l (.var v)) (counts : Counts c v)
    (way' : Passes c'.heap.store r' l' (.var q)) (counts' : Counts c' q)
    (apart : ∀ w, Paired c c' w q → w ∉ l) (apart' : ∀ p, Paired c c' v p → p ∉ l') :
    Paired c c' v q := by
  obtain ⟨p, one⟩ := twins.paired_of_counts counts
  obtain ⟨w, two⟩ := twins.symm.paired_of_counts counts'
  have two := two.symm
  obtain ⟨_, _, path⟩ := twins.idle.ends r spot.reads
  obtain ⟨_, _, path'⟩ := twins.idle'.ends r' spot.symm.reads
  have not_mem := way.not_mem path
  have not_mem' := way'.not_mem path'
  obtain ⟨_, _, stage, held, _, held'⟩ := twins.probe one two spot
  rw [twins.idle.chase_freeing (v := v) (w := w) spot.reads way
      (fun u mem => ⟨fun eq => not_mem (eq ▸ mem), fun eq => apart w two (eq ▸ mem)⟩)
      (.free (c.freeing_left v w)),
    twins.idle'.chase_freeing (v := p) (w := q) spot.symm.reads way'
      (fun u mem => ⟨fun eq => apart' p one (eq ▸ mem), fun eq => not_mem' (eq ▸ mem)⟩)
      (.free (c'.freeing_right p q))] at held'
  have same := stage.same held held' (.free (c.freeing_left v w)) (.free (c'.freeing_left p q))
    (.free (c.freeing_left v w)) (.free (c'.freeing_right p q))
  obtain rfl : p = q := Ref.same_vars_iff.1 (same.symm.trans (Ref.same_vars_iff.2 rfl))
  exact one

end Twins

/-! ## The matching -/

/-- **The moves that the tests show.** Two variables that count correspond when they are found at the
same place. A bound variable that does not count may be skipped. -/
def testedMoves (c c' : State F) : Moves F where
  moved := Paired c c'
  replaced v t := c.heap.store v = some t ∧ Reads c (.var v) ∧ ¬ Counts c v
  inserted p t := c'.heap.store p = some t ∧ Reads c' (.var p) ∧ ¬ Counts c' p

/-- Two references on the ways from the same place, behind the same variables that count. -/
def Seen (c c' : State F) (t t' : Ref F) : Prop :=
  ∃ r r' l l', Spot c c' r r' ∧ Passes c.heap.store r l t ∧ Passes c'.heap.store r' l' t' ∧
    ∀ w q, Paired c c' w q → (w ∈ l ↔ q ∈ l')

/-- **A matching of the variables that count in the two states.** Each has one partner, and of two
the older one has the older partner (`Alike.fits`). The kept values and the contents correspond
under it. A bound variable that does not count may be skipped, and a constant may have locations in
one state only. -/
structure Matching (c c' : State F) (m : Moves F) : Prop where
  counts : ∀ v p, m.moved v p → Counts c v ∧ Counts c' p
  all : ∀ v, Counts c v → ∃ p, m.moved v p
  all' : ∀ p, Counts c' p → ∃ v, m.moved v p
  alike : Alike m (fun _ n => n = 0) c.view c'.view

section Matching

variable {c c' : State F} {r r' s s' t t' : Ref F} {v w p q : ℕ} {l l' : List ℕ}
  {σ : ℕ → Option (Ref F)} {m : Moves F} {bare : F → ℕ → Prop} {R : Ref F → Ref F → Prop}
  {ops : List (Op F)}

theorem Moves.Meets.of_replaced (way : Passes σ r l s)
    (all : ∀ v ∈ l, ∀ t, σ v = some t → m.replaced v t) (meets : m.Meets bare R s r') :
    m.Meets bare R r r' := by
  induction way with
  | here => exact meets
  | bound bound _ ih =>
    exact .replaced (all _ List.mem_cons_self _ bound)
      (ih (fun v mem => all v (List.mem_cons_of_mem _ mem)) meets)

theorem Moves.Meets.of_inserted (way : Passes σ r' l s')
    (all : ∀ v ∈ l, ∀ t, σ v = some t → m.inserted v t) (meets : m.Meets bare R r s') :
    m.Meets bare R r r' := by
  induction way with
  | here => exact meets
  | bound bound _ ih =>
    exact .inserted (all _ List.mem_cons_self _ bound)
      (ih (fun v mem => all v (List.mem_cons_of_mem _ mem)) meets)

theorem Spot.seen (spot : Spot c c' r r') : Seen c c' r r' :=
  ⟨r, r', [], [], spot, .here, .here, fun _ _ _ =>
    iff_of_false List.not_mem_nil List.not_mem_nil⟩

/-- Two terms at the same place have their arguments at the same places. -/
theorem Twins.heads_of_terms (twins : Twins c c') (spot : Spot c c' r r')
    (at_r : c.deref r = s) (at_r' : c'.deref r' = s') (term : ∀ v, s ≠ .var v)
    (term' : ∀ v, s' ≠ .var v) :
    (testedMoves c c').Heads (fun _ n => n = 0) (Seen c c') s s' := by
  have shape := twins.shown_eq spot
  have kind := twins.kind_eq spot
  rw [at_r, at_r'] at shape kind
  cases s with
  | var v => exact (term v rfl).elim
  | shared f args =>
    cases s' with
    | var v => exact (term' v rfl).elim
    | shared f' args' =>
      obtain ⟨rfl, len⟩ := Out.term.inj shape
      exact .shared len fun i a a' at_i at_i' =>
        (Spot.part spot (i := i) (at_r ▸ at_i) (at_r' ▸ at_i')).seen
    | located f' cells' =>
      obtain ⟨rfl, len⟩ := Out.term.inj shape
      obtain rfl := empty_of_unnamed kind.symm
      obtain rfl := List.eq_nil_of_length_eq_zero len
      exact .constant rfl
  | located f cells =>
    cases s' with
    | var v => exact (term' v rfl).elim
    | shared f' args' =>
      obtain ⟨rfl, len⟩ := Out.term.inj shape
      obtain rfl := empty_of_unnamed kind
      exact .plain rfl len fun i w r' at_i => by simp at at_i
    | located f' cells' =>
      obtain ⟨rfl, len⟩ := Out.term.inj shape
      exact .located len fun i w p at_i at_i' => .cell spot at_r at_r' at_i at_i'

/-- **What is seen at the same place corresponds.** -/
theorem Twins.meets (twins : Twins c c') (seen : Seen c c' t t') :
    (testedMoves c c').Meets (fun _ n => n = 0) (Seen c c') t t' := by
  obtain ⟨r, r', l, l', spot, pass, pass', same⟩ := seen
  have read : Reads c t := spot.reads.trans pass.reaches
  have read' : Reads c' t' := spot.symm.reads.trans pass'.reaches
  obtain ⟨k, s, first, static, stop⟩ := twins.idle.first_stop read
  obtain ⟨k', s', first', static', stop'⟩ := twins.idle'.first_stop read'
  refine .of_replaced first
    (fun u mem a found => ⟨found, read.trans (first.reaches_mem mem), static u mem⟩)
    (.of_inserted first'
      (fun u mem a found => ⟨found, read'.trans (first'.reaches_mem mem), static' u mem⟩)
      (.heads ?_))
  have way := pass.trans first
  have way' := pass'.trans first'
  -- When the one partner is not on its way, the other is not on its way either.
  have apart {w q : ℕ} (pair : Paired c c' w q) (not_mem : q ∉ l' ++ k') : w ∉ l ++ k := by
    intro mem
    rcases List.mem_append.1 mem with mem | mem
    · exact not_mem (List.mem_append_left _ ((same w q pair).1 mem))
    · exact static w mem (pair.counts twins.idle)
  have apart' {w q : ℕ} (pair : Paired c c' w q) (not_mem : w ∉ l ++ k) : q ∉ l' ++ k' := by
    intro mem
    rcases List.mem_append.1 mem with mem | mem
    · exact not_mem (List.mem_append_left _ ((same w q pair).2 mem))
    · exact static' q mem (pair.symm.counts twins.idle')
  obtain ⟨_, _, path⟩ := twins.idle.ends r spot.reads
  obtain ⟨_, _, path'⟩ := twins.idle'.ends r' spot.symm.reads
  rcases stop with ⟨v, rfl, counts⟩ | ⟨ended, term⟩
  · have here : ∀ p, Paired c c' v p → p ∉ l' ++ k' := fun p pair => apart' pair (way.not_mem path)
    rcases stop' with ⟨q, rfl, counts'⟩ | ⟨ended', term'⟩
    · exact .moved (twins.same_stop spot way counts way' counts'
        (fun w pair => apart pair (way'.not_mem path')) here)
    · obtain ⟨p, eq⟩ := twins.no_term spot way counts way' here ended'
      exact (term' p eq).elim
  · rcases stop' with ⟨q, rfl, counts'⟩ | ⟨ended', term'⟩
    · obtain ⟨p, eq⟩ := twins.symm.no_term spot.symm way' counts' way
        (fun w pair => apart pair.symm (way'.not_mem path')) ended
      exact (term p eq).elim
    · exact twins.heads_of_terms spot (twins.idle.deref_eq spot.reads (way.leads ended))
        (twins.idle'.deref_eq spot.symm.reads (way'.leads ended')) term term'

theorem Twins.sends (twins : Twins c c') (seen : Seen c c' t t') :
    (testedMoves c c').Sends (fun _ n => n = 0) t t' :=
  ⟨Seen c c', fun _ _ => twins.meets, seen⟩

/-- Of two arguments that are a pair both are free or none is. -/
theorem Twins.not_bound (twins : Twins c c') (spot : Spot c c' (.var v) (.var p))
    (pair : Paired c c' v p) (free : c.heap.store v = none) : c'.heap.store p = none := by
  have at_v := twins.idle.deref_eq spot.reads (.free free)
  have shape := twins.shown_eq spot
  rw [at_v] at shape
  obtain ⟨q, at_p⟩ := eq_var_of_shown shape.symm
  obtain rfl := (twins.order pair (.free spot at_v at_p)).1.1 rfl
  exact twins.idle'.free_of_deref spot.symm.reads at_p

/-- **When no test tells two states apart, the variables that count match.** -/
theorem Twins.matching (twins : Twins c c') : Matching c c' (testedMoves c c') where
  counts _ _ pair := ⟨pair.counts twins.idle, pair.symm.counts twins.idle'⟩
  all _ := twins.paired_of_counts
  all' _ counts := (twins.symm.paired_of_counts counts).imp fun _ pair => pair.symm
  alike :=
    { fits :=
        { moved_lt := fun pair => twins.idle.allocated _ (pair.counts twins.idle).reads
          place_lt := fun pair => twins.idle'.allocated _ (pair.symm.counts twins.idle').reads
          replaced_lt := fun is => twins.idle.allocated _ is.2.1
          inserted_lt := fun is => twins.idle'.allocated _ is.2.1
          one_place := fun pair pair' => (twins.order pair pair').1.1 rfl
          order := fun pair pair' => (twins.order pair pair').2.1
          exclusive := fun pair is => is.2.2 (pair.counts twins.idle)
          exclusive' := fun pair is => is.2.2 (pair.symm.counts twins.idle') }
      store := fun v p pair => by
        show Option.Rel _ (c.heap.store v) (c'.heap.store p)
        cases pair with
        | free spot at_r at_r' =>
          rw [twins.idle.free_of_deref spot.reads at_r,
            twins.idle'.free_of_deref spot.symm.reads at_r']
          exact .none
        | @cell r r' f f' cells cells' i spot at_r at_r' at_i at_i' =>
          have pair : Paired c c' v p := .cell spot at_r at_r' at_i at_i'
          have here : Spot c c' (.var v) (.var p) := .part spot (i := i)
            (at_r ▸ congrArg (Option.map Ref.var) at_i) (at_r' ▸ congrArg (Option.map Ref.var) at_i')
          cases at_v : c.heap.store v with
          | none =>
            rw [twins.not_bound here pair at_v]
            exact .none
          | some t =>
            cases at_p : c'.heap.store p with
            | none => cases at_v.symm.trans (twins.symm.not_bound here.symm pair.symm at_p)
            | some t' =>
              exact .some (twins.sends ⟨_, _, [v], [p], here, .bound at_v .here, .bound at_p .here,
                fun w q pair' => by
                  rw [List.mem_singleton, List.mem_singleton]
                  exact (twins.order pair' pair).1⟩)
      replaced := fun _ _ is => is.1
      inserted := fun _ _ is => is.1
      regs := by
        show List.Forall₂ _ c.regs c'.regs
        rw [twins.idle.regs, twins.idle'.regs]
        exact .nil
      kept := fun k => by
        show Option.Rel _ (c.kept k) (c'.kept k)
        cases found : c.kept k with
        | none =>
          cases found' : c'.kept k with
          | none => exact .none
          | some r' =>
            obtain ⟨r, there⟩ := twins.symm.kept_partner found'
            cases found.symm.trans there
        | some r =>
          obtain ⟨r', found'⟩ := twins.kept_partner found
          rw [found']
          exact .some (twins.sends (Spot.kept found found').seen) }

open Classical in
/-- **The only candidate for a matching.** Two variables that count correspond when in both states
equally many older ones count. A bound variable that does not count may be skipped. -/
def movesInOrder (c c' : State F) : Moves F :=
  {testedMoves c c' with
    moved := fun v p =>
      Counts c v ∧ Counts c' p ∧ Nat.count (Counts c) v = Nat.count (Counts c') p}

open Classical in
/-- **The order says which variables correspond.** There is no choice in the pairs. -/
theorem Matching.moved_iff (matching : Matching c c' m) : m.moved v p ↔
    Counts c v ∧ Counts c' p ∧ Nat.count (Counts c) v = Nat.count (Counts c') p := by
  have fits := matching.alike.fits
  choose place at_place using matching.all
  have count {v p : ℕ} (moved : m.moved v p) :
      Nat.count (Counts c) v = Nat.count (Counts c') p := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun w mem => place w (Finset.mem_filter.1 mem).2) (fun w mem => ?_)
      (fun w _ w' _ same => fits.apart (at_place w _) (same ▸ at_place w' _)) fun q mem => ?_
    · obtain ⟨lt, counts⟩ := Finset.mem_filter.1 mem
      have moved' := at_place w counts
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ((fits.lt_iff moved' moved).1
        (Finset.mem_range.1 lt)), (matching.counts w _ moved').2⟩
    · obtain ⟨lt, counts⟩ := Finset.mem_filter.1 mem
      obtain ⟨w, moved'⟩ := matching.all' q counts
      exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_range.2 ((fits.lt_iff moved' moved).2
        (Finset.mem_range.1 lt)), (matching.counts w q moved').1⟩,
        fits.one_place (at_place w _) moved'⟩
  refine ⟨fun moved => ⟨(matching.counts v p moved).1, (matching.counts v p moved).2, count moved⟩,
    fun ⟨counts, counts', same⟩ => ?_⟩
  have moved := at_place v counts
  exact Nat.count_injective (matching.counts v _ moved).2 counts' ((count moved).symm.trans same) ▸
    moved

/-- **When the variables that count match, no program tells the states apart**, whatever it stores
for good, if following variables ends in one of the states. -/
theorem Matching.outs_eq (matching : Matching c c' m) (live : c.live = []) (live' : c'.live = [])
    (ends : FollowingEnds c ops ∨ FollowingEnds c' ops) : outs c ops = outs c' ops :=
  (matching.alike.outs_eq live live' (fun _ _ => id) ends).1

theorem State.Idle.followingEnds (idle : c.Idle) (tests : ∀ op ∈ ops, op.Tests) :
    FollowingEnds c ops := idle.sound.followingEnds (Op.Tests.settled tests c)

/-- **Tests tell two states apart exactly when the variables that count do not match** in their
order. -/
theorem untold_iff (idle : c.Idle) (idle' : c'.Idle) :
    Untold c c' ↔ Matching c c' (movesInOrder c c') := by
  refine ⟨fun untold => ?_, fun matching _ tests =>
    matching.outs_eq idle.live idle'.live (.inl (idle.followingEnds tests))⟩
  have matching := Twins.matching ⟨untold, idle, idle'⟩
  have same : testedMoves c c' = movesInOrder c c' :=
    congrArg (fun moved => {testedMoves c c' with moved := moved})
      (funext fun _ => funext fun _ => propext matching.moved_iff)
  exact same ▸ matching

/-- **If two states match in any way, they match in their order.** -/
theorem Matching.in_order (matching : Matching c c' m) (idle : c.Idle) (idle' : c'.Idle) :
    Matching c c' (movesInOrder c c') :=
  (untold_iff idle idle').1 fun _ tests =>
    matching.outs_eq idle.live idle'.live (.inl (idle.followingEnds tests))

/-- **Two states between two programs behave alike in every program exactly when the variables that
count match**, of all programs in which following variables ends in the first state. Whether such a
program stores something for good does not matter. -/
theorem indistinguishable_iff (idle : c.Idle) (idle' : c'.Idle) :
    (∀ ops, FollowingEnds c ops → outs c ops = outs c' ops) ↔
      Matching c c' (movesInOrder c c') :=
  ⟨fun same => (untold_iff idle idle').1 fun ops tests => same ops (idle.followingEnds tests),
    fun matching _ ends => matching.outs_eq idle.live idle'.live (.inl ends)⟩

/-- **The variables that count are those that some program finds free or writes.** -/
theorem counts_iff (idle : c.Idle) (lt : v < c.next) :
    Counts c v ↔ ∃ ops, FollowingEnds c ops ∧
      ((∃ x, (after c ops).value x = some (.var v)) ∨
        ∃ op undone, written (after c ops) op = some (v, undone)) := by
  constructor
  · rintro (⟨read, free⟩ | ⟨f, cells, mem, read⟩)
    · obtain ⟨ops, x, looks, value, _⟩ := get_read idle.sound read
      exact ⟨ops, idle.sound.followingEnds (Looks.settled looks c), .inl ⟨x, value.trans
        (congrArg some ((Leads.free free).chase_eq (Nat.zero_le _)))⟩⟩
    · obtain ⟨ops, x, looks, value, _⟩ := get_read idle.sound read
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
      rw [deref_located] at value
      exact ⟨ops, idle.sound.followingEnds (Looks.settled looks c),
        .inr ⟨.assign true x i none, true, by simp only [written, value, at_i, Option.map_some]⟩⟩
  · rintro ⟨ops, ends, found⟩
    have matching := (untold_iff idle idle).1 fun _ _ => rfl
    obtain ⟨_, m', grows, alike⟩ :=
      matching.alike.outs_eq idle.live idle.live (fun _ _ => id) (.inl ends)
    suffices ∃ p, m'.moved v p by
      obtain ⟨p, moved⟩ := this
      rcases grows.new v p moved with moved | ⟨le, _⟩
      · exact (matching.counts v p moved).1
      · exact absurd lt (Nat.not_lt.2 le)
    have registers : RegistersEnd (after c ops) := (ends ops List.prefix_rfl).registers
    have value (x : ℕ) : Found m' _ _ _ ((after c ops).value x) ((after c ops).value x) :=
      alike.sim.value registers x
    have free {x v : ℕ} (at_x : (after c ops).value x = some (.var v)) : ∃ p, m'.moved v p := by
      have found := value x
      rw [at_x] at found
      cases found with
      | free moved => exact ⟨_, moved⟩
    rcases found with ⟨x, at_x⟩ | ⟨op, undone, wrote⟩
    · exact free at_x
    · cases op with
      | bind x y =>
        rcases step_bind (after c ops) x y with ⟨_, not_written⟩ | ⟨w, _, at_x, _, _, wrote', _⟩
        · cases wrote.symm.trans not_written
        · cases wrote.symm.trans wrote'
          exact free at_x
      | assign undone x i y =>
        rcases step_assign (after c ops) undone x i y with
          ⟨_, not_written⟩ | ⟨f, cells, w, at_x, at_i, wrote', _⟩
        · cases wrote.symm.trans not_written
        · cases wrote.symm.trans wrote'
          have found := value x
          rw [at_x] at found
          cases found with
          | located len moved => exact ⟨_, moved i v v at_i at_i⟩
      | _ => cases wrote

end Matching

/-! ## Machines -/

section Machine

variable {l l' : Layered F} {k k' : Machine F} {ops : List (Op F)}

theorem Op.Tests.controls {op : Op F} (test : op.Tests) : ¬ op.Controls := by
  cases test <;> exact id

/-- **Two machines with layers between two programs behave alike in every program exactly when the
variables that count match**, if one rule raises their bars and it goes by the functor alone. Again
of all programs in which following variables ends. -/
theorem layered_indistinguishable_iff (idle : l.state.Idle) (idle' : l'.state.Idle)
    (layers : l.layers = []) (layers' : l'.layers = []) (bar : l.bar ≤ l.next)
    (bar' : l'.bar ≤ l'.next) (tidy : l.tidy = l'.tidy) (rule : l.rule = l'.rule)
    (functor : ∃ small older, l.rule = .byFunctor small older) :
    (∀ ops, l.Follows ops → l.outs ops = l'.outs ops) ↔
      Matching l.state l'.state (movesInOrder l.state l'.state) := by
  constructor
  · intro same
    refine (untold_iff idle idle').1 fun ops tests => ?_
    have free : ∀ op ∈ ops, ¬ op.Controls := fun op mem => (tests op mem).controls
    have run := Layered.run_of_free (l := l) (c := l.state) rfl free
    rw [← run.1, ← (Layered.run_of_free (l := l') (c := l'.state) rfl free).1]
    exact same ops (run.2.2 (idle.followingEnds tests))
  · intro matching ops ends
    exact (matching.alike.layered_outs_eq layers layers' bar bar' (fun _ _ => id) tidy rule
      (.inl functor) (.inl ends)).1

/-- **And so do two machines with a log.** -/
theorem machine_indistinguishable_iff (idle : k.toState.Idle) (idle' : k'.toState.Idle)
    (nested : k.Nested) (nested' : k'.Nested) (rule : k.rule = k'.rule)
    (functor : ∃ small older, k.rule = .byFunctor small older) :
    (∀ ops, k.FollowingEnds ops → k.outs ops = k'.outs ops) ↔
      Matching k.toState k'.toState (movesInOrder k.toState k'.toState) := by
  constructor
  · intro same
    refine (untold_iff idle idle').1 fun ops tests => ?_
    have run {k : Machine F} (nested : k.Nested) {ops : List (Op F)}
        (tests : ∀ op ∈ ops, op.Tests) : k.outs ops = outs k.toState ops ∧
          (k.after ops).toState.view = (after k.toState ops).view := by
      have run := Layered.run_of_free (l := k.layered) (c := k.toState) rfl
        fun op mem => (tests op mem).controls
      rw [Machine.layered_outs nested, Machine.layered_after nested] at run
      exact ⟨run.1, run.2.1⟩
    rw [← (run nested tests).1, ← (run nested' tests).1]
    refine same ops fun first start => ?_
    have tests : ∀ op ∈ first, op.Tests := fun op mem => tests op (start.subset mem)
    have ends : Ends (after k.toState first).view.state :=
      idle.followingEnds tests first List.prefix_rfl
    rw [← (run nested tests).2] at ends
    exact ends
  · intro matching ops ends
    exact (matching.alike.machine_outs_eq nested nested' idle.live idle'.live (fun _ _ => id) rule
      (.inl functor) (.inl ends)).1

/-- **And two machines that decide at the retry.** -/
theorem late_indistinguishable_iff {m m' : Late F} (idle : m.toState.Idle) (idle' : m'.toState.Idle)
    (noted : m.Noted) (noted' : m'.Noted) (rule : m.rule = m'.rule)
    (functor : ∃ small older, m.rule = .byFunctor small older) :
    (∀ ops, m.layered.Follows ops → m.outs ops = m'.outs ops) ↔
      Matching m.toState m'.toState (movesInOrder m.toState m'.toState) := by
  have iff := layered_indistinguishable_iff (l := m.layered) (l' := m'.layered)
    ⟨idle.regs, rfl, idle.allocated, idle.ends⟩ ⟨idle'.regs, rfl, idle'.allocated, idle'.ends⟩
    (Late.layered_layers idle.live) (Late.layered_layers idle'.live) noted.bar noted'.bar rfl rule
    functor
  simp only [Late.layered_outs noted, Late.layered_outs noted'] at iff
  exact iff.trans ⟨fun same => ⟨same.counts, same.all, same.all', same.alike⟩,
    fun same => ⟨same.counts, same.all, same.all', same.alike⟩⟩

end Machine

end Mettapedia.Machines.AssignableArguments
