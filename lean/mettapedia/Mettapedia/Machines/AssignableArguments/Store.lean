module

public import Mettapedia.Machines.ObservedUndoLog

/-!
# The store: terms whose arguments can be assigned

A reference (`Ref`) is a variable, a term that shares its arguments, or a term whose arguments are
*locations*, that is, variables of the store. To read such an argument is to follow a variable, and
to assign it is to overwrite the content of one. A state (`State`) has the contents of the variables
with the log of those writes that a retry undoes, the registers, registers that a retry leaves
alone, and the saved alternatives with their marks. A program is a list of operations (`Op`,
`step`), and all that it learns is their outputs (`outs`).

What follows holds of every program, whatever it stores for good.

* `undone_writes`, `lasting_writes`: what a retry finds in a variable. One that was written only in
  the way a retry undoes holds what it held at the save; one that was written only for good holds
  what it held before the retry.
* `Located`: an assignment always meets a location.
* `following_ends`: following variables ends, for the computation and for every alternative, when
  the newer of two free variables always refers to the older (`NewerToOlder`).
* `saved_tests`: a test that met no location at the save says the same at the retry, if following
  variables ended at the save.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore)

universe u

/-! ## Terms and their store -/

/-- What a register can hold: a variable; a term that shares its arguments; a term whose arguments
are locations. A location is a variable of the store, so reading an argument and following a
variable are one operation. A constant is a term without arguments. -/
inductive Ref (F : Type u) where
  | var (v : ℕ)
  | shared (f : F) (args : List (Ref F))
  | located (f : F) (cells : List ℕ)

/-- A saved alternative: the length of the log when it was saved, and its registers. -/
structure Choice (F : Type u) where
  mark : ℕ
  regs : List (Ref F)

/-- The contents of the variables with the log of the writes that a retry undoes, the registers,
the registers that a retry leaves alone (global variables, collected answers), the saved
alternatives, newest first, and which variables are locations. -/
structure State (F : Type u) where
  next : ℕ := 0
  heap : Keyed (fun _ : ℕ => Option (Ref F)) := ⟨fun _ => none, []⟩
  regs : List (Ref F) := []
  kept : ℕ → Option (Ref F) := fun _ => none
  live : List (Choice F) := []
  location : ℕ → Bool := fun _ => false

variable {F : Type u}

/-- Follow variables to a free one or to a term, in at most the given number of steps. -/
def chase (σ : ℕ → Option (Ref F)) : ℕ → Ref F → Ref F
  | n + 1, .var v => match σ v with
    | some r => chase σ n r
    | none => .var v
  | _, r => r

namespace State

/-- Where following ends, one step for each allocated variable is enough (`Leads.length_le`,
`Leads.chase_eq`). -/
def deref (c : State F) (r : Ref F) : Ref F := chase c.heap.store c.next r

/-- The value of a register: what it holds, followed to its end. -/
def value (c : State F) (x : ℕ) : Option (Ref F) := (c.regs[x]?).map c.deref

/-- A new register that holds `r`. -/
def push (c : State F) (r : Ref F) : State F := {c with regs := c.regs ++ [r]}

/-- A new variable with its first content. No record is needed: nothing saved reaches it. And one
would be wrong: the retry would take the content out of a term that was stored for good
(`Controls.first_content_recorded`). -/
def new (c : State F) (content : Option (Ref F)) : State F :=
  {c with next := c.next + 1
          heap := ⟨Function.update c.heap.store c.next content, c.heap.log⟩}

/-- A new variable that is the argument of a term. -/
def newLocation (c : State F) (content : Option (Ref F)) : State F :=
  {c.new content with location := Function.update c.location c.next true}

/-- Give every argument a location. `some x` holds the value of register `x`; `none` is a new
variable, which gets a register and is its own location. -/
def locate (c : State F) : List (Option ℕ) → State F × List ℕ
  | [] => (c, [])
  | none :: rest =>
    let d := ((c.newLocation none).push (.var c.next)).locate rest
    (d.1, c.next :: d.2)
  | some x :: rest =>
    let d := (c.newLocation (c.value x)).locate rest
    (d.1, c.next :: d.2)

/-- Share the arguments: `some x` is the value of register `x` itself. -/
def share (c : State F) : List (Option ℕ) → State F × List (Ref F)
  | [] => (c, [])
  | none :: rest =>
    let d := ((c.new none).push (.var c.next)).share rest
    (d.1, .var c.next :: d.2)
  | some x :: rest => match c.value x with
    | some r => let d := c.share rest; (d.1, r :: d.2)
    | none => let d := (c.new none).share rest; (d.1, .var c.next :: d.2)

/-- The alternative that a save makes. -/
def choice (c : State F) : Choice F := ⟨c.heap.log.length, c.regs⟩

/-- What the alternative `e` finds: the log is cut back to its mark. -/
def alternative (c : State F) (e : Choice F) : State F :=
  {c with heap := c.heap.rollback restore e.mark, regs := e.regs}

end State

/-! ## What a program can do -/

/-- The operations. They name their arguments by the numbers of registers, and what an operation
makes or finds comes into a new register. -/
inductive Op (F : Type u) where
  /-- A new variable. -/
  | fresh
  /-- Build a term, with a location for every argument or without. -/
  | build (named : Bool) (f : F) (args : List (Option ℕ))
  /-- Bind the free variable in the first register to the value of the second. -/
  | bind (x y : ℕ)
  /-- Assign argument `i` of the term in register `x`: the value of a register, or free again.
  `undone` tells whether a retry undoes it. -/
  | assign (undone : Bool) (x i : ℕ) (y : Option ℕ)
  /-- Read argument `i` into a new register. -/
  | arg (x i : ℕ)
  /-- Is the value a free variable, or a term, and of which functor and how many arguments? -/
  | look (x : ℕ)
  /-- Are the two one free variable, or one term? -/
  | same (x y : ℕ)
  /-- Of two free variables, is the first the older? -/
  | older (x y : ℕ)
  /-- Save the computation as the newest alternative. -/
  | save
  /-- Go back to the newest alternative, which is used up by this. -/
  | retry
  /-- Discard the newest `n` alternatives. -/
  | cut (n : ℕ)
  /-- Put a value where a retry leaves it alone. -/
  | put (k x : ℕ)
  /-- Read a value that was put there into a new register. -/
  | get (k : ℕ)

/-- What an operation tells the program. -/
inductive Out (F : Type u) where
  | ok
  | no
  /-- A free variable. -/
  | free
  | term (f : F) (arity : ℕ)
  /-- The operation needs the locations of a term that has none. -/
  | unnamed
  deriving DecidableEq

/-- Two free variables are one when they have one number, and two terms when they have the same
locations. A term without locations, a constant too, has no identity that the store knows. -/
def Ref.same : Ref F → Ref F → Out F
  | .var v, .var w => if v = w then .ok else .no
  | .var _, _ | _, .var _ => .no
  | .located _ cells, .located _ cells' =>
    if cells = [] ∨ cells' = [] then .unnamed else if cells = cells' then .ok else .no
  | _, _ => .unnamed

/-- The older of two free variables is the one that was made first: it has the lower number. -/
def Ref.older : Ref F → Ref F → Out F
  | .var v, .var w => if v < w then .ok else .no
  | _, _ => .no

/-- What an assignment stores in the location `w`: a location never refers to itself. -/
def content (c : State F) (w : ℕ) (y : Option ℕ) : Option (Ref F) :=
  match y.bind c.value with
  | some (.var v) => if v = w then none else some (.var v)
  | other => other

/-- One operation: the state after it, and what it tells the program. -/
def step (c : State F) : Op F → State F × Out F
  | .fresh => ((c.new none).push (.var c.next), .ok)
  | .build true f args => let d := c.locate args; (d.1.push (.located f d.2), .ok)
  | .build false f args => let d := c.share args; (d.1.push (.shared f d.2), .ok)
  | .bind x y => match c.value x, c.value y with
    | some (.var v), some r =>
      (match r with
        | .var w => if w = v then c else {c with heap := c.heap.write v (some r)}
        | _ => {c with heap := c.heap.write v (some r)}, .ok)
    | _, _ => (c, .no)
  | .assign undone x i y => match c.value x with
    | some (.located _ cells) => match cells[i]? with
      | some w =>
        (if undone then {c with heap := c.heap.write w (content c w y)}
          else {c with heap := ⟨Function.update c.heap.store w (content c w y), c.heap.log⟩}, .ok)
      | none => (c, .no)
    | some (.shared _ args) => (c, if i < args.length then .unnamed else .no)
    | _ => (c, .no)
  | .arg x i => match c.value x with
    | some (.located _ cells) => match cells[i]? with
      | some w => (c.push (c.deref (.var w)), .ok)
      | none => (c, .no)
    | some (.shared _ args) => match args[i]? with
      | some r => (c.push (c.deref r), .ok)
      | none => (c, .no)
    | _ => (c, .no)
  | .look x => (c, match c.value x with
    | some (.var _) => .free
    | some (.located f cells) => .term f cells.length
    | some (.shared f args) => .term f args.length
    | none => .no)
  | .same x y => (c, match c.value x, c.value y with
    | some r, some s => r.same s
    | _, _ => .no)
  | .older x y => (c, match c.value x, c.value y with
    | some r, some s => r.older s
    | _, _ => .no)
  | .save => ({c with live := c.choice :: c.live}, .ok)
  | .retry => match c.live with
    | [] => (c, .no)
    | e :: older => ({c.alternative e with live := older}, .ok)
  | .cut n => ({c with live := c.live.drop n}, .ok)
  | .put k x => match c.value x with
    | some r => ({c with kept := Function.update c.kept k (some r)}, .ok)
    | none => (c, .no)
  | .get k => match c.kept k with
    | some r => (c.push (c.deref r), .ok)
    | none => (c, .no)

/-- The state after a program. -/
def after (c : State F) (ops : List (Op F)) : State F := ops.foldl (fun c op => (step c op).1) c

/-- All that a program learns: the output of each operation. What it does next can depend only on
these, so equal outputs for every list of operations are equal behaviour for every program. -/
def outs (c : State F) : List (Op F) → List (Out F)
  | [] => []
  | op :: rest => (step c op).2 :: outs (step c op).1 rest

/-! ## Who reads the store -/

/-- `σ` can follow `r` to the variable or the term `t`. -/
inductive Reaches (σ : ℕ → Option (Ref F)) : Ref F → Ref F → Prop
  | here {r : Ref F} : Reaches σ r r
  | bound {v : ℕ} {r t : Ref F} : σ v = some r → Reaches σ r t → Reaches σ (.var v) t
  | part {f : F} {args : List (Ref F)} {r t : Ref F} :
      r ∈ args → Reaches σ r t → Reaches σ (.shared f args) t
  | cell {f : F} {cells : List ℕ} {w : ℕ} {t : Ref F} :
      w ∈ cells → Reaches σ (.var w) t → Reaches σ (.located f cells) t

/-- Those who will read the state, newest first, each with its mark: the computation itself, then
the alternatives. All of them can read what is kept. -/
def readers (c : State F) : List (State F × ℕ) :=
  (c, c.heap.log.length) :: c.live.map fun e => (c.alternative e, e.mark)

/-- The computation of `c` comes to `t` from a register or from what is kept. -/
def Reads (c : State F) (t : Ref F) : Prop :=
  (∃ r ∈ c.regs, Reaches c.heap.store r t) ∨ ∃ k r, c.kept k = some r ∧ Reaches c.heap.store r t

/-- It can assign `w`: it comes to a term of which `w` is an argument. -/
def Assigns (c : State F) (w : ℕ) : Prop := ∃ f cells, w ∈ cells ∧ Reads c (.located f cells)

/-! ## What a program writes -/

/-- The variable an operation writes, and whether a retry undoes that write. -/
def written (c : State F) : Op F → Option (ℕ × Bool)
  | .bind x y => match c.value x, c.value y with
    | some (.var v), some (.var w) => if w = v then none else some (v, true)
    | some (.var v), some _ => some (v, true)
    | _, _ => none
  | .assign undone x i _ => match c.value x with
    | some (.located _ cells) => (cells[i]?).map (·, undone)
    | _ => none
  | _ => none

/-- No operation of the run writes `w` in this way. -/
def Unwritten (c : State F) (ops : List (Op F)) (w : ℕ) (undone : Bool) : Prop :=
  ∀ first op rest, ops = first ++ op :: rest → written (after c first) op ≠ some (w, undone)

/-- The register whose value an operation stores for good. -/
def Op.stores : Op F → Option ℕ
  | .assign false _ _ y => y
  | .put _ x => some x
  | _ => none

/-- No variable that `r` reaches has a record that the retry of an alternative would undo. -/
def Unrecorded (c : State F) (r : Ref F) : Prop :=
  ∀ w, Reaches c.heap.store r (.var w) →
    ∀ e ∈ c.live, ∀ record ∈ c.heap.log.drop e.mark, record.1 ≠ w

/-- The value of register `x` does not change when any alternative is retried. -/
def Settled (c : State F) (x : ℕ) : Prop := ∀ r, c.value x = some r → Unrecorded c r

/-- Everything the program stores for good is settled at that moment. -/
def StoresSettled (c : State F) (ops : List (Op F)) : Prop :=
  ∀ first op rest, ops = first ++ op :: rest → ∀ x, op.stores = some x → Settled (after c first) x

/-! ## Runs -/

section Runs

variable {c : State F}

theorem after_append (c : State F) (first last : List (Op F)) :
    after c (first ++ last) = after (after c first) last := List.foldl_append

theorem after_cons (c : State F) (op : Op F) (rest : List (Op F)) :
    after c (op :: rest) = after (step c op).1 rest := rfl

theorem outs_append (c : State F) (first last : List (Op F)) :
    outs c (first ++ last) = outs c first ++ outs (after c first) last := by
  induction first generalizing c with
  | nil => rfl
  | cons op rest ih => exact congrArg (_ :: ·) (ih _)

/-- What holds at the start of a run and is kept by each of its steps holds at the end. The
invariant may speak of the operations that were run. -/
theorem after_induction {P : List (Op F) → State F → Prop} (ops : List (Op F)) (start : P [] c)
    (keep : ∀ first op rest, ops = first ++ op :: rest → P first (after c first) →
      P (first ++ [op]) (step (after c first) op).1) : P ops (after c ops) := by
  suffices ∀ last first, ops = first ++ last → P first (after c first) → P ops (after c ops) from
    this ops [] rfl start
  intro last
  induction last with
  | nil =>
    intro first split holds
    rw [split, List.append_nil]
    exact holds
  | cons op rest ih =>
    intro first split holds
    refine ih (first ++ [op]) (by rw [split, List.append_assoc]; rfl) ?_
    rw [after_append]
    exact keep first op rest split holds

theorem StoresSettled.left {first last : List (Op F)} (settled : StoresSettled c (first ++ last)) :
    StoresSettled c first := fun a op b split x stores =>
  settled a op (b ++ last) (by rw [split, List.append_assoc]; rfl) x stores

theorem StoresSettled.right {first last : List (Op F)} (settled : StoresSettled c (first ++ last)) :
    StoresSettled (after c first) last := fun a op b split x stores => by
  rw [← after_append]
  exact settled (first ++ a) op b (by rw [split, List.append_assoc]) x stores

theorem StoresSettled.append {first last : List (Op F)} (one : StoresSettled c first)
    (two : StoresSettled (after c first) last) : StoresSettled c (first ++ last) := by
  intro a op b split x stores
  rcases List.append_eq_append_iff.1 split with ⟨m, rfl, eq⟩ | ⟨m, rfl, eq⟩
  · rw [after_append]
    exact two m op b eq x stores
  · cases m with
    | nil =>
      have now : Settled (after c (a ++ [])) x := two [] op b eq.symm x stores
      rwa [List.append_nil] at now
    | cons op' m =>
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact one a op m rfl x stores

/-- A program that stores nothing for good. -/
theorem storesSettled_of_none {ops : List (Op F)} (none : ∀ op ∈ ops, op.stores = none)
    (c : State F) : StoresSettled c ops := fun first op rest split x stores => by
  rw [none op (split ▸ List.mem_append_right _ List.mem_cons_self)] at stores
  cases stores

end Runs

/-! ## Following variables -/

/-- `σ` leads from `r` through the bound variables `l`, in this order, to `t`: a free variable or
a term. -/
inductive Leads (σ : ℕ → Option (Ref F)) : Ref F → List ℕ → Ref F → Prop
  | free {v : ℕ} : σ v = none → Leads σ (.var v) [] (.var v)
  | shared {f : F} {args : List (Ref F)} : Leads σ (.shared f args) [] (.shared f args)
  | located {f : F} {cells : List ℕ} : Leads σ (.located f cells) [] (.located f cells)
  | bound {v : ℕ} {r t : Ref F} {l : List ℕ} :
      σ v = some r → Leads σ r l t → Leads σ (.var v) (v :: l) t

section Leads

variable {σ σ' : ℕ → Option (Ref F)} {r t t' : Ref F} {l l' : List ℕ} {v w : ℕ}

theorem Leads.chase_eq (path : Leads σ r l t) {n : ℕ} (enough : l.length ≤ n) :
    chase σ n r = t := by
  induction path generalizing n with
  | free free => cases n <;> simp [chase, free]
  | shared => cases n <;> rfl
  | located => cases n <;> rfl
  | bound bound _ ih =>
    cases n with
    | zero => simp at enough
    | succ n => simpa [chase, bound] using ih (Nat.le_of_succ_le_succ enough)

theorem Leads.unique (path : Leads σ r l t) (path' : Leads σ r l' t') : l = l' ∧ t = t' := by
  induction path generalizing l' with
  | free free =>
    cases path' with
    | free _ => exact ⟨rfl, rfl⟩
    | bound bound _ => simp [free] at bound
  | shared => cases path'; exact ⟨rfl, rfl⟩
  | located => cases path'; exact ⟨rfl, rfl⟩
  | bound bound _ ih =>
    cases path' with
    | free free => simp [bound] at free
    | bound bound' rest =>
      obtain rfl := Option.some.inj (bound.symm.trans bound')
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

/-- Where a path ends, following is over. -/
theorem Leads.ends (path : Leads σ r l t) : Leads σ t [] t := by
  induction path with
  | free free => exact .free free
  | shared => exact .shared
  | located => exact .located
  | bound _ _ ih => exact ih

theorem Leads.free_end (path : Leads σ r l (.var v)) : σ v = none := by
  cases path.ends with
  | free free => exact free

theorem Leads.from_mem (path : Leads σ r l t) (mem : v ∈ l) :
    ∃ l', (v :: l') <:+ l ∧ Leads σ (.var v) (v :: l') t := by
  induction path with
  | free | shared | located => simp at mem
  | @bound w r t l bound rest ih =>
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨l, List.suffix_rfl, .bound bound rest⟩
    · obtain ⟨l', suffix, path⟩ := ih mem
      exact ⟨l', suffix.trans (List.suffix_cons _ _), path⟩

/-- A path passes no variable twice. -/
theorem Leads.nodup (path : Leads σ r l t) : l.Nodup := by
  induction path with
  | free | shared | located => exact List.nodup_nil
  | bound bound rest ih =>
    refine List.nodup_cons.2 ⟨fun mem => ?_, ih⟩
    obtain ⟨l', suffix, path⟩ := rest.from_mem mem
    obtain ⟨same, _⟩ := (Leads.bound bound rest).unique path
    have shorter := suffix.length_le
    rw [← same, List.length_cons] at shorter
    exact Nat.not_succ_le_self _ shorter

theorem Leads.length_le (path : Leads σ r l t) {n : ℕ} (inside : ∀ v ∈ l, v < n) :
    l.length ≤ n := by
  simpa using path.nodup.length_le_of_subset (l₂ := List.range n)
    fun v mem => List.mem_range.2 (inside v mem)

theorem Leads.congr (path : Leads σ r l t) (same : ∀ v ∈ l, σ' v = σ v)
    (free : ∀ v, t = .var v → σ' v = none) : Leads σ' r l t := by
  induction path with
  | free _ => exact .free (free _ rfl)
  | shared => exact .shared
  | located => exact .located
  | bound bound _ ih =>
    exact .bound ((same _ List.mem_cons_self).trans bound)
      (ih (fun v mem => same v (List.mem_cons_of_mem _ mem)) free)

theorem Reaches.trans {s : Ref F} (first : Reaches σ r s) (second : Reaches σ s t) :
    Reaches σ r t := by
  induction first with
  | here => exact second
  | bound bound _ ih => exact .bound bound (ih second)
  | part mem _ ih => exact .part mem (ih second)
  | cell mem _ ih => exact .cell mem (ih second)

theorem Leads.reaches (path : Leads σ r l t) : Reaches σ r t := by
  induction path with
  | free | shared | located => exact .here
  | bound bound _ ih => exact .bound bound ih

theorem Leads.reaches_mem (path : Leads σ r l t) (mem : v ∈ l) : Reaches σ r (.var v) := by
  induction path with
  | free | shared | located => cases mem
  | bound bound _ ih =>
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .here
    · exact .bound bound (ih mem)

/-- A path still ends after a write, when the new content is a term or another free variable. -/
theorem Leads.update (path : Leads σ r l t) {content : Option (Ref F)}
    (avoids : ∀ s, content = some s → Leads σ s [] s ∧ s ≠ .var w) :
    ∃ l t, Leads (Function.update σ w content) r l t := by
  have written : ∃ l t, Leads (Function.update σ w content) (.var w) l t := by
    cases content with
    | none => exact ⟨[], _, .free (Function.update_self ..)⟩
    | some s =>
      obtain ⟨ends, ne⟩ := avoids s rfl
      refine ⟨[w], s, .bound (Function.update_self ..) (ends.congr nofun ?_)⟩
      rintro v rfl
      rw [Function.update_of_ne fun same : v = w => ne (congrArg Ref.var same)]
      exact ends.free_end
  induction path with
  | @free v free =>
    by_cases same : v = w
    · exact same ▸ written
    · exact ⟨[], _, .free ((Function.update_of_ne same _ _).trans free)⟩
  | shared => exact ⟨[], _, .shared⟩
  | located => exact ⟨[], _, .located⟩
  | @bound v _ _ _ bound _ ih =>
    by_cases same : v = w
    · exact same ▸ written
    · obtain ⟨l, t, path⟩ := ih
      exact ⟨v :: l, t, .bound ((Function.update_of_ne same _ _).trans bound) path⟩

end Leads

/-- `σ` leads from `r` through the bound variables `l`, in this order, to `s`, and from there
perhaps further. -/
inductive Passes (σ : ℕ → Option (Ref F)) : Ref F → List ℕ → Ref F → Prop
  | here {r : Ref F} : Passes σ r [] r
  | bound {v : ℕ} {r s : Ref F} {l : List ℕ} :
      σ v = some r → Passes σ r l s → Passes σ (.var v) (v :: l) s

section Passes

variable {σ : ℕ → Option (Ref F)} {r s t : Ref F} {l l' : List ℕ}

theorem Passes.leads (first : Passes σ r l s) (rest : Leads σ s l' t) :
    Leads σ r (l ++ l') t := by
  induction first with
  | here => exact rest
  | bound bound _ ih => exact .bound bound (ih rest)

/-- The way from `r` to its end goes on from `s`. -/
theorem Passes.split (first : Passes σ r l s) (path : Leads σ r l' t) :
    ∃ rest, l' = l ++ rest ∧ Leads σ s rest t := by
  induction first generalizing l' with
  | here => exact ⟨l', rfl, path⟩
  | bound bound _ ih =>
    cases path with
    | free free => cases free.symm.trans bound
    | bound bound' path =>
      obtain rfl := Option.some.inj (bound.symm.trans bound')
      obtain ⟨rest, rfl, last⟩ := ih path
      exact ⟨rest, rfl, last⟩

theorem Passes.reaches (first : Passes σ r l s) : Reaches σ r s := by
  induction first with
  | here => exact .here
  | bound bound _ ih => exact .bound bound ih

theorem Passes.reaches_mem {v : ℕ} (first : Passes σ r l s) (mem : v ∈ l) :
    Reaches σ r (.var v) := by
  induction first with
  | here => cases mem
  | bound bound _ ih =>
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .here
    · exact .bound bound (ih mem)

theorem Passes.trans (first : Passes σ r l s) (last : Passes σ s l' t) :
    Passes σ r (l ++ l') t := by
  induction first with
  | here => exact last
  | bound bound _ ih => exact .bound bound (ih last)

/-- The way stays when nothing on it is written. -/
theorem Passes.congr {σ' : ℕ → Option (Ref F)} (first : Passes σ r l s)
    (same : ∀ v ∈ l, σ' v = σ v) : Passes σ' r l s := by
  induction first with
  | here => exact .here
  | bound bound _ ih =>
    exact .bound ((same _ List.mem_cons_self).trans bound)
      (ih fun v mem => same v (List.mem_cons_of_mem _ mem))

/-- The way to a variable does not pass it before. -/
theorem Passes.not_mem {v : ℕ} (first : Passes σ r l (.var v)) (path : Leads σ r l' t) :
    v ∉ l := by
  obtain ⟨rest, rfl, last⟩ := first.split path
  intro mem
  obtain ⟨_, _, there⟩ := path.from_mem (List.mem_append_left _ mem)
  obtain ⟨rfl, _⟩ := last.unique there
  exact (List.nodup_append.1 path.nodup).2.2 v mem v List.mem_cons_self rfl

/-- Two variables each of which leads to the other are one. -/
theorem Passes.antisymm {v w : ℕ} {way : List ℕ} (first : Passes σ (.var w) l (.var v))
    (back : Passes σ (.var v) l' (.var w)) (path : Leads σ (.var w) way t) : v = w := by
  obtain ⟨rest, rfl, next⟩ := first.split path
  obtain ⟨last, rfl, again⟩ := back.split next
  -- The way from `w` begins with `l`, and it goes on from `w` once more.
  have same := congrArg List.length (again.unique path).1
  simp only [List.length_append] at same
  obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  cases first
  rfl

/-- The way leads to `v`, or it passes `v` nowhere and ends elsewhere. -/
theorem Leads.passes_or (path : Leads σ r l t) (v : ℕ) :
    (∃ l', Passes σ r l' (.var v)) ∨ (∀ u ∈ l, u ≠ v) ∧ t ≠ .var v := by
  induction path with
  | @free u _ =>
    by_cases same : u = v
    · exact .inl ⟨[], same ▸ .here⟩
    · exact .inr ⟨nofun, fun eq => same (Ref.var.inj eq)⟩
  | shared | located => exact .inr ⟨nofun, nofun⟩
  | @bound u _ _ _ bound _ ih =>
    by_cases same : u = v
    · exact .inl ⟨[], same ▸ .here⟩
    · exact ih.imp (fun ⟨l', pass⟩ => ⟨u :: l', .bound bound pass⟩) fun ⟨apart, ne⟩ =>
        ⟨List.forall_mem_cons.2 ⟨same, apart⟩, ne⟩

end Passes

/-- Following goes only to what is reached. -/
theorem reaches_chase (σ : ℕ → Option (Ref F)) : ∀ (n : ℕ) (r : Ref F), Reaches σ r (chase σ n r)
  | 0, _ => .here
  | n + 1, .var v => by
    simp only [chase]
    cases found : σ v with
    | none => exact .here
    | some r => exact .bound found (reaches_chase σ n r)
  | _ + 1, .shared .. => .here
  | _ + 1, .located .. => .here

section Reads

variable {c : State F} {ops : List (Op F)} {op : Op F} {r s t : Ref F} {x : ℕ}

theorem Reads.trans (read : Reads c r) (reaches : Reaches c.heap.store r t) : Reads c t :=
  read.imp (fun ⟨s, mem, there⟩ => ⟨s, mem, there.trans reaches⟩)
    fun ⟨k, s, found, there⟩ => ⟨k, s, found, there.trans reaches⟩

theorem State.reads_value (value : c.value x = some r) : Reads c r := by
  obtain ⟨s, at_x, rfl⟩ := Option.map_eq_some_iff.1 value
  exact .inl ⟨s, List.mem_of_getElem? at_x, reaches_chase _ _ _⟩

/-- One more register that holds what is read already: nothing else is read. -/
theorem reads_push (read : Reads c s) : Reads (c.push s) r ↔ Reads c r := by
  constructor
  · rintro (⟨t, mem, reaches⟩ | kept)
    · rcases List.mem_append.1 mem with mem | mem
      · exact .inl ⟨t, mem, reaches⟩
      · cases List.mem_singleton.1 mem
        exact read.trans reaches
    · exact .inr kept
  · rintro (⟨t, mem, reaches⟩ | kept)
    · exact .inl ⟨t, List.mem_append_left _ mem, reaches⟩
    · exact .inr kept

/-- Following ends for all that the computation reads. -/
def Ends (c : State F) : Prop := ∀ r, Reads c r → ∃ l t, Leads c.heap.store r l t

/-- Following ends for what the registers hold. -/
def RegistersEnd (c : State F) : Prop := ∀ r ∈ c.regs, ∃ l t, Leads c.heap.store r l t

theorem Ends.registers (ends : Ends c) : RegistersEnd c := fun r mem =>
  ends r (.inl ⟨r, mem, .here⟩)

/-- It still does after a new variable was made, when its content is a term or another free
variable. -/
theorem RegistersEnd.new (ends : RegistersEnd c) {content : Option (Ref F)}
    (avoids : ∀ s, content = some s → Leads c.heap.store s [] s ∧ s ≠ .var c.next) :
    RegistersEnd (c.new content) := fun r mem =>
  let ⟨_, _, path⟩ := ends r mem
  path.update avoids

theorem RegistersEnd.push (ends : RegistersEnd c) {l : List ℕ} (path : Leads c.heap.store r l t) :
    RegistersEnd (c.push r) := fun s mem => by
  rcases List.mem_append.1 mem with mem | mem
  · exact ends s mem
  · cases List.mem_singleton.1 mem
    exact ⟨l, t, path⟩

theorem RegistersEnd.fresh (ends : RegistersEnd c) :
    RegistersEnd ((c.new none).push (.var c.next)) :=
  (ends.new (content := none) nofun).push (.free (Function.update_self ..))

/-- **Following ends all through the run**: in each of its states, for all that the computation
reads there. -/
def FollowingEnds (c : State F) (ops : List (Op F)) : Prop :=
  ∀ first, first <+: ops → Ends (after c first)

theorem FollowingEnds.now (ends : FollowingEnds c ops) : Ends c := ends [] (List.nil_prefix)

theorem FollowingEnds.next (ends : FollowingEnds c (op :: ops)) :
    FollowingEnds (step c op).1 ops := fun first start =>
  ends (op :: first) (List.cons_prefix_cons.2 ⟨rfl, start⟩)

end Reads

/-! ## Terms whose variables lie in a set -/

/-- The variables of `r` satisfy `reads`, and those that are arguments of a located term
`assigns` as well. -/
inductive Ref.Within (reads assigns : ℕ → Prop) : Ref F → Prop
  | var {v : ℕ} : reads v → Within reads assigns (.var v)
  | shared {f : F} {args : List (Ref F)} : (∀ r ∈ args, Within reads assigns r) →
      Within reads assigns (.shared f args)
  | located {f : F} {cells : List ℕ} : (∀ w ∈ cells, reads w ∧ assigns w) →
      Within reads assigns (.located f cells)

section Within

variable {σ : ℕ → Option (Ref F)} {reads assigns reads' assigns' : ℕ → Prop} {r t : Ref F}
  {l : List ℕ}

theorem Ref.Within.mono (within : r.Within reads assigns) (read : ∀ v, reads v → reads' v)
    (assign : ∀ v, reads v → assigns v → assigns' v) : r.Within reads' assigns' := by
  induction within with
  | var h => exact .var (read _ h)
  | shared _ ih => exact .shared ih
  | located h => exact .located fun w mem => ⟨read w (h w mem).1, assign w (h w mem).1 (h w mem).2⟩

/-- Following does not leave a set that contains the contents of its variables. -/
theorem Reaches.within (reaches : Reaches σ r t)
    (closed : ∀ v r, reads v → σ v = some r → r.Within reads assigns)
    (within : r.Within reads assigns) : t.Within reads assigns := by
  induction reaches with
  | here => exact within
  | bound bound _ ih => cases within with
    | var read => exact ih (closed _ _ read bound)
  | part mem _ ih => cases within with
    | shared parts => exact ih (parts _ mem)
  | cell mem _ ih => cases within with
    | located cells => exact ih (.var (cells _ mem).1)

theorem Leads.within (path : Leads σ r l t)
    (closed : ∀ v r, reads v → σ v = some r → r.Within reads assigns)
    (within : r.Within reads assigns) : (∀ v ∈ l, reads v) ∧ t.Within reads assigns := by
  induction path with
  | free | shared | located => exact ⟨nofun, within⟩
  | bound bound _ ih => cases within with
    | var read =>
      obtain ⟨all, last⟩ := ih (closed _ _ read bound)
      exact ⟨List.forall_mem_cons.2 ⟨read, all⟩, last⟩

theorem chase_within (closed : ∀ v r, reads v → σ v = some r → r.Within reads assigns) :
    ∀ (n : ℕ) (r : Ref F), r.Within reads assigns → (chase σ n r).Within reads assigns
  | 0, _, within => within
  | n + 1, .var v, within => by
    simp only [chase]
    cases found : σ v with
    | none => exact within
    | some r => cases within with
      | var read => exact chase_within closed n r (closed v r read found)
  | _ + 1, .shared .., within => within
  | _ + 1, .located .., within => within

end Within

mutual
/-- No variable occurs in the term, and so no location: it never changes. -/
def Ref.fixed : Ref F → Bool
  | .var _ => false
  | .shared _ args => Ref.allFixed args
  | .located _ cells => cells.isEmpty
def Ref.allFixed : List (Ref F) → Bool
  | [] => true
  | r :: rest => r.fixed && Ref.allFixed rest
end

mutual
theorem Ref.fixed_within (reads assigns : ℕ → Prop) :
    ∀ r : Ref F, r.fixed = true → r.Within reads assigns
  | .var _, h => by simp [Ref.fixed] at h
  | .shared _ args, h => .shared (Ref.allFixed_within reads assigns args (by
      simpa [Ref.fixed] using h))
  | .located _ cells, h => by
    obtain rfl : cells = [] := by simpa [Ref.fixed] using h
    exact .located nofun
theorem Ref.allFixed_within (reads assigns : ℕ → Prop) :
    ∀ args : List (Ref F), Ref.allFixed args = true → ∀ r ∈ args, r.Within reads assigns
  | [], _ => nofun
  | r :: rest, h => by
    have both : r.fixed = true ∧ Ref.allFixed rest = true := by simpa [Ref.allFixed] using h
    exact List.forall_mem_cons.2 ⟨Ref.fixed_within reads assigns r both.1,
      Ref.allFixed_within reads assigns rest both.2⟩
end

theorem Ref.fixed_of_mem {f : F} {args : List (Ref F)} {r : Ref F}
    (fixed : (Ref.shared f args).fixed = true) (mem : r ∈ args) : r.fixed = true := by
  rw [Ref.fixed] at fixed
  induction args with
  | nil => cases mem
  | cons first rest ih =>
    rw [Ref.allFixed, Bool.and_eq_true] at fixed
    rcases List.mem_cons.1 mem with rfl | mem
    · exact fixed.1
    · exact ih fixed.2 mem

/-- Such a term reaches no variable. -/
theorem Reaches.not_fixed{σ : ℕ → Option (Ref F)} {r : Ref F} {v : ℕ}
    (reaches : Reaches σ r (.var v)) : ¬ r.fixed = true := fun fixed => by
  cases reaches.within (reads := fun _ => False) (assigns := fun _ => False)
    (fun _ _ no => no.elim) (r.fixed_within _ _ fixed) with
  | var no => exact no

/-! ## What each reader finds -/

section Seen

variable (H : Keyed fun _ : ℕ => Option (Ref F)) {v w m m' : ℕ} (s : Option (Ref F))

/-- What each variable holds for a reader whose log is cut back to `mark`. -/
def seen (H : Keyed fun _ : ℕ => Option (Ref F)) (mark : ℕ) : ℕ → Option (Ref F) :=
  (H.rollback restore mark).store

theorem seen_of_length_le (le : H.log.length ≤ m) : seen H m = H.store := by
  show (H.log.drop m).foldr restore H.store = H.store
  rw [List.drop_eq_nil_of_le le, List.foldr_nil]

theorem seen_length : seen H H.log.length = H.store := seen_of_length_le H (Nat.le_refl _)

theorem seen_rollback (le : m ≤ m') : seen (H.rollback restore m') m = seen H m :=
  congrArg (·.store) (Logged.rollback_rollback restore H le)

/-- A retry undoes a recorded write. -/
theorem seen_write (le : m ≤ H.log.length) : seen (H.write w s) m = seen H m := by
  rw [← seen_rollback (H.write w s) le, Logged.rollback_restores restore (H.write_undoes w s)]

theorem seen_of_unrecorded (unrecorded : ∀ record ∈ H.log.drop m, record.1 ≠ v) :
    seen H m v = H.store v :=
  Logged.rollback_of_unlogged Logged.restore_keyed.toLocalUndo H m unrecorded

variable {H} in
theorem seen_congr_at {H' : Keyed fun _ : ℕ => Option (Ref F)} (log : H'.log = H.log)
    (same : H'.store v = H.store v) : seen H' m v = seen H m v :=
  Logged.rollback_congr_at (L := H') (L' := H) Logged.restore_keyed log.symm m (.inl same)

theorem seen_overwrite_of_ne (ne : v ≠ w) :
    seen ⟨Function.update H.store w s, H.log⟩ m v = seen H m v :=
  Logged.rollback_congr_at (L := ⟨Function.update H.store w s, H.log⟩) (L' := H)
    Logged.restore_keyed rfl m (.inl (Function.update_of_ne ne _ _))

/-- A write without a record is lost at a retry to a mark below an older record of the variable. -/
theorem seen_overwrite_of_recorded (recorded : ∃ record ∈ H.log.drop m, record.1 = w) :
    seen ⟨Function.update H.store w s, H.log⟩ m = seen H m := by
  by_cases same : s = H.store w
  · rw [same, Function.update_eq_self]
  · funext v
    exact (ObservedUndoLog.replace_preserves_iff H (fun _ : Unit => m) (fun _ _ => True) w s same).2
      (fun _ _ => recorded) () v trivial

/-- Without such a record it lasts. -/
theorem seen_overwrite_of_unrecorded (unrecorded : ∀ record ∈ H.log.drop m, record.1 ≠ w) :
    seen ⟨Function.update H.store w s, H.log⟩ m = Function.update (seen H m) w s := by
  funext v
  by_cases same : v = w
  · subst same
    rw [Function.update_self]
    exact (seen_of_unrecorded ⟨Function.update H.store v s, H.log⟩ unrecorded).trans
      (Function.update_self ..)
  · rw [Function.update_of_ne same]
    exact seen_overwrite_of_ne H s same

variable {H} in
/-- What a reader finds in a variable is in the store or in a record of the variable. -/
theorem seen_origin {r : Ref F} (found : seen H m v = some r) :
    H.store v = some r ∨ ∃ record ∈ H.log.drop m, record.1 = v ∧ record.2 = some r := by
  have found : (H.log.drop m).foldr restore H.store v = some r := found
  generalize H.log.drop m = log at found ⊢
  induction log with
  | nil => exact .inl found
  | cons record log ih =>
    have found : Function.update (log.foldr restore H.store) record.1 record.2 v = some r := found
    by_cases same : v = record.1
    · subst same
      rw [Function.update_self] at found
      exact .inr ⟨record, List.mem_cons_self, rfl, found⟩
    · rw [Function.update_of_ne same] at found
      exact (ih found).imp_right fun ⟨record, mem, eq⟩ => ⟨record, List.mem_cons_of_mem _ mem, eq⟩

end Seen

/-! ## What the operations change -/

/-- `d` is `c` with new variables and registers: what was there is as it was, the log, the saved
alternatives and the kept values too. -/
structure Grown (c d : State F) : Prop where
  next : c.next ≤ d.next
  store : ∀ v < c.next, d.heap.store v = c.heap.store v
  log : d.heap.log = c.heap.log
  live : d.live = c.live
  kept : d.kept = c.kept
  location : ∀ v < c.next, d.location v = c.location v
  regs : c.regs <+: d.regs

section Grown

variable {c d e : State F} {args : List (Option ℕ)}

theorem Grown.refl (c : State F) : Grown c c :=
  ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, List.prefix_rfl⟩

theorem Grown.trans (first : Grown c d) (second : Grown d e) : Grown c e where
  next := Nat.le_trans first.next second.next
  store v lt := (second.store v (Nat.lt_of_lt_of_le lt first.next)).trans (first.store v lt)
  log := second.log.trans first.log
  live := second.live.trans first.live
  kept := second.kept.trans first.kept
  location v lt :=
    (second.location v (Nat.lt_of_lt_of_le lt first.next)).trans (first.location v lt)
  regs := first.regs.trans second.regs

theorem Grown.push (c : State F) (r : Ref F) : Grown c (c.push r) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, List.prefix_append _ _⟩

theorem Grown.new (c : State F) (content : Option (Ref F)) : Grown c (c.new content) :=
  ⟨Nat.le_succ _, fun _ lt => Function.update_of_ne (Nat.ne_of_lt lt) _ _, rfl, rfl, rfl,
    fun _ _ => rfl, List.prefix_rfl⟩

theorem Grown.newLocation (c : State F) (content : Option (Ref F)) :
    Grown c (c.newLocation content) :=
  ⟨Nat.le_succ _, fun _ lt => Function.update_of_ne (Nat.ne_of_lt lt) _ _, rfl, rfl, rfl,
    fun _ lt => Function.update_of_ne (Nat.ne_of_lt lt) _ _, List.prefix_rfl⟩

/-- To give the arguments locations takes two kinds of steps: a new variable in a new register, and
a location with the value of a register. -/
theorem State.locate_induction {P : State F → Prop}
    (free : ∀ d, P d → P ((d.newLocation none).push (.var d.next)))
    (filled : ∀ d x, some x ∈ args → P d → P (d.newLocation (d.value x))) (start : P c) :
    P (c.locate args).1 := by
  induction args generalizing c with
  | nil => exact start
  | cons arg rest ih =>
    have later : ∀ {d : State F}, P d → P (d.locate rest).1 :=
      ih (filled := fun d x mem => filled d x (List.mem_cons_of_mem _ mem))
    cases arg with
    | none => exact later (free c start)
    | some x => exact later (filled c x List.mem_cons_self start)

theorem Grown.locate (c : State F) (args : List (Option ℕ)) : Grown c (c.locate args).1 :=
  State.locate_induction (P := Grown c)
    (fun d grown => (grown.trans (.newLocation d none)).trans (.push _ _))
    (fun d _ _ grown => grown.trans (.newLocation d _)) (.refl c)

/-- The arguments are new variables, and locations. -/
theorem State.locate_cells (c : State F) (args : List (Option ℕ)) : ∀ w ∈ (c.locate args).2,
    c.next ≤ w ∧ w < (c.locate args).1.next ∧ (c.locate args).1.location w = true := by
  induction args generalizing c with
  | nil => exact nofun
  | cons arg rest ih =>
    -- The first location stays while the others are made.
    have first : ∀ d : State F, d.next = c.next + 1 → d.location c.next = true →
        c.next < (d.locate rest).1.next ∧ (d.locate rest).1.location c.next = true :=
      fun d next named =>
        have grown := Grown.locate d rest
        have lt : c.next < d.next := next ▸ Nat.lt_succ_self _
        ⟨Nat.lt_of_lt_of_le lt grown.next, (grown.location _ lt).trans named⟩
    have named : ∀ content, (c.newLocation content).location c.next = true := fun _ =>
      Function.update_self ..
    cases arg with
    | none =>
      refine List.forall_mem_cons.2 ⟨⟨Nat.le_refl _, first _ rfl (named none)⟩, fun w mem => ?_⟩
      have ⟨le, there⟩ := ih ((c.newLocation none).push (.var c.next)) w mem
      exact ⟨Nat.le_of_succ_le le, there⟩
    | some x =>
      refine List.forall_mem_cons.2 ⟨⟨Nat.le_refl _, first _ rfl (named _)⟩, fun w mem => ?_⟩
      have ⟨le, there⟩ := ih (c.newLocation (c.value x)) w mem
      exact ⟨Nat.le_of_succ_le le, there⟩

/-- **They lie next to each other**, as the arguments of a term do in the usual heap. No other
operation makes a located term. -/
theorem State.locate_range (c : State F) (args : List (Option ℕ)) :
    (c.locate args).2 = List.range' c.next args.length := by
  induction args generalizing c with
  | nil => rfl
  | cons arg rest ih => cases arg <;> exact congrArg (c.next :: ·) (ih _)

theorem Grown.share (c : State F) (args : List (Option ℕ)) : Grown c (c.share args).1 := by
  induction args generalizing c with
  | nil => exact .refl c
  | cons arg rest ih =>
    cases arg with
    | none => exact ((Grown.new c none).trans (.push _ _)).trans (ih _)
    | some x =>
      cases found : c.value x with
      | some r => simpa only [State.share, found] using ih c
      | none => simpa only [State.share, found] using (Grown.new c none).trans (ih _)

/-- To share the arguments takes two kinds of steps too: a new variable, in a new register or in
none. Each argument is the value of a register at one of these states, or the new variable; `Q` says
what holds of it. -/
theorem State.share_induction {P : State F → Prop} {Q : State F → Ref F → Prop}
    (free : ∀ d, P d → P ((d.new none).push (.var d.next))) (unset : ∀ d, P d → P (d.new none))
    (value : ∀ d x r, some x ∈ args → P d → d.value x = some r → Q d r)
    (new : ∀ d, P d → Q (d.new none) (.var d.next))
    (grow : ∀ d e r, Grown d e → Q d r → Q e r) (start : P c) :
    P (c.share args).1 ∧ ∀ r ∈ (c.share args).2, Q (c.share args).1 r := by
  induction args generalizing c with
  | nil => exact ⟨start, nofun⟩
  | cons arg rest ih =>
    have later : ∀ {d : State F}, P d →
        P (d.share rest).1 ∧ ∀ r ∈ (d.share rest).2, Q (d.share rest).1 r :=
      ih (value := fun d x r mem => value d x r (List.mem_cons_of_mem _ mem))
    cases arg with
    | none =>
      obtain ⟨last, parts⟩ := later (free c start)
      exact ⟨last, List.forall_mem_cons.2
        ⟨grow _ _ _ ((Grown.push _ _).trans (.share _ rest)) (new c start), parts⟩⟩
    | some x =>
      cases found : c.value x with
      | some r =>
        obtain ⟨last, parts⟩ := later start
        simp only [State.share, found]
        exact ⟨last, List.forall_mem_cons.2
          ⟨grow _ _ _ (.share c rest) (value c x r List.mem_cons_self start found), parts⟩⟩
      | none =>
        obtain ⟨last, parts⟩ := later (unset c start)
        simp only [State.share, found]
        exact ⟨last, List.forall_mem_cons.2 ⟨grow _ _ _ (.share _ rest) (new c start), parts⟩⟩

end Grown

/-- A binding does nothing, or writes the value of the second register into the free variable of
the first. -/
theorem step_bind (c : State F) (x y : ℕ) :
    (step c (.bind x y)).1 = c ∧ written c (.bind x y) = none ∨
    ∃ v r, c.value x = some (.var v) ∧ c.value y = some r ∧ r ≠ .var v ∧
      written c (.bind x y) = some (v, true) ∧
      (step c (.bind x y)).1 = {c with heap := c.heap.write v (some r)} := by
  simp only [step, written]
  cases c.value x with
  | none => exact .inl ⟨rfl, rfl⟩
  | some a =>
    cases a with
    | shared => exact .inl ⟨rfl, rfl⟩
    | located => exact .inl ⟨rfl, rfl⟩
    | var v =>
      cases c.value y with
      | none => exact .inl ⟨rfl, rfl⟩
      | some r =>
        cases r with
        | shared => exact .inr ⟨v, _, rfl, rfl, nofun, rfl, rfl⟩
        | located => exact .inr ⟨v, _, rfl, rfl, nofun, rfl, rfl⟩
        | var w =>
          by_cases same : w = v
          · exact .inl ⟨by simp [same], by simp [same]⟩
          · exact .inr ⟨v, _, rfl, rfl, fun eq => same (Ref.var.inj eq), by simp [same],
              by simp [same]⟩

/-- An assignment does nothing, or writes into a location. -/
theorem step_assign (c : State F) (undone : Bool) (x i : ℕ) (y : Option ℕ) :
    (step c (.assign undone x i y)).1 = c ∧ written c (.assign undone x i y) = none ∨
    ∃ f cells w, c.value x = some (.located f cells) ∧ cells[i]? = some w ∧
      written c (.assign undone x i y) = some (w, undone) ∧
      (step c (.assign undone x i y)).1 =
        if undone then {c with heap := c.heap.write w (content c w y)}
        else {c with heap := ⟨Function.update c.heap.store w (content c w y), c.heap.log⟩} := by
  simp only [step, written]
  cases c.value x with
  | none => exact .inl ⟨rfl, rfl⟩
  | some a =>
    cases a with
    | var => exact .inl ⟨rfl, rfl⟩
    | shared => exact .inl ⟨rfl, rfl⟩
    | located f cells =>
      cases at_i : cells[i]? with
      | none => exact .inl ⟨by simp [at_i], by simp [at_i]⟩
      | some w => exact .inr ⟨f, cells, w, rfl, at_i, by simp [at_i], by simp [at_i]⟩

/-- Only an assignment writes for good, and it does not fail. -/
theorem assign_of_written {c : State F} {op : Op F} {w : ℕ}
    (wrote : written c op = some (w, false)) :
    (∃ x i y, op = .assign false x i y) ∧ (step c op).2 = .ok := by
  cases op with
  | bind x y =>
    rcases step_bind c x y with ⟨_, unwritten⟩ | ⟨v, r, _, _, _, wrote', _⟩
    · rw [unwritten] at wrote; cases wrote
    · rw [wrote'] at wrote; cases wrote
  | assign undone x i y =>
    simp only [written] at wrote
    split at wrote
    · next f cells value =>
      cases at_i : cells[i]? with
      | none => rw [at_i] at wrote; cases wrote
      | some w' =>
        rw [at_i] at wrote
        cases wrote
        exact ⟨⟨x, i, y, rfl⟩, by simp only [step, value, at_i]⟩
    · cases wrote
  | _ => cases wrote

theorem content_some {c : State F} {w : ℕ} {y : Option ℕ} {s : Ref F}
    (found : content c w y = some s) : ∃ x, y = some x ∧ c.value x = some s ∧ s ≠ .var w := by
  cases y with
  | none => simp [content] at found
  | some x =>
    refine ⟨x, rfl, ?_⟩
    simp only [content, Option.bind_some] at found
    cases value : c.value x with
    | none => simp [value] at found
    | some a =>
      cases a with
      | shared => simp only [value, Option.some.injEq] at found; subst found; exact ⟨rfl, nofun⟩
      | located => simp only [value, Option.some.injEq] at found; subst found; exact ⟨rfl, nofun⟩
      | var v =>
        by_cases same : v = w
        · simp [value, same] at found
        · simp only [value, same, ite_false, Option.some.injEq] at found
          subst found
          exact ⟨rfl, fun eq => same (Ref.var.inj eq)⟩

/-- What an operation does to a state: it only adds to it, writes with a record or without, saves,
retries, cuts, or puts a value where a retry leaves it alone. -/
inductive Effect (c : State F) (op : Op F) : State F → Prop
  | grown {d : State F} : written c op = none → Grown c d → Effect c op d
  | write {w : ℕ} {content : Option (Ref F)} : written c op = some (w, true) →
      Effect c op {c with heap := c.heap.write w content}
  | overwrite {w : ℕ} {content : Option (Ref F)} : written c op = some (w, false) →
      (∀ s, content = some s → op.stores.bind c.value = some s) →
      Effect c op {c with heap := ⟨Function.update c.heap.store w content, c.heap.log⟩}
  | save : op = .save → Effect c op {c with live := c.choice :: c.live}
  | retry {e : Choice F} {older : List (Choice F)} : op = .retry → c.live = e :: older →
      Effect c op {c.alternative e with live := older}
  | cut {n : ℕ} : op = .cut n → Effect c op {c with live := c.live.drop n}
  | put {k x : ℕ} {r : Ref F} : op = .put k x → c.value x = some r →
      Effect c op {c with kept := Function.update c.kept k (some r)}

theorem step_effect (c : State F) (op : Op F) : Effect c op (step c op).1 := by
  cases op with
  | fresh => exact .grown rfl ((Grown.new c none).trans (.push _ _))
  | build named f args =>
    cases named with
    | true => exact .grown rfl ((Grown.locate c args).trans (.push _ _))
    | false => exact .grown rfl ((Grown.share c args).trans (.push _ _))
  | bind x y =>
    rcases step_bind c x y with ⟨same, unwritten⟩ | ⟨v, r, _, _, _, wrote, eq⟩
    · rw [same]; exact .grown unwritten (.refl c)
    · rw [eq]; exact .write wrote
  | assign undone x i y =>
    rcases step_assign c undone x i y with ⟨same, unwritten⟩ | ⟨f, cells, w, _, _, wrote, eq⟩
    · rw [same]; exact .grown unwritten (.refl c)
    · rw [eq]
      cases undone with
      | true => exact .write wrote
      | false =>
        refine .overwrite wrote fun s found => ?_
        obtain ⟨x', rfl, value, _⟩ := content_some found
        exact value
  | arg x i =>
    refine .grown rfl ?_
    simp only [step]
    repeat' split
    all_goals first | exact .push _ _ | exact .refl c
  | look | same | older => exact .grown rfl (.refl c)
  | save => exact .save rfl
  | retry =>
    simp only [step]
    split
    · exact .grown rfl (.refl c)
    · next live => exact .retry rfl live
  | cut n => exact .cut rfl
  | put k x =>
    simp only [step]
    split
    · next value => exact .put rfl value
    · exact .grown rfl (.refl c)
  | get k =>
    refine .grown rfl ?_
    simp only [step]
    split
    · exact .push _ _
    · exact .refl c

section Effect

variable {c d : State F} {op : Op F}

theorem Effect.next_le (effect : Effect c op d) : c.next ≤ d.next := by
  cases effect with
  | grown _ grown => exact grown.next
  | _ => exact Nat.le_refl _

theorem Effect.length_le (effect : Effect c op d) (not_retry : op ≠ .retry) :
    c.heap.log.length ≤ d.heap.log.length := by
  cases effect with
  | grown _ grown => exact Nat.le_of_eq (congrArg List.length grown.log).symm
  | write => simp only [Logged.write, List.length_append]; exact Nat.le_add_right _ _
  | retry same => exact (not_retry same).elim
  | _ => exact Nat.le_refl _

theorem Effect.same_live (effect : Effect c op d) (save : op ≠ .save) (retry : op ≠ .retry)
    (cut : ∀ n, op ≠ .cut n) : d.live = c.live := by
  cases effect with
  | grown _ grown => exact grown.live
  | save same => exact (save same).elim
  | retry same => exact (retry same).elim
  | cut same => exact (cut _ same).elim
  | _ => rfl

theorem Effect.of_written (effect : Effect c op d) {w : ℕ} (wrote : written c op = some (w, true)) :
    ∃ s, d = {c with heap := c.heap.write w s} := by
  cases effect with
  | grown unwritten => rw [unwritten] at wrote; cases wrote
  | write wrote' => rw [wrote'] at wrote; cases wrote; exact ⟨_, rfl⟩
  | overwrite wrote' => rw [wrote'] at wrote; cases wrote
  | save same | retry same | cut same | put same => rw [same] at wrote; cases wrote

/-- A write makes no new variable. -/
theorem Effect.next_of_written (effect : Effect c op d) {write : ℕ × Bool}
    (wrote : written c op = some write) : d.next = c.next := by
  cases effect with
  | grown unwritten => rw [unwritten] at wrote; cases wrote
  | retry same => rw [same] at wrote; cases wrote
  | _ => rfl

end Effect

/-! ## What a retry finds in a variable -/

/-- The alternative that a save in `c` makes is there after every part of `ops`. -/
def Stays (c : State F) (ops : List (Op F)) : Prop :=
  ∀ first last, ops = first ++ last → (c.choice :: c.live) <:+ (after c (.save :: first)).live

/-- At the end of `ops` it is the newest one, so that the next retry takes it. -/
def Newest (c : State F) (ops : List (Op F)) : Prop :=
  (after c (.save :: ops)).live = c.choice :: c.live

section Retry

variable {c : State F}

theorem after_retry (c : State F) {ops : List (Op F)} {e : Choice F} {older : List (Choice F)}
    (live : (after c ops).live = e :: older) :
    after c (ops ++ [.retry]) = {(after c ops).alternative e with live := older} := by
  rw [after_append]
  show (step (after c ops) .retry).1 = _
  simp only [step, live]

/-- **What an alternative finds in an allocated variable changes only by a write that lasts.** Its
mark is `m`, and the newest alternative is no older. -/
theorem Effect.seen_eq {d : State F} {op : Op F} (effect : Effect c op d) {m v : ℕ}
    (allocated : v < c.next) (inside : m ≤ c.heap.log.length)
    (newest : ∀ e older, c.live = e :: older → m ≤ e.mark)
    (unassigned : written c op ≠ some (v, false)) : seen d.heap m v = seen c.heap m v := by
  cases effect with
  | grown _ grown => exact seen_congr_at grown.log (grown.store v allocated)
  | write => exact congrFun (seen_write _ _ inside) v
  | overwrite wrote => exact seen_overwrite_of_ne _ _ fun eq => unassigned (by rw [wrote, eq])
  | retry _ popped => exact congrFun (seen_rollback _ (newest _ _ popped)) v
  | save | cut | put => rfl

/-- `d` lies in the branch that a save in `c` opened: the alternative saved there is still there,
below newer ones, and the log below its mark is as it was. -/
structure InBranch (c d : State F) : Prop where
  next : c.next ≤ d.next
  longer : c.heap.log.length ≤ d.heap.log.length
  log : d.heap.log.take c.heap.log.length = c.heap.log
  live : ∃ newer, d.live = newer ++ c.choice :: c.live ∧ ∀ e ∈ newer, c.heap.log.length ≤ e.mark

/-- An alternative that is retried within the branch is newer than the branch. -/
theorem InBranch.popped {d : State F} (branch : InBranch c d) {e : Choice F}
    {older : List (Choice F)} (live : d.live = e :: older)
    (stays : (c.choice :: c.live) <:+ older) :
    c.heap.log.length ≤ e.mark ∧ ∃ newer, older = newer ++ c.choice :: c.live ∧
      ∀ e ∈ newer, c.heap.log.length ≤ e.mark := by
  obtain ⟨newer, live', marks⟩ := branch.live
  rw [live'] at live
  cases newer with
  | nil =>
    obtain ⟨_, rfl⟩ := List.cons.inj live
    exact absurd stays.length_le (Nat.not_succ_le_self _)
  | cons e' newer =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj live
    exact ⟨marks _ (.head _), newer, rfl, fun e mem => marks e (.tail _ mem)⟩

theorem InBranch.of_effect {d d' : State F} {op : Op F} (branch : InBranch c d)
    (effect : Effect d op d') (stays : (c.choice :: c.live) <:+ d'.live) : InBranch c d' := by
  have ⟨next, longer, log, newer, live, marks⟩ := branch
  cases effect with
  | grown _ grown =>
    exact ⟨Nat.le_trans next grown.next, by rw [grown.log]; exact longer,
      by rw [grown.log]; exact log, newer, by rw [grown.live, live], marks⟩
  | write _ =>
    refine ⟨next, ?_, ?_, newer, live, marks⟩
    · simp only [Logged.write, List.length_append]
      omega
    · rw [Logged.write, List.take_append_of_le_length longer, log]
  | overwrite | put => exact ⟨next, longer, log, newer, live, marks⟩
  | save _ =>
    exact ⟨next, longer, log, d.choice :: newer, by rw [live]; rfl,
      List.forall_mem_cons.2 ⟨longer, marks⟩⟩
  | @retry e older _ popped =>
    obtain ⟨mark, newer, live, marks⟩ := branch.popped popped stays
    refine ⟨next, ?_, ?_, newer, live, marks⟩
    · simp only [State.alternative, Logged.rollback, List.length_take]
      omega
    · rw [State.alternative, Logged.rollback, List.take_take, Nat.min_eq_left mark, log]
  | @cut n _ =>
    refine ⟨next, longer, log, newer.drop n, ?_, fun e mem => marks e (List.mem_of_mem_drop mem)⟩
    have := stays.length_le
    simp only [live, List.length_cons, List.length_drop, List.length_append] at this
    simp only [live]
    exact List.drop_append_of_le_length (by omega)

/-- What holds at the save, and is kept by every step while the alternative is there, holds at the
end of the branch. -/
theorem branch_induction {ops : List (Op F)} {P : State F → Prop} (stays : Stays c ops)
    (start : P (step c .save).1)
    (keep : ∀ first op rest, ops = first ++ op :: rest → InBranch c (after c (.save :: first)) →
      (c.choice :: c.live) <:+ (step (after c (.save :: first)) op).1.live →
      P (after c (.save :: first)) → P (step (after c (.save :: first)) op).1) :
    InBranch c (after c (.save :: ops)) ∧ P (after c (.save :: ops)) := by
  refine after_induction (c := (step c .save).1) (P := fun _ d => InBranch c d ∧ P d) ops
    ⟨⟨Nat.le_refl _, Nat.le_refl _, List.take_length, [], rfl, nofun⟩, start⟩ ?_
  intro first op rest split ⟨branch, holds⟩
  have there : (c.choice :: c.live) <:+ (step (after (step c .save).1 first) op).1.live := by
    have := stays (first ++ [op]) rest (by rw [split, List.append_assoc]; rfl)
    rwa [after_cons, after_append] at this
  exact ⟨branch.of_effect (step_effect _ op) there, keep first op rest split branch there holds⟩

/-- **What a retry undoes.** A variable that was only written in the way a retry undoes holds after
the retry what it held at the save. -/
theorem undone_writes (c : State F) (ops : List (Op F)) (w : ℕ) (allocated : w < c.next)
    (stays : Stays c ops) (newest : Newest c ops)
    (unwritten : Unwritten (step c .save).1 ops w false) :
    (after c (.save :: ops ++ [.retry])).heap.store w = c.heap.store w := by
  rw [after_retry c newest]
  refine (branch_induction (P := fun d => seen d.heap c.heap.log.length w = c.heap.store w) stays
    (congrFun (seen_length c.heap) w) ?_).2
  intro first op rest split branch _ same
  refine ((step_effect _ op).seen_eq (Nat.lt_of_lt_of_le allocated branch.next) branch.longer
    (fun e older live => ?_) (unwritten first op rest split)).trans same
  obtain ⟨newer, live', marks⟩ := branch.live
  rw [live'] at live
  cases newer with
  | nil => obtain ⟨rfl, _⟩ := List.cons.inj live; exact Nat.le_refl _
  | cons e' newer => obtain ⟨rfl, _⟩ := List.cons.inj live; exact marks _ (.head _)

/-- **What a retry keeps.** A variable that was only written for good holds after the retry what it
held before it. -/
theorem lasting_writes (c : State F) (ops : List (Op F)) (w : ℕ) (newest : Newest c ops)
    (unwritten : Unwritten (step c .save).1 ops w true) :
    (after c (.save :: ops ++ [.retry])).heap.store w =
      (after c (.save :: ops)).heap.store w := by
  rw [after_retry c newest]
  refine seen_of_unrecorded _ ?_
  refine after_induction (c := (step c .save).1)
    (P := fun _ d => ∀ record ∈ d.heap.log.drop c.heap.log.length, record.1 ≠ w) ops
    (by simp [step]) ?_
  intro first op rest split unrecorded
  have kept := unwritten first op rest split
  have effect := step_effect (after (step c .save).1 first) op
  generalize (step (after (step c .save).1 first) op).1 = d' at effect ⊢
  generalize after (step c .save).1 first = d at unrecorded kept effect
  cases effect with
  | grown _ grown => rw [grown.log]; exact unrecorded
  | write wrote =>
    intro record mem
    simp only [Logged.write, List.drop_append, List.mem_append] at mem
    rcases mem with mem | mem
    · exact unrecorded record mem
    · rw [List.mem_singleton.1 (List.mem_of_mem_drop mem)]
      exact fun eq => kept (by rw [wrote, ← eq])
  | retry _ _ =>
    exact fun record mem => unrecorded record (Logged.mem_above_rollback restore _ mem)
  | overwrite | save | cut | put => exact unrecorded

/-- A run allocates; it never takes a variable back, and never turns one into a location. -/
theorem after_location (c : State F) (ops : List (Op F)) :
    c.next ≤ (after c ops).next ∧ ∀ v < c.next, (after c ops).location v = c.location v := by
  refine after_induction (P := fun _ d => c.next ≤ d.next ∧ ∀ v < c.next,
    d.location v = c.location v) ops ⟨Nat.le_refl _, fun _ _ => rfl⟩ ?_
  intro first op rest _ ⟨le, same⟩
  have effect := step_effect (after c first) op
  generalize (step (after c first) op).1 = d' at effect ⊢
  generalize after c first = d at le same effect
  cases effect with
  | grown _ grown =>
    exact ⟨Nat.le_trans le grown.next, fun v lt =>
      (grown.location v (Nat.lt_of_lt_of_le lt le)).trans (same v lt)⟩
  | _ => exact ⟨le, same⟩

end Retry

/-! ## What a state speaks of -/

/-- **The state speaks only of the variables of `reads`**, and names only those of `assigns` as the
arguments of located terms: in what the computation holds, and in what it finds in these variables.
They are allocated. -/
structure State.Speaks (c : State F) (reads assigns : ℕ → Prop) : Prop where
  allocated : ∀ v, reads v → v < c.next
  store : ∀ v r, reads v → c.heap.store v = some r → r.Within reads assigns
  regs : ∀ r ∈ c.regs, r.Within reads assigns
  kept : ∀ k r, c.kept k = some r → r.Within reads assigns

/-- **`d` goes on from `c`**, which speaks of `reads` and `assigns`: besides these it speaks of new
variables only. And what a new variable holds speaks of variables that are older than this one. -/
structure State.GoesOn (c : State F) (reads assigns : ℕ → Prop) (d : State F) : Prop where
  next : c.next ≤ d.next
  speaks : d.Speaks (fun v => reads v ∨ c.next ≤ v ∧ v < d.next)
    fun v => assigns v ∨ c.next ≤ v ∧ d.location v = true
  older : ∀ v r, c.next ≤ v → v < d.next → d.heap.store v = some r →
    r.Within (· < v) fun _ => True

section Speaks

variable {c d : State F} {reads assigns reads' assigns' : ℕ → Prop} {r : Ref F} {op : Op F}

theorem State.Speaks.congr (speaks : c.Speaks reads assigns) (same : ∀ v, reads v ↔ reads' v)
    (assign : ∀ v, reads v → assigns v → assigns' v) : c.Speaks reads' assigns' :=
  have mono {r : Ref F} (within : r.Within reads assigns) : r.Within reads' assigns' :=
    within.mono (fun v => (same v).1) assign
  ⟨fun v h => speaks.allocated v ((same v).2 h),
    fun v r h found => mono (speaks.store v r ((same v).2 h) found),
    fun r mem => mono (speaks.regs r mem), fun k r found => mono (speaks.kept k r found)⟩

/-- So the computation reads nothing else. -/
theorem State.Speaks.of_reads (speaks : c.Speaks reads assigns) (read : Reads c r) :
    r.Within reads assigns := by
  rcases read with ⟨s, mem, reaches⟩ | ⟨k, s, found, reaches⟩
  · exact reaches.within speaks.store (speaks.regs s mem)
  · exact reaches.within speaks.store (speaks.kept k s found)

theorem State.Speaks.deref (speaks : c.Speaks reads assigns) (within : r.Within reads assigns) :
    (c.deref r).Within reads assigns :=
  chase_within speaks.store _ _ within

theorem State.Speaks.value (speaks : c.Speaks reads assigns) {x : ℕ} (found : c.value x = some r) :
    r.Within reads assigns := by
  obtain ⟨s, at_x, rfl⟩ := Option.map_eq_some_iff.1 found
  exact speaks.deref (speaks.regs s (List.mem_of_getElem? at_x))

/-- What an operation writes is among it, and what it writes for good is an argument. -/
theorem State.Speaks.of_written (speaks : c.Speaks reads assigns) {w : ℕ} {undone : Bool}
    (wrote : written c op = some (w, undone)) : reads w ∧ (undone = false → assigns w) := by
  cases op with
  | bind x y =>
    rcases step_bind c x y with ⟨_, unwritten⟩ | ⟨v, r, first, _, _, wrote', _⟩
    · rw [unwritten] at wrote; cases wrote
    · rw [wrote'] at wrote
      cases wrote
      cases speaks.value first with
      | var h => exact ⟨h, nofun⟩
  | assign undone' x i y =>
    rcases step_assign c undone' x i y with ⟨_, unwritten⟩ | ⟨f, cells, w', value, at_i, wrote', _⟩
    · rw [unwritten] at wrote; cases wrote
    · rw [wrote'] at wrote
      cases wrote
      cases speaks.value value with
      | located all =>
        have both := all _ (List.mem_of_getElem? at_i)
        exact ⟨both.1, fun _ => both.2⟩
  | _ => cases wrote

theorem State.Speaks.push (speaks : c.Speaks reads assigns) (within : r.Within reads assigns) :
    (c.push r).Speaks reads assigns :=
  { speaks with
    regs := fun s mem => (List.mem_append.1 mem).elim (speaks.regs s) fun mem =>
      List.mem_singleton.1 mem ▸ within }

theorem State.Speaks.overwrite (speaks : c.Speaks reads assigns) (w : ℕ) {content : Option (Ref F)}
    (within : ∀ s, content = some s → s.Within reads assigns)
    (log : List ((_ : ℕ) × Option (Ref F))) :
    State.Speaks {c with heap := ⟨Function.update c.heap.store w content, log⟩} reads assigns :=
  { speaks with
    store := fun v r h found => by
      have found : Function.update c.heap.store w content v = some r := found
      by_cases same : v = w
      · subst same
        rw [Function.update_self] at found
        exact within r found
      · rw [Function.update_of_ne same] at found
        exact speaks.store v r h found }

/-- What was found in a register is kept. -/
theorem State.Speaks.put (speaks : c.Speaks reads assigns) (k : ℕ) (within : r.Within reads assigns) :
    State.Speaks {c with kept := Function.update c.kept k (some r)} reads assigns :=
  { speaks with
    kept := fun k' s found => by
      have found : Function.update c.kept k (some r) k' = some s := found
      by_cases same : k' = k
      · subst same
        rw [Function.update_self] at found
        exact Option.some.inj found ▸ within
      · rw [Function.update_of_ne same] at found
        exact speaks.kept k' s found }

/-- Without a new variable. -/
theorem State.Speaks.goesOn (speaks : d.Speaks reads assigns) (next : d.next = c.next) :
    c.GoesOn reads assigns d where
  next := Nat.le_of_eq next.symm
  speaks := speaks.congr (fun _ => ⟨.inl, fun h => h.elim id fun ⟨le, lt⟩ =>
    absurd (next ▸ lt) (Nat.not_lt.2 le)⟩) fun _ _ => .inl
  older _ _ le lt := absurd (next ▸ lt) (Nat.not_lt.2 le)

theorem State.GoesOn.push (goes : c.GoesOn reads assigns d)
    (within : r.Within (fun v => reads v ∨ c.next ≤ v ∧ v < d.next)
      fun v => assigns v ∨ c.next ≤ v ∧ d.location v = true) : c.GoesOn reads assigns (d.push r) :=
  ⟨goes.next, goes.speaks.push within, goes.older⟩

/-- With one more variable, a location or not. -/
theorem State.GoesOn.allocate (goes : c.GoesOn reads assigns d) {content : Option (Ref F)}
    (within : ∀ s, content = some s → s.Within (fun v => reads v ∨ c.next ≤ v ∧ v < d.next)
      fun v => assigns v ∨ c.next ≤ v ∧ d.location v = true) {location : ℕ → Bool}
    (same : ∀ v < d.next, location v = d.location v) :
    c.GoesOn reads assigns {d.new content with location := location} := by
  have ⟨next, speaks, older⟩ := goes
  have grow {r : Ref F} (within : r.Within (fun v => reads v ∨ c.next ≤ v ∧ v < d.next)
      fun v => assigns v ∨ c.next ≤ v ∧ d.location v = true) :
      r.Within (fun v => reads v ∨ c.next ≤ v ∧ v < d.next + 1)
        fun v => assigns v ∨ c.next ≤ v ∧ location v = true :=
    within.mono (fun _ => .imp_right fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩) fun v h =>
      .imp_right fun a => ⟨a.1, (same v (speaks.allocated v h)).trans a.2⟩
  have old {v : ℕ} (ne : v ≠ d.next) : Function.update d.heap.store d.next content v = d.heap.store v :=
    Function.update_of_ne ne _ _
  refine ⟨Nat.le_succ_of_le next, ⟨fun v h => h.elim
    (fun h => Nat.lt_succ_of_lt (speaks.allocated v (.inl h))) And.right, fun v r h found => ?_,
    fun r mem => grow (speaks.regs r mem), fun k r found => grow (speaks.kept k r found)⟩,
    fun v r le lt found => ?_⟩
  · have found : Function.update d.heap.store d.next content v = some r := found
    by_cases new : v = d.next
    · subst new
      rw [Function.update_self] at found
      exact grow (within r found)
    · rw [old new] at found
      exact grow (speaks.store v r (h.imp_right fun h =>
        ⟨h.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h.2) new⟩) found)
  · have found : Function.update d.heap.store d.next content v = some r := found
    by_cases new : v = d.next
    · subst new
      rw [Function.update_self] at found
      exact (within r found).mono speaks.allocated fun _ _ _ => trivial
    · rw [old new] at found
      exact older v r le (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) new) found

/-- **So does every operation but a retry**, whatever the variables of `reads` are. -/
theorem State.Speaks.of_step (speaks : c.Speaks reads assigns) (not_retry : op ≠ .retry) :
    c.GoesOn reads assigns (step c op).1 := by
  have same : c.GoesOn reads assigns c := speaks.goesOn rfl
  have free {d : State F} (goes : c.GoesOn reads assigns d) {location : ℕ → Bool}
      (same : ∀ v < d.next, location v = d.location v) :
      c.GoesOn reads assigns (State.push {d.new none with location := location} (.var d.next)) :=
    (goes.allocate (content := none) nofun same).push (.var (.inr ⟨goes.next, Nat.lt_succ_self _⟩))
  cases op with
  | fresh => exact free same fun _ _ => rfl
  | build named f args =>
    cases named with
    | true =>
      have goes : c.GoesOn reads assigns (c.locate args).1 := State.locate_induction
        (P := c.GoesOn reads assigns) (fun d goes => free goes (Grown.newLocation d none).location)
        (fun d x _ goes => goes.allocate (fun _ => goes.speaks.value)
          (Grown.newLocation d (d.value x)).location) same
      exact goes.push (.located fun w mem => have ⟨le, lt, location⟩ := c.locate_cells args w mem
        ⟨.inr ⟨le, lt⟩, .inr ⟨le, location⟩⟩)
    | false =>
      obtain ⟨goes, parts⟩ := State.share_induction (args := args) (P := c.GoesOn reads assigns)
        (Q := fun d r => r.Within (fun v => reads v ∨ c.next ≤ v ∧ v < d.next)
          fun v => assigns v ∨ c.next ≤ v ∧ d.location v = true)
        (fun _ goes => free goes fun _ _ => rfl)
        (fun _ goes => goes.allocate (content := none) nofun fun _ _ => rfl)
        (fun _ _ _ _ goes found => goes.speaks.value found)
        (fun _ goes => .var (.inr ⟨goes.next, Nat.lt_succ_self _⟩))
        (fun d e r grown within => within.mono
          (fun _ => .imp_right fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 grown.next⟩) fun v h =>
            .imp_right fun a => ⟨a.1, (grown.location v (h.elim (fun h =>
              absurd (speaks.allocated v h) (Nat.not_lt.2 a.1)) And.right)).trans a.2⟩) same
      exact goes.push (.shared parts)
  | bind x y =>
    rcases step_bind c x y with ⟨eq, _⟩ | ⟨v, r, _, second, _, _, eq⟩
    · rwa [eq]
    · rw [eq]
      exact (speaks.overwrite v (fun s eq => Option.some.inj eq ▸ speaks.value second) _).goesOn rfl
  | assign undone x i y =>
    rcases step_assign c undone x i y with ⟨eq, _⟩ | ⟨f, cells, w, _, _, _, eq⟩
    · rwa [eq]
    · rw [eq]
      have within : ∀ s, content c w y = some s → s.Within reads assigns := fun s found =>
        let ⟨_, _, value, _⟩ := content_some found
        speaks.value value
      cases undone <;> exact (speaks.overwrite w within _).goesOn rfl
  | arg x i =>
    simp only [step]
    split
    · next f cells value =>
      split
      · next w at_i =>
        cases speaks.value value with
        | located parts =>
          exact (speaks.push (speaks.deref (.var (parts w (List.mem_of_getElem? at_i)).1))).goesOn rfl
      · exact same
    · next f args value =>
      split
      · next r at_i =>
        cases speaks.value value with
        | shared parts =>
          exact (speaks.push (speaks.deref (parts r (List.mem_of_getElem? at_i)))).goesOn rfl
      · exact same
    · exact same
  | look | same | older => exact same
  | save | cut => exact State.Speaks.goesOn { speaks with } rfl
  | retry => exact (not_retry rfl).elim
  | put k x =>
    simp only [step]
    split
    · next value => exact (speaks.put k (speaks.value value)).goesOn rfl
    · exact same
  | get k =>
    simp only [step]
    split
    · next found => exact (speaks.push (speaks.deref (speaks.kept k _ found))).goesOn rfl
    · exact same

end Speaks

/-! ## Allocated variables and locations -/

/-- The variables in `r` are allocated, and the arguments of its located terms are locations. -/
def State.Named (c : State F) (r : Ref F) : Prop := r.Within (· < c.next) (c.location · = true)

/-- **An assignment always meets a location.** What the computation holds, what it finds in
allocated variables and what its log has speaks of allocated variables only, and names locations as
the arguments of its located terms. Every operation but a retry keeps this (`Located.of_step`). -/
structure Located (c : State F) : Prop extends c.Speaks (· < c.next) (c.location · = true) where
  log : ∀ record ∈ c.heap.log, record.1 < c.next ∧ ∀ r, record.2 = some r → c.Named r

/-- So does what the saved alternatives hold. Every operation keeps this (`AllLocated.of_step`). -/
structure AllLocated (c : State F) : Prop extends Located c where
  live : ∀ e ∈ c.live, ∀ r ∈ e.regs, c.Named r

section Located

variable {c d : State F} {r t : Ref F}

theorem State.Named.grow (named : c.Named r) (grown : Grown c d) : d.Named r :=
  Ref.Within.mono named (fun _ lt => Nat.lt_of_lt_of_le lt grown.next)
    fun v lt location => (grown.location v lt).trans location

theorem AllLocated.empty : AllLocated ({} : State F) :=
  ⟨⟨⟨fun _ => id, nofun, nofun, nofun⟩, nofun⟩, nofun⟩

theorem Located.push (located : Located c) (named : c.Named r) : Located (c.push r) :=
  { located.toSpeaks.push named with log := located.log }

theorem Located.overwrite (located : Located c) (w : ℕ) {content : Option (Ref F)}
    (named : ∀ s, content = some s → c.Named s) :
    Located {c with heap := ⟨Function.update c.heap.store w content, c.heap.log⟩} :=
  { located.toSpeaks.overwrite w named c.heap.log with log := located.log }

/-- An alternative finds its contents in the store or in the log. -/
theorem Located.alternative (located : Located c) {e : Choice F}
    (named : ∀ r ∈ e.regs, c.Named r) : Located (c.alternative e) where
  allocated _ := id
  store v r lt found := (seen_origin found).elim (located.store v r lt)
    fun ⟨record, mem, _, eq⟩ => (located.log record (List.mem_of_mem_drop mem)).2 r eq
  log record mem := located.log record (List.mem_of_mem_take mem)
  regs := named
  kept := located.kept

/-- What was made by operations that go on from `c` is located. -/
theorem Located.of_goesOn (located : Located c)
    (goes : c.GoesOn (· < c.next) (fun v => v < c.next ∧ c.location v = true) d)
    (location : ∀ v < c.next, d.location v = c.location v)
    (log : ∀ record ∈ d.heap.log, record ∈ c.heap.log ∨ record.1 < c.next ∧
      record.2 = c.heap.store record.1) : Located d := by
  have named {r : Ref F} (named : c.Named r) : d.Named r := Ref.Within.mono named
    (fun _ lt => Nat.lt_of_lt_of_le lt goes.next) fun v lt eq => (location v lt).trans eq
  refine ⟨goes.speaks.congr (fun v => ⟨fun h => h.elim (Nat.lt_of_lt_of_le · goes.next) And.right,
    fun lt => (Nat.lt_or_ge v c.next).imp_right (⟨·, lt⟩)⟩) fun v _ h => h.elim
      (fun h => (location v h.1).trans h.2) And.right, fun record mem => ?_⟩
  rcases log record mem with old | ⟨lt, eq⟩
  · have ⟨lt, all⟩ := located.log record old
    exact ⟨Nat.lt_of_lt_of_le lt goes.next, fun r found => named (all r found)⟩
  · exact ⟨Nat.lt_of_lt_of_le lt goes.next, fun r found =>
      named (located.store _ r lt (eq.symm.trans found))⟩

/-- With one more variable, a location or not. -/
theorem Located.allocate (located : Located c) {content : Option (Ref F)}
    (named : ∀ s, content = some s → c.Named s) {location : ℕ → Bool}
    (same : ∀ v < c.next, location v = c.location v) :
    Located {c.new content with location := location} :=
  have speaks := located.toSpeaks.congr (fun _ => Iff.rfl) fun _ => And.intro
  located.of_goesOn ((speaks.goesOn rfl).allocate (fun s found => (named s found).mono
    (fun _ => .inl) fun _ lt h => .inl ⟨lt, h⟩) same) same fun _ => .inl

theorem Located.of_step (located : Located c) {op : Op F} (not_retry : op ≠ .retry) :
    Located (step c op).1 := by
  refine located.of_goesOn ((located.toSpeaks.congr (fun _ => Iff.rfl) fun _ => And.intro).of_step
    not_retry) (after_location c [op]).2 fun record mem => ?_
  have effect := step_effect c op
  generalize (step c op).1 = d at effect mem
  cases effect with
  | grown _ grown => exact .inl (grown.log ▸ mem)
  | write wrote =>
    refine (List.mem_append.1 mem).imp_right fun mem => ?_
    rw [List.mem_singleton.1 mem]
    exact ⟨(located.of_written wrote).1, rfl⟩
  | retry same => exact (not_retry same).elim
  | _ => exact .inl mem

theorem AllLocated.of_step (all : AllLocated c) (op : Op F) : AllLocated (step c op).1 := by
  by_cases retry : op = .retry
  · subst retry
    simp only [step]
    split
    · exact all
    · next e older live =>
      obtain ⟨regs, rest⟩ := List.forall_mem_cons.1 (live ▸ all.live)
      exact { all.alternative regs with live := rest }
  · refine ⟨all.toLocated.of_step retry, ?_⟩
    have effect := step_effect c op
    generalize (step c op).1 = d at effect ⊢
    cases effect with
    | grown _ grown => exact fun e mem r at_r => (all.live e (grown.live ▸ mem) r at_r).grow grown
    | write | overwrite | put => exact all.live
    | save => exact List.forall_mem_cons.2 ⟨all.regs, all.live⟩
    | cut => exact fun e mem => all.live e (List.mem_of_mem_drop mem)
    | retry same => exact (retry same).elim

theorem AllLocated.after (all : AllLocated c) (ops : List (Op F)) : AllLocated (after c ops) :=
  after_induction (P := fun _ d => AllLocated d) ops all fun _ op _ _ all => all.of_step op

end Located

/-! ## Following ends when the newer variable refers to the older -/

/-- The operation makes no variable refer to a newer one: of two free variables it binds the newer
to the older. A newer free variable can still be given to a location. The program frees the
location, reads it, and binds the variable to it. That is for an assignment that a retry undoes. For
a lasting one the retry would take the binding back; there the variable has to be a location too
(`Controls.lasting_newer`). -/
def NewerToOlder (c : State F) : Op F → Prop
  | .bind x y => ∀ v w, c.value x = some (.var v) → c.value y = some (.var w) → w ≤ v
  | .assign _ x i y => ∀ f cells w v, c.value x = some (.located f cells) → cells[i]? = some w →
      content c w y = some (.var v) → v < w
  | _ => True

/-- Every variable that refers to a variable refers to an older one, in the records too. -/
structure Ordered (H : Keyed fun _ : ℕ => Option (Ref F)) : Prop where
  store : ∀ v w, H.store v = some (.var w) → w < v
  log : ∀ record ∈ H.log, ∀ w, record.2 = some (.var w) → w < record.1

section Ordered

variable {H : Keyed fun _ : ℕ => Option (Ref F)} {c : State F}

theorem Ordered.update (ordered : Ordered H) (w : ℕ) {content : Option (Ref F)}
    (lower : ∀ v, content = some (.var v) → v < w) :
    Ordered ⟨Function.update H.store w content, H.log⟩ :=
  ⟨fun v u found => by
    have found : Function.update H.store w content v = some (.var u) := found
    by_cases same : v = w
    · subst same
      rw [Function.update_self] at found
      exact lower u found
    · rw [Function.update_of_ne same] at found
      exact ordered.store v u found, ordered.log⟩

theorem Ordered.write (ordered : Ordered H) (w : ℕ) {content : Option (Ref F)}
    (lower : ∀ v, content = some (.var v) → v < w) : Ordered (H.write w content) :=
  ⟨(ordered.update w lower).store, fun record mem u found => by
    rcases List.mem_append.1 mem with mem | mem
    · exact ordered.log record mem u found
    · rw [List.mem_singleton.1 mem] at found ⊢
      exact ordered.store w u found⟩

theorem Ordered.rollback (ordered : Ordered H) (m : ℕ) : Ordered (H.rollback restore m) :=
  ⟨fun v u found => (seen_origin found).elim (ordered.store v u) fun ⟨record, mem, same, eq⟩ =>
      same ▸ ordered.log record (List.mem_of_mem_drop mem) u eq,
    fun record mem => ordered.log record (List.mem_of_mem_take mem)⟩

/-- A term that is built refers to older variables only. -/
theorem Ordered.of_step (located : Located c) (ordered : Ordered c.heap) {op : Op F}
    (down : NewerToOlder c op) : Ordered (step c op).1.heap := by
  cases op with
  | fresh => exact ordered.update c.next nofun
  | build named f args =>
    cases named with
    | true =>
      exact (State.locate_induction (P := fun d => Located d ∧ Ordered d.heap)
        (fun d ⟨located, ordered⟩ => ⟨(located.allocate (content := none) nofun
          (Grown.newLocation d none).location).push (.var (Nat.lt_succ_self _)),
          ordered.update d.next nofun⟩)
        (fun d x _ ⟨located, ordered⟩ => ⟨located.allocate (fun _ => located.value)
          (Grown.newLocation d (d.value x)).location, ordered.update d.next fun v found => by
            cases located.value found with
            | var lt => exact lt⟩) ⟨located, ordered⟩).2
    | false =>
      exact (State.share_induction (P := fun d => Ordered d.heap) (Q := fun _ _ => True)
        (fun d ordered => ordered.update d.next nofun)
        (fun d ordered => ordered.update d.next nofun)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) ordered).1
  | bind x y =>
    rcases step_bind c x y with ⟨same, _⟩ | ⟨v, r, first, second, ne, _, eq⟩
    · rwa [same]
    · rw [eq]
      refine ordered.write v fun w found => ?_
      obtain rfl := Option.some.inj found
      exact Nat.lt_of_le_of_ne (down v w first second) fun same => ne (by rw [same])
  | assign undone x i y =>
    rcases step_assign c undone x i y with ⟨same, _⟩ | ⟨f, cells, w, value, at_i, _, eq⟩
    · rwa [same]
    · rw [eq]
      cases undone with
      | true => exact ordered.write w (down f cells w · value at_i)
      | false => exact ordered.update w (down f cells w · value at_i)
  | arg x i =>
    simp only [step]
    repeat' split
    all_goals exact ordered
  | retry =>
    simp only [step]
    split
    · exact ordered
    · exact ordered.rollback _
  | put k x => simp only [step]; split <;> exact ordered
  | get k => simp only [step]; split <;> exact ordered
  | look | same | older | save | cut => exact ordered

/-- Every step goes to an older variable, so the way has an end. -/
theorem Ordered.leads (ordered : Ordered H) (r : Ref F) : ∃ l t, Leads H.store r l t := by
  cases r with
  | shared f args => exact ⟨[], _, .shared⟩
  | located f cells => exact ⟨[], _, .located⟩
  | var v =>
    induction v using Nat.strongRecOn with
    | ind v ih =>
      cases found : H.store v with
      | none => exact ⟨[], _, .free found⟩
      | some s =>
        cases s with
        | var w =>
          obtain ⟨l, t, path⟩ := ih w (ordered.store v w found)
          exact ⟨v :: l, t, .bound found path⟩
        | shared f args => exact ⟨[v], _, .bound found .shared⟩
        | located f cells => exact ⟨[v], _, .bound found .located⟩

/-- So following ends for every reader. -/
theorem Ordered.reader_leads (ordered : Ordered c.heap) {a : State F × ℕ} (mem : a ∈ readers c)
    (r : Ref F) : ∃ l t, Leads a.1.heap.store r l t := by
  rcases List.mem_cons.1 mem with rfl | mem
  · exact ordered.leads r
  · obtain ⟨e, _, rfl⟩ := List.mem_map.1 mem
    exact (ordered.rollback e.mark).leads r

theorem Ordered.of_after (all : AllLocated c) (ordered : Ordered c.heap) (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest → NewerToOlder (after c first) op) :
    Ordered (after c ops).heap :=
  after_induction (P := fun _ d => Ordered d.heap) ops ordered fun first op rest split ordered =>
    ordered.of_step (all.after first).toLocated (down first op rest split)

/-- So in such a program following ends all through the run. -/
theorem AllLocated.followingEnds (all : AllLocated c) (ordered : Ordered c.heap) (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (AssignableArguments.after c first) op) : FollowingEnds c ops := by
  rintro first ⟨last, rfl⟩ r _
  exact (ordered.of_after all first fun a op b split => down a op (b ++ last)
    (by rw [split, List.append_assoc]; rfl)).leads r

end Ordered

/-- **Following variables ends in every program that binds the newer variable to the older**, for
the computation and for every alternative, whatever the program stores for good. -/
theorem following_ends (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest → NewerToOlder (after {} first) op)
    (a : State F × ℕ) (mem : a ∈ readers (after {} ops)) (r : Ref F) :
    ∃ l t, Leads a.1.heap.store r l t :=
  (Ordered.of_after .empty ⟨nofun, nofun⟩ ops down).reader_leads mem r

theorem followingEnds_of_newerToOlder (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest → NewerToOlder (after {} first) op) :
    FollowingEnds {} ops := AllLocated.empty.followingEnds ⟨nofun, nofun⟩ ops down

/-! ## What a test said at the save

A machine that selects clauses by a test at the call wants to use the result at the retry. It may
where the test met no location: a retry gives every other variable back what it held at the save. -/

/-- Following `r` meets no location, on the way or at the end. -/
def MeetsNone (c : State F) (r : Ref F) : Prop :=
  ∀ l t, Leads c.heap.store r l t →
    (∀ v ∈ l, c.location v = false) ∧ ∀ v, t = .var v → c.location v = false

/-- The operation only reads, and meets no location. -/
def ReadsOutside (c : State F) : Op F → Prop
  | .look x => ∀ r, c.regs[x]? = some r → MeetsNone c r
  | .same x y | .older x y => (∀ r, c.regs[x]? = some r → MeetsNone c r) ∧
      ∀ r, c.regs[y]? = some r → MeetsNone c r
  | .arg x i => ∀ r, c.regs[x]? = some r → MeetsNone c r ∧
      (∀ f cells, c.deref r ≠ .located f cells) ∧
      ∀ f args s, c.deref r = .shared f args → args[i]? = some s → MeetsNone c s
  | _ => False

/-- So do all operations of the test. -/
def AllOutside : State F → List (Op F) → Prop
  | _, [] => True
  | c, op :: rest => ReadsOutside c op ∧ AllOutside (step c op).1 rest

/-- What the retried state `d` has of the saved state `c`. -/
structure Restored (c d : State F) : Prop where
  regs : d.regs = c.regs
  next : c.next ≤ d.next
  store : ∀ v < c.next, c.location v = false → d.heap.store v = c.heap.store v

section Restored

variable {c d : State F} {r : Ref F}

theorem Restored.deref (restored : Restored c d) (located : Located c) (named : c.Named r)
    {l : List ℕ} {t : Ref F} (path : Leads c.heap.store r l t) (outside : MeetsNone c r) :
    d.deref r = c.deref r := by
  obtain ⟨inside, last⟩ := path.within located.store named
  obtain ⟨none_met, none_last⟩ := outside l t path
  have short := path.length_le inside
  have there : Leads d.heap.store r l t := by
    refine path.congr (fun v mem => restored.store v (inside v mem) (none_met v mem)) ?_
    rintro v rfl
    cases last with
    | var lt => exact (restored.store v lt (none_last v rfl)).trans path.free_end
  exact (there.chase_eq (Nat.le_trans short restored.next)).trans (path.chase_eq short).symm

theorem Restored.value (restored : Restored c d) (located : Located c) (ends : Ends c) {x : ℕ}
    (outside : ∀ r, c.regs[x]? = some r → MeetsNone c r) : d.value x = c.value x := by
  simp only [State.value, restored.regs]
  cases at_x : c.regs[x]? with
  | none => rfl
  | some r =>
    have mem := List.mem_of_getElem? at_x
    obtain ⟨l, t, path⟩ := ends r (.inl ⟨r, mem, .here⟩)
    exact congrArg some (restored.deref located (located.regs r mem) path (outside r at_x))

theorem Restored.push (restored : Restored c d) (t : Ref F) : Restored (c.push t) (d.push t) :=
  ⟨by simp only [State.push, restored.regs], restored.next, restored.store⟩

/-- A test that meets no location says the same in both states. -/
theorem Restored.outs (restored : Restored c d) (located : Located c) (ends : Ends c)
    (tests : List (Op F)) (outside : AllOutside c tests) :
    AssignableArguments.outs d tests = AssignableArguments.outs c tests := by
  induction tests generalizing c d with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨now, later⟩ := outside
    cases op with
    | look x =>
      have same : (step d (.look x)).2 = (step c (.look x)).2 := by
        simp only [step, restored.value located ends now]
      simp only [AssignableArguments.outs, same]
      exact congrArg _ (ih restored located ends later)
    | same x y =>
      have same : (step d (.same x y)).2 = (step c (.same x y)).2 := by
        simp only [step, restored.value located ends now.1, restored.value located ends now.2]
      simp only [AssignableArguments.outs, same]
      exact congrArg _ (ih restored located ends later)
    | older x y =>
      have same : (step d (.older x y)).2 = (step c (.older x y)).2 := by
        simp only [step, restored.value located ends now.1, restored.value located ends now.2]
      simp only [AssignableArguments.outs, same]
      exact congrArg _ (ih restored located ends later)
    | arg x i =>
      have value := restored.value located ends fun r at_x => (now r at_x).1
      suffices both : (step d (.arg x i)).2 = (step c (.arg x i)).2 ∧
          Restored (step c (.arg x i)).1 (step d (.arg x i)).1 ∧ Ends (step c (.arg x i)).1 by
        simp only [AssignableArguments.outs, both.1]
        exact congrArg _ (ih both.2.1 (located.of_step nofun) both.2.2 later)
      cases at_x : c.regs[x]? with
      | none =>
        have here : c.value x = none := by simp only [State.value, at_x, Option.map_none]
        simp only [step, value, here]
        exact ⟨trivial, restored, ends⟩
      | some r =>
        obtain ⟨_, unlocated, parts⟩ := now r at_x
        have here : c.value x = some (c.deref r) := by
          simp only [State.value, at_x, Option.map_some]
        have read : Reads c (c.deref r) := State.reads_value here
        cases end_x : c.deref r with
        | var v =>
          simp only [step, value, here, end_x]
          exact ⟨trivial, restored, ends⟩
        | located f cells => exact absurd end_x (unlocated f cells)
        | shared f args =>
          cases at_i : args[i]? with
          | none =>
            simp only [step, value, here, end_x, at_i]
            exact ⟨trivial, restored, ends⟩
          | some s =>
            have part : Reads c s :=
              (end_x ▸ read).trans (.part (List.mem_of_getElem? at_i) .here)
            obtain ⟨l, t, path⟩ := ends s part
            have last : Reads c (c.deref s) := part.trans (reaches_chase _ _ s)
            simp only [step, value, here, end_x, at_i]
            rw [restored.deref located (located.of_reads part) path (parts f args s end_x at_i)]
            exact ⟨trivial, restored.push _, fun r read => ends r ((reads_push last).1 read)⟩
    | _ => exact now.elim

/-- What the retry of the alternative that was saved in `c` restores. -/
theorem restored_after (all : AllLocated c) (ops : List (Op F)) (stays : Stays c ops)
    (newest : Newest c ops) : Restored c (after c (.save :: ops ++ [.retry])) := by
  refine ⟨by rw [after_retry c newest]; rfl, (after_location c _).1, fun v lt outside => ?_⟩
  refine undone_writes c ops v lt stays newest fun first op rest _ wrote => ?_
  have named := (((all.of_step .save).after first).of_written wrote).2 rfl
  rw [(after_location (step c .save).1 first).2 v lt] at named
  exact Bool.false_ne_true (outside.symm.trans named)

end Restored

/-- **What a test outside locations said at the save it says again at the retry**, whatever was
assigned in between, and for good or not. The state at the save is that of a program
(`AllLocated.after`), or any other one with these two properties. Following ends in the region
(`followingEnds_of_settled`), and in every program that binds the newer variable to the older
(`followingEnds_of_newerToOlder`). -/
theorem saved_tests {c : State F} (all : AllLocated c) (ends : Ends c) (ops tests : List (Op F))
    (stays : Stays c ops) (newest : Newest c ops) (outside : AllOutside c tests) :
    outs (after c (.save :: ops ++ [.retry])) tests = outs c tests :=
  (restored_after all ops stays newest).outs all.toLocated ends tests outside

end Mettapedia.Machines.AssignableArguments
