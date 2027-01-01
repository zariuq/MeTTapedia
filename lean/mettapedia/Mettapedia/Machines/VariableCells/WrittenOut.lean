module

public import Mettapedia.Machines.VariableCells.OwnEnvironments
public import Mettapedia.Machines.VariableCells.OneBranch

/-!
# Cells that are written out when somebody looks

A run keeps its variables in cells. Only when somebody gets to look who lives on beside it is what has changed
written into the shared store, as a new version. The run goes on with its cells, nothing moves, and it may go
back to a point before the last look. The operations and their meaning are those of `Branches`.

**The law** (`Fits`): a version can stay the base of a branch as long as everything that may differ from it is
known to have changed. Going back is a change like any other.

A branch (`OnCells`) has its cells and its undo log, and besides these the version that was written out last
(`base`), how many of its oldest variables stand there as they are now (`seen`), which of these have changed
since (`notes`), and what stands there and has gone (`gone`). A look writes out what is noted and what was made
since the last look, and takes out what has gone.

## What is proved

* `Fits.written`, `fits_iff`: after writing out, the version is the environment.
* **`everybody_reads_his_own`**, `everybody_learns_the_same`: for every sequence of operations of all branches,
  every branch reads what it would read with an environment of its own. A run may begin anywhere
  (`everybody_reads_his_own_from`), for instance with the variables and bindings of its caller
  (`an_open_goal_reads_its_own`).
* **`whoever_looks_finds_everything`**: all that a term reaches stands in the version of the look at which it goes out,
  and nobody has to walk to find it.
* **`back_behind_a_look`**: after going back to an alternative that was left before a look, the branch finds the
  old contents, and so does whoever looks next.
* `reads_as_if_moved`: in every run the answers are those of the machine in which variables move. So what `Constructs`
  says about terms that come back holds here, too.
* `only_a_look_writes`, `nothing_noted_before_a_look`: a run at which nobody looks has nothing to do for it. A run
  that begins with variables of its caller may count them as not seen, and then the same is true of it
  (`Stands.count_nothing`).
* `Stands.count_more`: to note more than has changed is always right, a whole frame for instance.
* `among_iff_age`: what decides whether a change is noted is a comparison of two numbers, with the number that
  also decides whether the undo log needs a record. If variables are numbered by a clock that is never set back, `seen`
  can be the time of the last look, and going back leaves it as it is (`seen_is_a_time`, `left_is_a_time`).
* `Stands.fetched`: a cell that nobody has touched may be filled from the version at any time, without a record.

`WrittenOutCosts` says what it costs and how large a version is, `WrittenOutNumbers` adds the numbers for the check for
cycles, and `WrittenOutControls` shows who has to look and what goes wrong if one of the rules is left out.

## References

* C. Allain, B. Clément, A. Moine and G. Scherer, *Snapshottable Stores*, Proceedings of the ACM on Programming
  Languages 8 (ICFP), article 248, 2024: a store that is changed in place and can be taken back to any snapshot. A
  comparison of two numbers decides whether a change needs a record. A snapshot is reached by undoing and redoing, so
  the store is at one of them at a time; here a look writes a version that any number of readers can read at once.
* G. Gupta and B. Jayaraman, *Analysis of Or-Parallel Execution Models*, ACM Transactions on Programming Languages and
  Systems 15(4), 659–680, 1993: with finitely many processors, reading a variable, making a new task and changing to
  another task cannot all take constant time. Here whoever looks pays, by what has changed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore)

universe u v w

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X]

/-! ## Versions from which a variable can be taken out -/

/-- **A store of versions from which variables can be taken out again.** -/
structure DroppingVersions (X : Type u) (T : Type v) (S : Type w) [DecidableEq X] extends
    Versions X T S where
  /-- The version without `x`. -/
  drop : S → X → S
  find_drop : ∀ v x, find (drop v x) = Function.update (find v) x none

private theorem lookup_cons_iff (p : X × Option T) (v : List (X × Option T)) (y : X) :
    (p :: v).lookup y = if y = p.1 then some p.2 else v.lookup y := by
  obtain ⟨k, c⟩ := p
  rw [List.lookup_cons]
  by_cases here : y = k
  · subst here; simp
  · simp [here, beq_eq_false_iff_ne.mpr here]

/-- The simplest such store: a version is a list. -/
def DroppingVersions.lists : DroppingVersions X T (List (X × Option T)) :=
  { Versions.lists with
    drop := fun v x => v.filter fun p => decide (p.1 ≠ x)
    find_drop := fun v x => by
      funext y
      change (v.filter fun p => decide (p.1 ≠ x)).lookup y = Function.update (fun z => v.lookup z) x none y
      induction v with
      | nil => by_cases same : y = x <;> simp [same]
      | cons p v ih =>
          by_cases same : y = x
          · subst same
            rw [Function.update_self] at ih ⊢
            by_cases gone : p.1 = y
            · rwa [List.filter_cons_of_neg (by simpa using gone)]
            · rw [List.filter_cons_of_pos (by simpa using gone), lookup_cons_iff,
                ite_eq_right (Ne.symm gone), ih]
          · rw [Function.update_of_ne same] at ih ⊢
            rw [lookup_cons_iff]
            by_cases gone : p.1 = x
            · rw [List.filter_cons_of_neg (by simpa using gone), ih,
                ite_eq_right fun here => same (here.trans gone)]
            · rw [List.filter_cons_of_pos (by simpa using gone), lookup_cons_iff, ih] }

section Law

variable (store : DroppingVersions X T S)

/-- **The version `v`, with `changed` as what may differ from it, fits the environment `e`**: every other
variable stands in `v` as it is now. -/
def Fits (v : S) (changed : X → Prop) (e : Env X T) : Prop :=
  ∀ x ∈ e.known, ¬ changed x → store.find v x = some (e.value x)

/-- **Write out**: take what has gone out of the version `v`, and write the variables `xs` with their values. -/
def writeOut (value : X → Option T) (v : S) (gone xs : List X) : S :=
  xs.foldl (fun v x => store.add v x (value x)) (gone.foldl store.drop v)

theorem find_writeOut (value : X → Option T) (v : S) (gone xs : List X) (x : X) :
    store.find (writeOut store value v gone xs) x =
      if x ∈ xs then some (value x) else if x ∈ gone then none else store.find v x := by
  have drops : ∀ (gone : List X) (v : S), store.find (gone.foldl store.drop v) x =
      if x ∈ gone then none else store.find v x := by
    intro gone
    induction gone with
    | nil => intro v; simp
    | cons y gone ih =>
        intro v
        rw [List.foldl_cons, ih, store.find_drop]
        by_cases same : x = y
        · subst same; simp
        · simp [same]
  have adds : ∀ (xs : List X) (v : S), store.find (xs.foldl (fun v x => store.add v x (value x)) v) x =
      if x ∈ xs then some (value x) else store.find v x := by
    intro xs
    induction xs with
    | nil => intro v; simp
    | cons y xs ih =>
        intro v
        rw [List.foldl_cons, ih, store.find_add]
        by_cases same : x = y
        · subst same; simp
        · simp [same]
  rw [writeOut, adds, drops]

variable {store}

/-- **After writing out, the version is the environment.** -/
theorem Fits.written {v : S} {xs gone : List X} {e : Env X T} (fits : Fits store v (· ∈ xs) e)
    (away : ∀ x ∈ gone, x ∈ e.known → x ∈ xs) :
    Fits store (writeOut store e.value v gone xs) (fun _ => False) e := by
  intro x known _
  rw [find_writeOut]
  by_cases inside : x ∈ xs
  · simp [inside]
  · have here : x ∉ gone := fun left => inside (away x left known)
    simp only [inside, here, ite_false]
    exact fits x known inside

/-- **Whoever has such a version reads the environment in it.** -/
theorem fits_iff {v : S} {e : Env X T} :
    Fits store v (fun _ => False) e ↔ ∀ x ∈ e.known, store.find v x = e.look x := by
  unfold Fits Env.look
  exact ⟨fun fits x known => by simpa [known] using fits x known, fun reads x known _ => by
    simpa [known] using reads x known⟩

end Law

/-! ## The oldest variables -/

/-- The oldest `n` variables. The newest comes first in the list. -/
def oldest (known : List X) (n : ℕ) : List X := known.drop (known.length - n)

section Oldest

omit [DecidableEq X]

variable {known : List X} {m n : ℕ} {x : X}

theorem mem_of_oldest (inside : x ∈ oldest known n) : x ∈ known := List.mem_of_mem_drop inside

theorem oldest_length (le : n ≤ known.length) : (oldest known n).length = n := by
  simp only [oldest, List.length_drop]; omega

theorem oldest_all (le : known.length ≤ n) : oldest known n = known := by
  simp [oldest, Nat.sub_eq_zero_of_le le]

theorem oldest_none : oldest known 0 = [] := by simp [oldest]

theorem oldest_cons (le : n ≤ known.length) : oldest (x :: known) n = oldest known n := by
  simp only [oldest, List.length_cons, Nat.succ_sub le, List.drop_succ_cons]

theorem oldest_oldest (le : m ≤ n) : oldest (oldest known n) m = oldest known m := by
  simp only [oldest, List.drop_drop, List.length_drop]
  congr 1; omega

theorem oldest_mono (le : m ≤ n) (inside : x ∈ oldest known m) : x ∈ oldest known n :=
  mem_of_oldest (oldest_oldest le ▸ inside)

theorem mem_oldest_min (one : x ∈ oldest known m) (two : x ∈ oldest known n) :
    x ∈ oldest known (min m n) := by
  rcases le_total m n with le | le
  · rwa [min_eq_left le]
  · rwa [min_eq_right le]

end Oldest

/-- **To be one of the oldest `n` variables is a comparison of two numbers**, the age and `n`. -/
theorem among_iff_age {known : List X} (distinct : known.Nodup) {n : ℕ} (le : n ≤ known.length) {x : X}
    (inside : x ∈ known) : x ∈ oldest known n ↔ age known x ≤ n := by
  have same := mem_iff_age distinct (List.drop_suffix (known.length - n) known) inside
  change x ∈ oldest known n ↔ age known x ≤ (oldest known n).length at same
  rwa [oldest_length le] at same

/-! ## The branch -/

/-- **A branch on cells that writes out when somebody looks.** -/
structure OnCells (X : Type u) (T : Type v) (S : Type w) where
  /-- Its variables, the newest first. -/
  known : List X := []
  /-- Their cells, with the undo log. A cell that says `moved` has not been touched yet: its content stands in
  `base`. -/
  cells : Keyed (fun _ : X => Cell T) := ⟨fun _ => .free, []⟩
  /-- The version that was written out last. -/
  base : S
  /-- Its oldest `seen` variables stand in `base` as they are now, but for the `notes`. -/
  seen : ℕ := 0
  notes : List X := []
  /-- Variables that stand in `base` and are not there any more. -/
  gone : List X := []
  /-- The alternatives, the newest first: the length of the log and the number of variables of their time. -/
  left : List (ℕ × ℕ) := []

namespace OnCells

/-- The variables whose records are undone when the log goes back to `mark`. -/
def undone (b : OnCells X T S) (mark : ℕ) : List X := (b.cells.log.drop mark).map (·.1)

/-- What a look has to write out: what is noted, and what was made since the last look. -/
def changed (b : OnCells X T S) : List X :=
  b.known.filter fun x => decide (x ∉ oldest b.known b.seen ∨ x ∈ b.notes)

/-- **Go back** to the length `mark` of the log and the oldest `n` variables. The version stays the base. What is
undone is noted, as far as it is still there and was there at the last look; what has gone and stands in the
version has to be taken out of it; and all that will be made from now on is new to it. -/
def goBackTo (b : OnCells X T S) (mark n : ℕ) (older : List (ℕ × ℕ)) : OnCells X T S where
  known := oldest b.known n
  cells := b.cells.rollback restore mark
  base := b.base
  seen := min b.seen n
  notes := (b.notes ++ b.undone mark).dedup.filter fun x => decide (x ∈ oldest b.known (min b.seen n))
  gone := (oldest b.known b.seen).filter (fun x => decide (x ∉ oldest b.known n)) ++ b.gone
  left := older

/-- Whoever gets a version starts with it, and with cells that nobody has touched. -/
def fromVersion (known : List X) (v : S) : OnCells X T S :=
  { known, cells := ⟨fun _ => .moved, []⟩, base := v, seen := known.length }

/-- Drop the records since the newest alternative of variables that it does not have. -/
def tidy (b : OnCells X T S) : OnCells X T S :=
  match b.left with
  | [] => { b with cells := ⟨b.cells.store, []⟩ }
  | (mark, n) :: _ => { b with cells := ⟨b.cells.store, b.cells.log.take mark ++
      (b.cells.log.drop mark).filter fun r => decide (r.1 ∈ oldest b.known n)⟩ }

variable (store : DroppingVersions X T S) (vars : T → List X)

/-- The environment of the branch. -/
def now (b : OnCells X T S) : Env X T := ⟨b.known, content store.toVersions b.cells.store b.base⟩

/-- What the branch gets when it asks for `x`. -/
def look (b : OnCells X T S) (x : X) : Option (Option T) := (b.now store).look x

/-- **A change of a cell.** If the variable is older than the newest alternative, the log gets a record with the
content itself, also if it still stood in the store. If the variable was there at the last look, it is noted. -/
def write (b : OnCells X T S) (x : X) (t : T) : OnCells X T S :=
  { b with
    cells := if x ∈ oldest b.known ((b.left.map Prod.snd).headD 0) then
        ⟨Function.update b.cells.store x (.bound t),
          b.cells.log ++ [⟨x, .of (content store.toVersions b.cells.store b.base x)⟩]⟩
      else ObservedUndoLog.replace b.cells x (.bound t)
    notes := if x ∈ oldest b.known b.seen ∧ x ∉ b.notes then x :: b.notes else b.notes }

/-- **Somebody looks.** What has changed is written out, and what has gone is taken out. The branch goes on with
its cells. -/
def written (b : OnCells X T S) : OnCells X T S :=
  { b with
    base := writeOut store (content store.toVersions b.cells.store b.base) b.base b.gone b.changed
    seen := b.known.length
    notes := []
    gone := [] }

/-- One operation: the branch after it, and the branches that it makes. An alternative that goes on by itself is
written out as it was, and the branch that stays takes this version as its base, too: what has changed since the
alternative was left differs from it. -/
def step (b : OnCells X T S) : Op X T → OnCells X T S × List (OnCells X T S)
  | .make x => (if x ∈ b.known then b
      else { b with known := x :: b.known, cells := ObservedUndoLog.replace b.cells x .free }, [])
  | .bind x t => (if x ∈ b.known ∧ ∀ y ∈ vars t, y ∈ b.known then b.write store x t else b, [])
  | .read _ => (b, [])
  | .leave => ({ b with left := (b.cells.log.length, b.known.length) :: b.left }, [])
  | .back => (match b.left with
    | [] => b
    | a :: older => b.goBackTo a.1 a.2 older, [])
  | .cut n => ({ b with left := b.left.drop n }, [])
  | .escape t =>
    if ∀ y ∈ vars t, y ∈ b.known then
      (b.written store, [fromVersion ((b.now store).part vars t).known (b.written store).base])
    else (b, [])
  | .copy t => (b, if ∀ y ∈ vars t, y ∈ b.known then
      [{ known := ((b.now store).part vars t).known
         cells := ⟨fun x => .of ((b.now store).value x), []⟩
         base := store.start }]
      else [])
  | .detach i => match b.left[i]? with
    | none => (b, [])
    | some a =>
      let there := (b.goBackTo a.1 a.2 []).written store
      ({ b with
          left := b.left.eraseIdx i
          base := there.base
          seen := a.2
          notes := (b.undone a.1).dedup.filter fun x => decide (x ∈ oldest b.known a.2)
          gone := [] },
        [fromVersion there.known there.base])
  | .tidy => (b.tidy, [])

/-- One branch that has no variable yet. -/
def begin : List (OnCells X T S) := [{ base := store.start }]

/-- The branch after some operations of its own. -/
def after (b : OnCells X T S) (ops : List (Op X T)) : OnCells X T S :=
  ops.foldl (fun b op => (b.step store vars op).1) b

end OnCells

/-- **Does somebody get to look who lives on beside the branch?** -/
def Op.looks : Op X T → Bool
  | .escape _ | .detach _ => true
  | _ => false

/-! ## Contents, now and after going back -/

section Contents

variable (store : DroppingVersions X T S)

/-- **After going back** a cell holds what the oldest record says that is undone, and if there is none, what it
holds now. -/
theorem rollback_apply (L : Keyed (fun _ : X => Cell T)) (mark : ℕ) (x : X) :
    (L.rollback restore mark).store x =
      ((L.log.drop mark).find? fun r => decide (r.1 = x)).elim (L.store x) (·.2) := by
  change (L.log.drop mark).foldr restore L.store x = _
  induction L.log.drop mark with
  | nil => rfl
  | cons r rest ih =>
      rw [List.foldr_cons]
      change Function.update (rest.foldr restore L.store) r.1 r.2 x = _
      by_cases same : r.1 = x
      · subst same
        rw [Function.update_self, List.find?_cons_of_pos (by simp)]
        rfl
      · rw [Function.update_of_ne (Ne.symm same), ih, List.find?_cons_of_neg (by simpa using same)]

theorem content_same {cells cells' : X → Cell T} {v : S} {x : X} (same : cells' x = cells x) :
    content store.toVersions cells' v x = content store.toVersions cells v x := by
  unfold content; rw [same]

theorem content_of {cells : X → Cell T} {v : S} {x : X} {o : Option T} (is : cells x = .of o) :
    content store.toVersions cells v x = o := by
  unfold content; rw [is]; cases o <;> rfl

theorem content_moved {cells : X → Cell T} {v : S} {x : X} (moved : cells x = .moved) :
    content store.toVersions cells v x = (store.find v x).join := by
  unfold content; rw [moved]

/-- What is in a cell does not depend on the version. -/
theorem content_rebase {cells : X → Cell T} {v v' : S} {x : X}
    (same : cells x = .moved → (store.find v' x).join = (store.find v x).join) :
    content store.toVersions cells v' x = content store.toVersions cells v x := by
  unfold content
  cases here : cells x with
  | moved => exact same here
  | _ => rfl

theorem of_ne_moved (o : Option T) : Cell.of o ≠ .moved := by cases o <;> simp [Cell.of]

end Contents

section Pairs

variable {A B : Type*} {R R' : A → B → Prop}

theorem forall₂_imp_of_mem {l : List A} {l' : List B} (all : List.Forall₂ R l l')
    (imp : ∀ a ∈ l, ∀ b, R a b → R' a b) : List.Forall₂ R' l l' := by
  induction all with
  | nil => exact .nil
  | cons first _ ih =>
      exact .cons (imp _ (List.mem_cons_self ..) _ first) (ih fun a h => imp a (List.mem_cons_of_mem _ h))

theorem forall₂_eraseIdx {l : List A} {l' : List B} (all : List.Forall₂ R l l') (i : ℕ) :
    List.Forall₂ R (l.eraseIdx i) (l'.eraseIdx i) := by
  induction all generalizing i with
  | nil => exact .nil
  | cons first rest ih =>
      cases i with
      | zero => exact rest
      | succ i => exact .cons first (ih i)

theorem forall₂_getElem? {l : List A} {l' : List B} (all : List.Forall₂ R l l') {i : ℕ} {a : A}
    (here : l[i]? = some a) : ∃ b, l'[i]? = some b ∧ R a b := by
  induction all generalizing i with
  | nil => simp at here
  | cons first rest ih =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at here; subst here; exact ⟨_, rfl, first⟩
      | succ i => simpa using ih (by simpa using here)

end Pairs

/-! ## A branch stands for a branch with an environment of its own -/

section Stands

variable (store : DroppingVersions X T S)

/-- **A branch in order**: what holds at every moment of its cells, its version and its notes. -/
structure OnCells.InOrder (b : OnCells X T S) : Prop where
  distinct : b.known.Nodup
  marks : ∀ a ∈ b.left, a.1 ≤ b.cells.log.length ∧ a.2 ≤ b.known.length
  nested : b.left.Pairwise fun newer older => older.1 ≤ newer.1 ∧ older.2 ≤ newer.2
  seen_le : b.seen ≤ b.known.length
  /-- The law: what was there at the last look and is not noted stands in the version as it is now. -/
  law : ∀ x ∈ oldest b.known b.seen, x ∉ b.notes → store.find b.base x = some ((b.now store).value x)
  notes_once : b.notes.Nodup
  notes_seen : ∀ x ∈ b.notes, x ∈ oldest b.known b.seen
  gone_away : ∀ x ∈ b.gone, x ∉ oldest b.known b.seen
  /-- A cell that nobody has touched belongs to a variable that every alternative has. -/
  untouched : ∀ x ∈ b.known, b.cells.store x = .moved → ∀ a ∈ b.left, x ∈ oldest b.known a.2
  /-- A record holds a content, and its cell has been touched. -/
  records : ∀ r ∈ b.cells.log, r.2 ≠ .moved ∧ b.cells.store r.1 ≠ .moved

/-- The alternative `a` of the branch finds the environment `e`. -/
structure Finds (b : OnCells X T S) (a : ℕ × ℕ) (e : Env X T) : Prop where
  known : e.known = oldest b.known a.2
  value : ∀ x ∈ e.known,
    content store.toVersions (b.cells.rollback restore a.1).store b.base x = e.value x

/-- **The branch `b` stands for the branch `s` with separate environments.** -/
structure Stands (b : OnCells X T S) (s : Separate X T) : Prop where
  order : b.InOrder store
  known : s.now.known = b.known
  value : ∀ x ∈ b.known, (b.now store).value x = s.now.value x
  left : List.Forall₂ (Finds store b) b.left s.left

variable {store} {b : OnCells X T S} {s : Separate X T}

/-- A variable without a record that is undone keeps its cell. -/
theorem OnCells.kept {mark : ℕ} {x : X} (none : x ∉ b.undone mark) :
    (b.cells.rollback restore mark).store x = b.cells.store x := by
  rw [rollback_apply, List.find?_eq_none.mpr]
  · rfl
  · intro r inside same
    exact none (List.mem_map.mpr ⟨r, inside, by simpa using same⟩)

namespace OnCells.InOrder

variable (order : b.InOrder store)

include order

/-- A cell that says `moved` after going back says it now. -/
theorem moved_now {mark : ℕ} {x : X} (moved : (b.cells.rollback restore mark).store x = .moved) :
    b.cells.store x = .moved := by
  rw [rollback_apply] at moved
  cases found : (b.cells.log.drop mark).find? fun r => decide (r.1 = x) with
  | none => rwa [found] at moved
  | some r =>
      rw [found] at moved
      exact absurd moved (order.records r (List.mem_of_mem_drop (List.mem_of_find?_eq_some found))).1

/-- No alternative has more variables than the newest one. -/
theorem le_newest {a : ℕ × ℕ} (mem : a ∈ b.left) : a.2 ≤ (b.left.map Prod.snd).headD 0 := by
  have nested := order.nested
  cases left : b.left with
  | nil => rw [left] at mem; cases mem
  | cons first rest =>
      rw [left] at mem nested
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp nested).1 a mem).2

end OnCells.InOrder

namespace Stands

variable (r : Stands store b s)

include r

/-- **Both read the same.** -/
theorem look_eq : b.look store = s.look := by
  funext x
  change (if x ∈ b.known then some ((b.now store).value x) else none) =
    if x ∈ s.now.known then some (s.now.value x) else none
  rw [r.known]
  by_cases known : x ∈ b.known
  · simp only [known, ite_true, r.value x known]
  · simp only [known, ite_false]

theorem part_known (vars : T → List X) (t : T) :
    ((b.now store).part vars t).known = (s.now.part vars t).known := by
  have same : (b.now store).look = s.now.look := r.look_eq
  change b.known.filter (· ∈ reached vars (b.now store).look b.known.length t) = _
  rw [same, ← r.known]
  rfl

/-- With fewer alternatives. -/
theorem fewer {left : List (ℕ × ℕ)} {olds : List (Env X T)} (sub : List.Sublist left b.left)
    (all : List.Forall₂ (Finds store b) left olds) :
    Stands store { b with left := left } { s with left := olds } where
  order := { r.order with
    marks := fun a h => r.order.marks a (sub.subset h)
    nested := r.order.nested.sublist sub
    untouched := fun x known moved a h => r.order.untouched x known moved a (sub.subset h) }
  known := r.known
  value := r.value
  left := all.imp fun _ _ finds => ⟨finds.known, finds.value⟩

/-- **A new variable.** -/
theorem make {x : X} (new : x ∉ b.known) :
    Stands store { b with known := x :: b.known, cells := ObservedUndoLog.replace b.cells x .free }
      { s with now := s.now.make x } := by
  have order := r.order
  have other {y : X} (known : y ∈ b.known) : y ≠ x := by rintro rfl; exact new known
  have cell {y : X} (known : y ∈ b.known) :
      (ObservedUndoLog.replace b.cells x .free).store y = b.cells.store y :=
    Function.update_of_ne (other known) _ _
  refine ⟨⟨List.nodup_cons.mpr ⟨new, order.distinct⟩,
    fun a h => ⟨(order.marks a h).1, (order.marks a h).2.trans (Nat.le_succ _)⟩, order.nested,
    order.seen_le.trans (Nat.le_succ _), ?_, order.notes_once, ?_, ?_, ?_, ?_⟩,
    congrArg (x :: ·) r.known, ?_, ?_⟩
  · intro y inside unnoted
    rw [oldest_cons order.seen_le] at inside
    exact (order.law y inside unnoted).trans
      (congrArg some (content_same store (cell (mem_of_oldest inside))).symm)
  · intro y h
    rw [oldest_cons order.seen_le]
    exact order.notes_seen y h
  · intro y h
    rw [oldest_cons order.seen_le]
    exact order.gone_away y h
  · intro y known moved a h
    rw [oldest_cons (order.marks a h).2]
    rcases List.mem_cons.mp known with rfl | known
    · exact absurd ((Function.update_self ..).symm.trans moved) (by simp)
    · exact order.untouched y known ((cell known).symm.trans moved) a h
  · intro record h
    refine ⟨(order.records record h).1, ?_⟩
    by_cases same : record.1 = x
    · rw [same]
      exact fun moved => absurd ((Function.update_self ..).symm.trans moved) (by simp)
    · exact fun moved => (order.records record h).2 ((Function.update_of_ne same _ _).symm.trans moved)
  · intro y known
    rcases List.mem_cons.mp known with rfl | known
    · have free : (s.now.make y).value y = none := Function.update_self ..
      exact (content_of store (o := none) (Function.update_self ..)).trans free.symm
    · exact (content_same store (cell known)).trans ((r.value y known).trans
        (Function.update_of_ne (other known) _ _).symm)
  · refine forall₂_imp_of_mem r.left fun a h e finds => ⟨?_, fun y known => ?_⟩
    · rw [oldest_cons (order.marks a h).2]
      exact finds.known
    · have old : y ∈ b.known := mem_of_oldest (finds.known ▸ known)
      exact (content_same store (rollback_replace (other old) .free a.1)).trans (finds.value y known)

/-- **A binding.** -/
theorem bind {x : X} (known : x ∈ b.known) (t : T) :
    Stands store (b.write store x t) { s with now := s.now.bind x t } := by
  have order := r.order
  have cells : (b.write store x t).cells.store = Function.update b.cells.store x (.bound t) := by
    unfold OnCells.write; dsimp only; split <;> rfl
  have cell {y : X} (other : y ≠ x) : (b.write store x t).cells.store y = b.cells.store y := by
    rw [cells, Function.update_of_ne other]
  have own : (b.write store x t).cells.store x = .bound t := by rw [cells, Function.update_self]
  have touched {y : X} (moved : (b.write store x t).cells.store y = .moved) :
      y ≠ x ∧ b.cells.store y = .moved := by
    by_cases same : y = x
    · subst same; rw [own] at moved; cases moved
    · exact ⟨same, (cell same).symm.trans moved⟩
  have noted {y : X} (unnoted : y ∉ (b.write store x t).notes) (inside : y ∈ oldest b.known b.seen) :
      y ≠ x ∧ y ∉ b.notes := by
    simp only [OnCells.write] at unnoted
    split at unnoted
    · exact ⟨fun same => unnoted (same ▸ List.mem_cons_self ..),
        fun h => unnoted (List.mem_cons_of_mem _ h)⟩
    · next old => exact ⟨fun same => old ⟨same ▸ inside, same ▸ unnoted⟩, unnoted⟩
  have finds_same {a : ℕ × ℕ} (h : a ∈ b.left) {y : X} (inside : y ∈ oldest b.known a.2) :
      content store.toVersions ((b.write store x t).cells.rollback restore a.1).store b.base y =
        content store.toVersions (b.cells.rollback restore a.1).store b.base y := by
    by_cases older : x ∈ oldest b.known ((b.left.map Prod.snd).headD 0)
    · have written : (b.write store x t).cells = ⟨Function.update b.cells.store x (.bound t), b.cells.log ++
          [⟨x, .of (content store.toVersions b.cells.store b.base x)⟩]⟩ := by
        simp only [OnCells.write, older, ite_true]
      have after := rollback_apply (b.write store x t).cells a.1 y
      have before := rollback_apply b.cells a.1 y
      rw [written] at after ⊢
      simp only [List.drop_append_of_le_length (order.marks a h).1, List.find?_append] at after
      cases found : (b.cells.log.drop a.1).find? fun r => decide (r.1 = y) with
      | some record =>
          rw [found] at after before
          exact content_same store (after.trans before.symm)
      | none =>
          rw [found] at after before
          by_cases same : x = y
          · subst same
            simp only [Option.none_or, List.find?_cons_of_pos (a := (⟨x, _⟩ : (_ : X) × Cell T))
              (p := fun r => decide (r.1 = x)) (by simp), Option.elim_some] at after
            exact (content_of store after).trans (content_same store before).symm
          · simp only [Option.none_or, List.find?_cons, same, decide_false, List.find?_nil,
              Option.elim_none, Function.update_of_ne (Ne.symm same)] at after
            exact content_same store (after.trans before.symm)
    · have written : (b.write store x t).cells = ObservedUndoLog.replace b.cells x (.bound t) := by
        simp only [OnCells.write, older, ite_false]
      have other : y ≠ x := by
        rintro rfl
        exact older (oldest_mono (order.le_newest h) inside)
      rw [written]
      exact content_same store (rollback_replace other (.bound t) a.1)
  have log_le : b.cells.log.length ≤ (b.write store x t).cells.log.length := by
    unfold OnCells.write; dsimp only; split
    · simp
    · exact le_rfl
  refine ⟨⟨order.distinct, fun a h => ⟨(order.marks a h).1.trans log_le, (order.marks a h).2⟩, order.nested,
    order.seen_le, ?_, ?_, ?_, order.gone_away, ?_, ?_⟩, r.known, ?_, ?_⟩
  · intro y inside unnoted
    obtain ⟨other, unnoted⟩ := noted unnoted inside
    exact (order.law y inside unnoted).trans (congrArg some (content_same store (cell other)).symm)
  · simp only [OnCells.write]
    split
    · next new => exact List.nodup_cons.mpr ⟨new.2, order.notes_once⟩
    · exact order.notes_once
  · intro y h
    simp only [OnCells.write] at h
    split at h
    · next new =>
        rcases List.mem_cons.mp h with rfl | h
        · exact new.1
        · exact order.notes_seen y h
    · exact order.notes_seen y h
  · intro y inside moved a h
    exact order.untouched y inside (touched moved).2 a h
  · intro record h
    have old : record.2 ≠ .moved ∧ (record.1 = x ∨ b.cells.store record.1 ≠ .moved) := by
      simp only [OnCells.write] at h
      split at h
      · rcases List.mem_append.mp h with h | h
        · exact ⟨(order.records record h).1, .inr (order.records record h).2⟩
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨of_ne_moved _, .inl rfl⟩
      · exact ⟨(order.records record h).1, .inr (order.records record h).2⟩
    refine ⟨old.1, fun moved => ?_⟩
    obtain ⟨other, moved⟩ := touched moved
    exact old.2.elim other fun still => still moved
  · intro y inside
    by_cases same : y = x
    · subst same
      have bound : (s.now.bind y t).value y = some t := Function.update_self ..
      exact (content_of store (o := some t) own).trans bound.symm
    · exact (content_same store (cell same)).trans ((r.value y inside).trans
        (Function.update_of_ne same _ _).symm)
  · exact forall₂_imp_of_mem r.left fun a h e finds =>
      ⟨finds.known, fun y inside => (finds_same h (finds.known ▸ inside)).trans (finds.value y inside)⟩

/-- **An alternative is left.** -/
theorem leave : Stands store { b with left := (b.cells.log.length, b.known.length) :: b.left }
    { s with left := s.now :: s.left } where
  order := { r.order with
    marks := fun a h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨le_rfl, le_rfl⟩
      · exact r.order.marks a h
    nested := List.pairwise_cons.mpr ⟨fun a h => r.order.marks a h, r.order.nested⟩
    untouched := fun x known moved a h => by
      rcases List.mem_cons.mp h with rfl | h
      · rwa [oldest_all le_rfl]
      · exact r.order.untouched x known moved a h }
  known := r.known
  value := r.value
  left := .cons ⟨by rw [oldest_all le_rfl]; exact r.known, fun x known => by
      have same : b.cells.rollback restore b.cells.log.length = b.cells := Logged.rollback_length restore _
      change content store.toVersions (b.cells.rollback restore b.cells.log.length).store b.base x = _
      rw [same]
      exact r.value x (r.known ▸ known)⟩
    (r.left.imp fun _ _ finds => ⟨finds.known, finds.value⟩)

/-- **Going back** to an alternative, with `rest` as the older ones that remain. -/
theorem goBackTo {a : ℕ × ℕ} {e : Env X T} (mem : a ∈ b.left) (finds : Finds store b a e)
    {rest : List (ℕ × ℕ)} {olds : List (Env X T)} (sub : ∀ a' ∈ rest, a' ∈ b.left)
    (nested : rest.Pairwise fun newer older => older.1 ≤ newer.1 ∧ older.2 ≤ newer.2)
    (older : ∀ a' ∈ rest, a'.1 ≤ a.1 ∧ a'.2 ≤ a.2) (all : List.Forall₂ (Finds store b) rest olds) :
    Stands store (b.goBackTo a.1 a.2 rest) ⟨e, olds⟩ := by
  have order := r.order
  obtain ⟨mark_le, count_le⟩ := order.marks a mem
  have count : (oldest b.known a.2).length = a.2 := oldest_length count_le
  have inner {x : X} : x ∈ oldest (oldest b.known a.2) (min b.seen a.2) ↔
      x ∈ oldest b.known (min b.seen a.2) := by rw [oldest_oldest (min_le_right _ _)]
  refine ⟨⟨order.distinct.sublist (List.drop_sublist _ _), fun a' h => ⟨?_, ?_⟩, nested, ?_, ?_,
    (List.nodup_dedup _).filter _, ?_, ?_, ?_, ?_⟩, finds.known, ?_, ?_⟩
  · change a'.1 ≤ (b.cells.log.take a.1).length
    rw [List.length_take, min_eq_left mark_le]
    exact (older a' h).1
  · change a'.2 ≤ (oldest b.known a.2).length
    rw [count]
    exact (older a' h).2
  · change min b.seen a.2 ≤ (oldest b.known a.2).length
    rw [count]
    exact min_le_right _ _
  · intro x inside unnoted
    have inside := inner.mp inside
    have both : x ∉ b.notes ++ b.undone a.1 := fun h =>
      unnoted (List.mem_filter.mpr ⟨List.mem_dedup.mpr h, by simpa using inside⟩)
    have still := OnCells.kept fun h => both (List.mem_append_right _ h)
    exact (order.law x (oldest_mono (min_le_left _ _) inside) fun h => both (List.mem_append_left _ h)).trans
      (congrArg some (content_same store still).symm)
  · intro x h
    exact inner.mpr (by simpa using (List.mem_filter.mp h).2)
  · intro x h inside
    have inside := inner.mp inside
    rcases List.mem_append.mp h with h | h
    · exact (by simpa using (List.mem_filter.mp h).2 : x ∉ oldest b.known a.2)
        (oldest_mono (min_le_right _ _) inside)
    · exact order.gone_away x h (oldest_mono (min_le_left _ _) inside)
  · intro x inside moved a' h
    change x ∈ oldest (oldest b.known a.2) a'.2
    rw [oldest_oldest (older a' h).2]
    exact order.untouched x (mem_of_oldest inside) (order.moved_now moved) a' (sub a' h)
  · intro record h
    have h := List.mem_of_mem_take h
    exact ⟨(order.records record h).1, fun moved => (order.records record h).2 (order.moved_now moved)⟩
  · intro x inside
    exact finds.value x (finds.known ▸ inside)
  · refine forall₂_imp_of_mem all fun a' h e' finds' => ⟨?_, fun x inside => ?_⟩
    · change e'.known = oldest (oldest b.known a.2) a'.2
      rw [oldest_oldest (older a' h).2]
      exact finds'.known
    · change content store.toVersions ((b.cells.rollback restore a.1).rollback restore a'.1).store b.base x = _
      rw [Logged.rollback_rollback restore _ (older a' h).1]
      exact finds'.value x inside

/-- **Another version may become the base**, if it has the same contents for the cells that nobody has touched,
and what is not counted as changed stands in it as it is now. -/
theorem rebase {v : S} {seen : ℕ} {notes gone : List X}
    (same : ∀ x ∈ b.known, b.cells.store x = .moved → (store.find v x).join = (store.find b.base x).join)
    (seen_le : seen ≤ b.known.length)
    (law : ∀ x ∈ oldest b.known seen, x ∉ notes → store.find v x = some ((b.now store).value x))
    (once : notes.Nodup) (among : ∀ x ∈ notes, x ∈ oldest b.known seen)
    (away : ∀ x ∈ gone, x ∉ oldest b.known seen) :
    Stands store { b with base := v, seen := seen, notes := notes, gone := gone } s where
  order := { r.order with
    seen_le := seen_le
    law := fun x inside unnoted => (law x inside unnoted).trans (congrArg some
      (content_rebase store (same x (mem_of_oldest inside))).symm)
    notes_once := once
    notes_seen := among
    gone_away := away }
  known := r.known
  value := fun x known => (content_rebase store (same x known)).trans (r.value x known)
  left := r.left.imp fun _ _ finds => ⟨finds.known, fun x known =>
    (content_rebase store fun moved => same x (mem_of_oldest (finds.known ▸ known))
      (r.order.moved_now moved)).trans (finds.value x known)⟩

/-- **The version of a look has every variable of the branch as it is now.** -/
theorem find_written {x : X} (known : x ∈ b.known) :
    store.find (b.written store).base x = some ((b.now store).value x) := by
  change store.find (writeOut store _ b.base b.gone b.changed) x = _
  rw [find_writeOut]
  by_cases changed : x ∈ b.changed
  · simp only [changed, ite_true]; rfl
  · have old : x ∈ oldest b.known b.seen ∧ x ∉ b.notes := by
      simpa [OnCells.changed, known, not_or] using changed
    have here : x ∉ b.gone := fun h => r.order.gone_away x h old.1
    simp only [changed, here, ite_false]
    exact r.order.law x old.1 old.2

/-- **Somebody looks.** The branch stands for the same as before. -/
theorem written : Stands store (b.written store) s := by
  refine r.rebase (v := (b.written store).base) (seen := b.known.length) (notes := []) (gone := [])
    (fun x known moved => ?_) le_rfl (fun x inside _ => r.find_written (mem_of_oldest inside)) List.nodup_nil
    (List.forall_mem_nil _) (List.forall_mem_nil _)
  rw [r.find_written known]
  exact content_moved store moved

omit r in
/-- **Whoever begins with a version that has his environment** stands for it. The version may have more. -/
theorem from_version {e : Env X T} {v : S} (distinct : e.known.Nodup)
    (fits : Fits store v (fun _ => False) e) : Stands store (.fromVersion e.known v) ⟨e, []⟩ := by
  have value {x : X} (known : x ∈ e.known) :
      content store.toVersions (fun _ => Cell.moved) v x = e.value x := by
    rw [content_moved store rfl, fits x known not_false]
    rfl
  refine ⟨⟨distinct, ?_, List.Pairwise.nil, le_rfl, fun x inside _ => ?_, List.nodup_nil, ?_, ?_, ?_, ?_⟩,
    rfl, fun _ => value, .nil⟩
  · exact fun _ h => nomatch h
  · exact (fits x (mem_of_oldest inside) not_false).trans
      (congrArg some (value (mem_of_oldest inside)).symm)
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · exact fun _ _ _ _ h => nomatch h
  · exact fun _ h => nomatch h

end Stands

end Stands

/-! ## Every operation, every run -/

section Runs

variable {store : DroppingVersions X T S} {vars : T → List X} {b : OnCells X T S} {s : Separate X T}

namespace Stands

/-- **A copy goes out.** Whoever gets it has what the term reaches, in cells of his own. -/
theorem copied (r : Stands store b s) (vars : T → List X) (t : T) :
    Stands store { known := ((b.now store).part vars t).known
                   cells := ⟨fun x => .of ((b.now store).value x), []⟩, base := store.start }
      ⟨s.now.part vars t, []⟩ := by
  have inside {x : X} (h : x ∈ ((b.now store).part vars t).known) : x ∈ b.known := List.mem_of_mem_filter h
  refine ⟨⟨r.order.distinct.sublist List.filter_sublist, List.forall_mem_nil _, List.Pairwise.nil,
    Nat.zero_le _, fun x h => ?_, List.nodup_nil, List.forall_mem_nil _, List.forall_mem_nil _,
    fun _ _ _ => List.forall_mem_nil _, List.forall_mem_nil _⟩, (r.part_known vars t).symm, fun x h => ?_,
    .nil⟩
  · rw [oldest_none] at h
    cases h
  · exact (content_of store rfl).trans (r.value x (inside h))

/-- **The term itself goes out.** Whoever gets it begins with the version of this look. -/
theorem handed (r : Stands store b s) (vars : T → List X) (t : T) :
    Stands store (.fromVersion ((b.now store).part vars t).known (b.written store).base)
      ⟨s.now.part vars t, []⟩ := by
  rw [r.part_known vars t]
  refine .from_version ?_ fun x h _ => ?_
  · rw [← r.part_known vars t]
    exact r.order.distinct.sublist List.filter_sublist
  · have known : x ∈ b.known := r.known ▸ List.mem_of_mem_filter h
    rw [r.find_written known, r.value x known]
    rfl

/-- **An alternative goes on by itself.** It begins with a version of its own, and the branch that stays takes
this version as its base. -/
theorem detached (r : Stands store b s) {i : ℕ} {a : ℕ × ℕ} {e : Env X T} (here : b.left[i]? = some a)
    (finds : Finds store b a e) :
    Stands store { b with
        left := b.left.eraseIdx i
        base := ((b.goBackTo a.1 a.2 []).written store).base
        seen := a.2
        notes := (b.undone a.1).dedup.filter fun x => decide (x ∈ oldest b.known a.2)
        gone := [] } { s with left := s.left.eraseIdx i } ∧
      Stands store (.fromVersion ((b.goBackTo a.1 a.2 []).written store).known
        ((b.goBackTo a.1 a.2 []).written store).base) ⟨e, []⟩ := by
  have mem : a ∈ b.left := List.mem_of_getElem? here
  have there : Stands store (b.goBackTo a.1 a.2 []) ⟨e, []⟩ :=
    r.goBackTo mem finds (List.forall_mem_nil _) .nil (List.forall_mem_nil _) .nil
  have version {x : X} (h : x ∈ oldest b.known a.2) :
      store.find ((b.goBackTo a.1 a.2 []).written store).base x =
        some (content store.toVersions (b.cells.rollback restore a.1).store b.base x) :=
    there.find_written h
  constructor
  · have rebased := r.rebase (v := ((b.goBackTo a.1 a.2 []).written store).base) (seen := a.2)
      (notes := (b.undone a.1).dedup.filter fun x => decide (x ∈ oldest b.known a.2)) (gone := [])
      (fun x known moved => by
        have inside := r.order.untouched x known moved a mem
        have still : (b.cells.rollback restore a.1).store x = .moved := by
          rw [rollback_apply]
          cases found : (b.cells.log.drop a.1).find? fun record => decide (record.1 = x) with
          | none => exact moved
          | some record =>
              have same : record.1 = x := by simpa using List.find?_some found
              exact absurd (same ▸ moved)
                (r.order.records record (List.mem_of_mem_drop (List.mem_of_find?_eq_some found))).2
        rw [version inside, content_moved store still]
        rfl)
      (r.order.marks a mem).2
      (fun x inside unnoted => by
        have still : x ∉ b.undone a.1 := fun h => unnoted
          (List.mem_filter.mpr ⟨List.mem_dedup.mpr h, by simpa using inside⟩)
        rw [version inside, content_same store (OnCells.kept still)]
        rfl)
      ((List.nodup_dedup _).filter _) (fun x h => by simpa using (List.mem_filter.mp h).2)
      (List.forall_mem_nil _)
    exact rebased.fewer (List.eraseIdx_sublist ..) (forall₂_eraseIdx rebased.left i)
  · have known : ((b.goBackTo a.1 a.2 []).written store).known = e.known := finds.known.symm
    rw [known]
    refine .from_version (finds.known ▸ there.order.distinct) fun x h _ => ?_
    rw [version (finds.known ▸ h), finds.value x h]

/-- **The branch that stays may also keep its own version** when an alternative goes on. That costs less if more has
changed since the alternative was left than between the last look and then. -/
theorem keeps_its_version (r : Stands store b s) (i : ℕ) :
    Stands store { b with left := b.left.eraseIdx i } { s with left := s.left.eraseIdx i } :=
  r.fewer (List.eraseIdx_sublist ..) (forall₂_eraseIdx r.left i)

/-- **A cell may be filled from the version at any time**, with no record and no note. Nobody has touched it, so its
content is the same for the branch and for all its alternatives. So a whole frame can be fetched when one of its
variables is needed. -/
theorem fetched (r : Stands store b s) {x : X} (moved : b.cells.store x = .moved) :
    Stands store { b with cells := ⟨Function.update b.cells.store x
      (.of (content store.toVersions b.cells.store b.base x)), b.cells.log⟩ } s := by
  have order := r.order
  let filled : OnCells X T S := { b with cells := ⟨Function.update b.cells.store x
      (.of (content store.toVersions b.cells.store b.base x)), b.cells.log⟩ }
  have own : filled.cells.store x = .of (content store.toVersions b.cells.store b.base x) :=
    Function.update_self ..
  have others {y : X} (other : y ≠ x) : filled.cells.store y = b.cells.store y :=
    Function.update_of_ne other _ _
  have now (y : X) : content store.toVersions filled.cells.store b.base y =
      content store.toVersions b.cells.store b.base y := by
    by_cases same : y = x
    · subst same; exact content_of store own
    · exact content_same store (others same)
  have undone (mark : ℕ) (y : X) : content store.toVersions (filled.cells.rollback restore mark).store b.base y =
      content store.toVersions (b.cells.rollback restore mark).store b.base y := by
    by_cases same : y = x
    · subst same
      have none : y ∉ b.undone mark := fun h => by
        obtain ⟨record, inside, same⟩ := List.mem_map.mp h
        exact (order.records record (List.mem_of_mem_drop inside)).2 (same ▸ moved)
      rw [content_same store (OnCells.kept (b := filled) none), content_same store (OnCells.kept none)]
      exact now y
    · refine content_same store ?_
      rw [rollback_apply, rollback_apply, others same]
  refine ⟨{ order with
      law := fun y inside unnoted => (order.law y inside unnoted).trans (congrArg some (now y).symm)
      untouched := fun y known still a h => ?_
      records := fun record h => ⟨(order.records record h).1, ?_⟩ }, r.known,
    fun y known => (now y).trans (r.value y known),
    r.left.imp fun a _ finds => ⟨finds.known, fun y known => (undone a.1 y).trans (finds.value y known)⟩⟩
  · have other : y ≠ x := by rintro rfl; exact of_ne_moved _ (own.symm.trans still)
    exact order.untouched y known ((others other).symm.trans still) a h
  · by_cases same : record.1 = x
    · change filled.cells.store record.1 ≠ .moved
      rw [same, own]
      exact of_ne_moved _
    · exact fun still => (order.records record h).2 ((others same).symm.trans still)

/-- **Records of variables that the newest alternative does not have can go.** -/
theorem tidied (r : Stands store b s) : Stands store b.tidy s := by
  have order := r.order
  unfold OnCells.tidy
  split
  · next none =>
      refine ⟨{ order with
          marks := fun a h => by rw [none] at h; cases h
          records := List.forall_mem_nil _ }, r.known, r.value, ?_⟩
      have left := r.left
      rw [none] at left
      change List.Forall₂ _ b.left s.left
      rw [none]
      generalize s.left = olds at left
      cases left
      exact .nil
  · next mark n rest is =>
      have newest : (mark, n) ∈ b.left := is ▸ List.mem_cons_self ..
      have mark_le := (order.marks _ newest).1
      have le {a : ℕ × ℕ} (h : a ∈ b.left) : a.1 ≤ mark ∧ a.2 ≤ n := by
        have nested := order.nested
        rw [is] at h nested
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨le_rfl, le_rfl⟩
        · exact (List.pairwise_cons.mp nested).1 a h
      have short : (b.cells.log.take mark).length = mark := by rw [List.length_take, min_eq_left mark_le]
      refine ⟨{ order with
          marks := fun a h => ⟨by
            change a.1 ≤ (b.cells.log.take mark ++ _).length
            rw [List.length_append, short]
            exact (le h).1.trans (Nat.le_add_right _ _), (order.marks a h).2⟩
          records := fun record h => ?_ }, r.known, r.value, ?_⟩
      · rcases List.mem_append.mp h with h | h
        · exact order.records record (List.mem_of_mem_take h)
        · exact order.records record (List.mem_of_mem_drop (List.mem_of_mem_filter h))
      · refine forall₂_imp_of_mem r.left fun a h e finds => ⟨finds.known, fun x known => ?_⟩
        refine Eq.trans (content_same store ?_) (finds.value x known)
        have inside : x ∈ oldest b.known n := oldest_mono (le h).2 (finds.known ▸ known)
        rw [rollback_apply, rollback_apply]
        have split : b.cells.log.drop a.1 =
            (b.cells.log.take mark).drop a.1 ++ b.cells.log.drop mark := by
          conv_lhs => rw [← List.take_append_drop mark b.cells.log]
          rw [List.drop_append_of_le_length (by rw [short]; exact (le h).1)]
        change ((((b.cells.log.take mark ++ (b.cells.log.drop mark).filter
          fun record => decide (record.1 ∈ oldest b.known n)).drop a.1).find?
            fun record => decide (record.1 = x)).elim _ _) = _
        rw [split, List.drop_append_of_le_length (by rw [short]; exact (le h).1), List.find?_append,
          List.find?_append, List.find?_filter]
        congr 3
        funext record
        by_cases same : record.1 = x
        · simp [same, inside]
        · simp [same]

end Stands

/-- **Every operation keeps it**, for the branch that does it and for those that it makes. -/
theorem step_stands (r : Stands store b s) (op : Op X T) :
    Stands store (b.step store vars op).1 (s.step vars op).1 ∧
      List.Forall₂ (Stands store) (b.step store vars op).2 (s.step vars op).2 := by
  cases op with
  | make x =>
      simp only [OnCells.step, Separate.step, r.known]
      split
      · exact ⟨r, .nil⟩
      · next new => exact ⟨r.make new, .nil⟩
  | bind x t =>
      simp only [OnCells.step, Separate.step, r.known]
      split
      · next known => exact ⟨r.bind known.1 t, .nil⟩
      · exact ⟨r, .nil⟩
  | read x => exact ⟨r, .nil⟩
  | leave => exact ⟨r.leave, .nil⟩
  | back =>
      have left := r.left
      have nested := r.order.nested
      simp only [OnCells.step, Separate.step]
      cases is : b.left with
      | nil =>
          rw [is] at left
          cases separate : s.left with
          | nil => exact ⟨r, .nil⟩
          | cons e olds => rw [separate] at left; cases left
      | cons a rest =>
          rw [is] at left nested
          cases separate : s.left with
          | nil => rw [separate] at left; cases left
          | cons e olds =>
              rw [separate] at left
              cases left with
              | cons finds all =>
                  exact ⟨r.goBackTo (is ▸ List.mem_cons_self ..) finds
                    (fun a' h => is ▸ List.mem_cons_of_mem _ h) (List.pairwise_cons.mp nested).2
                    (List.pairwise_cons.mp nested).1 all, .nil⟩
  | cut n => exact ⟨r.fewer (List.drop_sublist _ _) (List.forall₂_drop n r.left), .nil⟩
  | escape t =>
      simp only [OnCells.step, Separate.step, r.known]
      split
      · exact ⟨r.written, .cons (r.handed vars t) .nil⟩
      · exact ⟨r, .nil⟩
  | copy t =>
      simp only [OnCells.step, Separate.step, r.known]
      refine ⟨r, ?_⟩
      split
      · exact .cons (r.copied vars t) .nil
      · exact .nil
  | detach i =>
      simp only [OnCells.step, Separate.step]
      cases here : b.left[i]? with
      | none =>
          have there : s.left[i]? = none := by
            rw [List.getElem?_eq_none_iff] at here ⊢
            exact r.left.length_eq ▸ here
          rw [there]
          exact ⟨r, .nil⟩
      | some a =>
          obtain ⟨e, there, finds⟩ := forall₂_getElem? r.left here
          rw [there]
          obtain ⟨stays, goes⟩ := r.detached here finds
          exact ⟨stays, .cons goes .nil⟩
  | tidy => exact ⟨r.tidied, .nil⟩

theorem begin_stands (store : DroppingVersions X T S) :
    List.Forall₂ (Stands store) (OnCells.begin store) [{}] :=
  .cons ⟨⟨List.nodup_nil, List.forall_mem_nil _, .nil, le_rfl, List.forall_mem_nil _, .nil,
    List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _⟩, rfl,
    List.forall_mem_nil _, .nil⟩ .nil

/-- **Everybody reads his own**, wherever the run begins: for every sequence of operations of all branches each
branch gets the answers that it would get with an environment of its own. The branches of the beginning may
have variables, bindings, alternatives and versions. -/
theorem everybody_reads_his_own_from {bs : List (OnCells X T S)} {ss : List (Separate X T)}
    (start : List.Forall₂ (Stands store) bs ss) (ops : List (ℕ × Op X T)) (i : ℕ) (x : X) :
    ask (OnCells.look store) (run (OnCells.step store vars) bs ops) i x =
      ask Separate.look (run (Separate.step vars) ss ops) i x :=
  ask_related (fun _ _ r => r.look_eq) (run_related (fun _ _ op r => step_stands r op) ops start) i x

/-- **Everybody reads his own**, in a run that begins with nothing. -/
theorem everybody_reads_his_own (store : DroppingVersions X T S) (vars : T → List X)
    (ops : List (ℕ × Op X T)) (i : ℕ) (x : X) :
    ask (OnCells.look store) (run (OnCells.step store vars) (OnCells.begin store) ops) i x =
      ask Separate.look (run (Separate.step vars) [{}] ops) i x :=
  everybody_reads_his_own_from (begin_stands store) ops i x

/-- **A run that begins with the variables and bindings of its caller**, an open goal for instance: the caller
has them in the version `v`, which may have more. -/
theorem an_open_goal_reads_its_own {e : Env X T} {v : S} (distinct : e.known.Nodup)
    (fits : Fits store v (fun _ => False) e) (ops : List (ℕ × Op X T)) (i : ℕ) (x : X) :
    ask (OnCells.look store) (run (OnCells.step store vars) [.fromVersion e.known v] ops) i x =
      ask Separate.look (run (Separate.step vars) [⟨e, []⟩] ops) i x :=
  everybody_reads_his_own_from (.cons (.from_version distinct fits) .nil) ops i x

/-- **The programs learn the same**: every read of a run gets the same answer. -/
theorem everybody_learns_the_same {bs : List (OnCells X T S)} {ss : List (Separate X T)}
    (start : List.Forall₂ (Stands store) bs ss) (ops : List (ℕ × Op X T)) :
    answers (OnCells.step store vars) (OnCells.look store) bs ops =
      answers (Separate.step vars) Separate.look ss ops := by
  induction ops generalizing bs ss with
  | nil => rfl
  | cons o rest ih =>
      have next := act_related (fun _ _ op r => step_stands (vars := vars) r op) start o
      obtain ⟨i, op⟩ := o
      cases op with
      | read x => exact congrArg₂ List.cons (ask_related (fun _ _ r => r.look_eq) start i x) (ih next)
      | _ => exact ih next

/-- **It reads as if what goes out had moved.** In every run the machine of `Branches`, in which variables move, gives
the same answers. So whatever is proved of its answers holds here, too, for instance what a branch has to do when a
term comes back to it (`taken_back` in `Constructs`). -/
theorem reads_as_if_moved (store : DroppingVersions X T S) (vars : T → List X) (ops : List (ℕ × Op X T)) (i : ℕ)
    (x : X) : ask (OnCells.look store) (run (OnCells.step store vars) (OnCells.begin store) ops) i x =
      ask (Branch.look store.toVersions)
        (run (Branch.step store.toVersions vars) (begin store.toVersions) ops) i x :=
  (everybody_reads_his_own store vars ops i x).trans
    (every_branch_reads_its_own store.toVersions vars ops i x).symm

/-! ## What whoever looks finds -/

/-- The bindings of a branch lead only to variables that it has, and so it is with its alternatives. -/
def Separate.Closed (vars : T → List X) (s : Separate X T) : Prop :=
  s.now.Closed vars ∧ ∀ e ∈ s.left, e.Closed vars

omit [DecidableEq X] in
/-- A run that begins with nothing. -/
theorem nothing_closed (vars : T → List X) : ∀ s ∈ [({} : Separate X T)], s.Closed vars := fun s h => by
  obtain rfl := List.mem_singleton.mp h
  exact ⟨Env.closed_empty, List.forall_mem_nil _⟩

theorem Separate.Closed.step (closed : s.Closed vars) (op : Op X T) :
    (s.step vars op).1.Closed vars ∧ ∀ n ∈ (s.step vars op).2, n.Closed vars := by
  obtain ⟨now, left⟩ := closed
  cases op with
  | make x =>
      simp only [Separate.step]
      split
      · exact ⟨⟨now, left⟩, List.forall_mem_nil _⟩
      · exact ⟨⟨now.make x, left⟩, List.forall_mem_nil _⟩
  | bind x t =>
      simp only [Separate.step]
      split
      · next known => exact ⟨⟨now.bind x known.2, left⟩, List.forall_mem_nil _⟩
      · exact ⟨⟨now, left⟩, List.forall_mem_nil _⟩
  | leave =>
      refine ⟨⟨now, fun e h => ?_⟩, List.forall_mem_nil _⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact now
      · exact left e h
  | back =>
      simp only [Separate.step]
      split
      · exact ⟨⟨now, left⟩, List.forall_mem_nil _⟩
      · next e older is =>
          exact ⟨⟨left e (is ▸ List.mem_cons_self ..), fun e' h => left e' (is ▸ List.mem_cons_of_mem _ h)⟩,
            List.forall_mem_nil _⟩
  | cut n => exact ⟨⟨now, fun e h => left e (List.mem_of_mem_drop h)⟩, List.forall_mem_nil _⟩
  | escape t | copy t =>
      refine ⟨⟨now, left⟩, fun n h => ?_⟩
      simp only [Separate.step] at h
      split at h
      · next has =>
          obtain rfl := List.mem_singleton.mp h
          exact ⟨now.part has, List.forall_mem_nil _⟩
      · cases h
  | detach i =>
      simp only [Separate.step]
      split
      · exact ⟨⟨now, left⟩, List.forall_mem_nil _⟩
      · next e is =>
          refine ⟨⟨now, fun e' h => left e' (List.mem_of_mem_eraseIdx h)⟩, fun n h => ?_⟩
          obtain rfl := List.mem_singleton.mp h
          exact ⟨left e (List.mem_of_getElem? is), List.forall_mem_nil _⟩
  | read x | tidy => exact ⟨⟨now, left⟩, List.forall_mem_nil _⟩

/-- **Whoever looks finds everything that his term reaches.** After any run branch `i` hands out `t`. The new branch
has exactly the variables to which the bindings lead from `t`, and each of them stands in its version as branch `i`
read it at that moment. This stays so, whatever all the others do `later`. No walk was needed for it: the version
has all that branch `i` has. -/
theorem whoever_looks_finds_everything {bs : List (OnCells X T S)} {ss : List (Separate X T)}
    (start : List.Forall₂ (Stands store) bs ss) (closed : ∀ s ∈ ss, s.Closed vars)
    (ops later : List (ℕ × Op X T)) {i : ℕ} {b : OnCells X T S} {t : T}
    (here : (run (OnCells.step store vars) bs ops)[i]? = some b) (has : ∀ y ∈ vars t, y ∈ b.known)
    (others : ∀ o ∈ later, o.1 ≠ (run (OnCells.step store vars) bs ops).length) : ∃ d, (run (OnCells.step store vars) bs (ops ++ (i, .escape t) :: later))[
          (run (OnCells.step store vars) bs ops).length]? = some d ∧
      (∀ x, x ∈ d.known ↔ Reaches vars (bindings (b.look store)) t x) ∧
        ∀ x ∈ d.known, store.find d.base x = b.look store x := by
  obtain ⟨s, there, r⟩ := forall₂_getElem?
    (run_related (fun _ _ op r => step_stands (vars := vars) r op) ops start) here
  have now : s.now.Closed vars :=
    (run_invariant (fun _ closed o _ => closed.step o.2) closed s (List.mem_of_getElem? there)).1
  have made : (act (OnCells.step store vars) (run (OnCells.step store vars) bs ops) (i, .escape t))[
      (run (OnCells.step store vars) bs ops).length]? =
        some (.fromVersion ((b.now store).part vars t).known (b.written store).base) := by
    simp only [act, here, OnCells.step, ite_eq_left has]
    rw [List.getElem?_append_right (by simp)]
    simp
  refine ⟨.fromVersion ((b.now store).part vars t).known (b.written store).base, ?_, fun x => ?_,
    fun x mem => ?_⟩
  · rw [run_append]
    exact run_other (l := act (OnCells.step store vars) (run (OnCells.step store vars) bs ops) (i, .escape t))
      made others
  · change x ∈ ((b.now store).part vars t).known ↔ _
    rw [r.part_known vars t, Env.mem_part_iff now (by rw [r.known]; exact has), r.look_eq]
    rfl
  · have known : x ∈ b.known := List.mem_of_mem_filter mem
    change store.find (b.written store).base x = _
    rw [r.find_written known]
    exact (ite_eq_left known).symm

/-! ## Going back behind a look -/

/-- After operations of its own a branch stands for the same branch with separate environments. -/
theorem Stands.after (r : Stands store b s) (ops : List (Op X T)) :
    Stands store (b.after store vars ops) (ops.foldl (fun s op => (s.step vars op).1) s) := by
  induction ops generalizing b s with
  | nil => exact r
  | cons op ops ih => exact ih (step_stands r op).1

/-- **Going back behind a look.** Branch `i` leaves an alternative. Then anybody does anything (`later`): the branch
hands out terms, lets other alternatives go on by themselves, leaves more, goes back to them, discards them. If the
alternative is still there, with `n` newer ones above it, the branch goes back over these and to it. Then it reads for
every variable what it read when it left it, and whoever looks next finds the same in his version. -/
theorem back_behind_a_look {bs : List (OnCells X T S)} {ss : List (Separate X T)}
    (start : List.Forall₂ (Stands store) bs ss) (later : List (ℕ × Op X T)) {i n : ℕ} {b : OnCells X T S}
    (here : bs[i]? = some b) (stays : newerAfter i later 0 = some n) :
    ∃ d, (run (OnCells.step store vars) bs
        ((i, .leave) :: later ++ List.replicate (n + 1) (i, .back)))[i]? = some d ∧
      (∀ x, d.look store x = b.look store x) ∧
        ∀ x ∈ b.known, store.find (d.written store).base x = b.look store x := by
  obtain ⟨s, there, r⟩ := forall₂_getElem? start here
  obtain ⟨s', after, left⟩ := run_newer (vars := vars) later
    (act_here (step := Separate.step vars) there .leave) rfl stays
  have back := run_backs (vars := vars) n after left
  rw [← run_append] at back
  have all := run_related (fun _ _ op r => step_stands (vars := vars) r op)
    ((i, .leave) :: later ++ List.replicate (n + 1) (i, .back)) start
  obtain ⟨d, is, stands⟩ := forall₂_getElem? (R := flip (Stands store)) all.flip back
  have stands : Stands store d ⟨s.now, s'.left.drop (n + 1)⟩ := stands
  have same : d.look store = b.look store := by
    rw [stands.look_eq, r.look_eq]
    rfl
  refine ⟨d, is, congrFun same, fun x known => ?_⟩
  have still : x ∈ d.known := by rw [← stands.known]; exact r.known ▸ known
  rw [stands.find_written still, ← same]
  exact (ite_eq_left still).symm

/-! ## Times instead of numbers of variables -/

omit [DecidableEq X] in
/-- **A time can stand for a number of variables.** `made` says for each variable when it was made. The oldest `n` are
those that were made up to `time`. -/
def Dated (known : List X) (n : ℕ) (made : X → ℕ) (time : ℕ) : Prop :=
  ∀ x ∈ known, x ∈ oldest known n ↔ made x ≤ time

omit [DecidableEq X] in
/-- The time now stands for all variables that are there. -/
theorem dated_now {known : List X} {made : X → ℕ} {time : ℕ} (all : ∀ x ∈ known, made x ≤ time) :
    Dated known known.length made time := fun x inside =>
  ⟨fun _ => all x inside, fun _ => by rwa [oldest_all le_rfl]⟩

/-- When the variables are made. A variable that is made now, perhaps in the place of an old one, gets the time
`now`. -/
def OnCells.madeAfter (b : OnCells X T S) (made : X → ℕ) (now : ℕ) : Op X T → X → ℕ
  | .make x => if x ∈ b.known then made else Function.update made x now
  | _ => made

/-- **Such times stay right, whatever the branch does**, also when it goes back and has fewer variables than `n`. The
clock must never be set back: a variable that is made now gets a later time. -/
theorem dates_stay (r : Stands store b s) {n : ℕ} (le : n ≤ b.known.length) {made : X → ℕ} {time now : ℕ}
    (before : Dated b.known n made time) (later : time < now) (op : Op X T) :
    Dated (b.step store vars op).1.known (min n (b.step store vars op).1.known.length)
      (b.madeAfter made now op) time := by
  have same : Dated b.known (min n b.known.length) made time := by rwa [min_eq_left le]
  cases op with
  | make x =>
      by_cases known : x ∈ b.known
      · simpa only [OnCells.step, OnCells.madeAfter, known, ite_true] using same
      · simp only [OnCells.step, OnCells.madeAfter, known, ite_false]
        intro y inside
        have short : n ≤ (x :: b.known).length := le.trans (Nat.le_succ _)
        rw [min_eq_left short, oldest_cons le]
        rcases List.mem_cons.mp inside with rfl | old
        · rw [Function.update_self]
          exact ⟨fun h => absurd (mem_of_oldest h) known, fun h => absurd h (by omega)⟩
        · have other : y ≠ x := fun same => known (same ▸ old)
          rw [Function.update_of_ne other]
          exact before y old
  | bind x t => simp only [OnCells.step]; split <;> exact same
  | back =>
      simp only [OnCells.step]
      split
      · exact same
      · next a rest is =>
          intro y inside
          have count := (r.order.marks a (is ▸ List.mem_cons_self ..)).2
          have inside : y ∈ oldest b.known a.2 := inside
          change y ∈ oldest (oldest b.known a.2) (min n (oldest b.known a.2).length) ↔ made y ≤ time
          rw [oldest_length count, oldest_oldest (min_le_right _ _), ← before y (mem_of_oldest inside)]
          exact ⟨oldest_mono (min_le_left _ _), fun h => mem_oldest_min h inside⟩
  | escape t => simp only [OnCells.step]; split <;> exact same
  | detach i => simp only [OnCells.step]; split <;> exact same
  | tidy => simp only [OnCells.step, OnCells.tidy]; split <;> exact same
  | _ => exact same

/-- **`seen` can be the time of the last look.** Until the next look nothing has to be done with it, also not when the
branch goes back. -/
theorem seen_is_a_time (r : Stands store b s) {made : X → ℕ} {time now : ℕ}
    (before : Dated b.known b.seen made time) (later : time < now) (op : Op X T) (quiet : op.looks = false) :
    Dated (b.step store vars op).1.known (b.step store vars op).1.seen (b.madeAfter made now op) time := by
  have stays := dates_stay (vars := vars) r r.order.seen_le before later op
  have same : b.seen = min b.seen b.known.length := (min_eq_left r.order.seen_le).symm
  suffices is : (b.step store vars op).1.seen = min b.seen (b.step store vars op).1.known.length by rwa [is]
  cases op with
  | make x =>
      simp only [OnCells.step]
      split
      · exact same
      · exact (min_eq_left (r.order.seen_le.trans (Nat.le_succ _))).symm
  | bind x t => simp only [OnCells.step]; split <;> exact same
  | back =>
      simp only [OnCells.step]
      split
      · exact same
      · next a rest is =>
          change min b.seen a.2 = min b.seen (oldest b.known a.2).length
          rw [oldest_length (r.order.marks a (is ▸ List.mem_cons_self ..)).2]
  | tidy => simp only [OnCells.step, OnCells.tidy]; split <;> exact same
  | escape t | detach n => cases quiet
  | _ => exact same

/-- **The number of an alternative can be the time when it was left**, as long as it is there. -/
theorem left_is_a_time (r : Stands store b s) {a : ℕ × ℕ} (mem : a ∈ b.left) {made : X → ℕ} {time now : ℕ}
    (before : Dated b.known a.2 made time) (later : time < now) (op : Op X T)
    (still : a ∈ (b.step store vars op).1.left) :
    Dated (b.step store vars op).1.known a.2 (b.madeAfter made now op) time := by
  have stays := dates_stay (vars := vars) r (r.order.marks a mem).2 before later op
  rwa [min_eq_left ((step_stands (vars := vars) r op).1.order.marks a still).2] at stays

/-! ## A run at which nobody looks -/

/-- **Only a look writes**: every other operation leaves the version as it is, and a copy begins with the empty
one. -/
theorem only_a_look_writes {op : Op X T} (quiet : op.looks = false) :
    (b.step store vars op).1.base = b.base ∧ ∀ c ∈ (b.step store vars op).2, c.base = store.start := by
  cases op with
  | make x => simp only [OnCells.step]; split <;> exact ⟨rfl, List.forall_mem_nil _⟩
  | bind x t => simp only [OnCells.step]; split <;> exact ⟨rfl, List.forall_mem_nil _⟩
  | back => simp only [OnCells.step]; split <;> exact ⟨rfl, List.forall_mem_nil _⟩
  | copy t =>
      refine ⟨rfl, fun c h => ?_⟩
      simp only [OnCells.step] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        rfl
      · cases h
  | tidy => simp only [OnCells.step, OnCells.tidy]; split <;> exact ⟨rfl, List.forall_mem_nil _⟩
  | escape t | detach n => cases quiet
  | _ => exact ⟨rfl, List.forall_mem_nil _⟩

/-- **Nothing is noted before the first look.** As long as nothing counts as seen, no operation but a look notes
anything. So a run at which nobody looks does for it nothing but the comparison with 0. -/
theorem nothing_noted_before_a_look (never : b.seen = 0 ∧ b.notes = []) {ops : List (Op X T)}
    (quiet : ∀ op ∈ ops, op.looks = false) :
    (b.after store vars ops).seen = 0 ∧ (b.after store vars ops).notes = [] ∧
      (b.after store vars ops).gone = b.gone := by
  induction ops generalizing b with
  | nil => exact ⟨never.1, never.2, rfl⟩
  | cons op ops ih =>
      have one : ((b.step store vars op).1.seen = 0 ∧ (b.step store vars op).1.notes = []) ∧
          (b.step store vars op).1.gone = b.gone := by
        have quiet := quiet op (List.mem_cons_self ..)
        cases op with
        | make x => simp only [OnCells.step]; split <;> exact ⟨never, rfl⟩
        | bind x t =>
            simp only [OnCells.step]
            split
            · simp [OnCells.write, never.1, never.2, oldest_none]
            · exact ⟨never, rfl⟩
        | back =>
            simp only [OnCells.step]
            split
            · exact ⟨never, rfl⟩
            · simp [OnCells.goBackTo, never.1, oldest_none]
        | tidy => simp only [OnCells.step, OnCells.tidy]; split <;> exact ⟨never, rfl⟩
        | escape t | detach n => cases quiet
        | _ => exact ⟨never, rfl⟩
      obtain ⟨seen, notes, gone⟩ := ih one.1 fun o h => quiet o (List.mem_cons_of_mem _ h)
      exact ⟨seen, notes, gone.trans one.2⟩

/-- **It is always right to count less as seen and more as changed**, for instance all variables of a frame if one of
them has changed. What is then written out once too often is what stands there already.

But a variable that was seen and does not count as seen any more is not taken out of the version when it goes. So a
run should lower `seen` in this way only behind variables that do not go before it ends, such as those of its caller. -/
theorem Stands.count_more (r : Stands store b s) {seen : ℕ} {notes : List X} (le : seen ≤ b.seen)
    (once : notes.Nodup) (among : ∀ x ∈ notes, x ∈ oldest b.known seen)
    (all : ∀ x ∈ b.notes, x ∈ oldest b.known seen → x ∈ notes) :
    Stands store { b with seen := seen, notes := notes } s where
  order := { r.order with
    seen_le := le.trans r.order.seen_le
    law := fun x inside unnoted =>
      r.order.law x (oldest_mono le inside) fun h => unnoted (all x h inside)
    notes_once := once
    notes_seen := among
    gone_away := fun x h inside => r.order.gone_away x h (oldest_mono le inside) }
  known := r.known
  value := r.value
  left := r.left.imp fun _ _ finds => ⟨finds.known, finds.value⟩

/-- **To count nothing as seen.** Then nothing is noted, and the next look writes everything out that is there. A run
that begins with variables of its caller may do that, if it does not expect a look. -/
theorem Stands.count_nothing (r : Stands store b s) : Stands store { b with seen := 0, notes := [] } s :=
  r.count_more (Nat.zero_le _) .nil (List.forall_mem_nil _) fun x _ h => by
    rw [oldest_none] at h; cases h

end Runs

end Mettapedia.Machines.VariableCells
