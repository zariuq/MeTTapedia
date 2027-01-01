module

public import Mettapedia.Machines.VariableCells.Constructs
public import Mettapedia.Languages.MeTTa.RankedOccursCheck

/-!
# When a binding needs no check for cycles

**Younger than everything in the value is not enough.** In `V = f(X), X = g(V)` the variable `X` was
made after `V`, and `V` is all that `g(V)` mentions, but the second binding closes a cycle
(`younger_than_its_value`). An older variable can be bound to something younger, and the head of a
clause does that all the time. What counts is what the value *reaches*: binding `x` to `t` closes a cycle
exactly if `t` reaches `x` (`bind_acyclic_iff`).

**A test without a walk.** A number is kept with each cell and with each term, its *level*, so that the
level of a term is at least that of every cell that the term reaches (`Levelled`). Then

* `Levelled.no_check`: `x` can be bound to `t` without a walk if the level of `t` is below that of `x`.
  This is one comparison.

To keep the levels right costs nothing in most cases:

* a new cell can have any level, for instance the time at which it is made (`Levelled.make`), and a new term
  any number that is not below its parts, which are cells and older terms (`Levelled.build`). The time at
  which it is built will do (`Levelled.clock`);
* a binding whose value is not above the variable changes no level (`Levelled.bind`), and neither does the
  first binding of a variable that no term mentions (`Levelled.first`);
* **if the value is above the variable, the cells that it reaches come down to the level of the
  variable** (`Levelled.lower`). For cells that are made for this value, as in the head of a clause, this
  is the level that they get when they are made (`Levelled.build_for`). For others the walk that looks for
  the cycle does it on its way (`Levelled.walk`). It may pass by every older term whose level is small
  enough. More cells than these may come down, for instance all of one activation;
* going back does not have to restore levels (`Levelled.back`). So a walk is paid once: when the same
  binding is made again after going back, the comparison is enough (`Levelled.again`). This is so because
  a variable is bound once. For places that get several values see
  `RankedOccursCheck.Controls.newer_ranks_unsound_after_overwrite`;
* whoever gets a term can take the levels with it (`Levelled.part`).

So a branch that binds in this way never closes a cycle, in any run, with all the alternatives that it leaves,
cuts and goes back to, and whoever gets a term from it does not either (`Checked`, `no_cycle_in_any_run`,
`no_cycle_in_the_cells`). The levels that a term had when it was built are not enough if nobody lowers a
cell (`level_at_birth`).

**A term that comes back closes no cycle** (`take_back_acyclic`): the branch has nothing that mentions the new
variables. But it is a new term for the branch, and so are the values that come with it. The numbers that
they had may be too low, since the branch may have bound one of its own variables in them in the meantime.
Then it is as in `level_at_birth`. The time at which they come back will do (`Levelled.clock`).

**The head of a clause** (`Head`, `head_needs_no_check`, `head_on_a_branch`). Its variables are new. No check is
needed for the first occurrence of a variable of the clause, whatever it is bound to, and none for a
variable of the goal that is bound to a term of the clause in which every variable occurs for the first
time. Every other binding needs it (`part_by_part`, `second_occurrence`).

For the terms of MeTTa, reaching is the relation of `FreshFrameOccursCheck` (`reaches_iff_of_atoms`), where
the case of new variables is proved for whole activations. The ranks of `RankedOccursCheck` are levels
(`levelled_of_ranks`). There a value may not be above its variable. Here that is allowed, if every term
that mentions the variable is above both.

## References

* D. Rémy, *Extension of ML type system with a sorted equation theory on types*, INRIA Research Report
  1766, 1992: levels of type variables, lowered when an older variable is bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

universe u v w

variable {X : Type u} {T : Type v} {vars : T → List X} {σ : X → Option T}

/-! ## The check, exactly -/

/-- No variable is reached from its own value. -/
def Acyclic (vars : T → List X) (σ : X → Option T) : Prop :=
  ∀ x t, σ x = some t → ¬ Reaches vars σ t x

/-- With fewer bindings there are not more cycles. -/
theorem Acyclic.of_sub {τ : X → Option T} (acyclic : Acyclic vars τ)
    (fewer : ∀ y u, σ y = some u → τ y = some u) : Acyclic vars σ :=
  fun x t bound reach => acyclic x t (fewer x t bound) (reach.of_sub fewer)

theorem acyclic_empty : Acyclic vars fun _ => none := fun _ _ none => by cases none

variable [DecidableEq X]

/-- With one more binding a term reaches what it reached, and if this was the bound variable, also what
the value reaches. -/
theorem reaches_update {x y : X} {t u : T}
    (reach : Reaches vars (Function.update σ x (some t)) u y) :
    Reaches vars σ u y ∨ Reaches vars σ u x ∧ Reaches vars σ t y := by
  refine reach.mem (L := fun z => Reaches vars σ u z ∨ Reaches vars σ u x ∧ Reaches vars σ t z)
    (fun z w bound mem v occurs => ?_) fun _ mem => .inl (.of_mem mem)
  by_cases same : z = x
  · subst same
    rw [Function.update_self, Option.some.injEq] at bound
    exact .inr ⟨mem.elim id And.left, .of_mem (bound ▸ occurs)⟩
  · rw [Function.update_of_ne same] at bound
    exact mem.imp (·.trans bound (.of_mem occurs)) fun m => ⟨m.1, m.2.trans bound (.of_mem occurs)⟩

/-- What a term reaches does not change up to the variable that is bound. -/
theorem reaches_after {x : X} {t : T} (reach : Reaches vars σ t x) :
    Reaches vars (Function.update σ x (some t)) t x := by
  by_contra outside
  refine outside (reach.mem (L := Reaches vars (Function.update σ x (some t)) t)
    (fun y u bound mem v occurs => ?_) fun _ => .of_mem)
  have other : y ≠ x := by rintro rfl; exact outside mem
  exact mem.trans (by rwa [Function.update_of_ne other]) (.of_mem occurs)

/-- **The check, exactly.** Binding `x` to `t` closes a cycle if and only if `t` reaches `x`. -/
theorem bind_acyclic_iff (acyclic : Acyclic vars σ) (x : X) (t : T) :
    Acyclic vars (Function.update σ x (some t)) ↔ ¬ Reaches vars σ t x := by
  constructor
  · exact fun after reach => after x t (Function.update_self ..) (reaches_after reach)
  · intro clear y u bound reach
    by_cases same : y = x
    · subst same
      rw [Function.update_self, Option.some.injEq] at bound
      subst bound
      exact clear ((reaches_update reach).elim id And.left)
    · rw [Function.update_of_ne same] at bound
      rcases reaches_update reach with own | ⟨passes, back⟩
      · exact acyclic y u bound own
      · exact clear (back.trans bound passes)

section
open Controls

/-- `V = f(X)`: variable 0 is made first, then variable 1, and then 0 is bound to a term with 1 in it. -/
def upwards : Ops := [(0, .make 0), (0, .make 1), (0, .bind 0 (.pair (.num 5) (.var 1)))]

/-- **It is not enough that a variable is younger than everything in the value.** After `V = f(X)`
nothing is cyclic, and `V` is the only variable of `g(V)` and older than `X`. But `X = g(V)` closes a
cycle. -/
theorem younger_than_its_value :
    ∃ s, (separate upwards)[0]? = some s ∧
      let value : Tiny := .pair (.num 6) (.var 0)
      Acyclic Tiny.vars (bindings s.look) ∧ (∀ y ∈ value.vars, age s.now.known y < age s.now.known 1) ∧
        ¬ Acyclic Tiny.vars (Function.update (bindings s.look) 1 (some value)) := by
  refine ⟨⟨((Env.make (Env.make {} 0) 1).bind 0 (.pair (.num 5) (.var 1))), []⟩, rfl, ?_⟩
  have bound : bindings (Separate.look (⟨((Env.make (Env.make {} 0) 1).bind 0
      (.pair (.num 5) (.var 1))), []⟩ : Separate ℕ Tiny)) =
      Function.update (fun _ => none) 0 (some (.pair (.num 5) (.var 1))) := by
    funext x
    match x with
    | 0 => rfl
    | 1 => rfl
    | x + 2 => simp [bindings, Separate.look, Env.look, Env.bind, Env.make]
  have reachesOne : ∀ x, Reaches Tiny.vars (fun _ : ℕ => (none : Option Tiny))
      (.pair (.num 5) (.var 1)) x → x = 1 := fun x reach =>
    reach.mem (L := (· = 1)) (fun _ _ none => by cases none) (by simp [Tiny.vars])
  have acyclic := (bind_acyclic_iff (vars := Tiny.vars) acyclic_empty 0 (.pair (.num 5) (.var 1))).2
    fun reach => absurd (reachesOne 0 reach) (by decide)
  refine ⟨by rw [bound]; exact acyclic, by decide, ?_⟩
  rw [bound]
  refine fun after => (bind_acyclic_iff acyclic 1 _).1 after ?_
  exact (Reaches.of_mem (x := 0) (by decide)).trans (Function.update_self ..) (.of_mem (by decide))

end

/-! ## Levels: a test without a walk -/

/-- **Levels.** A number for each cell and a number for each term, such that the number of a term is at
least that of every cell that the term reaches. `held` says which terms there are. The values of bound
variables are among them. If two equal terms can have different numbers, `T` is the type of the places
where terms stand. -/
structure Levelled (vars : T → List X) (σ : X → Option T) (cell : X → ℕ) (term : T → ℕ)
    (held : T → Prop) : Prop where
  values : ∀ x t, σ x = some t → held t
  above : ∀ t, held t → ∀ y, Reaches vars σ t y → cell y ≤ term t

namespace Levelled

variable {cell cell' : X → ℕ} {term term' : T → ℕ} {held held' : T → Prop} {t : T} {x : X}

omit [DecidableEq X] in
/-- **One comparison.** If the level of a term is below that of `x`, the term does not reach `x`. -/
theorem no_check (levels : Levelled vars σ cell term held) (there : held t) (below : term t < cell x) :
    ¬ Reaches vars σ t x :=
  fun reach => Nat.not_lt.2 (levels.above t there x reach) below

omit [DecidableEq X] in
/-- **Going back does not have to restore levels.** With fewer bindings a term reaches less. So the
numbers that cells and terms have now are right for the bindings that are left. Terms that are no value
can be forgotten. -/
theorem back (levels : Levelled vars σ cell term held) {before : X → Option T}
    (fewer : ∀ y u, before y = some u → σ y = some u) (sub : ∀ u, held' u → held u)
    (values : ∀ y u, before y = some u → held' u) : Levelled vars before cell term held' where
  values := values
  above u here y reach := levels.above u (sub u here) y (reach.of_sub fewer)

omit [DecidableEq X] in
/-- Cells may come down and terms may go up at any time. A term that is not there can have any number. -/
theorem renumber (levels : Levelled vars σ cell term held) (down : ∀ y, cell' y ≤ cell y)
    (up : ∀ u, held u → term u ≤ term' u) : Levelled vars σ cell' term' held where
  values := levels.values
  above u here y reach := (down y).trans ((levels.above u here y reach).trans (up u here))

private theorem values_update (values : ∀ y u, σ y = some u → held u) {y : X} {u : T}
    (bound : Function.update σ x (some t) y = some u) : held u ∨ u = t := by
  by_cases same : y = x
  · subst same
    rw [Function.update_self, Option.some.injEq] at bound
    exact .inr bound.symm
  · rw [Function.update_of_ne same] at bound
    exact .inl (values y u bound)

/-- **After any binding the levels are right again if the cells that the value reaches come down to the
level of the variable**, or below it, to `l`. Other cells may come down too. The value can be new. Its
number is not below `l`, and other terms may come down to `l` if all that they reach does. -/
theorem lower (levels : Levelled vars σ cell term held) {l : ℕ} (low : l ≤ cell x)
    (down : ∀ y, cell' y ≤ cell y) (reached : ∀ y, Reaches vars σ t y → cell' y ≤ l) (own : l ≤ term' t)
    (numbers : ∀ u, held u → term u ≤ term' u ∨
      l ≤ term' u ∧ ∀ y, Reaches vars σ u y → cell' y ≤ l) :
    Levelled vars (Function.update σ x (some t)) cell' term' fun u => held u ∨ u = t where
  values _ _ := values_update levels.values
  above u here y reach := by
    rcases here with old | rfl
    · rcases numbers u old with kept | ⟨lowered, within⟩
      · rcases reaches_update reach with own | ⟨passes, onward⟩
        · exact (down y).trans ((levels.above u old y own).trans kept)
        · exact (reached y onward).trans (low.trans ((levels.above u old x passes).trans kept))
      · rcases reaches_update reach with own | ⟨_, onward⟩
        · exact (within y own).trans lowered
        · exact (reached y onward).trans lowered
    · rcases reaches_update reach with own' | ⟨_, onward⟩
      · exact (reached y own').trans own
      · exact (reached y onward).trans own

/-- **A binding whose value is not above the variable changes no level.** -/
theorem bind (levels : Levelled vars σ cell term held) (there : held t) (le : term t ≤ cell x) :
    Levelled vars (Function.update σ x (some t)) cell term held := by
  have after := levels.lower le (fun _ => le_rfl) (levels.above t there) le_rfl fun _ _ => .inl le_rfl
  refine after.back (fun _ _ => id) (fun _ => .inl) fun y u bound => ?_
  rcases values_update levels.values bound with old | rfl
  · exact old
  · exact there

omit [DecidableEq X] in
/-- A variable that no term mentions is reached by none. -/
theorem unmentioned (levels : Levelled vars σ cell term held) (new : ∀ u, held u → x ∉ vars u)
    (there : held t) : ¬ Reaches vars σ t x := fun reach =>
  reach.mem (L := (· ≠ x)) (fun z w bound _ _ occurs same => new w (levels.values z w bound) (same ▸ occurs))
    (fun _ occurs same => new t there (same ▸ occurs)) rfl

/-- **The first binding of a variable that no term mentions changes no level**, whatever the numbers are. -/
theorem first (levels : Levelled vars σ cell term held) (there : held t)
    (new : ∀ u, held u → x ∉ vars u) : Levelled vars (Function.update σ x (some t)) cell term held where
  values y u bound := by
    rcases values_update levels.values bound with old | rfl
    · exact old
    · exact there
  above u here y reach := by
    rcases reaches_update reach with own | ⟨passes, _⟩
    · exact levels.above u here y own
    · exact absurd passes (levels.unmentioned new here)

/-- A new cell can have any level, for instance the time at which it is made: no term mentions it. -/
theorem make (levels : Levelled vars σ cell term held) (new : ∀ u, held u → x ∉ vars u) (l : ℕ) :
    Levelled vars σ (Function.update cell x l) term held where
  values := levels.values
  above u here y reach := by
    have other : y ≠ x := by
      rintro rfl
      exact levels.unmentioned new here reach
    rw [Function.update_of_ne other]
    exact levels.above u here y reach

omit [DecidableEq X] in
/-- **A new term can have any number that is not below its parts.** Each of its variables is in an older term
that is a part of it, and then the number of this older term counts. Or it stands there itself, and then its
cell and its value count. -/
theorem build (levels : Levelled vars σ cell term held)
    (parts : ∀ y ∈ vars t, (∃ u, held u ∧ y ∈ vars u ∧ term u ≤ term t) ∨
      cell y ≤ term t ∧ ∀ u, σ y = some u → term u ≤ term t) :
    Levelled vars σ cell term fun u => held u ∨ u = t where
  values x u bound := .inl (levels.values x u bound)
  above u here y reach := by
    rcases here with old | rfl
    · exact levels.above u old y reach
    · rcases part_by_part.1 reach with occurs | ⟨z, mem, w, bound, onward⟩
      · rcases parts y occurs with ⟨w, there, inside, le⟩ | ⟨le, _⟩
        · exact (levels.above w there y (.of_mem inside)).trans le
        · exact le
      · rcases parts z mem with ⟨w', there, inside, le⟩ | ⟨_, le⟩
        · exact (levels.above w' there y ((Reaches.of_mem inside).trans bound onward)).trans le
        · exact (levels.above w (levels.values z w bound) y onward).trans (le w bound)

omit [DecidableEq X] in
/-- The time at which a term is built will do, if no cell is above it. -/
theorem clock (levels : Levelled vars σ cell term held) (now : ∀ y, cell y ≤ term t) :
    Levelled vars σ cell term fun u => held u ∨ u = t where
  values x u bound := .inl (levels.values x u bound)
  above u here y reach := by
    rcases here with old | rfl
    · exact levels.above u old y reach
    · exact now y

omit [DecidableEq X] in
/-- **The walk that looks for `x`, and brings down what it finds to a level `l`.** `seen` are the terms into which
it looks. What it does with a variable in such a term:
* it passes by the variable if it is in an older term that has a number up to `l` and below that of `x`;
* otherwise the variable is not `x`, its cell comes down to `l`, and its value is a term into which the walk
  looks too, or one that it passes by for the same reason.

Then no term into which it has looked reaches `x`, and all that they reach is at `l` or below. -/
theorem walk (levels : Levelled vars σ cell term held) {l : ℕ} (down : ∀ y, cell' y ≤ cell y)
    {seen : T → Prop} (looked : ∀ u, seen u → ∀ y ∈ vars u,
      (∃ w, held w ∧ term w ≤ l ∧ term w < cell x ∧ y ∈ vars w) ∨
        y ≠ x ∧ cell' y ≤ l ∧ ∀ w, σ y = some w → seen w ∨ term w ≤ l ∧ term w < cell x) {u : T}
    (there : seen u) : ¬ Reaches vars σ u x ∧ ∀ y, Reaches vars σ u y → cell' y ≤ l := by
  have all : ∀ y, Reaches vars σ u y → y ≠ x ∧ cell' y ≤ l := fun y reach => by
    have both := reach.mem (L := fun z =>
      (∃ w, held w ∧ term w ≤ l ∧ term w < cell x ∧ Reaches vars σ w z) ∨
        z ≠ x ∧ cell' z ≤ l ∧ ∀ w, σ z = some w → seen w ∨ term w ≤ l ∧ term w < cell x)
      (fun z w bound mem v occurs => by
        rcases mem with ⟨w', here, low, below, inside⟩ | ⟨_, _, values⟩
        · exact .inl ⟨w', here, low, below, inside.trans bound (.of_mem occurs)⟩
        · rcases values w bound with seen | ⟨low, below⟩
          · rcases looked w seen v occurs with ⟨w', here, low, below, inside⟩ | met
            · exact .inl ⟨w', here, low, below, .of_mem inside⟩
            · exact .inr met
          · exact .inl ⟨w, levels.values z w bound, low, below, .of_mem occurs⟩)
      fun v occurs => by
        rcases looked u there v occurs with ⟨w', here, low, below, inside⟩ | met
        · exact .inl ⟨w', here, low, below, .of_mem inside⟩
        · exact .inr met
    rcases both with ⟨w, here, low, below, inside⟩ | ⟨other, lowered, _⟩
    · refine ⟨?_, (down y).trans ((levels.above w here y inside).trans low)⟩
      rintro rfl
      exact levels.no_check here below inside
    · exact ⟨other, lowered⟩
  exact ⟨fun reach => (all x reach).1 rfl, fun y reach => (all y reach).2⟩

/-- **A term that is built for `x`**, as in the head of a clause. Each variable in it is in an older term with a
level below that of `x`, or it is a cell, new or old, but not `x`, and its value, if it has one, has such a
level. Then `x` gets the term without a walk, and the levels are right if the cells in the term come down to
the level of `x`. New cells get it when they are made. -/
theorem build_for (levels : Levelled vars σ cell term held) (down : ∀ y, cell' y ≤ cell y)
    (parts : ∀ y ∈ vars t, (∃ w, held w ∧ term w < cell x ∧ y ∈ vars w) ∨
      y ≠ x ∧ cell' y ≤ cell x ∧ ∀ w, σ y = some w → term w < cell x) (number : cell x ≤ term t) :
    ¬ Reaches vars σ t x ∧
      Levelled vars (Function.update σ x (some t)) cell' term fun u => held u ∨ u = t := by
  obtain ⟨clear, reached⟩ := levels.walk (x := x) (l := cell x) down (seen := (· = t)) (u := t)
    (fun u same y occurs => by
      subst same
      rcases parts y occurs with ⟨w, here, below, inside⟩ | ⟨other, low, values⟩
      · exact .inl ⟨w, here, below.le, below, inside⟩
      · exact .inr ⟨other, low, fun w bound => .inr ⟨(values w bound).le, values w bound⟩⟩) rfl
  exact ⟨clear, levels.lower le_rfl down reached number fun _ _ => .inl le_rfl⟩

/-- **A walk is paid once.** The walk found that `t` does not reach `x`, and brought what `t` reaches, and
`t` itself, down to a level `l` below that of `x`. The branch goes back to where `x` was free. The levels
are right there as they are now, and the same binding needs only the comparison. -/
theorem again (levels : Levelled vars σ cell term held) (free : σ x = none) {l : ℕ}
    (low : l < cell x) (down : ∀ y, cell' y ≤ cell y) (reached : ∀ y, Reaches vars σ t y → cell' y ≤ l)
    (numbers : ∀ u, held u → term u ≤ term' u ∨
      l ≤ term' u ∧ ∀ y, Reaches vars σ u y → cell' y ≤ l)
    (own : cell' x = cell x) (number : term' t = l) :
    Levelled vars σ cell' term' (fun u => held u ∨ u = t) ∧ term' t < cell' x := by
  refine ⟨(levels.lower low.le down reached number.ge numbers).back (fun y u bound => ?_) (fun _ => id)
    fun y u bound => .inl (levels.values y u bound), by rw [own, number]; exact low⟩
  have other : y ≠ x := by
    rintro rfl
    rw [free] at bound
    cases bound
  rw [Function.update_of_ne other]
  exact bound

/-- **Whoever gets a term can take the levels with it**: they are right for the part of the environment that he
has. -/
theorem part {e : Env X T} (levels : Levelled vars (bindings e.look) cell term held) (t : T) :
    Levelled vars (bindings (e.part vars t).look) cell term held :=
  have fewer : ∀ y u, bindings (e.part vars t).look y = some u → bindings e.look y = some u :=
    fun _ _ bound => by
      obtain ⟨mem, value⟩ := Env.bindings_look.1 bound
      exact Env.bindings_look.2 ⟨(Env.mem_part.1 mem).1, value⟩
  levels.back fewer (fun _ => id) fun y u bound => levels.values y u (fewer y u bound)

end Levelled

section
open Controls

/-- **The level that a term had when it was built is not enough.** `T = g(V)` is built, then `X` is made,
and then `V = f(X)` is bound and nobody lowers the level of `X`. The test lets `X = T` through, and `T`
reaches `X`. -/
theorem level_at_birth :
    let T : Tiny := .pair (.num 6) (.var 0)
    let made : ℕ → ℕ := fun x => if x = 0 then 1 else 3
    let built : Tiny → ℕ := fun _ => 2
    Levelled Tiny.vars (fun _ => none) made built (· = T) ∧ built T < made 1 ∧
      Reaches Tiny.vars (Function.update (fun _ => none) 0 (some (.pair (.num 5) (.var 1)))) T 1 := by
  refine ⟨⟨fun _ _ none => (by cases none), fun t here y reach => ?_⟩, by decide, ?_⟩
  · subst here
    rcases part_by_part.1 reach with occurs | ⟨_, _, _, bound, _⟩
    · simp [Tiny.vars] at occurs
      simp [occurs]
    · cases bound
  · exact (Reaches.of_mem (x := 0) (by decide)).trans (Function.update_self ..) (.of_mem (by decide))

end

/-! ## Every run -/

namespace Env

/-- To make a variable binds nothing. -/
theorem bindings_make {e : Env X T} {x : X} (new : x ∉ e.known) :
    bindings (e.make x).look = bindings e.look := by
  funext y
  by_cases same : y = x
  · subst same
    simp [bindings, look, make, new]
  · simp [bindings, look, make, same]

theorem bindings_bind {e : Env X T} {x : X} (known : x ∈ e.known) (t : T) :
    bindings (e.bind x t).look = Function.update (bindings e.look) x (some t) := by
  funext y
  by_cases same : y = x
  · subst same
    simp [bindings, look, bind, known]
  · simp [bindings, look, bind, same]

end Env

/-- What a branch keeps for the test: the numbers of its cells and of the terms, and which terms there are. -/
structure Numbers (X : Type u) (T : Type v) where
  cell : X → ℕ
  term : T → ℕ
  held : T → Prop

/-- **A branch that binds with the test**, in the way described above. `Checked vars s n` says that the branch `s`
has come about by such operations, and that it has the numbers `n` now. -/
inductive Checked (vars : T → List X) : Separate X T → Numbers X T → Prop
  /-- At the start there is no variable and no term. -/
  | start (cell : X → ℕ) (term : T → ℕ) : Checked vars {} ⟨cell, term, fun _ => False⟩
  /-- Make a cell, with any number. No term that is there mentions it. -/
  | make {s : Separate X T} {n : Numbers X T} {x : X} (l : ℕ) : Checked vars s n → x ∉ s.now.known →
      (∀ u, n.held u → x ∉ vars u) →
      Checked vars (s.step vars (.make x)).1 {n with cell := Function.update n.cell x l}
  /-- Build a term from cells and older terms, with a number that is not below theirs. -/
  | build {s : Separate X T} {n : Numbers X T} {t : T} : Checked vars s n →
      (∀ y ∈ vars t, (∃ u, n.held u ∧ y ∈ vars u ∧ n.term u ≤ n.term t) ∨
        n.cell y ≤ n.term t ∧ ∀ u, bindings s.look y = some u → n.term u ≤ n.term t) →
      Checked vars s {n with held := fun u => n.held u ∨ u = t}
  /-- Bring cells down or terms up. A term that is not there can have any number. -/
  | renumber {s : Separate X T} {n : Numbers X T} {cell' : X → ℕ} {term' : T → ℕ} : Checked vars s n →
      (∀ y, cell' y ≤ n.cell y) → (∀ u, n.held u → n.term u ≤ term' u) →
      Checked vars s ⟨cell', term', n.held⟩
  /-- Forget terms that are no value, for instance after going back. -/
  | forget {s : Separate X T} {n : Numbers X T} {held' : T → Prop} : Checked vars s n →
      (∀ u, held' u → n.held u) → (∀ y u, bindings s.look y = some u → held' u) →
      Checked vars s {n with held := held'}
  /-- Bind a free variable that no term mentions, without looking at any number. -/
  | first {s : Separate X T} {n : Numbers X T} {x : X} {t : T} : Checked vars s n → n.held t →
      (∀ u, n.held u → x ∉ vars u) → x ∈ s.now.known → bindings s.look x = none →
      (∀ y ∈ vars t, y ∈ s.now.known) → Checked vars (s.step vars (.bind x t)).1 n
  /-- Bind a free variable after one comparison. -/
  | compare {s : Separate X T} {n : Numbers X T} {x : X} {t : T} : Checked vars s n → n.held t →
      n.term t < n.cell x → x ∈ s.now.known → bindings s.look x = none →
      (∀ y ∈ vars t, y ∈ s.now.known) → Checked vars (s.step vars (.bind x t)).1 n
  /-- Bind a free variable after a walk that did not find it, and that brought down what it met
  (`Levelled.walk`). The term can be there already or be built for the variable, and then the walk looks at
  its parts. The terms into which it has looked may take a lower number, down to `l`. -/
  | walk {s : Separate X T} {n : Numbers X T} {x : X} {t : T} {l : ℕ} {cell' : X → ℕ} {term' : T → ℕ}
      {seen : T → Prop} : Checked vars s n → seen t →
      (∀ u, seen u → ∀ y ∈ vars u,
        (∃ w, n.held w ∧ n.term w ≤ l ∧ n.term w < n.cell x ∧ y ∈ vars w) ∨
          y ≠ x ∧ cell' y ≤ l ∧
            ∀ w, bindings s.look y = some w → seen w ∨ n.term w ≤ l ∧ n.term w < n.cell x) →
      l ≤ n.cell x → (∀ y, cell' y ≤ n.cell y) → l ≤ term' t →
      (∀ u, n.held u → n.term u ≤ term' u ∨ l ≤ term' u ∧ seen u) → x ∈ s.now.known →
      bindings s.look x = none → (∀ y ∈ vars t, y ∈ s.now.known) →
      Checked vars (s.step vars (.bind x t)).1 ⟨cell', term', fun u => n.held u ∨ u = t⟩
  /-- Everything else leaves the numbers as they are now: reading, leaving an alternative, going back,
  discarding alternatives, handing out terms, tidying the log. -/
  | other {s : Separate X T} {n : Numbers X T} {op : Op X T} : Checked vars s n → (∀ x, op ≠ .make x) →
      (∀ x t, op ≠ .bind x t) → Checked vars (s.step vars op).1 n
  /-- Whoever gets a term, and an alternative that goes on by itself, takes the numbers with it. -/
  | handed {s made : Separate X T} {n : Numbers X T} {op : Op X T} : Checked vars s n →
      made ∈ (s.step vars op).2 → Checked vars made n

/-- The numbers are right, nothing is cyclic, and an alternative has no binding that is not there now. -/
private structure Right (vars : T → List X) (s : Separate X T) (n : Numbers X T) : Prop where
  levels : Levelled vars (bindings s.look) n.cell n.term n.held
  acyclic : Acyclic vars (bindings s.look)
  nested : (s.now :: s.left).Pairwise fun newer older =>
    ∀ y u, bindings older.look y = some u → bindings newer.look y = some u

private theorem Right.now {s : Separate X T} {n n' : Numbers X T} {e : Env X T} (right : Right vars s n)
    (levels : Levelled vars (bindings e.look) n'.cell n'.term n'.held) (acyclic : Acyclic vars (bindings e.look))
    (more : ∀ y u, bindings s.look y = some u → bindings e.look y = some u) :
    Right vars {s with now := e} n' := by
  obtain ⟨here, further⟩ := List.pairwise_cons.1 right.nested
  exact ⟨levels, acyclic, List.pairwise_cons.2 ⟨fun a mem y u old => more y u (here a mem y u old), further⟩⟩

private theorem Right.bound {s : Separate X T} {n n' : Numbers X T} (right : Right vars s n) {x : X} {t : T}
    (known : x ∈ s.now.known) (free : bindings s.look x = none) (inside : ∀ y ∈ vars t, y ∈ s.now.known)
    (clear : ¬ Reaches vars (bindings s.look) t x)
    (levels : Levelled vars (Function.update (bindings s.look) x (some t)) n'.cell n'.term n'.held) :
    Right vars (s.step vars (.bind x t)).1 n' := by
  have step : (s.step vars (.bind x t)).1 = {s with now := s.now.bind x t} := ite_eq_left ⟨known, inside⟩
  have same : bindings (s.now.bind x t).look = Function.update (bindings s.look) x (some t) :=
    Env.bindings_bind known t
  rw [step]
  refine right.now (by rw [same]; exact levels)
    (by rw [same]; exact (bind_acyclic_iff right.acyclic x t).2 clear) fun y u bound => ?_
  have other : y ≠ x := by rintro rfl; rw [free] at bound; cases bound
  rw [same, Function.update_of_ne other]
  exact bound

private theorem Right.alternative {s : Separate X T} {n : Numbers X T} (right : Right vars s n)
    {e : Env X T} (mem : e ∈ s.left) :
    Levelled vars (bindings e.look) n.cell n.term n.held ∧ Acyclic vars (bindings e.look) := by
  have fewer := (List.pairwise_cons.1 right.nested).1 e mem
  exact ⟨right.levels.back fewer (fun _ => id) fun y u bound => right.levels.values y u (fewer y u bound),
    right.acyclic.of_sub fewer⟩

private theorem Checked.right {s : Separate X T} {n : Numbers X T} (checked : Checked vars s n) :
    Right vars s n := by
  induction checked with
  | start cell term =>
    have none : bindings (Separate.look ({} : Separate X T)) = fun _ => none := by
      funext y
      simp [bindings, Separate.look, Env.look]
    exact ⟨⟨fun y u bound => (by rw [none] at bound; cases bound), nofun⟩,
      (by rw [none]; exact acyclic_empty), List.pairwise_singleton ..⟩
  | @make s n x l _ unknown new right =>
    have step : (s.step vars (.make x)).1 = {s with now := s.now.make x} := ite_eq_right unknown
    have same : bindings (s.now.make x).look = bindings s.look := Env.bindings_make unknown
    rw [step]
    exact right.now (by rw [same]; exact right.levels.make new l) (by rw [same]; exact right.acyclic)
      fun y u bound => by rw [same]; exact bound
  | build _ parts right => exact ⟨right.levels.build parts, right.acyclic, right.nested⟩
  | renumber _ down up right => exact ⟨right.levels.renumber down up, right.acyclic, right.nested⟩
  | forget _ sub values right =>
    exact ⟨right.levels.back (fun _ _ => id) sub values, right.acyclic, right.nested⟩
  | first _ there new known free inside right =>
    exact right.bound known free inside (right.levels.unmentioned new there) (right.levels.first there new)
  | compare _ there below known free inside right =>
    exact right.bound known free inside (right.levels.no_check there below) (right.levels.bind there below.le)
  | walk _ first looked low down own numbers known free inside right =>
    have walked := fun u (there : _) => right.levels.walk down looked (u := u) there
    exact right.bound known free inside (walked _ first).1 (right.levels.lower low down (walked _ first).2 own
      fun u old => (numbers u old).imp id fun ⟨lowered, seen⟩ => ⟨lowered, (walked u seen).2⟩)
  | @other s n op _ notMake notBind right =>
    cases op with
    | make x => exact absurd rfl (notMake x)
    | bind x t => exact absurd rfl (notBind x t)
    | read x | escape t | copy t | tidy => exact right
    | leave =>
      obtain ⟨here, _⟩ := List.pairwise_cons.1 right.nested
      exact ⟨right.levels, right.acyclic, List.pairwise_cons.2
        ⟨List.forall_mem_cons.2 ⟨fun _ _ => id, here⟩, right.nested⟩⟩
    | back =>
      simp only [Separate.step]
      split
      · exact right
      · next e older left =>
        have own := right.alternative (left ▸ List.mem_cons_self)
        have nested := right.nested
        rw [left] at nested
        exact ⟨own.1, own.2, (List.pairwise_cons.1 nested).2⟩
    | cut k =>
      exact ⟨right.levels, right.acyclic, right.nested.sublist ((List.drop_sublist k _).cons_cons _)⟩
    | detach k =>
      simp only [Separate.step]
      split
      · exact right
      · exact ⟨right.levels, right.acyclic, right.nested.sublist ((List.eraseIdx_sublist ..).cons_cons _)⟩
  | @handed s made n op _ mem right =>
    have part : ∀ t, Right vars (⟨s.now.part vars t, []⟩ : Separate X T) n := fun t =>
      ⟨right.levels.part t, right.acyclic.of_sub fun _ _ bound => by
        obtain ⟨mem, value⟩ := Env.bindings_look.1 bound
        exact Env.bindings_look.2 ⟨(Env.mem_part.1 mem).1, value⟩, List.pairwise_singleton ..⟩
    cases op with
    | escape t | copy t =>
      simp only [Separate.step] at mem
      split at mem
      · rw [List.mem_singleton.1 mem]
        exact part t
      · cases mem
    | detach k =>
      simp only [Separate.step] at mem
      split at mem
      · cases mem
      · next e there =>
        rw [List.mem_singleton.1 mem]
        have own := right.alternative (List.mem_of_getElem? there)
        exact ⟨own.1, own.2, List.pairwise_singleton ..⟩
    | _ => cases mem

/-- **No run ever closes a cycle, and the numbers are always right.** The branch, and whoever gets a term from
it, can do whatever it likes in any order, with any alternatives, as long as it binds in one of the ways
above: a variable that no term mentions, or after one comparison, or after a walk. Then nothing is
cyclic, for the branch and for each of its alternatives. -/
theorem no_cycle_in_any_run {s : Separate X T} {n : Numbers X T} (checked : Checked vars s n) :
    Acyclic vars (bindings s.look) ∧ Levelled vars (bindings s.look) n.cell n.term n.held ∧
      ∀ e ∈ s.left, Acyclic vars (bindings e.look) :=
  have right := checked.right
  ⟨right.acyclic, right.levels, fun _ mem => (right.alternative mem).2⟩

/-- **And so it is in the cells.** What a branch of the machine reads for its variables is not cyclic, if the
branch for which it stands binds with the test. -/
theorem no_cycle_in_the_cells {S : Type w} {store : Versions X T S} {b : Branch X T S} {s : Separate X T}
    {n : Numbers X T} (r : Represents store vars b s) (checked : Checked vars s n) :
    Acyclic vars (bindings (b.look store)) := by
  rw [r.look_eq]
  exact (no_cycle_in_any_run checked).1

section
open Controls

/-- `V` is variable 0 and `X` is variable 1. These are `f(X)` and `g(V)`. -/
abbrev Controls.fX : Tiny := .pair (.num 5) (.var 1)
abbrev Controls.gV : Tiny := .pair (.num 6) (.var 0)

/-- Both variables are made and an alternative is left. `V` is bound to `f(X)`,
the branch goes back, and it binds `V` to `f(X)` again. -/
def twice : List (Op ℕ Tiny) := [.make 0, .make 1, .leave, .bind 0 fX, .back, .bind 0 fX]

/-- **A run with the test.** The cells get the numbers 1 and 3, `g(V)` is built with 2 and `f(X)` with 4. The
first binding of the older variable `V` to `f(X)` needs a walk, which brings `X` and `f(X)` down to 0. After
going back the same binding needs only the comparison. At the end `X` cannot be bound to `g(V)` by a
comparison, and that is right, since `g(V)` reaches `X`. -/
theorem twice_checked :
    ∃ n, Checked Tiny.vars (twice.foldl (fun s op => (s.step Tiny.vars op).1) {}) n ∧ n.held gV ∧
      n.term fX < n.cell 0 ∧ ¬ n.term gV < n.cell 1 := by
  let number : Tiny → ℕ := fun t => if t = fX then 4 else 2
  let lowered : Tiny → ℕ := fun t => if t = fX then 0 else 2
  have made := (Checked.start (vars := Tiny.vars) (fun _ : ℕ => 0) number).make (x := 0) 1 (by decide) nofun
  have built := made.build (t := gV) (by
    intro y occurs
    obtain rfl : y = 0 := by simpa [Tiny.vars] using occurs
    exact .inr ⟨by decide, fun u bound => by cases bound⟩)
  have both := built.make (x := 1) 3 (by decide) (by rintro u (⟨⟨⟩⟩ | rfl); decide)
  have all := both.build (t := fX) (by
    intro y occurs
    obtain rfl : y = 1 := by simpa [Tiny.vars] using occurs
    exact .inr ⟨by decide, fun u bound => by cases bound⟩)
  have left := all.other (op := .leave) nofun nofun
  have walked := left.walk (x := 0) (t := fX) (l := 0) (seen := (· = fX)) (term' := lowered)
    (cell' := fun x => if x = 1 then 0 else if x = 0 then 1 else 0) rfl
    (by
      rintro u rfl y occurs
      obtain rfl : y = 1 := by simpa [Tiny.vars] using occurs
      exact .inr ⟨by decide, by decide, fun u bound => by cases bound⟩)
    (Nat.zero_le _)
    (by
      intro y
      by_cases one : y = 1
      · subst one; decide
      · by_cases zero : y = 0
        · subst zero; decide
        · simp [one, zero])
    (Nat.zero_le _)
    (by
      rintro u ((⟨⟨⟩⟩ | rfl) | rfl)
      · exact .inl (by decide)
      · exact .inr ⟨Nat.zero_le _, rfl⟩)
    (by decide) rfl (by decide)
  have back := walked.other (op := .back) nofun nofun
  exact ⟨_, back.compare (x := 0) (t := fX) (.inr rfl) (by decide) (by decide) rfl (by decide),
    .inl (.inl (.inr rfl)), by decide, by decide⟩

end

/-! ## What comes back -/

/-- **A term that comes back closes no cycle.** If nothing is cyclic in the branch and in what was kept, then
nothing is cyclic after the branch has taken in what was kept, whichever of its variables are the
branch's own. So nothing has to be checked. -/
theorem take_back_acyclic (s : Separate X T) {e : Env X T} (closed : s.now.Closed vars)
    (closed' : e.Closed vars) (acyclic : Acyclic vars (bindings s.look))
    (acyclic' : Acyclic vars (bindings e.look)) {rename : (X → X) → T → T}
    (names : ∀ ρ t, vars (rename ρ t) = (vars t).map ρ) {own : X → Bool} {fresh : X → X}
    (has : ∀ x ∈ e.known, own x = true → x ∈ s.now.known)
    (new : ∀ x ∈ e.known, own x = false → fresh x ∉ s.now.known)
    (apart : ∀ x ∈ e.known, ∀ y ∈ e.known, own x = false → own y = false → fresh x = fresh y → x = y) :
    Acyclic vars (bindings
      ((takeIn rename own fresh e).foldl (fun s op => (Separate.step vars s op).1) s).look) := by
  obtain ⟨_, known, old, others⟩ := takeIn_spec s closed' names has new apart
  set s' := (takeIn rename own fresh e).foldl (fun s op => (Separate.step vars s op).1) s
  -- the bindings of the branch lead only to its own variables
  have stays : ∀ z u, bindings s'.look z = some u → z ∈ s.now.known →
      bindings s.look z = some u ∧ ∀ y ∈ vars u, y ∈ s.now.known := fun z u bound mem => by
    rw [bindings, old z mem] at bound
    exact ⟨bound, closed z mem u (Env.bindings_look.1 bound).2⟩
  -- the values that came back lead to those that came back, as they did, or to the branch's own
  have back : ∀ x ∈ e.known, own x = false → ∀ u, bindings s'.look (fresh x) = some u →
      ∃ w, bindings e.look x = some w ∧ ∀ y ∈ vars u, y ∈ s.now.known ∨
        ∃ z ∈ vars w, z ∈ e.known ∧ own z = false ∧ fresh z = y := fun x mem notOwn u bound => by
    rw [bindings, others x mem notOwn, Option.join_some, Option.map_eq_some_iff] at bound
    obtain ⟨w, value, rfl⟩ := bound
    refine ⟨w, Env.bindings_look.2 ⟨mem, value⟩, fun y occurs => ?_⟩
    rw [names] at occurs
    obtain ⟨z, inside, rfl⟩ := List.mem_map.1 occurs
    have kept := closed' x mem w value z inside
    unfold nameBack
    cases kind : own z with
    | true => exact .inl (has z kept kind)
    | false => exact .inr ⟨z, inside, kept, kind, rfl⟩
  intro z t bound reach
  by_cases mine : z ∈ s.now.known
  · obtain ⟨before, inside⟩ := stays z t bound mine
    refine acyclic z t before (reach.mem
      (L := fun y => y ∈ s.now.known ∧ Reaches vars (bindings s.look) t y)
      (fun y u step mem v occurs => ?_) fun y occurs => ⟨inside y occurs, .of_mem occurs⟩).2
    obtain ⟨step', inside'⟩ := stays y u step mem.1
    exact ⟨inside' v occurs, mem.2.trans step' (.of_mem occurs)⟩
  · have there : z ∈ s'.now.known := by
      by_contra absent
      simp [bindings, Separate.look, Env.look, absent] at bound
    obtain ⟨x, mem, notOwn, rfl⟩ := ((known z).1 there).resolve_left mine
    obtain ⟨w, value, parts⟩ := back x mem notOwn t bound
    have cycle := reach.mem (L := fun y => y ∈ s.now.known ∨
        ∃ v ∈ e.known, own v = false ∧ fresh v = y ∧ Reaches vars (bindings e.look) w v)
      (fun y u step here v occurs => by
        rcases here with inside | ⟨y', mem', notOwn', rfl, reach'⟩
        · exact .inl ((stays y u step inside).2 v occurs)
        · obtain ⟨w', value', parts'⟩ := back y' mem' notOwn' u step
          exact (parts' v occurs).imp id fun ⟨v', inside, kept, kind, same⟩ =>
            ⟨v', kept, kind, same, reach'.trans value' (.of_mem inside)⟩)
      fun y occurs => (parts y occurs).imp id fun ⟨v, inside, kept, kind, same⟩ =>
        ⟨v, kept, kind, same, .of_mem inside⟩
    obtain ⟨v, kept, kind, same, reach'⟩ := cycle.resolve_left mine
    exact acyclic' x w value (apart v kept x mem kind notOwn same ▸ reach')

/-! ## The head of a clause -/

/-- No value mentions `x`. -/
def Unmentioned (vars : T → List X) (σ : X → Option T) (x : X) : Prop :=
  ∀ y u, σ y = some u → x ∉ vars u

omit [DecidableEq X] in
/-- A variable that no value mentions is reached only by terms in which it occurs. -/
theorem Unmentioned.not_reaches {x : X} (new : Unmentioned vars σ x) {t : T} (absent : x ∉ vars t) :
    ¬ Reaches vars σ t x := fun reach =>
  reach.mem (L := (· ≠ x)) (fun y u bound _ _ occurs same => new y u bound (same ▸ occurs))
    (fun _ mem same => absent (same ▸ mem)) rfl

/-- A variable that the branch did not have is free when it is made, and no value mentions it. To make
variables binds nothing (`Env.bindings_make`), so this holds for all variables of a clause together. -/
theorem unknown_unmentioned {e : Env X T} (closed : e.Closed vars) {x : X} (new : x ∉ e.known) :
    bindings e.look x = none ∧ Unmentioned vars (bindings e.look) x := by
  refine ⟨by simp [bindings, Env.look, new], fun y t bound occurs => ?_⟩
  obtain ⟨mem, value⟩ := Env.bindings_look.1 bound
  exact new (closed y mem t value x occurs)

/-- The bindings of the head of a clause, one after the other. `unmet` are the variables of the clause that
have not occurred so far. Two kinds need no check, and nobody has to walk or to compare. -/
inductive Head (vars : T → List X) : (X → Option T) → Finset X → List (X × T) → Prop
  | nil {σ : X → Option T} {unmet : Finset X} : Head vars σ unmet []
  /-- A variable of the clause at its first occurrence gets the argument that stands there. -/
  | first {σ : X → Option T} {unmet : Finset X} {x : X} {t : T} {rest : List (X × T)} : x ∈ unmet →
      (∀ y ∈ vars t, y ∉ unmet) → Head vars (Function.update σ x (some t)) (unmet.erase x) rest →
      Head vars σ unmet ((x, t) :: rest)
  /-- A variable of the goal gets a term of the clause in which every variable occurs for the first
  time. -/
  | build {σ : X → Option T} {unmet : Finset X} {x : X} {t : T} {rest : List (X × T)} : x ∉ unmet →
      (∀ y ∈ vars t, y ∈ unmet) →
      Head vars (Function.update σ x (some t)) (unmet \ (vars t).toFinset) rest →
      Head vars σ unmet ((x, t) :: rest)
  /-- Any other binding, with the check. -/
  | checked {σ : X → Option T} {unmet : Finset X} {x : X} {t : T} {rest : List (X × T)} : x ∉ unmet →
      ¬ Reaches vars σ t x → Head vars (Function.update σ x (some t)) (unmet \ (vars t).toFinset) rest →
      Head vars σ unmet ((x, t) :: rest)

/-- **None of the bindings of a head closes a cycle**, in whatever order they come, if the check is made for those
that are not a first occurrence and not a new term. At the start the variables of the clause are new: they
are free, and no value mentions them. -/
theorem head_needs_no_check {unmet : Finset X} {writes : List (X × T)} (head : Head vars σ unmet writes)
    (acyclic : Acyclic vars σ) (new : ∀ x ∈ unmet, σ x = none ∧ Unmentioned vars σ x) :
    Acyclic vars (writes.foldl (fun σ w => Function.update σ w.1 (some w.2)) σ) := by
  have goal : ∀ {σ : X → Option T} {unmet : Finset X} {x : X} {t : T},
      (∀ x ∈ unmet, σ x = none ∧ Unmentioned vars σ x) → x ∉ unmet → ∀ y ∈ unmet \ (vars t).toFinset,
        Function.update σ x (some t) y = none ∧ Unmentioned vars (Function.update σ x (some t)) y := by
    intro σ unmet x t new outside y left
    obtain ⟨old, notHere⟩ := Finset.mem_sdiff.1 left
    have other : y ≠ x := by rintro rfl; exact outside old
    refine ⟨by rw [Function.update_of_ne other]; exact (new y old).1, fun z u bound occurs => ?_⟩
    by_cases same : z = x
    · subst same
      rw [Function.update_self, Option.some.injEq] at bound
      exact notHere (List.mem_toFinset.2 (bound ▸ occurs))
    · rw [Function.update_of_ne same] at bound
      exact (new y old).2 z u bound occurs
  induction head with
  | nil => exact acyclic
  | @first σ unmet x t rest mem avoids _ ih =>
    have absent : x ∉ vars t := fun occurs => avoids x occurs mem
    refine ih ((bind_acyclic_iff acyclic x t).2 ((new x mem).2.not_reaches absent)) fun y left => ?_
    obtain ⟨other, old⟩ := Finset.mem_erase.1 left
    refine ⟨by rw [Function.update_of_ne other]; exact (new y old).1, fun z u bound occurs => ?_⟩
    by_cases same : z = x
    · subst same
      rw [Function.update_self, Option.some.injEq] at bound
      exact avoids y (bound ▸ occurs) old
    · rw [Function.update_of_ne same] at bound
      exact (new y old).2 z u bound occurs
  | @build σ unmet x t rest outside inside _ ih =>
    have clear : ¬ Reaches vars σ t x := fun reach => by
      rcases part_by_part.1 reach with occurs | ⟨y, occurs, u, bound, _⟩
      · exact outside (inside x occurs)
      · rw [(new y (inside y occurs)).1] at bound
        cases bound
    exact ih ((bind_acyclic_iff acyclic x t).2 clear) (goal new outside)
  | @checked σ unmet x t rest outside clear _ ih =>
    exact ih ((bind_acyclic_iff acyclic x t).2 clear) (goal new outside)

/-- **On a branch**: the variables of the clause are any that the branch does not have yet. -/
theorem head_on_a_branch {e : Env X T} (closed : e.Closed vars) (acyclic : Acyclic vars (bindings e.look))
    {unmet : Finset X} (new : ∀ x ∈ unmet, x ∉ e.known) {writes : List (X × T)}
    (head : Head vars (bindings e.look) unmet writes) :
    Acyclic vars (writes.foldl (fun σ w => Function.update σ w.1 (some w.2)) (bindings e.look)) :=
  head_needs_no_check head acyclic fun x mem => unknown_unmentioned closed (new x mem)

section
open Controls

/-- The head `p(X, f(X), Y)` and the goal `p(A, B, C)`, where the variables of the goal are 0, 1 and 2, `X`
is 10 and `Y` is 11: `X` gets `A`, `B` gets `f(X)`, and `Y` gets `C`. The first and the last binding need
no check. The second one does, because `X` has occurred before: `A` and `B` could be the same variable. -/
theorem first_occurrences :
    Head Tiny.vars (fun _ => none) {10, 11} [(10, .var 0), (1, .pair (.num 5) (.var 10)), (11, .var 2)] := by
  refine .first (by decide) (by decide) (.checked (by decide) (fun reach => ?_)
    (.first (by decide) (by decide) .nil))
  have inside : 1 = 10 ∨ 1 = 0 := reach.mem (L := fun y => y = 10 ∨ y = 0)
    (fun z u bound _ y occurs => by
      by_cases same : z = 10
      · subst same
        rw [Function.update_self, Option.some.injEq] at bound
        subst bound
        exact .inr (by simpa [Tiny.vars] using occurs)
      · rw [Function.update_of_ne same] at bound
        cases bound)
    fun y occurs => .inl (by simpa [Tiny.vars] using occurs)
  omega

/-- The head `p(f(X))` and the goal `p(A)`: `A` gets `f(X)`, without a check. -/
theorem new_term : Head Tiny.vars (fun _ => none) {10} [(0, .pair (.num 5) (.var 10))] :=
  .build (by decide) (by decide) .nil

/-- **A variable that has occurred before needs a check.** With the head `p(X, f(X))` and the goal
`p(A, A)`, `X` gets `A`, and then `A` gets `f(X)`. That closes a cycle, although `X` is new in this
clause. -/
theorem second_occurrence :
    Acyclic Tiny.vars (Function.update (fun _ => none) 10 (some (.var 0))) ∧
      ¬ Acyclic Tiny.vars (Function.update (Function.update (fun _ => none) 10 (some (.var 0))) 0
        (some (.pair (.num 5) (.var 10)))) := by
  have acyclic : Acyclic Tiny.vars (Function.update (fun _ : ℕ => none) 10 (some (Tiny.var 0))) :=
    head_needs_no_check (unmet := {10}) (writes := [(10, Tiny.var 0)])
      (.first (by decide) (by decide) .nil) acyclic_empty
      fun x _ => ⟨rfl, fun _ _ none => by cases none⟩
  refine ⟨acyclic, fun after => (bind_acyclic_iff acyclic 0 _).1 after ?_⟩
  exact (Reaches.of_mem (x := 10) (by decide)).trans (Function.update_self ..) (.of_mem (by decide))

end

/-! ## The terms of MeTTa -/

section Atoms

open Languages.MeTTa.OSLFCore (Atom)
open Languages.MeTTa.SubstitutionAlgebra (Subst Var)

omit [DecidableEq X] in
/-- For the terms of MeTTa this is the relation of `FreshFrameOccursCheck`, so everything that is proved
there holds of it. -/
theorem reaches_iff_of_atoms {σ : Subst} {t : Atom} {x : Var} :
    Reaches Languages.MeTTa.SubstitutionAlgebra.vars σ t x ↔
      Languages.MeTTa.FreshFrameOccursCheck.Reaches σ t x := by
  constructor
  · intro reach
    by_contra apart
    obtain ⟨L, stays, starts, outside⟩ :=
      Languages.MeTTa.FreshFrameOccursCheck.not_reaches_iff_outClosed.1 apart
    exact outside (reach.mem stays starts)
  · exact fun reach =>
      Languages.MeTTa.FreshFrameOccursCheck.reaches_mem_of_outClosed (stays_reaches t) (fun _ => .of_mem) reach

/-- **The ranks of `RankedOccursCheck` are levels**: if no value mentions a variable above its own, and the rank
of a term bounds those of its variables, then it bounds those of all that the term reaches. -/
theorem levelled_of_ranks {rank : Var → ℕ} {termRank : Atom → ℕ} {σ : Subst}
    (weak : Languages.MeTTa.RankedOccursCheck.WeaklyRanked rank σ)
    (ranks : Languages.MeTTa.RankedOccursCheck.RanksTerms termRank rank) {held : Atom → Prop}
    (values : ∀ x t, σ x = some t → held t) :
    Levelled Languages.MeTTa.SubstitutionAlgebra.vars σ rank termRank held where
  values := values
  above t _ _ reach := reach.mem (L := fun z => rank z ≤ termRank t)
    (fun z u bound le y occurs => (weak z u bound y occurs).trans le) (ranks t)

end Atoms

end Mettapedia.Machines.VariableCells
