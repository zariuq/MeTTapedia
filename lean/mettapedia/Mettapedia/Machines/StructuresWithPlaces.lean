module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Perm.Basic
public import Mettapedia.Machines.ConstructorContext

/-!
# Structures with open places

A function may put the results of its last call into structures of its own, as in `[x|ys]`, where `ys`
is what the call returns. Such a structure need not wait for the call. It can be made first, with an
open place where the result belongs; then the call gets the place, and fills it. So the call is a
jump, and the function runs as a loop, however often it calls itself.

`ConstructorContext` has this for functions with one result. Here a call may have several results, each
with a place of its own, as in `partition/4`. And a result may be handed on as it is: then the call gets
the very place that the caller was given, and nothing is written.

## The idea

A place is **a position in the result**. So nothing has to be said about addresses: two places are the
same if and only if they are the same part of the same result.

What a run has made so far is a structure with open places (`Structure`), and a jump puts structures into
these places (`Structure.into`). A machine does not go through the structure to do so. It keeps for each
result of the next call the place where it belongs, and what it has written (`Site`); a jump writes below
these places and nowhere else (`Site.jump`). The memory is the list of all that was written, in the order
in which it was written. So one can say that a place was written twice, and what is read there then.

## What is proved

* `Structure.fill_into`: to put structures into places and then to fill what is open is the same as to
  fill the structures first.
* **`Run.holds`**: at every moment of a run, what has been written are the cells of the structure made so
  far, each of them once, and the places of the next call are its open places, each of them once.
* `Run.written_once`: no place is written twice, and none is written that is still open.
* **`Run.returns`**: when the last call has returned, what is read at the place of a result is the value
  that the result has if each call returns first and the structures are made afterwards; and nothing else
  can be read there.
* `Run.unfinished`: before that, nothing can be read at the place of a result in which a place is open.
* `Run.elsewhere`: a run writes nowhere but in its own results.
* `Run.Stops.written_le`, `Run.Stops.written_lt`: how much it has written, if it writes at most `c` cells
  in each jump and stops when there are `N`: at most `c` for each jump, and never as many as `N + c`.
* `frames_run`: for functions with one result this is the theory of `ConstructorContext`.

## What is assumed

`Run.Once`: **each result of the next call stands at most at one place** in the structures. It may stand
at none; then nobody wants it. `Controls.twice`: if it stands at two places, one of them is never
filled. `Controls.one_place_for_two`: if two results get the same place, it is written twice, and what is
read there depends on who looks.

## What is not covered

How a machine finds room for a cell, and that different positions lie at different addresses: see
`ConstructorContextHeap` for one result. What other goals of the caller may do with a result before it
is there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StructuresWithPlaces

open ConstructorContext (Frame plug plug_append)

universe u v w w'

/-! ## Structures -/

/-- **What values are made of.** Each shape has a number of parts, and `make` is the value that it has if
its parts have these values. -/
structure Making (Value : Type u) : Type (max u (v + 1)) where
  Shape : Type v
  parts : Shape → ℕ
  make : (s : Shape) → (Fin (parts s) → Value) → Value

variable {Value : Type u} {M : Making.{u, v} Value} {P : Type w} {Q : Type w'}

/-- **A structure with open places.** It is a value that is there already; or a place that is still open,
with the name of what belongs there; or a shape with structures as its parts. -/
inductive Structure (M : Making.{u, v} Value) (P : Type w) : Type (max u v w)
  | value (x : Value)
  | place (p : P)
  | made (s : M.Shape) (kids : Fin (M.parts s) → Structure M P)

/-- **One cell of memory**: a value that was there already, or a shape. The parts of a shape are at the
positions below it. -/
inductive Cell (M : Making.{u, v} Value) : Type (max u v)
  | value (x : Value)
  | shape (s : M.Shape)

namespace Structure

/-- **The value of a structure**, if what belongs into its places has the values `y`. -/
def fill (y : P → Value) : Structure M P → Value
  | .value x => x
  | .place p => y p
  | .made s kids => M.make s fun i => (kids i).fill y

/-- **Put a structure into each place.** -/
def into (g : P → Structure M Q) : Structure M P → Structure M Q
  | .value x => .value x
  | .place p => g p
  | .made s kids => .made s fun i => (kids i).into g

/-- To put structures into places and then to fill what is open is the same as to fill the structures
first. -/
theorem fill_into (g : P → Structure M Q) (y : Q → Value) (t : Structure M P) :
    (t.into g).fill y = t.fill fun p => (g p).fill y := by
  induction t with
  | value x => rfl
  | place p => rfl
  | made s kids ih => exact congrArg (M.make s) (funext ih)

end Structure

/-! ## Positions -/

section Positions

variable {X Y : Type*} {n : ℕ}

/-- Something at a position, seen from further up: `a` is the way down to where it was seen from. -/
def below (a : List ℕ) (e : List ℕ × X) : List ℕ × X := (a ++ e.1, e.2)

theorem map_below_nil (l : List (List ℕ × X)) : l.map (below []) = l := List.map_id' l

theorem below_below (a b : List ℕ) (l : List (List ℕ × X)) :
    (l.map (below b)).map (below a) = l.map (below (a ++ b)) := by
  rw [List.map_map]
  exact List.map_congr_left fun e _ => by simp only [Function.comp, below, List.append_assoc]

/-- **What is at the positions of several things side by side.** The first number of a position says in
which of them it is. -/
def gather (f : Fin n → List (List ℕ × X)) : List (List ℕ × X) :=
  (List.finRange n).flatMap fun i => (f i).map (below [i.val])

theorem mem_gather {f : Fin n → List (List ℕ × X)} {a : List ℕ} {x : X} :
    (a, x) ∈ gather f ↔ ∃ i : Fin n, ∃ b, a = i.val :: b ∧ (b, x) ∈ f i := by
  simp only [gather, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨i, ⟨b, x'⟩, member, same⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨i, b, rfl, member⟩
  · rintro ⟨i, b, rfl, member⟩
    exact ⟨i, (b, x), member, rfl⟩

theorem gather_nil : (gather fun _ : Fin n => ([] : List (List ℕ × X))) = [] := by
  simp only [gather, List.map_nil, List.flatMap_eq_nil_iff, implies_true]

/-- What is put into the places of several things is put into the places of each. -/
theorem gather_flatMap (f : Fin n → List (List ℕ × X)) (h : X → List (List ℕ × Y)) :
    (gather fun i => (f i).flatMap fun e => (h e.2).map (below e.1)) =
      (gather f).flatMap fun e => (h e.2).map (below e.1) := by
  simp only [gather, List.flatMap_assoc]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun e _ => below_below ..

theorem gather_append (f f' : Fin n → List (List ℕ × X)) :
    (gather fun i => f i ++ f' i).Perm (gather f ++ gather f') := by
  simp only [gather, List.map_append]
  exact (List.flatMap_append_perm _ _ _).symm

theorem gather_perm {f f' : Fin n → List (List ℕ × X)} (same : ∀ i, (f i).Perm (f' i)) :
    (gather f).Perm (gather f') :=
  List.Perm.flatMap_left _ fun i _ => (same i).map _

theorem positions_gather (f : Fin n → List (List ℕ × X)) :
    (gather f).map Prod.fst =
      (List.finRange n).flatMap fun i => ((f i).map Prod.fst).map (i.val :: ·) := by
  simp only [gather, List.map_flatMap, List.map_map]
  rfl

/-- **If no position is taken twice in any of them, none is taken twice in all together.** -/
theorem gather_nodup {f : Fin n → List (List ℕ × X)} {f' : Fin n → List (List ℕ × Y)}
    (each : ∀ i, ((f i).map Prod.fst ++ (f' i).map Prod.fst).Nodup) :
    ((gather f).map Prod.fst ++ (gather f').map Prod.fst).Nodup := by
  have all : ((List.finRange n).flatMap fun i =>
      ((f i).map Prod.fst ++ (f' i).map Prod.fst).map (i.val :: ·)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => (each i).map List.cons_injective, ?_⟩
    refine (List.nodup_finRange n).imp fun {i j} different => ?_
    intro a here there
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp here
    obtain ⟨b', -, same⟩ := List.mem_map.mp there
    exact different (Fin.ext (List.cons.inj same).1.symm)
  simp only [List.map_append] at all
  rw [positions_gather, positions_gather]
  exact (List.flatMap_append_perm _ _ _).nodup_iff.mpr all

end Positions

namespace Structure

/-- **All that has to be written for a structure**, each cell with its position. -/
def cells : Structure M P → List (List ℕ × Cell M)
  | .value x => [([], .value x)]
  | .place _ => []
  | .made s kids => ([], .shape s) :: gather fun i => (kids i).cells

/-- **The open places of a structure**, each with its position and the name of what belongs there. -/
def opens : Structure M P → List (List ℕ × P)
  | .value _ => []
  | .place p => [([], p)]
  | .made _ kids => gather fun i => (kids i).opens

/-- The value depends on nothing but what belongs into the open places. -/
theorem fill_congr {y y' : P → Value} {t : Structure M P} (same : ∀ e ∈ t.opens, y e.2 = y' e.2) :
    t.fill y = t.fill y' := by
  induction t with
  | value x => rfl
  | place p => exact same ([], p) (List.mem_cons_self ..)
  | made s kids ih =>
      exact congrArg (M.make s) (funext fun i => ih i fun e member =>
        same (i.val :: e.1, e.2) (mem_gather.mpr ⟨i, e.1, rfl, member⟩))

theorem opens_into (g : P → Structure M Q) (t : Structure M P) :
    (t.into g).opens = t.opens.flatMap fun e => (g e.2).opens.map (below e.1) := by
  induction t with
  | value x => rfl
  | place p =>
      simp only [into, opens, List.flatMap_cons, List.flatMap_nil, List.append_nil, map_below_nil]
  | made s kids ih =>
      simp only [into, opens, ih]
      exact gather_flatMap (fun i => (kids i).opens) fun p => (g p).opens

/-- **What has to be written for a structure into which others are put**: its own cells, and those of the
others at its open places. -/
theorem cells_into (g : P → Structure M Q) (t : Structure M P) :
    (t.into g).cells.Perm (t.cells ++ t.opens.flatMap fun e => (g e.2).cells.map (below e.1)) := by
  induction t with
  | value x => exact .refl _
  | place p =>
      simp only [into, cells, opens, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        map_below_nil, List.nil_append]
      exact .refl _
  | made s kids ih =>
      simp only [into, opens, cells, List.cons_append]
      refine .cons _ ((gather_perm ih).trans ((gather_append _ _).trans (.of_eq ?_)))
      rw [gather_flatMap (fun i => (kids i).opens) fun p => (g p).cells]

/-- **No position is taken twice**: at each there is one cell, or one open place, or nothing. -/
theorem positions_nodup (t : Structure M P) :
    (t.cells.map Prod.fst ++ t.opens.map Prod.fst).Nodup := by
  induction t with
  | value x => exact List.nodup_singleton _
  | place p => exact List.nodup_singleton _
  | made s kids ih =>
      simp only [cells, opens, List.map_cons, List.cons_append]
      refine List.nodup_cons.mpr ⟨fun member => ?_, gather_nodup ih⟩
      rcases List.mem_append.mp member with member | member <;>
        · obtain ⟨⟨a, x⟩, there, same⟩ := List.mem_map.mp member
          obtain ⟨i, b, rfl, -⟩ := mem_gather.mp there
          cases same

end Structure

/-! ## Several results -/

section Several

variable {n n' : ℕ}

/-- The cells of several structures side by side. The first number of a position says in which one it
is. -/
abbrev allCells (T : Fin n → Structure M P) : List (List ℕ × Cell M) := gather fun j => (T j).cells

/-- The open places of several structures side by side. -/
abbrev allOpens (T : Fin n → Structure M P) : List (List ℕ × P) := gather fun j => (T j).opens

theorem allOpens_into (g : P → Structure M Q) (T : Fin n → Structure M P) :
    (allOpens fun j => (T j).into g) =
      (allOpens T).flatMap fun e => (g e.2).opens.map (below e.1) := by
  simp only [allOpens, Structure.opens_into]
  exact gather_flatMap (fun j => (T j).opens) fun p => (g p).opens

theorem allCells_into (g : P → Structure M Q) (T : Fin n → Structure M P) :
    (allCells fun j => (T j).into g).Perm
      (allCells T ++ (allOpens T).flatMap fun e => (g e.2).cells.map (below e.1)) := by
  refine (gather_perm fun j => (T j).cells_into g).trans ((gather_append _ _).trans (.of_eq ?_))
  rw [gather_flatMap (fun j => (T j).opens) fun p => (g p).cells]

theorem all_nodup (T : Fin n → Structure M P) :
    ((allCells T).map Prod.fst ++ (allOpens T).map Prod.fst).Nodup :=
  gather_nodup fun j => (T j).positions_nodup

/-- **Each result of the next call stands at most at one place** in the structures that are made for the
results of this one. -/
def Once (made : Fin n → Structure M P) : Prop := ((allOpens made).map Prod.snd).Nodup

instance [DecidableEq P] (made : Fin n → Structure M P) : Decidable (Once made) :=
  inferInstanceAs (Decidable (List.Nodup _))

theorem names_gather (made : Fin n → Structure M P) : (allOpens made).map Prod.snd =
    (List.finRange n).flatMap fun i => (made i).opens.map Prod.snd := by
  simp only [allOpens, gather, List.map_flatMap, List.map_map]
  rfl

/-- **So it is after several jumps**, if it is so in each of them. -/
theorem Once.into {T : Fin n → Structure M (Fin n')} (once : Once T) {g : Fin n' → Structure M P}
    (next : Once g) : Once fun j => (T j).into g := by
  have names : (allOpens fun j => (T j).into g).map Prod.snd =
      (allOpens T).flatMap fun e => (g e.2).opens.map Prod.snd := by
    rw [allOpens_into, List.map_flatMap]
    refine List.flatMap_congr fun e _ => ?_
    rw [List.map_map]
    rfl
  rw [Once, names]
  rw [Once, names_gather] at next
  obtain ⟨each, apart⟩ := List.nodup_flatMap.mp next
  refine List.nodup_flatMap.mpr ⟨fun e _ => each e.2 (List.mem_finRange _), ?_⟩
  have _ : Std.Symm (Function.onFun List.Disjoint fun i => (g i).opens.map Prod.snd) :=
    ⟨fun _ _ apart _ here there => apart there here⟩
  exact (List.pairwise_map.mp once).imp fun different =>
    apart.forall (List.mem_finRange _) (List.mem_finRange _) different

end Several

/-! ## Writing at places -/

section Sites

variable {n₀ n n' : ℕ}

/-- **What a run has in its hands** when it comes to a call with `n` results: for each of them the place
where it belongs, if it belongs anywhere; and all that has been written so far, in the order in which it
was written. -/
structure Site (M : Making.{u, v} Value) (n : ℕ) : Type (max u v) where
  goal : Fin n → Option (List ℕ)
  written : List (List ℕ × Cell M)

/-- The results that belong somewhere, each with its place. -/
def Site.goals (site : Site M n) : List (List ℕ × Fin n) :=
  (List.finRange n).filterMap fun i => (site.goal i).map fun a => (a, i)

/-- At the beginning each result belongs to a place of its own, and nothing is written. -/
def Site.start : Site M n := ⟨fun j => some [j.val], []⟩

/-- **A jump.** `made` are the structures for the results of this call. Their cells are written, each
structure at the place where its result belongs. Each result of the next call belongs to the first place
that is open for it. A structure that is nothing but a place is handed on: nothing is written, and the
next call gets the place itself. -/
def Site.jump (site : Site M n) (made : Fin n → Structure M (Fin n')) : Site M n' where
  goal i := ((site.goals.flatMap fun e => (made e.2).opens.map (below e.1)).find?
    fun e => e.2 = i).map Prod.fst
  written := site.written ++ site.goals.flatMap fun e => (made e.2).cells.map (below e.1)

/-- **The return** of the last call: its results are written at their places, and nothing is open. -/
def Site.finish (site : Site M n) (results : Fin n → Value) : Site M 0 :=
  site.jump fun i => .value (results i)

/-- **The site belongs to the structures `T`**: what is written are their cells, each of them once; and
the places of the next call are their open places, each of them once, and each for another result. -/
structure Site.Holds (site : Site M n) (T : Fin n₀ → Structure M (Fin n)) : Prop where
  written : site.written.Perm (allCells T)
  goals : site.goals.Perm (allOpens T)
  once : Once T

theorem mem_goals {site : Site M n} {a : List ℕ} {i : Fin n} :
    (a, i) ∈ site.goals ↔ site.goal i = some a := by
  simp only [Site.goals, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, there⟩
    obtain ⟨b, goal, same⟩ := Option.map_eq_some_iff.mp there
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact goal
  · exact fun goal => ⟨i, by rw [goal]; rfl⟩

/-- No result has two places. -/
theorem goals_once (site : Site M n) : (site.goals.map Prod.snd).Nodup := by
  have fewer : ∀ l : List (Fin n),
      ((l.filterMap fun i => (site.goal i).map fun a => (a, i)).map Prod.snd).Sublist l := by
    intro l
    induction l with
    | nil => exact .slnil
    | cons i l ih =>
        cases goal : site.goal i with
        | none =>
            rw [List.filterMap_cons_none (by rw [goal]; rfl)]
            exact ih.cons i
        | some a =>
            rw [List.filterMap_cons_some (by rw [goal]; rfl)]
            exact ih.cons_cons i
  exact (List.nodup_finRange n).sublist (fewer _)

/-- If every name occurs once, the first place with this name is the only one. -/
theorem find_name {X : Type*} [DecidableEq X] {l : List (List ℕ × X)}
    (once : (l.map Prod.snd).Nodup) {a : List ℕ} {x : X} :
    (l.find? fun e => e.2 = x).map Prod.fst = some a ↔ (a, x) ∈ l := by
  induction l with
  | nil => simp
  | cons e l ih =>
      obtain ⟨b, x'⟩ := e
      obtain ⟨new, once⟩ := List.nodup_cons.mp once
      by_cases same : x' = x
      · subst same
        rw [List.find?_cons_of_pos (by simp)]
        constructor
        · intro found
          obtain rfl := Option.some.inj found
          exact List.mem_cons_self ..
        · intro member
          rcases List.mem_cons.mp member with here | later
          · obtain ⟨rfl, -⟩ := Prod.mk.inj here
            rfl
          · exact absurd (List.mem_map_of_mem (f := Prod.snd) later) new
      · rw [List.find?_cons_of_neg (by simpa using same), ih once]
        constructor
        · exact List.mem_cons_of_mem _
        · intro member
          rcases List.mem_cons.mp member with here | later
          · exact absurd (Prod.mk.inj here).2.symm same
          · exact later

theorem Site.start_holds : (Site.start : Site M n).Holds fun j => .place j where
  written := .of_eq gather_nil.symm
  goals := by
    refine .of_eq ?_
    simp only [Site.goals, Site.start, allOpens, gather, Structure.opens, Option.map_some,
      List.filterMap_eq_map', List.map_cons, List.map_nil, below, List.append_nil]
    exact List.map_eq_flatMap ..
  once := by
    rw [Once, names_gather]
    simp only [Structure.opens, List.map_cons, List.map_nil]
    rw [← List.map_eq_flatMap, List.map_id']
    exact List.nodup_finRange n

/-- **A jump puts the structures into the places**, if each result of the next call stands at most at one
place. -/
theorem Site.Holds.jump {site : Site M n} {T : Fin n₀ → Structure M (Fin n)} (holds : site.Holds T)
    {made : Fin n → Structure M (Fin n')} (once : Once made) :
    (site.jump made).Holds fun j => (T j).into made := by
  have names := holds.once.into once
  have same : (site.goals.flatMap fun e => (made e.2).opens.map (below e.1)).Perm
      (allOpens fun j => (T j).into made) := by
    rw [allOpens_into]
    exact holds.goals.flatMap_right _
  have names' := (same.map Prod.snd).nodup_iff.mpr names
  refine ⟨(holds.written.append (holds.goals.flatMap_right _)).trans (allCells_into made T).symm,
    .trans ?_ same, names⟩
  refine (List.perm_ext_iff_of_nodup (goals_once _).of_map names'.of_map).mpr ?_
  rintro ⟨a, i⟩
  rw [mem_goals]
  exact find_name names'

/-! ## Reading -/

/-- **What is read at a place** of all that was written: a value that was written there; or, if a shape
was written there, the value that it has with what is read at the places of its parts. -/
inductive Reads (written : List (List ℕ × Cell M)) : List ℕ → Value → Prop
  | value {a : List ℕ} {x : Value} : (a, .value x) ∈ written → Reads written a x
  | shape {a : List ℕ} {s : M.Shape} {f : Fin (M.parts s) → Value} : (a, .shape s) ∈ written →
      (∀ i, Reads written (a ++ [i.val]) (f i)) → Reads written a (M.make s f)

variable {written : List (List ℕ × Cell M)}

/-- If no place was written twice, one value at most is read at each. -/
theorem Reads.unique (once : (written.map Prod.fst).Nodup) {a : List ℕ} {x x' : Value}
    (reads : Reads written a x) (reads' : Reads written a x') : x = x' := by
  have one : ∀ {a : List ℕ} {c c' : Cell M}, (a, c) ∈ written → (a, c') ∈ written → c = c' :=
    fun here there => (Prod.mk.inj (List.inj_on_of_nodup_map once here there rfl)).2
  induction reads generalizing x' with
  | value here =>
      cases reads' with
      | value there => exact Cell.value.inj (one here there)
      | shape there _ => cases one here there
  | shape here _ ih =>
      cases reads' with
      | value there => cases one here there
      | shape there parts =>
          obtain rfl := Cell.shape.inj (one here there)
          exact congrArg _ (funext fun i => ih i (parts i))

theorem opens_kid {s : M.Shape} {kids : Fin (M.parts s) → Structure M P}
    (closed : (Structure.made s kids).opens = []) (i : Fin (M.parts s)) : (kids i).opens = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun e member => ?_
  have there : (i.val :: e.1, e.2) ∈ (Structure.made s kids).opens :=
    mem_gather.mpr ⟨i, e.1, rfl, member⟩
  rw [closed] at there
  cases there

/-- **A structure without open places is read where its cells were written.** -/
theorem reads_structure {t : Structure M P} (closed : t.opens = []) {a : List ℕ}
    (there : ∀ e ∈ t.cells, below a e ∈ written) (y : P → Value) :
    Reads written a (t.fill y) := by
  induction t generalizing a with
  | value x =>
      have here := there ([], .value x) (List.mem_cons_self ..)
      rw [below, List.append_nil] at here
      exact .value here
  | place p => cases closed
  | made s kids ih =>
      have here := there ([], .shape s) (List.mem_cons_self ..)
      rw [below, List.append_nil] at here
      refine .shape here fun i => ih i (opens_kid closed i) fun e member => ?_
      have inside := there (i.val :: e.1, e.2)
        (List.mem_cons_of_mem _ (mem_gather.mpr ⟨i, e.1, rfl, member⟩))
      rw [below, List.append_assoc]
      exact inside

/-- **As long as a place is open, nothing is read above it.** -/
theorem not_reads_open {t : Structure M P} (some_ : t.opens ≠ []) {a : List ℕ}
    (only : ∀ b c, (a ++ b, c) ∈ written → (b, c) ∈ t.cells) {x : Value} :
    ¬ Reads written a x := by
  induction t generalizing a x with
  | value x => exact absurd rfl some_
  | place p =>
      have none_ : ∀ c, (a, c) ∉ written := fun c member =>
        List.not_mem_nil (only [] c (by rwa [List.append_nil]))
      intro reads
      cases reads with
      | value here => exact none_ _ here
      | shape here _ => exact none_ _ here
  | made s kids ih =>
      have top : ∀ c, (a, c) ∈ written → c = .shape s := fun c member => by
        rcases List.mem_cons.mp (only [] c (by rwa [List.append_nil])) with same | inside
        · exact (Prod.mk.inj same).2
        · obtain ⟨i, b, impossible, -⟩ := mem_gather.mp inside
          cases impossible
      intro reads
      cases reads with
      | value here => cases top _ here
      | shape here parts =>
          obtain rfl := Cell.shape.inj (top _ here)
          obtain ⟨e, member⟩ := List.exists_mem_of_ne_nil _ some_
          obtain ⟨i, b, -, inside⟩ := mem_gather.mp (show (e.1, e.2) ∈ _ from member)
          refine ih i (List.ne_nil_of_mem inside) (fun b c there => ?_) (parts i)
          rw [List.append_assoc] at there
          rcases List.mem_cons.mp (only (i.val :: b) c there) with impossible | within
          · cases (Prod.mk.inj impossible).1
          · obtain ⟨i', b', same, found⟩ := mem_gather.mp within
            obtain ⟨first, rfl⟩ := List.cons.inj same
            obtain rfl := Fin.ext first
            exact found

end Sites

/-! ## Runs -/

/-- **A run**: one jump after another. It began with a call that has `n₀` results, and has come to one
that has `n`. -/
inductive Run (M : Making.{u, v} Value) (n₀ : ℕ) : ℕ → Type (max u v)
  | start : Run M n₀ n₀
  | jump {n n' : ℕ} (run : Run M n₀ n) (made : Fin n → Structure M (Fin n')) : Run M n₀ n'

namespace Run

variable {n₀ n n' : ℕ}

/-- **What the run has made so far**, with an open place for each result of the next call. -/
def whole : {n : ℕ} → Run M n₀ n → Fin n₀ → Structure M (Fin n)
  | _, .start => fun j => .place j
  | _, .jump run made => fun j => (run.whole j).into made

/-- **What the machine has in its hands.** It never looks at the whole. -/
def site : {n : ℕ} → Run M n₀ n → Site M n
  | _, .start => .start
  | _, .jump run made => run.site.jump made

/-- **The results of the first call**, if the next one returns the values `y`: each call returns first,
and then the structures are made. -/
def value : {n : ℕ} → Run M n₀ n → (Fin n → Value) → Fin n₀ → Value
  | _, .start, y => y
  | _, .jump run made, y => run.value fun i => (made i).fill y

/-- In each jump, each result of the next call stands at most at one place. -/
inductive Once : {n : ℕ} → Run M n₀ n → Prop
  | start : Once .start
  | jump {n n' : ℕ} {run : Run M n₀ n} {made : Fin n → Structure M (Fin n')} :
      Once run → StructuresWithPlaces.Once made → Once (run.jump made)

theorem whole_fill (run : Run M n₀ n) (y : Fin n → Value) (j : Fin n₀) :
    (run.whole j).fill y = run.value y j := by
  induction run with
  | start => rfl
  | jump run made ih => exact ((run.whole j).fill_into made y).trans (ih _)

/-- **At every moment of a run**, what has been written are the cells of the structure made so far, each
of them once, and the places of the next call are its open places, each of them once. -/
theorem holds {run : Run M n₀ n} (once : run.Once) : run.site.Holds run.whole := by
  induction once with
  | start => exact Site.start_holds
  | jump _ next ih => exact ih.jump next

/-- **No place is written twice, and none is written that is still open.** -/
theorem written_once {run : Run M n₀ n} (once : run.Once) :
    (run.site.written.map Prod.fst ++ run.site.goals.map Prod.fst).Nodup :=
  (((holds once).written.map _).append ((holds once).goals.map _)).nodup_iff.mpr (all_nodup _)

theorem mem_written {run : Run M n₀ n} (once : run.Once) {j : Fin n₀} {b : List ℕ} {c : Cell M} :
    ([j.val] ++ b, c) ∈ run.site.written ↔ (b, c) ∈ (run.whole j).cells := by
  rw [(holds once).written.mem_iff, mem_gather]
  constructor
  · rintro ⟨j', b', same, member⟩
    obtain ⟨first, rfl⟩ := List.cons.inj same
    obtain rfl := Fin.ext first
    exact member
  · exact fun member => ⟨j, b, rfl, member⟩

/-- **A run writes nowhere but in its own results**, and its open places are there, too. Whoever does
not know the places of the results sees nothing of it, whether it ends, fails or is given up. -/
theorem elsewhere {run : Run M n₀ n} (once : run.Once) {a : List ℕ}
    (member : a ∈ run.site.written.map Prod.fst ++ run.site.goals.map Prod.fst) :
    ∃ j : Fin n₀, [j.val] <+: a := by
  rcases List.mem_append.mp member with member | member
  · obtain ⟨⟨a, c⟩, there, rfl⟩ := List.mem_map.mp member
    obtain ⟨j, b, rfl, -⟩ := mem_gather.mp ((holds once).written.mem_iff.mp there)
    exact ⟨j, b, rfl⟩
  · obtain ⟨⟨a, i⟩, there, rfl⟩ := List.mem_map.mp member
    obtain ⟨j, b, rfl, -⟩ := mem_gather.mp ((holds once).goals.mem_iff.mp there)
    exact ⟨j, b, rfl⟩

/-- The return is a jump, too, that leaves nothing open. -/
theorem Once.finish {run : Run M n₀ n} (once : run.Once) (results : Fin n → Value) :
    (run.jump fun i => (.value (results i) : Structure M (Fin 0))).Once := by
  refine once.jump ?_
  rw [StructuresWithPlaces.Once, show (allOpens fun i =>
    (.value (results i) : Structure M (Fin 0))) = [] from gather_nil]
  exact List.nodup_nil

/-- **No place is written twice**, the return included. -/
theorem finished_once {run : Run M n₀ n} (once : run.Once) (results : Fin n → Value) :
    ((run.site.finish results).written.map Prod.fst).Nodup :=
  List.Nodup.of_append_left (written_once (once.finish results))

/-- **When the last call has returned**, the place of each result holds the value that this result has if
each call returns first and the structures are made afterwards, and nothing else can be read there. -/
theorem returns {run : Run M n₀ n} (once : run.Once) (results : Fin n → Value) {j : Fin n₀}
    {x : Value} :
    Reads (run.site.finish results).written [j.val] x ↔ x = run.value results j := by
  have closed : ((run.jump fun i => (.value (results i) : Structure M (Fin 0))).whole j).opens = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun e _ => e.2.elim0
  have reads := reads_structure closed (a := [j.val])
    (fun e member => (mem_written (once.finish results)).mpr member) Fin.elim0
  rw [whole_fill] at reads
  exact ⟨fun other => other.unique (finished_once once results) reads, fun same => same ▸ reads⟩

/-- **Before that, nothing can be read** at the place of a result in which a place is open. -/
theorem unfinished {run : Run M n₀ n} (once : run.Once) {j : Fin n₀}
    (some_ : (run.whole j).opens ≠ []) {x : Value} : ¬ Reads run.site.written [j.val] x :=
  not_reads_open some_ fun _ _ => (mem_written once).mp

/-! ### How much is written -/

/-- A jump writes the cells of its structures, or fewer, if a result belongs nowhere. -/
theorem jump_written_le (site : Site M n) (made : Fin n → Structure M (Fin n')) :
    (site.jump made).written.length ≤ site.written.length + (allCells made).length := by
  have fewer : ∀ l : List (Fin n), ((l.filterMap fun i => (site.goal i).map fun a => (a, i)).flatMap
      fun e => (made e.2).cells.map (below e.1)).length ≤
        (l.flatMap fun i => (made i).cells.map (below [i.val])).length := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons i l ih =>
        cases goal : site.goal i with
        | none =>
            rw [List.filterMap_cons_none (by rw [goal]; rfl), List.flatMap_cons, List.length_append]
            exact ih.trans (Nat.le_add_left ..)
        | some a =>
            rw [List.filterMap_cons_some (by rw [goal]; rfl), List.flatMap_cons, List.flatMap_cons,
              List.length_append, List.length_append, List.length_map, List.length_map]
            exact Nat.add_le_add_left ih _
  rw [Site.jump, List.length_append]
  exact Nat.add_le_add_left (fewer _) _

/-- The number of jumps. -/
def jumps : {n : ℕ} → Run M n₀ n → ℕ
  | _, .start => 0
  | _, .jump run _ => run.jumps + 1

/-- **A run that stops when it has written `N` cells**, or before, and writes at most `c` in each jump. For
a program `c` can be read off its text: a jump writes the structures of one clause, and a value that is
there already is one cell. -/
inductive Stops (c N : ℕ) : {n : ℕ} → Run M n₀ n → Prop
  | start : Stops c N .start
  | jump {n n' : ℕ} {run : Run M n₀ n} {made : Fin n → Structure M (Fin n')} :
      Stops c N run → run.site.written.length < N → (allCells made).length ≤ c →
        Stops c N (run.jump made)

/-- **It has written at most `c` cells for each jump.** So whoever copies them pays with the work of the
jumps. -/
theorem Stops.written_le {c N : ℕ} {run : Run M n₀ n} (stops : run.Stops c N) :
    run.site.written.length ≤ c * run.jumps := by
  induction stops with
  | start => exact Nat.zero_le _
  | @jump _ _ run made _ _ short ih =>
      have one := jump_written_le run.site made
      rw [jumps, Nat.mul_add, Nat.mul_one]
      exact one.trans (Nat.add_le_add ih short)

/-- **It never has as many as `N + c`**, however long it goes on. -/
theorem Stops.written_lt {c N : ℕ} (some_ : 0 < N) {run : Run M n₀ n} (stops : run.Stops c N) :
    run.site.written.length < N + c := by
  cases stops with
  | start => exact Nat.add_pos_left some_ c
  | jump _ open_ short =>
      exact (jump_written_le _ _).trans_lt (Nat.add_lt_add_of_lt_of_le open_ short)

end Run

/-! ## One result -/

section OneResult

variable {Label : Type v} {n₀ : ℕ}

/-- The values that `build` makes of a label and any number of parts. -/
def Making.ofBuild (build : Label → List Value → Value) : Making.{u, v} Value where
  Shape := Label × ℕ
  parts := Prod.snd
  make s f := build s.1 (List.ofFn f)

/-- The parts of a frame: values, and one open place among them. -/
def partsOf (build : Label → List Value → Value) (frame : Frame Label Value) :
    List (Structure (Making.ofBuild build) (Fin 1)) :=
  frame.before.map .value ++ .place 0 :: frame.after.map .value

/-- **A frame of `ConstructorContext` is a structure with one place**, where its hole is. -/
def ofFrame (build : Label → List Value → Value) (frame : Frame Label Value) :
    Structure (Making.ofBuild build) (Fin 1) :=
  .made (frame.label, (partsOf build frame).length) (partsOf build frame).get

theorem ofFrame_fill (build : Label → List Value → Value) (frame : Frame Label Value)
    (y : Fin 1 → Value) : (ofFrame build frame).fill y = frame.apply build (y 0) := by
  change build frame.label (List.ofFn fun i => ((partsOf build frame)[i.val]).fill y) = _
  rw [List.ofFn_getElem_eq_map (partsOf build frame) (·.fill y), partsOf, List.map_append,
    List.map_cons, List.map_map, List.map_map]
  refine congrArg (build frame.label) (congrArg₂ (· ++ ·) (List.map_id' _)
    (congrArg (y 0 :: ·) (List.map_id' _)))

/-- The run that makes one frame after another, the outermost first. -/
def ofFrames (build : Label → List Value → Value) (frames : List (Frame Label Value)) :
    Run (Making.ofBuild build) 1 1 :=
  frames.foldl (fun run frame => run.jump fun _ => ofFrame build frame) .start

/-- **For functions with one result this is the theory of `ConstructorContext`**: the run has the value
that the frames have around the result of the last call. -/
theorem frames_run (build : Label → List Value → Value) (frames : List (Frame Label Value))
    (y : Fin 1 → Value) : (ofFrames build frames).value y 0 = plug build frames (y 0) := by
  induction frames using List.reverseRecOn generalizing y with
  | nil => rfl
  | append_singleton frames frame ih =>
      rw [ofFrames, List.foldl_append, plug_append]
      refine (ih _).trans ?_
      rw [ofFrame_fill]
      rfl

end OneResult

/-! ## Controls -/

namespace Controls

/-- Numbers and pairs. -/
inductive Tree where
  | num (n : ℕ)
  | pair (a b : Tree)
  deriving DecidableEq, Repr

/-- Trees are made of pairs. -/
abbrev pairs : Making Tree := ⟨Unit, fun _ => 2, fun _ f => .pair (f 0) (f 1)⟩

/-- `[x|p]`, where `p` is an open place. -/
def cons {n : ℕ} (x : ℕ) (p : Fin n) : Structure pairs (Fin n) :=
  .made () ![.value (.num x), .place p]

/-- **`partition/4`, two turns.** There are two results, `Low` and `High`. In the first turn `3` belongs
to `Low`, and `High` is handed on; in the second `7` belongs to `High`, and `Low` is handed on. -/
def parted : Run pairs 2 2 :=
  .jump (.jump .start ![cons 3 0, .place 1]) ![.place 0, cons 7 1]

theorem parted_once : parted.Once := .jump (.jump .start (by decide)) (by decide)

/-- After the two turns four cells are written, two for each result. The place of `Low` for the next call
is below its first one, and so is that of `High`. -/
theorem parted_site : parted.site.goal 0 = some [0, 1] ∧ parted.site.goal 1 = some [1, 1] ∧
    parted.site.written = [([0], .shape ()), ([0, 0], .value (.num 3)), ([1], .shape ()),
      ([1, 0], .value (.num 7))] := ⟨rfl, rfl, rfl⟩

/-- When the call after them returns `1` and `2`, one reads `[3|1]` and `[7|2]`. -/
theorem parted_returns (x : Tree) :
    (Reads (parted.site.finish ![.num 1, .num 2]).written [0] x ↔ x = .pair (.num 3) (.num 1)) ∧
      (Reads (parted.site.finish ![.num 1, .num 2]).written [1] x ↔ x = .pair (.num 7) (.num 2)) :=
  ⟨Run.returns parted_once _ (j := 0), Run.returns parted_once _ (j := 1)⟩

/-- **A result that stands at two places**: `[y|y]`. -/
def both : Fin 1 → Structure pairs (Fin 1) := fun _ => .made () fun _ => .place 0

/-- **Then one of the places is never filled.** If the call returns first, the result is `[5|5]`. If the
structure is made first, the call fills one of the two places, and nothing can be read. -/
theorem twice : ¬ Once both ∧
    (Run.jump .start both).value (fun _ => .num 5) 0 = .pair (.num 5) (.num 5) ∧
      ((Site.start.jump both).finish fun _ => .num 5).written =
          [([0], .shape ()), ([0, 0], .value (.num 5))] ∧
        ∀ x, ¬ Reads ((Site.start.jump both).finish fun _ => .num 5).written [0] x := by
  have written : ((Site.start.jump both).finish fun _ => .num 5).written =
      [([0], .shape ()), ([0, 0], .value (.num 5))] := rfl
  refine ⟨by decide, rfl, written, fun x reads => ?_⟩
  rw [written] at reads
  have none_ : ∀ {x : Tree} {a : List ℕ}, a = [0, 1] →
      ¬ Reads (M := pairs) [([0], .shape ()), ([0, 0], .value (.num 5))] a x := by
    rintro x a rfl reads
    cases reads with
    | value here => simp at here
    | shape here _ => simp at here
  cases reads with
  | value here => simp at here
  | shape _ parts => exact none_ rfl (parts (1 : Fin 2))

/-- **Two results that get the same place**, as if they were known to be the same. -/
def shared : Site pairs 2 := ⟨fun _ => some [0], []⟩

/-- **Then the place is written twice**, and what is read there depends on who looks. That the results
`5` and `6` are not the same, nobody notices. -/
theorem one_place_for_two :
    ¬ ((shared.finish ![.num 5, .num 6]).written.map Prod.fst).Nodup ∧
      Reads (shared.finish ![.num 5, .num 6]).written [0] (.num 5) ∧
        Reads (shared.finish ![.num 5, .num 6]).written [0] (.num 6) := by
  have written : (shared.finish ![.num 5, .num 6]).written =
      [([0], .value (.num 5)), ([0], .value (.num 6))] := rfl
  rw [written]
  exact ⟨by decide, .value (List.mem_cons_self ..), .value (List.mem_cons_of_mem _
    (List.mem_cons_self ..))⟩

end Controls

end Mettapedia.Machines.StructuresWithPlaces

/-! ## Axioms -/

#print axioms Mettapedia.Machines.StructuresWithPlaces.Structure.fill_into
#print axioms Mettapedia.Machines.StructuresWithPlaces.Run.holds
#print axioms Mettapedia.Machines.StructuresWithPlaces.Run.written_once
#print axioms Mettapedia.Machines.StructuresWithPlaces.Run.elsewhere
#print axioms Mettapedia.Machines.StructuresWithPlaces.Run.returns
#print axioms Mettapedia.Machines.StructuresWithPlaces.Run.unfinished
#print axioms Mettapedia.Machines.StructuresWithPlaces.Run.Stops.written_le
#print axioms Mettapedia.Machines.StructuresWithPlaces.Run.Stops.written_lt
#print axioms Mettapedia.Machines.StructuresWithPlaces.frames_run
#print axioms Mettapedia.Machines.StructuresWithPlaces.Controls.twice
#print axioms Mettapedia.Machines.StructuresWithPlaces.Controls.one_place_for_two
