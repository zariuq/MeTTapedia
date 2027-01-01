module

public import Mettapedia.Machines.AnswerRecipes.Recipes

/-!
# A variable known on both sides stays one variable

The fast machine keeps variables in cells, the general interpreter has names for them. Terms cross in both
directions, again and again: a goal and its values go over, an answer comes back, and what it brings goes over
with the next goal. A table says which cell and which name are the same variable. Meanwhile each side makes
new variables, forgets old ones, and entries of the table go with their frames.

Here every variable has an identity, a number that no machine sees. The table is right if a cell and a name
that are both still held are together in it exactly if they are the same variable (`Sound`).

## What is proved

* **`Sound.carries`**: a term that crosses **means the same on both sides**, nothing that the other side had
  before changes its meaning, and the table stays right. `Sides.turned` turns the picture round, so this holds
  for both directions.
* `Sound.there_and_back`: a term that goes over and comes back is the same term.
* `Sound.makes`, `Sound.forgets`: either side may make new variables and forget old ones.
* **`Sound.drops`**: an entry may be dropped if one of the two sides has forgotten the variable.
* `Controls`: an entry that is dropped while both sides still hold the variable makes two of it, and a new name
  that the other side already has makes one of two.

`Machines.AnswerRecipes.TierBoundary` says which name an answer should show: the caller's, that of a stored
term, or a new one for each copy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.AnswerRecipes (Tm)

/-- **The two sides**: the table, and which variable each cell and each name is, if it is still held. -/
structure Sides (C V : Type) where
  known : List (C × V)
  cells : C → Option ℕ
  names : V → Option ℕ

namespace Sides

variable {C V : Type}

/-- **The table is right.** -/
structure Sound (x : Sides C V) : Prop where
  /-- On each side a variable is held once. -/
  one_cell : ∀ {c c' i}, x.cells c = some i → x.cells c' = some i → c = c'
  one_name : ∀ {v v' i}, x.names v = some i → x.names v' = some i → v = v'
  /-- The table gives a cell one name, and a name one cell. -/
  names_one : ∀ {c v v'}, (c, v) ∈ x.known → (c, v') ∈ x.known → v = v'
  cells_one : ∀ {c c' v}, (c, v) ∈ x.known → (c', v) ∈ x.known → c = c'
  /-- What both sides hold is together in the table exactly if it is the same variable. -/
  same_iff : ∀ {c v i j}, x.cells c = some i → x.names v = some j → ((c, v) ∈ x.known ↔ i = j)

/-- The same picture, seen from the other side. -/
def turned (x : Sides C V) : Sides V C := ⟨x.known.map Prod.swap, x.names, x.cells⟩

theorem mem_turned {x : Sides C V} {c : C} {v : V} : (v, c) ∈ x.turned.known ↔ (c, v) ∈ x.known := by
  simp only [turned, List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, inside, rfl, rfl⟩ => inside, fun inside => ⟨c, v, inside, rfl, rfl⟩⟩

theorem Sound.turned {x : Sides C V} (sound : x.Sound) : x.turned.Sound where
  one_cell := sound.one_name
  one_name := sound.one_cell
  names_one h h' := sound.cells_one (mem_turned.mp h) (mem_turned.mp h')
  cells_one h h' := sound.names_one (mem_turned.mp h) (mem_turned.mp h')
  same_iff held held' := by
    rw [mem_turned, sound.same_iff held' held]
    exact eq_comm

/-- A name that is free: nobody holds it, and it is not in the table. -/
def FreeName (x : Sides C V) (v : V) : Prop := x.names v = none ∧ ∀ c, (c, v) ∉ x.known

/-! ### What may be forgotten -/

/-- **A side forgets variables**, as when a frame goes. -/
theorem Sound.forgets {x : Sides C V} (sound : x.Sound) {cells : C → Option ℕ}
    (less : ∀ c i, cells c = some i → x.cells c = some i) : ({ x with cells } : Sides C V).Sound where
  one_cell first second := sound.one_cell (less _ _ first) (less _ _ second)
  one_name := sound.one_name
  names_one := sound.names_one
  cells_one := sound.cells_one
  same_iff holds named := sound.same_iff (less _ _ holds) named

/-- **Entries may be dropped if one of the two sides has forgotten the variable.** -/
theorem Sound.drops {x : Sides C V} (sound : x.Sound) {known : List (C × V)}
    (less : ∀ p ∈ known, p ∈ x.known)
    (forgotten : ∀ c v, (c, v) ∈ x.known → (c, v) ∉ known → x.cells c = none ∨ x.names v = none) :
    ({ x with known } : Sides C V).Sound where
  one_cell := sound.one_cell
  one_name := sound.one_name
  names_one first second := sound.names_one (less _ first) (less _ second)
  cells_one first second := sound.cells_one (less _ first) (less _ second)
  same_iff {c v i j} holds named := by
    dsimp only at holds named ⊢
    rw [← sound.same_iff holds named]
    refine ⟨less _, fun inside => ?_⟩
    by_contra gone
    rcases forgotten c v inside gone with none | none
    · rw [holds] at none; cases none
    · rw [named] at none; cases none

/-! ### Crossing -/

variable [DecidableEq C]

/-- The name of a cell in the table. -/
def nameOf (known : List (C × V)) (c : C) : Option V := (known.find? fun p => p.1 = c).map Prod.snd

theorem mem_of_nameOf {known : List (C × V)} {c : C} {v : V} (named : nameOf known c = some v) :
    (c, v) ∈ known := by
  obtain ⟨⟨c', v'⟩, found, rfl⟩ := Option.map_eq_some_iff.mp named
  have here := List.find?_some found
  simp only [decide_eq_true_eq] at here
  exact here ▸ List.mem_of_find?_eq_some found

theorem nameOf_eq_none {known : List (C × V)} {c : C} (none : nameOf known c = none) (v : V) :
    (c, v) ∉ known := fun inside => by
  have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ inside
  simp at this

variable [DecidableEq V]

/-- **A variable crosses**: by the name that the table has for it, and otherwise by a new one. -/
def send (new : Sides C V → V) (x : Sides C V) (c : C) : Sides C V :=
  match nameOf x.known c with
  | some v => { x with names := Function.update x.names v (x.cells c) }
  | none => { x with
      known := (c, new x) :: x.known
      names := Function.update x.names (new x) (x.cells c) }

omit [DecidableEq C] in
/-- What the other side holds afterwards, and that the table is right, if a variable has crossed by the name
`v`. -/
theorem Sound.sent {x : Sides C V} (sound : x.Sound) {c : C} {i : ℕ} (held : x.cells c = some i) {v : V}
    {known : List (C × V)} (more : ∀ p, p ∈ known ↔ p = (c, v) ∨ p ∈ x.known)
    (only : ∀ {v'}, (c, v') ∈ x.known → v' = v) (alone : ∀ {c'}, (c', v) ∈ x.known → c' = c)
    (before : ∀ {j}, x.names v = some j → j = i) :
    (⟨known, x.cells, Function.update x.names v (some i)⟩ : Sides C V).Sound := by
  have now {v' j} (named : Function.update x.names v (some i) v' = some j) :
      v' = v ∧ j = i ∨ v' ≠ v ∧ x.names v' = some j := by
    by_cases same : v' = v
    · subst same
      rw [Function.update_self] at named
      exact .inl ⟨rfl, (Option.some.inj named).symm⟩
    · rw [Function.update_of_ne same] at named
      exact .inr ⟨same, named⟩
  have another {v'} (named : x.names v' = some i) : v' = v :=
    only ((sound.same_iff held named).mpr rfl)
  refine ⟨sound.one_cell, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ j first second
    rcases now first with ⟨rfl, rfl⟩ | ⟨other, h⟩ <;> rcases now second with ⟨rfl, same⟩ | ⟨other', h'⟩
    · rfl
    · exact (another h').symm
    · exact another (same ▸ h)
    · exact sound.one_name h h'
  · intro c₁ v₁ v₂ first second
    rcases (more _).mp first with same | h <;> rcases (more _).mp second with same' | h'
    · exact (Prod.mk.inj same).2.trans (Prod.mk.inj same').2.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact (only h').symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same'
      exact only h
    · exact sound.names_one h h'
  · intro c₁ c₂ v₁ first second
    rcases (more _).mp first with same | h <;> rcases (more _).mp second with same' | h'
    · exact (Prod.mk.inj same).1.trans (Prod.mk.inj same').1.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact (alone h').symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same'
      exact alone h
    · exact sound.cells_one h h'
  · intro c₁ v₁ i₁ j holds named
    dsimp only at holds named
    rcases now named with ⟨rfl, rfl⟩ | ⟨other, named⟩
    · constructor
      · intro inside
        have here : c₁ = c := ((more _).mp inside).elim (fun same => (Prod.mk.inj same).1) alone
        subst here
        exact Option.some.inj (holds.symm.trans held)
      · rintro rfl
        exact (more _).mpr (.inl (Prod.ext (sound.one_cell holds held) rfl))
    · rw [more, sound.same_iff holds named |>.symm]
      exact or_iff_right fun same => other (Prod.mk.inj same).2

/-- **One variable crosses**: the table stays right, the variable is known afterwards by a name that means the
same, and what the other side had keeps its meaning. -/
theorem Sound.sends {new : Sides C V → V} (free : ∀ x : Sides C V, x.FreeName (new x)) {x : Sides C V} (sound : x.Sound)
    {c : C} {i : ℕ} (held : x.cells c = some i) :
    (x.send new c).Sound ∧ (x.send new c).cells = x.cells ∧
      (∀ p, p ∈ x.known → p ∈ (x.send new c).known) ∧
      (∃ v, (c, v) ∈ (x.send new c).known ∧ (x.send new c).names v = some i) ∧
      ∀ v j, x.names v = some j → (x.send new c).names v = some j := by
  unfold send
  split
  · next v named =>
      have inside := mem_of_nameOf named
      rw [held]
      refine ⟨sound.sent held (fun p => ⟨.inr, fun h => h.elim (· ▸ inside) id⟩)
        (fun other => sound.names_one other inside) (fun other => sound.cells_one other inside)
        (fun named => ((sound.same_iff held named).mp inside).symm), rfl, fun _ => id,
        ⟨v, inside, Function.update_self ..⟩, fun v' j before => ?_⟩
      by_cases same : v' = v
      · subst same
        dsimp only
        rw [Function.update_self, (sound.same_iff held before).mp inside]
      · dsimp only
        rw [Function.update_of_ne same, before]
  · next none =>
      obtain ⟨nobody, nowhere⟩ := free x
      rw [held]
      refine ⟨sound.sent held (fun p => List.mem_cons)
        (fun other => absurd other (nameOf_eq_none none _)) (fun other => absurd other (nowhere _))
        (fun named => by rw [nobody] at named; cases named), rfl, fun _ => List.mem_cons_of_mem _,
        ⟨new x, List.mem_cons_self .., Function.update_self ..⟩, fun v' j before => ?_⟩
      have other : v' ≠ new x := by
        rintro rfl
        rw [nobody] at before
        cases before
      dsimp only
      rw [Function.update_of_ne other, before]

/-- The variables cross, one after the other. -/
def sendAll (new : Sides C V → V) (x : Sides C V) (cs : List C) : Sides C V := cs.foldl (send new) x

/-- A term, by the names in the table. -/
def carried (known : List (C × V)) : Tm C → Option (Tm V)
  | .var c => (nameOf known c).map .var
  | .sym s => some (.sym s)
  | .app f a => (carried known f).bind fun f' => (carried known a).map (.app f')

theorem Sound.sendsAll {new : Sides C V → V} (free : ∀ x : Sides C V, x.FreeName (new x)) (cs : List C)
    {x : Sides C V} (sound : x.Sound) (held : ∀ c ∈ cs, (x.cells c).isSome) :
    (x.sendAll new cs).Sound ∧ (x.sendAll new cs).cells = x.cells ∧
      (∀ p, p ∈ x.known → p ∈ (x.sendAll new cs).known) ∧
      (∀ c ∈ cs, ∃ v, (c, v) ∈ (x.sendAll new cs).known ∧ (x.sendAll new cs).names v = x.cells c) ∧
      ∀ v j, x.names v = some j → (x.sendAll new cs).names v = some j := by
  induction cs generalizing x with
  | nil => exact ⟨sound, rfl, fun _ => id, (fun _ inside => nomatch inside), fun _ _ => id⟩
  | cons c cs ih =>
      obtain ⟨i, here⟩ := Option.isSome_iff_exists.mp (held c (List.mem_cons_self ..))
      obtain ⟨sound', cells, more, ⟨v, inside, means⟩, keeps⟩ := sound.sends free here
      obtain ⟨sound'', cells', more', others, keeps'⟩ := ih sound' fun c' h => by
        rw [cells]
        exact held c' (List.mem_cons_of_mem _ h)
      refine ⟨sound'', cells'.trans cells, fun p h => more' p (more p h), fun c' h => ?_,
        fun v j h => keeps' v j (keeps v j h)⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨v, more' _ inside, (keeps' v i means).trans here.symm⟩
      · obtain ⟨v', inside', means'⟩ := others c' h
        exact ⟨v', inside', means'.trans (congrFun cells c')⟩

/-- **A term that crosses means the same on both sides.** The table stays right, and nothing that the other
side had before changes its meaning. -/
theorem Sound.carries {new : Sides C V → V} (free : ∀ x : Sides C V, x.FreeName (new x)) {x : Sides C V}
    (sound : x.Sound) (t : Tm C) (held : ∀ c ∈ t.vars, (x.cells c).isSome) :
    (x.sendAll new t.vars).Sound ∧
      (∃ t', carried (x.sendAll new t.vars).known t = some t' ∧
        t'.map (x.sendAll new t.vars).names = t.map x.cells) ∧
      ∀ v j, x.names v = some j → (x.sendAll new t.vars).names v = some j := by
  obtain ⟨sound', -, -, there, keeps⟩ := sound.sendsAll free t.vars held
  refine ⟨sound', ?_, keeps⟩
  generalize x.sendAll new t.vars = y at sound' there
  clear held keeps
  induction t with
  | var c =>
      obtain ⟨v, inside, means⟩ := there c (List.mem_singleton_self c)
      have named : nameOf y.known c = some v := by
        cases found : nameOf y.known c with
        | none => exact absurd inside (nameOf_eq_none found v)
        | some v' => exact congrArg some (sound'.names_one (mem_of_nameOf found) inside)
      exact ⟨.var v, by simp [carried, named], by simp [means]⟩
  | sym s => exact ⟨.sym s, rfl, rfl⟩
  | app f a ihf iha =>
      obtain ⟨f', first, means⟩ := ihf fun c h => there c (List.mem_append_left _ h)
      obtain ⟨a', second, means'⟩ := iha fun c h => there c (List.mem_append_right _ h)
      exact ⟨.app f' a', by simp [carried, first, second], by simp [means, means']⟩

/-- **A term that goes over and comes back is the same term.** -/
theorem Sound.there_and_back {x : Sides C V} (sound : x.Sound) {t : Tm C} {t' : Tm V}
    (over_ : carried x.known t = some t') : carried x.turned.known t' = some t := by
  induction t generalizing t' with
  | var c =>
      obtain ⟨v, named, rfl⟩ := Option.map_eq_some_iff.mp over_
      have back := mem_turned.mpr (mem_of_nameOf named)
      have : nameOf x.turned.known v = some c := by
        cases found : nameOf x.turned.known v with
        | none => exact absurd back (nameOf_eq_none found c)
        | some c' => exact congrArg some (sound.turned.names_one (mem_of_nameOf found) back)
      simp [carried, this]
  | sym s => cases over_; rfl
  | app f a ihf iha =>
      obtain ⟨f', first, rest⟩ := Option.bind_eq_some_iff.mp over_
      obtain ⟨a', second, rfl⟩ := Option.map_eq_some_iff.mp rest
      simp [carried, ihf first, iha second]

/-! ### New variables -/

omit [DecidableEq V] in
/-- **A side makes a new variable**: a cell that is free, for a variable that nobody has yet. -/
theorem Sound.makes {x : Sides C V} (sound : x.Sound) {c : C} (free : x.turned.FreeName c) {i : ℕ}
    (new : ∀ v, x.names v ≠ some i) (new' : ∀ c, x.cells c ≠ some i) :
    ({ x with cells := Function.update x.cells c (some i) } : Sides C V).Sound := by
  have now {c' j} (holds : Function.update x.cells c (some i) c' = some j) :
      c' = c ∧ j = i ∨ c' ≠ c ∧ x.cells c' = some j := by
    by_cases same : c' = c
    · subst same
      rw [Function.update_self] at holds
      exact .inl ⟨rfl, (Option.some.inj holds).symm⟩
    · rw [Function.update_of_ne same] at holds
      exact .inr ⟨same, holds⟩
  refine ⟨?_, sound.one_name, sound.names_one, sound.cells_one, ?_⟩
  · intro c₁ c₂ j first second
    rcases now first with ⟨rfl, rfl⟩ | ⟨-, h⟩ <;> rcases now second with ⟨rfl, same⟩ | ⟨-, h'⟩
    · rfl
    · exact absurd h' (new' _)
    · exact absurd (same ▸ h) (new' _)
    · exact sound.one_cell h h'
  · intro c₁ v j j' holds named
    dsimp only at holds named
    rcases now holds with ⟨rfl, rfl⟩ | ⟨-, holds⟩
    · exact ⟨fun inside => absurd (mem_turned.mpr inside) (free.2 v), fun same => absurd (same ▸ named) (new v)⟩
    · exact sound.same_iff holds named

/-! ## Examples -/

namespace Controls

/-- The smallest name that is greater than all names in the table and than those that are held up to 9. -/
def newName (x : Sides ℕ ℕ) : ℕ :=
  ((x.known.map Prod.snd) ++ (List.range 10).filter fun v => (x.names v).isSome).foldr max 0 + 1

/-- Both sides hold the variable 100, the cell 1 and the name 5, and the general side has another one, 200, by
the name 6. -/
def both : Sides ℕ ℕ := ⟨[(1, 5)], fun c => if c = 1 then some 100 else if c = 2 then some 300 else none,
  fun v => if v = 5 then some 100 else if v = 6 then some 200 else none⟩

/-- The term `(1 2)` goes over as `(5 7)`: the old variable by its old name, the new one by a new name. -/
theorem goes_over :
    carried (both.sendAll newName [1, 2]).known (.app (.var 1) (.var 2)) = some (.app (.var 5) (.var 7)) ∧
      (both.sendAll newName [1, 2]).names 7 = some 300 := by
  decide

/-- The entry is dropped, though both sides still hold the variable. Its next crossing gives it a second name on
the other side: one variable has become two, and what is done to the one is not seen at the other. -/
theorem two_of_one :
    let x := ({ both with known := [] } : Sides ℕ ℕ).send newName 1
    x.names 5 = some 100 ∧ x.names 7 = some 100 := by
  decide

/-- The new name is one that the general side has already, though not in the table. The variables 200 and 300
have become one: the name 6 means 300 now. -/
theorem one_of_two :
    let x := both.send (fun _ => 6) 2
    both.names 6 = some 200 ∧ x.names 6 = some 300 := by
  decide

end Controls

end Sides

end Mettapedia.Machines.MixedExecution
