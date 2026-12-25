module

public import Mettapedia.Machines.AssignableArguments.ForgottenLayers

/-!
# What a collector may do

A collector gives variables new places, loses what no reader can get at, and drops records that no
reader needs. `CollectedLayers` says when it may do this to a machine with layers. Each reader has a
set of variables that it can get at.

* The set has the variables in the registers of the reader, those in the kept values, and those in
  what the variables of the set hold, as this reader finds them (`View.Closed`).
* It has what the newer readers can get at, as far as it lies below the bound of the alternative. One
  of them may store a term with such a variable for good, and then the older reader reads it too.

A reader has to find in the variables of its set what it found there, moved (`View.Moved`). The
places are in the order of the variables, and the bounds of the alternatives separate the same
variables as before. And of the variables that the newer reader can get at, a retry takes back the
change of the same ones as before (`Layer.Moved`). Nothing else is asked:

* A change of a variable that the alternative cannot get at need not be taken back.
* What a variable holds now need not stay when only alternatives can get at it. It may get at once
  what the retry would give it, and then the retry has nothing to do for it.

This is what is proved with it.

* `Carried.collect`: after a collection the readers still find the same. It is the relation of
  `Layers`, for the moves before and after one another.
* `Gets.covers`, `Covers.gets`: `Gets` has the least such sets, one for each reader.
  `Covers.collected` says reader by reader what has to be checked of a collection.
* `Layered.Run.outs_eq`: a run gives the same outputs however often it is collected, whatever the
  program stores for good. It may also forget registers that the rest of the program never mentions.
  And the frontier may go up at any time, and what lies at or above it does not matter. At any time it
  differs from the machine that is never collected in the numbers alone (`Layered.Run.renumbered`).

## References

* K. Appleby, M. Carlsson, S. Haridi and D. Sahlin, *Garbage collection for Prolog based on WAM*,
  Communications of the ACM 31 (6), 719–741, 1988; R. Vandeginste and B. Demoen, *Incremental copying
  garbage collection for WAM-based Prolog systems*, Theory and Practice of Logic Programming 7 (5),
  505–536, 2007. The second says in §3.4 that a collector may give a variable at once what
  backtracking would give it, if the newer readers do not reach it (*early reset*), and in §1 that a
  collector keeps the order of the variables when it slides, and not when it copies. What a store for
  good adds is that an older reader can also get at what a newer one can.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F C : Type u}

/-! ## Moves one after the other, and moves seen from the other state -/

/-- First the moves `m`, and then each variable of `stays` goes on to its place. -/
def Moves.andThen (m : Moves F) (stays : ℕ → Prop) (place : ℕ → ℕ) : Moves F :=
  {m with moved := fun v q => ∃ p, m.moved v p ∧ stays p ∧ place p = q}

/-- The same moves, seen from the other state. -/
def Moves.back (m : Moves F) : Moves F := ⟨fun p v => m.moved v p, m.inserted, m.replaced⟩

/-- Every variable below `n` stays where it is. -/
def Moves.same (n : ℕ) : Moves F := {moved := fun v p => v < n ∧ v = p}

/-- **What a reader can get at**: `reached` has the variables in its registers and in the kept
values, and those in what the variables of `reached` hold that lie below the frontier. -/
structure View.Closed (c : View F) (reached : ℕ → Prop) : Prop where
  regs : ∀ r ∈ c.regs, r.Within reached reached
  kept : ∀ k r, c.kept k = some r → r.Within reached reached
  store : ∀ v r, reached v → v < c.next → c.store v = some r → r.Within reached reached

/-- **The reader finds the same, moved**, in the variables of `reached`. -/
structure View.Moved (reached : ℕ → Prop) (place : ℕ → ℕ) (c c' : View F) : Prop where
  store : ∀ v, reached v → v < c.next → c'.store (place v) = (c.store v).map (Ref.move place)
  regs : c'.regs = c.regs.map (Ref.move place)
  kept : ∀ k, c'.kept k = (c.kept k).map (Ref.move place)

section Moves

variable {m : Moves F} {bare : F → ℕ → Prop} {found stays reached : ℕ → Prop} {place : ℕ → ℕ}
  {next next' n : ℕ} {c₀ c c' : View F}

theorem Moves.fits_same (n : ℕ) : (Moves.same n : Moves F).Fits n n where
  moved_lt h := h.1
  place_lt h := h.2 ▸ h.1
  replaced_lt := False.elim
  inserted_lt := False.elim
  one_place h h' := h.2.symm.trans h'.2
  order h h' lt := h.2 ▸ h'.2 ▸ lt
  exclusive _ := False.elim
  exclusive' _ := False.elim

/-- Moves of variables alone are plain. -/
theorem plain_moved (moved : ℕ → ℕ → Prop) :
    Moves.Plain ({moved := moved} : Moves F) fun _ _ => False :=
  ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id⟩

/-- What a term is made of moves with it. -/
theorem Ref.Within.sends_move {r : Ref F} (within : r.Within reached reached)
    (moved : ∀ v, reached v → m.moved v (place v)) : m.Sends bare r (r.move place) := by
  induction within with
  | var h => exact .moved (moved _ h)
  | shared _ ih =>
    rw [Ref.move, moveAll_eq_map]
    refine .shared (List.length_map _).symm fun i r r' at_i at_i' => ?_
    rw [List.getElem?_map, at_i] at at_i'
    cases at_i'
    exact ih r (List.mem_of_getElem? at_i)
  | located h =>
    rw [Ref.move]
    refine .located (List.length_map _).symm fun i w p at_i at_i' => ?_
    rw [List.getElem?_map, at_i] at at_i'
    cases at_i'
    exact moved w (h w (List.mem_of_getElem? at_i)).1

theorem Moves.Plain.andThen (plain : m.Plain bare) (stays : ℕ → Prop) (place : ℕ → ℕ) :
    (m.andThen stays place).Plain bare :=
  ⟨plain.1, plain.2, plain.3⟩

theorem Moves.Plain.below (plain : m.Plain bare) (b b' : ℕ) : (m.below b b').Plain bare :=
  ⟨plain.1, fun v t is => plain.2 v t is.1, fun p t is => plain.3 p t is.1⟩

theorem Moves.Fits.andThen (fits : m.Fits next next') (plain : m.Plain bare)
    (order : ∀ v w, stays v → stays w → v < w → place v < place w)
    (room : ∀ v, stays v → v < next' → place v < n) : (m.andThen stays place).Fits next n where
  moved_lt := fun ⟨_, h, _⟩ => fits.moved_lt h
  place_lt := by
    rintro v _ ⟨p, h, stay, rfl⟩
    exact room p stay (fits.place_lt h)
  replaced_lt is := (plain.2 _ _ is).elim
  inserted_lt is := (plain.3 _ _ is).elim
  one_place := by
    rintro v _ _ ⟨p, h, _, rfl⟩ ⟨p', h', _, rfl⟩
    rw [fits.one_place h h']
  order := by
    rintro v w _ _ ⟨p, h, stay, rfl⟩ ⟨q, h', stay', rfl⟩ lt
    exact order p q stay stay' (fits.order h h' lt)
  exclusive _ is := (plain.2 _ _ is).elim
  exclusive' _ is := (plain.3 _ _ is).elim

/-- What corresponds before the second moves corresponds after them. -/
theorem Moves.Sends.andThen {r r' : Ref F} (sends : (m.on found).Sends bare r r')
    (plain : m.Plain bare) (fits : m.Fits next next') (within : r'.Within reached reached)
    (staying : ∀ v, reached v → stays v) :
    ((m.andThen stays place).on fun v => found v ∧ ∀ p, m.moved v p → reached p).Sends bare r
      (r'.move place) := by
  refine ⟨fun s t => ∃ s', (m.on found).Sends bare s s' ∧ s'.Within reached reached ∧
    s'.move place = t, ?_, r', sends, within, rfl⟩
  rintro s _ ⟨s', sends, within, rfl⟩
  have moved {v p : ℕ} (h : (m.on found).moved v p) (reach : reached p) :
      ((m.andThen stays place).on fun v => found v ∧ ∀ p, m.moved v p → reached p).moved v
        (place p) :=
    ⟨⟨p, h.1, staying p reach, rfl⟩, h.2, fun p' h' => fits.one_place h.1 h' ▸ reach⟩
  cases sends.meets with
  | replaced is => exact (plain.2 _ _ is).elim
  | inserted is => exact (plain.3 _ _ is).elim
  | heads heads =>
    refine .heads ?_
    cases heads with
    | plain ok | constant ok => exact (plain.1 _ _ ok).elim
    | moved h => cases within with
      | var reach => exact .moved (moved h reach)
    | shared len parts => cases within with
      | shared all =>
        rw [Ref.move, moveAll_eq_map]
        refine .shared (by rw [List.length_map, len]) fun i r t at_i at_i' => ?_
        rw [List.getElem?_map] at at_i'
        obtain ⟨r', at_p, rfl⟩ := Option.map_eq_some_iff.1 at_i'
        exact ⟨r', parts i r r' at_i at_p, all r' (List.mem_of_getElem? at_p), rfl⟩
    | located len places => cases within with
      | located all =>
        rw [Ref.move]
        refine .located (by rw [List.length_map, len]) fun i w q at_i at_i' => ?_
        rw [List.getElem?_map] at at_i'
        obtain ⟨p, at_p, rfl⟩ := Option.map_eq_some_iff.1 at_i'
        exact moved (places i w p at_i at_p) (all p (List.mem_of_getElem? at_p)).1

/-- **Two views that show the same still do so when one is moved**, with all that its reader can get
at. -/
theorem Alike.moved (alike : Alike (m.on found) bare c₀ c) (fits : m.Fits c₀.next c.next)
    (plain : m.Plain bare) (order : ∀ v w, stays v → stays w → v < w → place v < place w)
    (room : ∀ v, stays v → v < c.next → place v < c'.next) (staying : ∀ v, reached v → stays v)
    (closed : c.Closed reached) (moved : View.Moved reached place c c') :
    Alike ((m.andThen stays place).on fun v => found v ∧ ∀ p, m.moved v p → reached p) bare
      c₀ c' where
  fits := (fits.andThen plain order room).of_sub (Moves.on_sub _ _)
  store := by
    rintro v _ ⟨⟨p, h, _, rfl⟩, at_v, all⟩
    have rel := alike.store v p ⟨h, at_v⟩
    have within := fun r => closed.store p r (all p h) (fits.place_lt h)
    rw [moved.store p (all p h) (fits.place_lt h)]
    generalize c₀.store v = a, c.store p = a' at rel within
    cases rel with
    | none => exact .none
    | some sends => exact .some (sends.andThen plain fits (within _ rfl) staying)
  replaced v t is := (plain.2 v t is).elim
  inserted p t is := (plain.3 p t is).elim
  regs := by
    rw [moved.regs, List.forall₂_map_right_iff]
    exact forall₂_iff_getElem?.2 <| (forall₂_iff_getElem?.1 alike.regs).imp_right
      fun all i r r' at_i at_i' => (all i r r' at_i at_i').andThen plain fits
        (closed.regs r' (List.mem_of_getElem? at_i')) staying
  kept k := by
    have rel := alike.kept k
    have within := closed.kept k
    rw [moved.kept k]
    generalize c₀.kept k = a, c.kept k = a' at rel within
    cases rel with
    | none => exact .none
    | some sends => exact .some (sends.andThen plain fits (within _ rfl) staying)

theorem Moves.Fits.back (fits : m.Fits next next') : m.back.Fits next' next where
  moved_lt := fits.place_lt
  place_lt := fits.moved_lt
  replaced_lt := fits.inserted_lt
  inserted_lt := fits.replaced_lt
  one_place := fits.apart
  order moved moved' := (fits.lt_iff moved moved').2
  exclusive := fits.exclusive'
  exclusive' := fits.exclusive

theorem Moves.Plain.back (plain : m.Plain bare) : m.back.Plain bare :=
  ⟨plain.1, plain.3, plain.2⟩

/-- When each term has its locations in both states or in none, one can go back. -/
theorem Moves.Sends.back {r r' : Ref F} (sends : m.Sends bare r r') (none : ∀ f n, ¬ bare f n) :
    m.back.Sends bare r' r := by
  refine ⟨fun s' s => m.Sends bare s s', fun s' s sends => ?_, sends⟩
  have meets := sends.meets
  clear sends
  induction meets with
  | replaced is _ ih => exact .inserted is ih
  | inserted is _ ih => exact .replaced is ih
  | heads heads =>
    refine .heads ?_
    cases heads with
    | moved moved => exact .moved moved
    | shared len parts => exact .shared len.symm fun i r r' at_i at_i' => parts i r' r at_i' at_i
    | located len places =>
      exact .located len.symm fun i w p at_i at_i' => places i p w at_i' at_i
    | plain ok | constant ok => exact (none _ _ ok).elim

theorem Alike.back (alike : Alike m bare c c') (none : ∀ f n, ¬ bare f n) :
    Alike m.back bare c' c :=
  have rel {a a' : Option (Ref F)} (rel : Option.Rel (m.Sends bare) a a') :
      Option.Rel (m.back.Sends bare) a' a := by
    cases rel with
    | none => exact .none
    | some sends => exact .some (sends.back none)
  { fits := alike.fits.back
    store := fun p v moved => rel (alike.store v p moved)
    replaced := alike.inserted
    inserted := alike.replaced
    regs := (alike.regs.imp fun _ _ sends => sends.back none).flip
    kept := fun k => rel (alike.kept k) }

/-- What corresponds to something after plain moves has only variables that are moved. -/
theorem Moves.Plain.within (plain : m.Plain bare) : ∀ (r : Ref F) {r' : Ref F}, m.Sends bare r r' →
    r.Within (fun v => ∃ p, m.moved v p) fun v => ∃ p, m.moved v p
  | .var _, _, sends => by
    cases plain.heads sends with
    | moved moved => exact .var ⟨_, moved⟩
  | .shared f args, _, sends => .shared fun r mem => by
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
    cases plain.heads sends with
    | shared len parts =>
      obtain ⟨r', at_i'⟩ := getElem?_partner len at_i
      exact plain.within r (parts i r r' at_i at_i')
    | constant => cases mem
  | .located _ cells, _, sends => .located fun w mem => by
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
    cases plain.heads sends with
    | located len places =>
      obtain ⟨p, at_i'⟩ := getElem?_partner len at_i
      exact ⟨⟨p, places i w p at_i at_i'⟩, p, places i w p at_i at_i'⟩
    | plain ok => exact (plain.bare _ _ ok).elim
termination_by r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem mem
  simp only [Ref.shared.sizeOf_spec]
  omega

/-- When each variable goes to its place, a term becomes the moved term. -/
theorem Moves.Plain.eq_move (plain : m.Plain bare) (moved : ∀ v p, m.moved v p → p = place v) :
    ∀ (r : Ref F) {r' : Ref F}, m.Sends bare r r' → r' = r.move place
  | .var v, _, sends => by
    cases plain.heads sends with
    | moved h => exact congrArg Ref.var (moved _ _ h)
  | .shared f args, _, sends => by
    cases plain.heads sends with
    | constant ok => exact (plain.bare _ _ ok).elim
    | shared len parts =>
      rw [Ref.move, moveAll_eq_map]
      refine congrArg (Ref.shared f) (List.ext_getElem? fun i => ?_)
      rw [List.getElem?_map]
      cases at_i : args[i]? with
      | none => exact List.getElem?_eq_none_iff.2 (len ▸ List.getElem?_eq_none_iff.1 at_i)
      | some r =>
        obtain ⟨r', at_i'⟩ := getElem?_partner len at_i
        rw [at_i', plain.eq_move moved r (parts i r r' at_i at_i')]
        rfl
  | .located f cells, _, sends => by
    cases plain.heads sends with
    | plain ok => exact (plain.bare _ _ ok).elim
    | located len places =>
      rw [Ref.move]
      refine congrArg (Ref.located f) (List.ext_getElem? fun i => ?_)
      rw [List.getElem?_map]
      cases at_i : cells[i]? with
      | none => exact List.getElem?_eq_none_iff.2 (len ▸ List.getElem?_eq_none_iff.1 at_i)
      | some w =>
        obtain ⟨p, at_i'⟩ := getElem?_partner len at_i
        rw [at_i', moved w p (places i w p at_i at_i')]
        rfl
termination_by r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? at_i)
  simp only [Ref.shared.sizeOf_spec]
  omega

/-- What corresponds after more moves corresponds after the first ones, if these already moved all
that stands in it. -/
theorem Moves.Sends.restrict {m' : Moves F} {r r' : Ref F} (sends : m'.Sends bare r r')
    (plain : m'.Plain bare) (within : r.Within reached reached)
    (old : ∀ v p, reached v → m'.moved v p → m.moved v p) : m.Sends bare r r' := by
  refine ⟨fun s s' => m'.Sends bare s s' ∧ s.Within reached reached, ?_, sends, within⟩
  rintro s s' ⟨sends, within⟩
  refine .heads ?_
  cases plain.heads sends with
  | plain ok | constant ok => exact (plain.bare _ _ ok).elim
  | moved h => cases within with
    | var reach => exact .moved (old _ _ reach h)
  | shared len parts => cases within with
    | shared all =>
      exact .shared len fun i r r' at_i at_i' =>
        ⟨parts i r r' at_i at_i', all r (List.mem_of_getElem? at_i)⟩
  | located len places => cases within with
    | located all =>
      exact .located len fun i w p at_i at_i' =>
        old w p (all w (List.mem_of_getElem? at_i)).1 (places i w p at_i at_i')

/-- **So the second view shows only places.** -/
theorem Alike.closed (alike : Alike m bare c c') (plain : m.Plain bare) :
    c'.Closed fun p => ∃ v, m.moved v p :=
  have back := alike.back plain.bare
  have content {a a' : Option (Ref F)} (rel : Option.Rel (m.back.Sends bare) a a') :
      ∀ r, a = some r → r.Within (fun p => ∃ v, m.moved v p) fun p => ∃ v, m.moved v p := by
    rintro r rfl
    cases rel with
    | some sends => exact plain.back.within r sends
  { regs := fun r' mem => by
      obtain ⟨len, sends⟩ := forall₂_iff_getElem?.1 back.regs
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
      obtain ⟨r, at_i'⟩ := getElem?_partner len at_i
      exact plain.back.within r' (sends i r' r at_i at_i')
    kept := fun k => content (back.kept k)
    store := fun p r ⟨v, moved⟩ _ => content (back.store p v moved) r }

/-- What a state reads has all that it leads to. -/
theorem State.closed (c : State F) : c.view.Closed fun v => Reads c (.var v) :=
  have within {r : Ref F} (read : Reads c r) :
      r.Within (fun v => Reads c (.var v)) fun v => Reads c (.var v) :=
    read.within.mono (fun _ h => h) fun _ h _ => h
  { regs := fun r mem => within (.inl ⟨r, mem, .here⟩)
    kept := fun k r found => within (.inr ⟨k, r, found, .here⟩)
    store := fun _ _ read _ found => within (read.trans (.bound found .here)) }

/-- And a set of allocated variables that has the registers, the kept values and all that these lead
to has what the state reads. -/
theorem View.Closed.within {c : State F} (closed : c.view.Closed reached)
    (allocated : ∀ v, reached v → v < c.next) {r : Ref F} (read : Reads c r) :
    r.Within reached reached := by
  have store : ∀ v r, reached v → c.heap.store v = some r → r.Within reached reached :=
    fun v r reach => closed.store v r reach (allocated v reach)
  rcases read with ⟨s, mem, reaches⟩ | ⟨k, s, found, reaches⟩
  · exact reaches.within store (closed.regs s mem)
  · exact reaches.within store (closed.kept k s found)

end Moves

/-! ## A collection -/

/-- **What is asked of an alternative**, with the bound `b` before and `b'` afterwards. They separate
the same variables. Of the variables that the newer reader can get at, `reached`, the retry takes
back the change of the same ones. And it gives nothing back at or above its bound. -/
structure Layer.Moved (stays reached : ℕ → Prop) (place : ℕ → ℕ) (b b' : ℕ) (e e' : Layer F) :
    Prop where
  level : ∀ v, stays v → (v < b ↔ place v < b')
  back : ∀ v, reached v → (e'.back (place v) = none ↔ e.back v = none)
  low : ∀ v, e.back v ≠ none → v < b
  low' : ∀ p, e'.back p ≠ none → p < b'

/-- **What a collector may do**, for the newest reader and so on to the oldest. Of all variables
those of `stays` stay; `reached` has those that the newest reader can get at. -/
inductive CollectedLayers (stays : ℕ → Prop) (place : ℕ → ℕ) (bar bar' : ℕ) :
    (ℕ → Prop) → View F → View F → List (Layer F) → List (Layer F) → Prop
  | last {reached : ℕ → Prop} {c c' : View F} : (∀ v, reached v → stays v) → c.Closed reached →
      View.Moved reached place c c' → bar' ≤ c'.next →
      CollectedLayers stays place bar bar' reached c c' [] []
  | more {reached reached' : ℕ → Prop} {c c' : View F} {e e' : Layer F}
      {older older' : List (Layer F)} : (∀ v, reached v → stays v) → c.Closed reached →
      View.Moved reached place c c' → (∀ v, reached v → v < max e.own bar → reached' v) →
      max e'.own bar' ≤ c'.next →
      Layer.Moved stays reached place (max e.own bar) (max e'.own bar') e e' →
      CollectedLayers stays place bar bar' reached' (c.returned e (max e.own bar))
        (c'.returned e' (max e'.own bar')) older older' →
      CollectedLayers stays place bar bar' reached c c' (e :: older) (e' :: older')

section Collect

variable {m : Moves F} {bare : F → ℕ → Prop} {found stays reached : ℕ → Prop} {place : ℕ → ℕ}
  {bar₀ bar bar' : ℕ} {c₀ c c' : View F} {ls₀ ls ls' : List (Layer F)}

/-- **After a collection the readers still find the same.** Whatever is garbage before does not
matter: only that what the readers can get at is moved. -/
theorem Carried.collect (carried : Carried bare bar₀ bar m found c₀ c ls₀ ls)
    (plain : m.Plain bare) (order : ∀ v w, stays v → stays w → v < w → place v < place w)
    (room : ∀ v, stays v → v < c.next → place v < c'.next)
    (collected : CollectedLayers stays place bar bar' reached c c' ls ls') :
    Carried bare bar₀ bar' (m.andThen stays place) (fun v => found v ∧ ∀ p, m.moved v p → reached p)
      c₀ c' ls₀ ls' := by
  induction collected generalizing m found c₀ ls₀ with
  | last staying closed moved le =>
    cases carried with
    | last fits now low =>
      exact .last (fits.andThen plain order room)
        (now.moved fits plain order room staying closed moved) low le
  | @more reached reached' c c' e e' older older' staying closed moved up le layer _ ih =>
    cases carried with
    | @more _ _ found' _ _ e₀ _ older₀ _ fits now wider returns rest =>
      obtain ⟨bound, _, level, undo, known, _, _, _⟩ := returns
      have next := ih rest (plain.below _ _) fun v stay => (layer.level v stay).1
      -- The moves for the older readers are those for the newest, below the bounds.
      have same : (m.below (max e₀.own bar₀) (max e.own bar)).andThen stays place =
          (m.andThen stays place).below (max e₀.own bar₀) (max e'.own bar') := by
        simp only [Moves.andThen, Moves.below, Moves.mk.injEq]
        refine ⟨funext₂ fun v q => propext ⟨?_, ?_⟩, trivial, funext₂ fun p t => propext
          ⟨fun is => (plain.3 p t is.1).elim, fun is => (plain.3 p t is.1).elim⟩⟩
        · rintro ⟨p, ⟨h, lt, lt'⟩, stay, rfl⟩
          exact ⟨⟨p, h, stay, rfl⟩, lt, (layer.level p stay).1 lt'⟩
        · rintro ⟨⟨p, h, stay, rfl⟩, lt, lt'⟩
          exact ⟨p, ⟨h, lt, (layer.level p stay).2 lt'⟩, stay, rfl⟩
      rw [same] at next
      refine .more (fits.andThen plain order room)
        (now.moved fits plain order room staying closed moved)
        (fun v ⟨at_v, all⟩ => ⟨wider v at_v, fun p h => up p (all p h.1) h.2.2⟩)
        ⟨bound, le, ?_, ?_, known, fun p some => Nat.lt_of_lt_of_le (layer.low' p some) le,
          fun v t is => (plain.2 v t is).elim, fun p t is => (plain.3 p t is).elim⟩ next
      · rintro v _ ⟨p, h, stay, rfl⟩
        exact (level v p h).trans (layer.level p stay)
      · rintro v _ ⟨p, h, stay, rfl⟩ ⟨at_v, all⟩
        have undone := undo v p h at_v
        have back := layer.back p (all p h)
        cases old : e.back p with
        | none =>
          rw [old] at undone
          rw [back.2 old]
          generalize e₀.back v = a at undone ⊢
          cases undone
          exact .none
        | some x =>
          -- What the retry gives back is what the older reader finds.
          have lt := layer.low p (by rw [old]; exact Option.some_ne_none x)
          have there := next.alike.store v (place p) ⟨⟨⟨p, h, stay, rfl⟩, (level v p h).2 lt,
            (layer.level p stay).1 lt⟩, wider v at_v, fun p' h' => up p' (all p' h'.1) h'.2.2⟩
          obtain ⟨y, new⟩ := Option.ne_none_iff_exists'.1 (mt back.1 (by rw [old]; nofun))
          simp only [View.returned, new, Option.getD_some] at there
          rw [old] at undone
          rw [new]
          generalize e₀.back v = a at undone there ⊢
          cases undone with
          | some => exact .some (sends_mono there
              ((Moves.below_sub ..).on fun _ _ h reach => .inr ⟨reach, h.2.1⟩))

/-- **The frontier may go up at any time**: some numbers are then never given to a variable. And what
stands at or above it does not matter. -/
theorem Carried.skip (carried : Carried bare bar₀ bar m found c₀ c ls₀ ls) {n : ℕ}
    {σ : ℕ → Option (Ref F)} (le : c.next ≤ n) (same : ∀ v < c.next, σ v = c.store v) :
    Carried bare bar₀ bar m found c₀ {c with next := n, store := σ} ls₀ ls := by
  have carried := carried.congr (d := c₀) (d' := {c with store := σ}) (fun _ _ => rfl) same rfl rfl
  have now := carried.alike
  have fits : ∀ {m' : Moves F}, m'.Fits c₀.next c.next → m'.Fits c₀.next n := fun fits =>
    ⟨fits.moved_lt, fun h => Nat.lt_of_lt_of_le (fits.place_lt h) le, fits.replaced_lt,
      fun h => Nat.lt_of_lt_of_le (fits.inserted_lt h) le, fits.one_place, fits.order,
      fits.exclusive, fits.exclusive'⟩
  exact carried.change (fits carried.fits)
    ⟨fits now.fits, now.store, now.replaced, now.inserted, now.regs, now.kept⟩ (.refl m)
    (fun _ _ => .inl) ⟨fun _ _ => .inl, fun _ _ => .inl⟩ (fun _ _ => id) (fun _ => .inl)
    (Nat.le_refl _) le (.inl ⟨rfl, rfl⟩) (fun _ _ _ => .inl ⟨fun _ => rfl, fun _ => rfl⟩)
    fun _ => .inl ⟨rfl, rfl⟩

end Collect

/-! ## The readers by number -/

/-- **What the reader number `j` finds**, when the alternatives have the layers `ls`. The computation
has the number 0, the newest alternative the number 1, and so on to the oldest. -/
def View.reader (bar : ℕ) : View F → List (Layer F) → ℕ → View F
  | c, e :: older, j + 1 => (c.returned e (max e.own bar)).reader bar older j
  | c, _, _ => c

/-- **`reached j` has all that the reader number `j` can get at**, or more: all that it reads, and
all that the next newer reader can get at and that lies below the bound of the alternative. -/
structure Covers (bar : ℕ) (c : View F) (ls : List (Layer F)) (reached : ℕ → ℕ → Prop) : Prop where
  closed : ∀ j ≤ ls.length, (c.reader bar ls j).Closed (reached j)
  newer : ∀ (j : ℕ) (e : Layer F), ls[j]? = some e → ∀ v, reached j v → v < max e.own bar →
    reached (j + 1) v

/-- **What the reader number `j` can get at.** It reads something by itself. And the next newer reader
may store for good what it can get at, so far as this lies below the bound of the alternative. The
older one then finds that too, and all that it leads to.

These are the least sets that `Covers` allows. They count a bound variable also where a register only
leads through it, though a program cannot store this variable itself. -/
inductive Gets (bar : ℕ) (c : View F) (ls : List (Layer F)) : ℕ → ℕ → Prop
  | reads {j v : ℕ} : j ≤ ls.length → Reads (c.reader bar ls j).state (.var v) → Gets bar c ls j v
  | linked {j u v : ℕ} {e : Layer F} : Gets bar c ls j u → ls[j]? = some e → u < max e.own bar →
      Reaches (c.reader bar ls (j + 1)).store (.var u) (.var v) → Gets bar c ls (j + 1) v

/-- What comes back to a variable from the layers `ls`, newest first: what the oldest one gives back
that gives anything back. -/
def givenBack : List (Layer F C) → ℕ → Option (Option C)
  | [], _ => none
  | e :: older, v => (givenBack older v).or (e.back v)

/-- **What becomes of the alternative number `j + 1`.** Of each variable `v` that some reader can get
at (`got`) the collector has a number `upTo v`. The variable gets at once what the reader of this
number finds in it. So the alternative gives something back only to those with `upTo v ≤ j`, and to
these the same as before. -/
structure Layer.Rewritten (stays got : ℕ → Prop) (place upTo : ℕ → ℕ) (j b b' : ℕ)
    (e e' : Layer F) : Prop where
  regs : e'.regs = e.regs.map (Ref.move place)
  level : ∀ v, stays v → (v < b ↔ place v < b')
  back : ∀ v, got v → e'.back (place v) =
    if upTo v ≤ j then (e.back v).map (Option.map (Ref.move place)) else none
  low : ∀ v, e.back v ≠ none → v < b
  low' : ∀ p, e'.back p ≠ none → p < b'

section Readers

variable {bar bar' bar₀ : ℕ} {c c' c₀ : View F} {e : Layer F} {ls ls' ls₀ older : List (Layer F)}
  {reached : ℕ → ℕ → Prop} {j v : ℕ}

/-- The computation is the first reader. -/
theorem View.reader_zero (bar : ℕ) (c : View F) (ls : List (Layer F)) : c.reader bar ls 0 = c := by
  cases ls <;> rfl

/-- No reader has its frontier higher than the computation. -/
theorem View.reader_next_le : ∀ {c : View F} {ls : List (Layer F)},
    (c.next :: ls.map fun e => max e.own bar).Pairwise (fun a b => b ≤ a) →
      ∀ j, (c.reader bar ls j).next ≤ c.next
  | _, [], _, _ | _, _ :: _, _, 0 => Nat.le_refl _
  | c, e :: _, sorted, j + 1 =>
    have ⟨first, rest⟩ := List.pairwise_cons.1 sorted
    (View.reader_next_le (c := c.returned e (max e.own bar)) rest j).trans (first _ (.head _))

theorem View.reader_kept (bar : ℕ) : ∀ (c : View F) (ls : List (Layer F)) (j : ℕ),
    (c.reader bar ls j).kept = c.kept
  | _, [], _ | _, _ :: _, 0 => rfl
  | c, e :: older, j + 1 => View.reader_kept bar (c.returned e (max e.own bar)) older j

theorem View.reader_add (bar : ℕ) : ∀ (c : View F) (ls : List (Layer F)) (i k : ℕ),
    i ≤ ls.length → c.reader bar ls (i + k) = (c.reader bar ls i).reader bar (ls.drop i) k
  | c, ls, 0, k, _ => by rw [Nat.zero_add, View.reader_zero, List.drop_zero]
  | c, e :: older, i + 1, k, le => by
    rw [Nat.succ_add]
    exact View.reader_add bar (c.returned e (max e.own bar)) older i k (Nat.le_of_succ_le_succ le)

/-- The next older reader finds what its alternative gives back. -/
theorem View.reader_succ {e : Layer F} : ∀ {c : View F} {ls : List (Layer F)} {j : ℕ},
    ls[j]? = some e → c.reader bar ls (j + 1) = (c.reader bar ls j).returned e (max e.own bar)
  | _, [], _, at_j => nomatch at_j
  | c, _ :: older, 0, at_j => by
    cases at_j
    exact View.reader_zero bar (c.returned e (max e.own bar)) older
  | c, first :: _, _ + 1, at_j =>
    View.reader_succ (c := c.returned first (max first.own bar)) at_j

/-- **What a reader finds in a variable** is what comes back to it, or else what it holds now. -/
theorem View.reader_found (bar v : ℕ) : ∀ (c : View F) (ls : List (Layer F)) (j : ℕ),
    (c.reader bar ls j).store v = (givenBack (ls.take j) v).getD (c.store v)
  | _, [], _ => by rw [List.take_nil]; rfl
  | _, _ :: _, 0 => rfl
  | c, e :: older, j + 1 =>
    (View.reader_found bar v (c.returned e (max e.own bar)) older j).trans (by
      show (givenBack (older.take j) v).getD ((e.back v).getD (c.store v)) =
        ((givenBack (older.take j) v).or (e.back v)).getD (c.store v)
      cases givenBack (older.take j) v <;> rfl)

theorem Covers.tail (covers : Covers bar c (e :: older) reached) :
    Covers bar (c.returned e (max e.own bar)) older fun j => reached (j + 1) :=
  ⟨fun j le => covers.closed (j + 1) (Nat.succ_le_succ le), fun j => covers.newer (j + 1)⟩

/-- A reader can get at all that leads on from what it can get at. -/
theorem Gets.follow {w : ℕ} (got : Gets bar c ls j v)
    (reaches : Reaches (c.reader bar ls j).store (.var v) (.var w)) : Gets bar c ls j w := by
  cases got with
  | reads le read => exact .reads le (read.trans reaches)
  | linked got at_j lt first => exact .linked got at_j lt (first.trans reaches)

/-- So it can get at the variables in what it finds there. -/
theorem Gets.within {r : Ref F} (got : Gets bar c ls j v)
    (found : (c.reader bar ls j).store v = some r) :
    r.Within (Gets bar c ls j) (Gets bar c ls j) := by
  let d : State F := {heap := ⟨(c.reader bar ls j).store, []⟩, regs := [.var v]}
  have read : Reads d r := .inl ⟨_, .head _, .bound found .here⟩
  have back {w : ℕ} (read : Reads d (.var w)) : Gets bar c ls j w := by
    rcases read with ⟨_, mem, reaches⟩ | ⟨_, _, no, _⟩
    · cases List.mem_singleton.1 mem
      exact got.follow reaches
    · cases no
  exact read.within.mono (fun _ => back) fun _ h _ => back h

/-- `Gets` has all that each reader can get at. -/
theorem Gets.covers (bar : ℕ) (c : View F) (ls : List (Layer F)) :
    Covers bar c ls (Gets bar c ls) :=
  ⟨fun j le => ⟨fun r mem => ((c.reader bar ls j).state.closed.regs r mem).mono
      (fun _ => .reads le) fun _ h _ => .reads le h,
    fun k r found => ((c.reader bar ls j).state.closed.kept k r found).mono
      (fun _ => .reads le) fun _ h _ => .reads le h,
    fun _ _ got _ => got.within⟩, fun _ _ at_j _ got lt => .linked got at_j lt .here⟩

/-- And whatever has all that each reader can get at has `Gets`, if it is allocated. -/
theorem Covers.gets (covers : Covers bar c ls reached)
    (allocated : ∀ j v, reached j v → v < (c.reader bar ls j).next) (got : Gets bar c ls j v) :
    reached j v := by
  induction got with
  | @reads j v le read =>
    cases (covers.closed j le).within (c := (c.reader bar ls j).state) (allocated j) read with
    | var h => exact h
  | @linked j u v e _ at_j lt reaches ih =>
    have le : j + 1 ≤ ls.length := (List.getElem?_eq_some_iff.1 at_j).1
    have within := reaches.within (fun v r reach => (covers.closed (j + 1) le).store v r reach
      (allocated _ v reach)) (.var (covers.newer j e at_j u ih lt))
    cases within with
    | var h => exact h

/-- **What has to be checked of a collection, reader by reader.** `reached` covers what the readers
can get at. All of it stays, and a variable gets at once what the reader number `upTo v` finds in it,
if no newer reader can get at it. -/
theorem Covers.collected {stays : ℕ → Prop} {place : ℕ → ℕ} : ∀ {ls ls' : List (Layer F)}
    {c c' : View F} {reached : ℕ → ℕ → Prop} {upTo : ℕ → ℕ}, Covers bar c ls reached →
    (∀ j v, reached j v → stays v ∧ upTo v ≤ j) → c'.regs = c.regs.map (Ref.move place) →
    (∀ k, c'.kept k = (c.kept k).map (Ref.move place)) →
    (∀ j v, reached j v →
      c'.store (place v) = ((c.reader bar ls (upTo v)).store v).map (Ref.move place)) →
    bar' ≤ c'.next → (c'.next :: ls'.map fun e => max e.own bar').Pairwise (fun a b => b ≤ a) →
    ls.length = ls'.length →
    (∀ j e e', ls[j]? = some e → ls'[j]? = some e' → Layer.Rewritten stays
      (fun v => ∃ k, reached k v) place upTo j (max e.own bar) (max e'.own bar') e e') →
    CollectedLayers stays place bar bar' (reached 0) c c' ls ls'
  | [], [], _, _, _, _, covers, stay, regs, kept, store, le, _, _, _ =>
    .last (fun v h => (stay 0 v h).1) (covers.closed 0 (Nat.le_refl _))
      ⟨fun v h _ => store 0 v h, regs, kept⟩ le
  | e :: older, e' :: older', c, c', reached, upTo, covers, stay, regs, kept, store, le, bounds, len,
      each => by
    have here := each 0 e e' rfl rfl
    obtain ⟨first, bounds⟩ := List.pairwise_cons.1 bounds
    have zero : ∀ v, reached 0 v → upTo v = 0 := fun v h => Nat.le_zero.1 (stay 0 v h).2
    refine .more (fun v h => (stay 0 v h).1) (covers.closed 0 (Nat.zero_le _))
      ⟨fun v h _ => ?_, regs, kept⟩ (covers.newer 0 e rfl) (first _ (.head _))
      ⟨here.level, fun v h => ?_, here.low, here.low'⟩
      (covers.tail.collected (upTo := fun v => upTo v - 1)
        (fun j v h => ⟨(stay _ v h).1, Nat.sub_le_iff_le_add.2 (stay _ v h).2⟩) here.regs kept
        (fun j v h => ?_) (Nat.le_max_right ..) bounds (Nat.succ.inj len)
        fun j e e' at_j at_j' => ?_)
    · rw [store 0 v h, zero v h]
      rfl
    · rw [here.back v ⟨0, h⟩, zero v h, ite_eq_left (Nat.le_refl 0), Option.map_eq_none_iff]
    · show (e'.back (place v)).getD (c'.store (place v)) =
        (((c.returned e (max e.own bar)).reader bar older (upTo v - 1)).store v).map _
      rw [here.back v ⟨j + 1, h⟩, store (j + 1) v h]
      cases upTo v with
      | zero =>
        rw [ite_eq_left (Nat.le_refl 0), Nat.zero_sub, View.reader_zero, View.reader_zero]
        show _ = ((e.back v).getD (c.store v)).map _
        cases e.back v <;> rfl
      | succ k =>
        rw [ite_eq_right (Nat.not_succ_le_zero k)]
        rfl
    · have rewritten := each (j + 1) e e' at_j at_j'
      refine ⟨rewritten.regs, rewritten.level, fun v ⟨k, h⟩ => ?_, rewritten.low, rewritten.low'⟩
      rw [rewritten.back v ⟨k + 1, h⟩]
      simp only [Nat.sub_le_iff_le_add]

/-- **What the readers can get at is allocated**, if after moves of variables alone they find what
the readers of another machine find. -/
theorem Carried.covers {m : Moves F} {bare : F → ℕ → Prop} {found : ℕ → Prop}
    (carried : Carried bare bar₀ bar m found c₀ c ls₀ ls) (plain : m.Plain bare) :
    ∃ reached : ℕ → ℕ → Prop, (∀ p, (∃ v, m.moved v p ∧ found v) → reached 0 p) ∧
      Covers bar c ls reached ∧ ∀ j p, reached j p → p < (c.reader bar ls j).next := by
  induction carried with
  | @last m found c₀ c fits now =>
    exact ⟨fun _ p => ∃ v, m.moved v p ∧ found v, fun _ => id,
      ⟨fun _ _ => now.closed (plain.on found), nofun⟩, fun _ _ ⟨_, h, _⟩ => fits.place_lt h⟩
  | @more m found found' c₀ c e₀ e older₀ older fits now wider returns _ ih =>
    obtain ⟨reached, first, covers, allocated⟩ := ih (plain.below _ _)
    refine ⟨fun | 0, p => ∃ v, m.moved v p ∧ found v | j + 1, p => reached j p, fun _ => id,
      ⟨fun | 0, _ => now.closed (plain.on found)
           | j + 1, le => covers.closed j (Nat.le_of_succ_le_succ le),
        fun | 0, _, rfl => ?_ | j + 1, e, at_j => covers.newer j e at_j⟩,
      fun | 0, _, ⟨_, h, _⟩ => fits.place_lt h | j + 1, p, h => allocated j p h⟩
    exact fun p ⟨v, h, at_v⟩ lt => first p ⟨v, ⟨h, (returns.level v p h).2 lt, lt⟩, wider v at_v⟩

/-- A view shows what it shows itself. `found` has all of `reached`, and nothing else that is
allocated. -/
theorem View.Closed.alike {bare : F → ℕ → Prop} {reached found : ℕ → Prop} (closed : c.Closed reached)
    (allocated : ∀ v, reached v → v < c.next) (finds : ∀ v, reached v → found v)
    (only : ∀ v < c.next, found v → reached v) : Alike ((Moves.same c.next).on found) bare c c :=
  have sends {r : Ref F} (within : r.Within reached reached) :
      ((Moves.same c.next).on found).Sends bare r r := by
    have same := within.sends_move (bare := bare) (place := id) (m := (Moves.same c.next).on found)
      fun v h => ⟨⟨allocated v h, rfl⟩, finds v h⟩
    rwa [Ref.move_id] at same
  have content {a : Option (Ref F)} (within : ∀ r, a = some r → r.Within reached reached) :
      Option.Rel (((Moves.same c.next).on found).Sends bare) a a := by
    cases a with
    | none => exact .none
    | some r => exact .some (sends (within r rfl))
  { fits := (Moves.fits_same _).of_sub (Moves.on_sub _ _)
    store := by
      rintro v _ ⟨⟨lt, rfl⟩, at_v⟩
      exact content fun r => closed.store v r (only v lt at_v) lt
    replaced := fun _ _ => False.elim
    inserted := fun _ _ => False.elim
    regs := List.forall₂_same.2 fun r mem => sends (closed.regs r mem)
    kept := fun k => content (closed.kept k) }

/-- What is moved in the old order is found again. -/
theorem View.Moved.alike {bare : F → ℕ → Prop} {reached : ℕ → Prop} {place : ℕ → ℕ}
    (moved : View.Moved reached place c c') (closed : c.Closed reached)
    (allocated : ∀ v, reached v → v < c.next) (room : ∀ v, reached v → place v < c'.next)
    (order : ∀ v w, reached v → reached w → v < w → place v < place w) :
    Alike {moved := fun v p => reached v ∧ place v = p} bare c c' :=
  have sends {r : Ref F} (within : r.Within reached reached) :
      Moves.Sends {moved := fun v p => reached v ∧ place v = p} bare r (r.move place) :=
    within.sends_move fun _ h => ⟨h, rfl⟩
  { fits :=
      { moved_lt := fun h => allocated _ h.1
        place_lt := fun h => h.2 ▸ room _ h.1
        replaced_lt := False.elim
        inserted_lt := False.elim
        one_place := fun h h' => h.2.symm.trans h'.2
        order := fun h h' lt => h.2 ▸ h'.2 ▸ order _ _ h.1 h'.1 lt
        exclusive := fun _ => id
        exclusive' := fun _ => id }
    store := by
      rintro v _ ⟨h, rfl⟩
      rw [moved.store v h (allocated v h)]
      cases found : c.store v with
      | none => exact .none
      | some r => exact .some (sends (closed.store v r h (allocated v h) found))
    replaced := fun _ _ => False.elim
    inserted := fun _ _ => False.elim
    regs := by
      rw [moved.regs, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun r mem => sends (closed.regs r mem)
    kept := fun k => by
      rw [moved.kept k]
      cases found : c.kept k with
      | none => exact .none
      | some r => exact .some (sends (closed.kept k r found)) }

/-- **A machine finds what it finds itself**, for each reader and all that it can get at, if this is
allocated. -/
theorem Covers.carried {bare : F → ℕ → Prop} : ∀ {ls : List (Layer F)} {c : View F}
    {reached : ℕ → ℕ → Prop} {found : ℕ → Prop}, Covers bar c ls reached →
    (∀ j v, reached j v → v < (c.reader bar ls j).next) → (∀ v, reached 0 v → found v) →
    (∀ v < c.next, found v → reached 0 v) → bar ≤ c.next →
    (c.next :: ls.map fun e => max e.own bar).Pairwise (fun a b => b ≤ a) →
    (∀ e ∈ ls, ∀ v, e.back v ≠ none → v < max e.own bar) →
    Carried bare bar bar (.same c.next) found c c ls ls
  | [], _, _, _, covers, allocated, finds, only, le, _, _ =>
    .last (Moves.fits_same _) ((covers.closed 0 (Nat.le_refl 0)).alike (allocated 0) finds only) le le
  | e :: older, c, reached, found, covers, allocated, finds, only, le, sorted, low => by
    have now := (covers.closed 0 (Nat.zero_le _)).alike (bare := bare) (allocated 0) finds only
    obtain ⟨first, rest⟩ := List.pairwise_cons.1 sorted
    have inside : max e.own bar ≤ c.next := first _ (.head _)
    have low_e := low e (.head _)
    have closed := covers.tail.closed 0 (Nat.zero_le _)
    have below := allocated 1
    have shift : c.reader bar (e :: older) 1 = c.returned e (max e.own bar) :=
      View.reader_zero bar (c.returned e (max e.own bar)) older
    rw [View.reader_zero] at closed
    rw [shift] at below
    have next := Covers.carried (bare := bare) (found := fun v => found v ∨ reached 1 v) covers.tail
      (fun j => allocated (j + 1)) (fun _ => .inr)
      (fun v lt h => h.elim (fun h =>
        covers.newer 0 e rfl v (only v (Nat.lt_of_lt_of_le lt inside) h) lt) id)
      (Nat.le_max_right ..) rest (List.forall_mem_cons.1 low).2
    have same : (Moves.same c.next : Moves F).below (max e.own bar) (max e.own bar) =
        .same (max e.own bar) := by
      simp only [Moves.below, Moves.same, Moves.mk.injEq]
      exact ⟨funext₂ fun v p => propext ⟨fun h => ⟨h.2.1, h.1.2⟩,
          fun h => ⟨⟨Nat.lt_of_lt_of_le h.1 inside, h.2⟩, h.1, h.2 ▸ h.1⟩⟩,
        funext₂ fun _ _ => propext ⟨And.left, False.elim⟩,
        funext₂ fun _ _ => propext ⟨And.left, False.elim⟩⟩
    refine .more (Moves.fits_same _) now (fun _ => .inl) ⟨inside, inside, fun v p h => h.2 ▸ Iff.rfl,
      ?_, fun v some => Nat.lt_of_lt_of_le (low_e v some) inside,
      fun v some => Nat.lt_of_lt_of_le (low_e v some) inside, fun _ _ => False.elim,
      fun _ _ => False.elim⟩ (same ▸ next)
    rintro v _ ⟨lt, rfl⟩ at_v
    cases old : e.back v with
    | none => exact .none
    | some content =>
      cases content with
      | none => exact .some .none
      | some r =>
        -- What comes back is what the older reader finds.
        have lt' := low_e v (by rw [old]; nofun)
        have within := closed.store v r (covers.newer 0 e rfl v (only v lt at_v) lt') lt'
          (show (e.back v).getD (c.store v) = some r by rw [old]; rfl)
        have sends := within.sends_move (place := id) (bare := bare) (m := (Moves.same c.next).on
          fun u => found u ∨ (found u ∨ reached 1 u) ∧ u < max e.own bar) fun u h =>
            ⟨⟨Nat.lt_of_lt_of_le (below u h) inside, rfl⟩, .inr ⟨.inr h, below u h⟩⟩
        rw [Ref.move_id] at sends
        exact .some (.some sends)

end Readers

/-! ## Runs with collections -/

/-- **A collection of a machine with layers.** The variables of `stays` stay, each at its place, and
`reached` has those that the computation can get at. -/
structure Layered.Collected (l l' : Layered F) (stays reached : ℕ → Prop) (place : ℕ → ℕ) :
    Prop where
  order : ∀ v w, stays v → stays w → v < w → place v < place w
  room : ∀ v, stays v → v < l.next → place v < l'.next
  readers : CollectedLayers stays place l.bar l'.bar reached l.toView l'.toView l.layers l'.layers
  rule : l'.rule = l.rule
  tidy : l'.tidy = l.tidy

/-- What the reader number `j` of a machine finds. -/
abbrev Layered.reader (l : Layered F) (j : ℕ) : View F := l.toView.reader l.bar l.layers j

/-- The reader number `j` of the machine can get at `v`. -/
abbrev Layered.InReach (l : Layered F) (j v : ℕ) : Prop := Gets l.bar l.toView l.layers j v

/-- **All that a reader can get at is allocated**: it lies below the frontier that the reader finds. -/
def Layered.Allocated (l : Layered F) : Prop :=
  ∀ j v, l.InReach j v → v < (l.reader j).next

/-- So is what the computation reads. -/
theorem Layered.Allocated.reads {l : Layered F} (allocated : l.Allocated) {v : ℕ}
    (read : Reads l.state (.var v)) : v < l.next := by
  have lt := allocated 0 v (.reads (Nat.zero_le _) (by rwa [View.reader_zero]))
  rwa [Layered.reader, View.reader_zero] at lt

/-- **Two machines that differ in the numbers of their variables alone**, for each reader and all
that it can get at. They have tidy cuts and the same rule. -/
structure Layered.Renumbered (l₀ l : Layered F) : Prop where
  carried : ∃ (m : Moves F) (found : ℕ → Prop), m.Plain (fun _ _ => False) ∧
    Carried (fun _ _ => False) l₀.bar l.bar m found l₀.toView l.toView l₀.layers l.layers
  tidy : l₀.tidy = true ∧ l.tidy = true
  rule : l₀.rule = l.rule

/-- **A run in which a collector comes at any time** between two operations: with the program `ops`
still to run, `l` gives the outputs `out` and comes to `n` with `rest` still to run. The machine may
forget registers that the rest of the program never mentions. The frontier may also go up, and at or
above it anything may stand. -/
inductive Layered.Run :
    Layered F → List (Op F) → List (Out F) → Layered F → List (Op F) → Prop
  | done {l : Layered F} {rest : List (Op F)} : Run l rest [] l rest
  | step {l n : Layered F} {op : Op F} {ops rest : List (Op F)} {out : List (Out F)} :
      Run (l.step op) ops out n rest → Run l (op :: ops) (l.out op :: out) n rest
  | forget {l l' n : Layered F} {gone : Gone} {ops rest : List (Op F)} {out : List (Out F)} :
      Spares gone ops → l.Forgotten gone l' → Run l' ops out n rest → Run l ops out n rest
  | collect {l l' n : Layered F} {stays reached : ℕ → Prop} {place : ℕ → ℕ}
      {ops rest : List (Op F)} {out : List (Out F)} : l.Collected l' stays reached place →
      Run l' ops out n rest → Run l ops out n rest
  | skip {l n : Layered F} {next : ℕ} {σ : ℕ → Option (Ref F)} {ops rest : List (Op F)}
      {out : List (Out F)} : l.next ≤ next → (∀ v < l.next, σ v = l.store v) →
      Run {l with next := next, store := σ} ops out n rest → Run l ops out n rest

section Run

variable {l₀ l l' : Layered F}

theorem Layered.Renumbered.empty (rule : Rule F) :
    Layered.Renumbered ({rule := rule} : Layered F) {rule := rule} :=
  ⟨⟨_, _, ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id⟩, (Sim.empty (fun _ _ => False)
    .all).alike.carried (Nat.le_refl 0) (Nat.le_refl 0)⟩, ⟨rfl, rfl⟩, rfl⟩

/-- **They give the same outputs**, if following variables ends in the first one, and they differ in
the numbers alone afterwards. -/
theorem Layered.Renumbered.outs_eq (like : l₀.Renumbered l) {ops : List (Op F)}
    (ends : l₀.Follows ops) :
    l₀.outs ops = l.outs ops ∧ (l₀.after ops).Renumbered (l.after ops) := by
  obtain ⟨⟨m, found, plain, carried⟩, tidy, rule⟩ := like
  obtain ⟨outs, _, m', found', plain', _, last⟩ := carried.outs_eq (tidy.1.trans tidy.2.symm)
    (.inl tidy.1) (List.forall₂_same.2 fun op _ => .same op) (.inl ends)
    (.inl fun _ _ => False.elim) (.inr ⟨rule, .inr plain⟩)
  have same : ∀ (l : Layered F) (ops : List (Op F)),
      (l.after ops).rule = l.rule ∧ (l.after ops).tidy = l.tidy := by
    intro l ops
    induction ops generalizing l with
    | nil => exact ⟨rfl, rfl⟩
    | cons op rest ih =>
      exact ⟨(ih (l.step op)).1.trans (l.step_same op).1, (ih (l.step op)).2.trans (l.step_same op).2⟩
  exact ⟨outs, ⟨m', found', plain' plain, last⟩,
    ⟨(same l₀ ops).2.trans tidy.1, (same l ops).2.trans tidy.2⟩,
    (same l₀ ops).1.trans (rule.trans (same l ops).1.symm)⟩

/-- And following variables ends in the second one as well. -/
theorem Layered.Renumbered.follows (like : l₀.Renumbered l) {ops : List (Op F)}
    (ends : l₀.Follows ops) : l.Follows ops :=
  let ⟨⟨_, _, plain, carried⟩, tidy, rule⟩ := like
  (carried.outs_eq (tidy.1.trans tidy.2.symm) (.inl tidy.1)
    (List.forall₂_same.2 fun op _ => .same op) (.inl ends) (.inl fun _ _ => False.elim)
    (.inr ⟨rule, .inr plain⟩)).2.1.2

theorem Layered.Renumbered.step (like : l₀.Renumbered l) (ends : Ends l₀.state) (op : Op F) :
    l₀.out op = l.out op ∧ (l₀.step op).Renumbered (l.step op) :=
  have run := like.outs_eq (ops := [op]) ⟨ends, trivial⟩
  ⟨(List.cons.inj run.1).1, run.2⟩

theorem Layered.Renumbered.collect (like : l₀.Renumbered l) {stays reached : ℕ → Prop}
    {place : ℕ → ℕ} (collected : l.Collected l' stays reached place) : l₀.Renumbered l' :=
  let ⟨⟨_, _, plain, carried⟩, tidy, rule⟩ := like
  ⟨⟨_, _, plain.andThen _ _,
      carried.collect plain collected.order collected.room collected.readers⟩,
    ⟨tidy.1, collected.tidy.trans tidy.2⟩, rule.trans collected.rule.symm⟩

/-- Both may forget. -/
theorem Layered.Renumbered.forget (like : l₀.Renumbered l) {gone : Gone}
    (forgotten : l.Forgotten gone l') :
    ∃ l₀' : Layered F, l₀.Forgotten gone l₀' ∧ l₀'.Renumbered l' := by
  obtain ⟨⟨m, found, plain, carried⟩, tidy, rule⟩ := like
  cases forgotten with | intro regs layers =>
  obtain ⟨_, _, regs₀, layers₀, next⟩ := carried.forget regs layers
  exact ⟨_, .intro regs₀ layers₀, ⟨m, found, plain, next⟩, tidy, rule⟩

theorem Layered.Renumbered.skip (like : l₀.Renumbered l) {next : ℕ} {σ : ℕ → Option (Ref F)}
    (le : l.next ≤ next) (same : ∀ v < l.next, σ v = l.store v) :
    l₀.Renumbered {l with next := next, store := σ} :=
  let ⟨⟨m, found, plain, carried⟩, tidy, rule⟩ := like
  ⟨⟨m, found, plain, carried.skip le same⟩, tidy, rule⟩

/-- And both may end their program: they read less then. -/
theorem Layered.Renumbered.ended (like : l₀.Renumbered l) : l₀.ended.Renumbered l.ended :=
  let ⟨⟨m, found, plain, carried⟩, tidy, rule⟩ := like
  ⟨⟨m, found, plain, .last carried.fits {carried.alike with regs := .nil} carried.bars.1
    carried.bars.2⟩, tidy, rule⟩

/-- In such a machine all that a reader can get at is allocated. -/
theorem Layered.Renumbered.allocated (like : l₀.Renumbered l) : l.Allocated := fun j v got =>
  let ⟨⟨_, _, plain, carried⟩, _, _⟩ := like
  let ⟨_, _, covers, allocated⟩ := carried.covers plain
  allocated j v (covers.gets allocated got)

/-- **And where this is so, the machine is one that differs in nothing from itself.** The numbers have
to be in order, and each alternative gives back only what lies below its bound. -/
theorem Layered.Allocated.renumbered (allocated : l.Allocated) (tidy : l.tidy = true)
    (bar : l.bar ≤ l.next)
    (sorted : (l.next :: l.layers.map fun e => max e.own l.bar).Pairwise fun a b => b ≤ a)
    (low : ∀ e ∈ l.layers, ∀ v, e.back v ≠ none → v < max e.own l.bar) : l.Renumbered l :=
  ⟨⟨_, _, plain_moved _, (Gets.covers l.bar l.toView l.layers).carried allocated (fun _ => id)
    (fun _ _ => id) bar sorted low⟩, ⟨tidy, tidy⟩, rfl⟩

/-- **What a run comes to, next to the machine that is never collected.** The operations that are done
gave the outputs of this machine. The two machines differ then in the numbers alone, and in registers
that are never mentioned again. This holds whatever the program stores for good, if following
variables ends. -/
theorem Layered.Run.renumbered {n : Layered F} {ops rest : List (Op F)} {out : List (Out F)}
    (run : l.Run ops out n rest) (like : l₀.Renumbered l) (ends : l₀.Follows ops) :
    ∃ first, ops = first ++ rest ∧ out = l₀.outs first ∧ ∃ gone l₁, Spares gone rest ∧
      (l₀.after first).Forgotten gone l₁ ∧ l₁.Renumbered n ∧ l₁.Follows rest := by
  induction run generalizing l₀ with
  | done =>
    obtain ⟨gone, spares, same⟩ := l₀.forgotten_nothing
    exact ⟨[], rfl, rfl, gone, l₀, spares _, same, like, ends⟩
  | @step l n op ops rest out _ ih =>
    obtain ⟨here, next⟩ := like.step ends.1 op
    obtain ⟨first, rfl, rfl, last⟩ := ih next ends.2
    exact ⟨op :: first, rfl, congrArg (· :: _) here.symm, last⟩
  | forget spares forgotten _ ih =>
    obtain ⟨l₀', forgotten₀, like'⟩ := like.forget forgotten
    obtain ⟨first, rfl, rfl, _, l₁, spares', forgotten', last⟩ :=
      ih like' (forgotten₀.follows spares ends)
    obtain ⟨before, spares⟩ := spares_append.1 spares
    obtain ⟨outs, before⟩ := forgotten₀.after before
    obtain ⟨both, len⟩ := before.trans forgotten'
    exact ⟨first, rfl, outs, _, l₁, spares.or spares' len, both, last⟩
  | collect collected _ ih => exact ih (like.collect collected) ends
  | skip le same _ ih => exact ih (like.skip le same) ends

/-- **However often a run is collected, it gives the outputs of the program.** What it has given
already, followed by what it gives for the rest, are the outputs of the machine that is never
collected. -/
theorem Layered.Run.outs_eq {n : Layered F} {ops rest : List (Op F)} {out : List (Out F)}
    (run : l.Run ops out n rest) (like : l₀.Renumbered l) (ends : l₀.Follows ops) :
    out ++ n.outs rest = l₀.outs ops := by
  obtain ⟨first, rfl, rfl, _, _, spares, forgotten, last, follows⟩ := run.renumbered like ends
  rw [l₀.outs_append, ← (last.outs_eq follows).1, forgotten.outs_eq spares]

end Run

end Mettapedia.Machines.AssignableArguments
