module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Set.Basic

/-!
# Nested worlds: a store of worlds within worlds

The state of the step for nested soups. A world holds the atoms on its boundary, the atoms inside it and the worlds
inside it, and the root of a state is a world. A rule instance fires at one world. There it takes boundary atoms,
atoms and whole worlds; it reads boundary atoms and atoms; and it makes boundary atoms, atoms and worlds. A world it
takes goes with everything inside it, and the instance names those contents. So moving a world into another, out of
its parent, dissolving it into its parent, copying it or dropping it are rules that make worlds and atoms from
contents they took. Fresh names come from one ledger for the whole tree.

* **The membrane law** (`Fires.inside`, `Fires.within`): what fires in a world fires in it wherever the world sits.
* **Locality** (`fires_iff_position`): a firing changes one world, at one position, and nothing outside it. A rule's
  atoms are taken and read in one world (`Fires.atoms_in_one_world`): atoms in two worlds never fire together
  (`crossing_never_fires`), though on a flat store a rule that does not mention places fires across them
  (`flat_crossing_fires`).
* **The ledger** (`Fires.unissued`, `Fires.distinct`, `Fires.reissue`): a firing issues names not issued before, and
  fires at any ledger apart from them.
* **Firings in different worlds commute** (`commute_inside`), and so do a firing at a world and one inside a world it
  does not take (`commute_here_inside`).
* **With no worlds it is multiset rewriting** with the ledger (`fires_flat_iff`).
* **Copying a world** of `k` atoms is one firing (`divide_fires`), while a rule set making at most `c` atoms a firing
  needs at least `k / c` firings to make `k` atoms (`Runs.count_le`, `copies_need_firings`).
* **A world is taken whole**: discarding it is one firing and leaves nothing of it (`discard_fires`, `discard_whole`).
  Flat rewriting is monotone (`Fires.flat_frame`, `Runs.flat_frame`), so no flat firing discards exactly the atoms at
  a place (`flat_never_discards`), and no flat run announces that a place is empty (`flat_never_announces_empty`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested

universe u v

/-- **A world**: the atoms on its boundary, the atoms inside it, and the worlds inside it. The root of a state is a
world. -/
inductive World (T : Type u) where
  | mk (boundary : List T) (atoms : List T) (worlds : List (World T))

namespace World

variable {T : Type u}

/-- The atoms on the boundary of a world. -/
def boundary : World T → List T
  | mk boundary _ _ => boundary

/-- The atoms inside a world. -/
def atoms : World T → List T
  | mk _ atoms _ => atoms

/-- The worlds inside a world. -/
def worlds : World T → List (World T)
  | mk _ _ worlds => worlds

@[simp] theorem boundary_mk (boundary atoms : List T) (worlds : List (World T)) :
    (mk boundary atoms worlds).boundary = boundary := rfl

@[simp] theorem atoms_mk (boundary atoms : List T) (worlds : List (World T)) :
    (mk boundary atoms worlds).atoms = atoms := rfl

@[simp] theorem worlds_mk (boundary atoms : List T) (worlds : List (World T)) :
    (mk boundary atoms worlds).worlds = worlds := rfl

/-- **The same world up to order**: the same atoms on the boundary and inside, and the same worlds up to order, at
every depth. -/
inductive Equiv : World T → World T → Prop where
  | mk {boundary boundary' atoms atoms' : List T} {worlds middle worlds' : List (World T)} :
      boundary.Perm boundary' → atoms.Perm atoms' → worlds.Perm middle → List.Forall₂ Equiv middle worlds' →
        Equiv (mk boundary atoms worlds) (mk boundary' atoms' worlds')

theorem Equiv.refl : ∀ world : World T, Equiv world world
  | World.mk boundary atoms worlds => .mk (.refl boundary) (.refl atoms) (.refl worlds) (reflList worlds)
where
  /-- Every list of worlds is related to itself, world by world. -/
  reflList : ∀ worlds : List (World T), List.Forall₂ Equiv worlds worlds
    | [] => .nil
    | world :: worlds => .cons (Equiv.refl world) (reflList worlds)

/-- Worlds with the same lists, the worlds in another order, are the same world up to order. -/
theorem Equiv.of_perm (boundary atoms : List T) {worlds worlds' : List (World T)} (perm : worlds.Perm worlds') :
    Equiv (World.mk boundary atoms worlds) (World.mk boundary atoms worlds') :=
  .mk (.refl boundary) (.refl atoms) perm (Equiv.refl.reflList worlds')

/-- **The atoms of a world**, on boundaries and inside, at every depth. -/
def count : World T → Nat
  | mk boundary atoms worlds => boundary.length + atoms.length + countList worlds
where
  /-- The atoms of a list of worlds. -/
  countList : List (World T) → Nat
    | [] => 0
    | world :: worlds => count world + countList worlds

theorem countList_append : ∀ first second : List (World T),
    count.countList (first ++ second) = count.countList first + count.countList second
  | [], _ => by simp [count.countList]
  | world :: first, second => by
      rw [List.cons_append, count.countList, count.countList, countList_append first second, Nat.add_assoc]

theorem countList_perm {worlds worlds' : List (World T)} (perm : worlds.Perm worlds') :
    count.countList worlds = count.countList worlds' := by
  induction perm with
  | nil => rfl
  | cons _ _ recurse => rw [count.countList, count.countList, recurse]
  | swap first second rest =>
      simp only [count.countList]
      omega
  | trans _ _ first second => exact first.trans second

end World

open World (count)

/-- **A rule instance at a world**: the boundary atoms, atoms and worlds it takes; the boundary atoms and atoms it
reads; the boundary atoms, atoms and worlds it makes. A taken world goes with everything inside it; the instance names
those contents, so the worlds and atoms it makes can be made of them. -/
structure Rule (T : Type u) where
  takeBoundary : List T := []
  readBoundary : List T := []
  makeBoundary : List T := []
  take : List T := []
  read : List T := []
  make : List T := []
  takeWorlds : List (World T) := []
  makeWorlds : List (World T) := []

/-- **The atoms a rule instance makes**, on the boundary, inside, and in the worlds it makes. -/
def Rule.madeCount {T : Type u} (rule : Rule T) : Nat :=
  rule.makeBoundary.length + rule.make.length + count.countList rule.makeWorlds

variable {T : Type u} {N : Type v}

/-- **The ledger after issuing**: the names issued before, and the fresh ones. -/
def issue (issued : Set N) (fresh : List N) : Set N := issued ∪ {name | name ∈ fresh}

/-- **Issuing nothing** leaves the ledger as it was. -/
theorem issue_nil (issued : Set N) : issue issued [] = issued := by
  simp [issue]

/-- **A firing at a world**: a rule instance admitted with the names it issues, none of them issued before. Its taken
and read boundary atoms are on the boundary, its taken and read atoms inside, and its taken worlds among the worlds,
each up to order; they are replaced by what it makes, beside the same rest. -/
inductive Fire (Rules : Rule T → List N → Prop) (issued : Set N) : World T → World T → List N → Prop
  | mk {rule : Rule T} {fresh : List N} {boundary atoms : List T} {worlds : List (World T)}
      {boundaryRest atomsRest : List T} {taken worldsRest : List (World T)}
      (admitted : Rules rule fresh) (distinct : fresh.Nodup) (unissued : ∀ name ∈ fresh, name ∉ issued)
      (onBoundary : boundary.Perm (rule.takeBoundary ++ rule.readBoundary ++ boundaryRest))
      (inside : atoms.Perm (rule.take ++ rule.read ++ atomsRest))
      (among : worlds.Perm (taken ++ worldsRest))
      (matched : List.Forall₂ World.Equiv taken rule.takeWorlds) :
      Fire Rules issued (.mk boundary atoms worlds)
        (.mk (rule.makeBoundary ++ rule.readBoundary ++ boundaryRest) (rule.make ++ rule.read ++ atomsRest)
          (rule.makeWorlds ++ worldsRest)) fresh

/-- **A firing in a world**: at the world, or inside one of its worlds. The second case is the membrane law. -/
inductive Fires (Rules : Rule T → List N → Prop) (issued : Set N) : World T → World T → List N → Prop
  | here {world world' : World T} {fresh : List N} (fire : Fire Rules issued world world' fresh) :
      Fires Rules issued world world' fresh
  | inside {inner inner' : World T} {fresh : List N} {boundary atoms : List T}
      {worlds worldsRest : List (World T)}
      (fires : Fires Rules issued inner inner' fresh) (among : worlds.Perm (inner :: worldsRest)) :
      Fires Rules issued (.mk boundary atoms worlds) (.mk boundary atoms (inner' :: worldsRest)) fresh

/-- **The step**: a state is a root world and the names issued so far. -/
def Step (Rules : Rule T → List N → Prop) (state state' : World T × Set N) : Prop :=
  ∃ fresh, Fires Rules state.2 state.1 state'.1 fresh ∧ state'.2 = issue state.2 fresh

variable {Rules : Rule T → List N → Prop}

/-! ## Positions and the membrane law -/

/-- **A position in a world**: a path into its worlds, with what each world along it holds beside the next. -/
inductive Context (T : Type u) where
  | hole
  | inside (boundary atoms : List T) (worldsRest : List (World T)) (context : Context T)

namespace Context

/-- The world with another world at the position. -/
def fill : Context T → World T → World T
  | hole, world => world
  | inside boundary atoms worldsRest context, world => .mk boundary atoms (context.fill world :: worldsRest)

/-- **A world sits at the position**, up to the order of the worlds along the path. -/
inductive Holds : Context T → World T → World T → Prop
  | hole (world : World T) : Holds hole world world
  | inside {context : Context T} {world inner : World T} {boundary atoms : List T}
      {worlds worldsRest : List (World T)}
      (holds : Holds context world inner) (among : worlds.Perm (inner :: worldsRest)) :
      Holds (inside boundary atoms worldsRest context) world (.mk boundary atoms worlds)

theorem holds_fill : ∀ (context : Context T) (world : World T), Holds context world (context.fill world)
  | hole, world => .hole world
  | inside _ _ _ context, world => .inside (holds_fill context world) (.refl _)

end Context

/-- **The membrane law**: what fires in a world fires in it at every position. -/
theorem Fires.within {issued : Set N} {world world' : World T} {fresh : List N}
    (fires : Fires Rules issued world world' fresh) : ∀ context : Context T,
      Fires Rules issued (context.fill world) (context.fill world') fresh
  | .hole => fires
  | .inside _ _ _ context => .inside (fires.within context) (.refl _)

/-- **Locality**: a firing is a firing at one world, at one position; outside that world nothing changes. -/
theorem fires_iff_position {issued : Set N} {world world' : World T} {fresh : List N} :
    Fires Rules issued world world' fresh ↔
      ∃ (context : Context T) (inner inner' : World T),
        context.Holds inner world ∧ world' = context.fill inner' ∧ Fire Rules issued inner inner' fresh := by
  constructor
  · intro fires
    induction fires with
    | here fire => exact ⟨.hole, _, _, .hole _, rfl, fire⟩
    | @inside inner inner' _ boundary atoms _ worldsRest _ among recurse =>
        obtain ⟨context, deep, deep', holds, filled, fire⟩ := recurse
        exact ⟨.inside boundary atoms worldsRest context, deep, deep', .inside holds among,
          by rw [Context.fill, ← filled], fire⟩
  · rintro ⟨context, inner, inner', holds, rfl, fire⟩
    induction holds with
    | hole => exact .here fire
    | inside _ among recurse => exact .inside (recurse fire) among

/-- **A rule's atoms are in one world**: the atoms a firing takes and reads are inside one world of the state. -/
theorem Fires.atoms_in_one_world {issued : Set N} {world world' : World T} {fresh : List N}
    (fires : Fires Rules issued world world' fresh) :
    ∃ (context : Context T) (inner : World T) (rule : Rule T) (rest : List T),
      context.Holds inner world ∧ Rules rule fresh ∧ inner.atoms.Perm (rule.take ++ rule.read ++ rest) := by
  obtain ⟨context, inner, _, holds, _, fire⟩ := fires_iff_position.mp fires
  cases fire with
  | mk admitted _ _ _ inside _ _ => exact ⟨context, _, _, _, holds, admitted, inside⟩

/-! ## The ledger -/

theorem Fire.unissued {issued : Set N} {world world' : World T} {fresh : List N}
    (fire : Fire Rules issued world world' fresh) : ∀ name ∈ fresh, name ∉ issued := by
  cases fire with
  | mk _ _ unissued _ _ _ _ => exact unissued

theorem Fire.distinct {issued : Set N} {world world' : World T} {fresh : List N}
    (fire : Fire Rules issued world world' fresh) : fresh.Nodup := by
  cases fire with
  | mk _ distinct _ _ _ _ _ => exact distinct

/-- A firing at a world fires at any ledger that has not issued its names. -/
theorem Fire.reissue {issued : Set N} {world world' : World T} {fresh : List N}
    (fire : Fire Rules issued world world' fresh) {other : Set N} (apart : ∀ name ∈ fresh, name ∉ other) :
    Fire Rules other world world' fresh := by
  cases fire with
  | mk admitted distinct _ onBoundary inside among matched =>
      exact .mk admitted distinct apart onBoundary inside among matched

/-- **A firing issues names not issued before.** -/
theorem Fires.unissued {issued : Set N} {world world' : World T} {fresh : List N}
    (fires : Fires Rules issued world world' fresh) : ∀ name ∈ fresh, name ∉ issued := by
  induction fires with
  | here fire => exact fire.unissued
  | inside _ _ recurse => exact recurse

/-- **A firing issues each name once.** -/
theorem Fires.distinct {issued : Set N} {world world' : World T} {fresh : List N}
    (fires : Fires Rules issued world world' fresh) : fresh.Nodup := by
  induction fires with
  | here fire => exact fire.distinct
  | inside _ _ recurse => exact recurse

/-- **A firing fires at any ledger that has not issued its names.** -/
theorem Fires.reissue {issued : Set N} {world world' : World T} {fresh : List N}
    (fires : Fires Rules issued world world' fresh) {other : Set N} (apart : ∀ name ∈ fresh, name ∉ other) :
    Fires Rules other world world' fresh := by
  induction fires with
  | here fire => exact .here (fire.reissue apart)
  | inside _ among recurse => exact .inside (recurse apart) among

theorem not_mem_issue {issued : Set N} {fresh : List N} {name : N} (old : name ∉ issued) (new : name ∉ fresh) :
    name ∉ issue issued fresh := by
  rintro (inOld | inNew)
  · exact old inOld
  · exact new inNew

theorem issue_comm (issued : Set N) (first second : List N) :
    issue (issue issued first) second = issue (issue issued second) first :=
  Set.union_right_comm _ _ _

/-! ## Firings in different worlds commute -/

/-- **Firings in two worlds of a world commute**: in either order they reach the same world up to order, having
issued the same names. -/
theorem commute_inside {issued : Set N} {boundary atoms : List T} {worlds rest : List (World T)}
    {first second first' second' : World T} {firstFresh secondFresh : List N}
    (among : worlds.Perm (first :: second :: rest))
    (firstFires : Fires Rules issued first first' firstFresh)
    (secondFires : Fires Rules issued second second' secondFresh)
    (apart : ∀ name ∈ secondFresh, name ∉ firstFresh) :
    Fires Rules issued (.mk boundary atoms worlds) (.mk boundary atoms (first' :: second :: rest)) firstFresh ∧
      Fires Rules (issue issued firstFresh) (.mk boundary atoms (first' :: second :: rest))
        (.mk boundary atoms (second' :: first' :: rest)) secondFresh ∧
      Fires Rules issued (.mk boundary atoms worlds) (.mk boundary atoms (second' :: first :: rest)) secondFresh ∧
      Fires Rules (issue issued secondFresh) (.mk boundary atoms (second' :: first :: rest))
        (.mk boundary atoms (first' :: second' :: rest)) firstFresh ∧
      World.Equiv (.mk boundary atoms (second' :: first' :: rest)) (.mk boundary atoms (first' :: second' :: rest)) :=
  ⟨.inside firstFires among,
    .inside (secondFires.reissue fun name fresh =>
        not_mem_issue (secondFires.unissued name fresh) (apart name fresh)) (List.Perm.swap second first' rest),
    .inside secondFires (among.trans (List.Perm.swap second first rest)),
    .inside (firstFires.reissue fun name fresh =>
        not_mem_issue (firstFires.unissued name fresh) fun inSecond => apart name inSecond fresh)
      (List.Perm.swap first second' rest),
    World.Equiv.of_perm boundary atoms (List.Perm.swap first' second' rest)⟩

/-- **A firing at a world commutes with one inside a world it does not take**: in either order they reach the same
world up to order, having issued the same names. -/
theorem commute_here_inside {issued : Set N} {rule : Rule T} {hereFresh innerFresh : List N}
    {boundary atoms boundaryRest atomsRest : List T} {worlds taken others : List (World T)} {inner inner' : World T}
    (admitted : Rules rule hereFresh) (distinct : hereFresh.Nodup) (unissued : ∀ name ∈ hereFresh, name ∉ issued)
    (onBoundary : boundary.Perm (rule.takeBoundary ++ rule.readBoundary ++ boundaryRest))
    (inside : atoms.Perm (rule.take ++ rule.read ++ atomsRest))
    (among : worlds.Perm (taken ++ inner :: others))
    (matched : List.Forall₂ World.Equiv taken rule.takeWorlds)
    (innerFires : Fires Rules issued inner inner' innerFresh)
    (apart : ∀ name ∈ innerFresh, name ∉ hereFresh) :
    let boundary' := rule.makeBoundary ++ rule.readBoundary ++ boundaryRest
    let atoms' := rule.make ++ rule.read ++ atomsRest
    Fires Rules issued (.mk boundary atoms worlds) (.mk boundary' atoms' (rule.makeWorlds ++ inner :: others))
        hereFresh ∧
      Fires Rules (issue issued hereFresh) (.mk boundary' atoms' (rule.makeWorlds ++ inner :: others))
        (.mk boundary' atoms' (inner' :: (rule.makeWorlds ++ others))) innerFresh ∧
      Fires Rules issued (.mk boundary atoms worlds) (.mk boundary atoms (inner' :: (taken ++ others))) innerFresh ∧
      Fires Rules (issue issued innerFresh) (.mk boundary atoms (inner' :: (taken ++ others)))
        (.mk boundary' atoms' (rule.makeWorlds ++ inner' :: others)) hereFresh ∧
      World.Equiv (.mk boundary' atoms' (inner' :: (rule.makeWorlds ++ others)))
        (.mk boundary' atoms' (rule.makeWorlds ++ inner' :: others)) :=
  ⟨.here (.mk admitted distinct unissued onBoundary inside among matched),
    .inside (innerFires.reissue fun name fresh =>
        not_mem_issue (innerFires.unissued name fresh) (apart name fresh)) List.perm_middle,
    .inside innerFires (among.trans List.perm_middle),
    .here (.mk admitted distinct
      (fun name fresh => not_mem_issue (unissued name fresh) fun inInner => apart name inInner fresh)
      onBoundary inside (List.perm_middle.symm) matched),
    World.Equiv.of_perm _ _ List.perm_middle.symm⟩

/-! ## With no worlds it is multiset rewriting -/

/-- **A flat rule instance**: it takes, reads and makes atoms only. -/
def Rule.Flat (rule : Rule T) : Prop :=
  rule.takeBoundary = [] ∧ rule.readBoundary = [] ∧ rule.makeBoundary = [] ∧ rule.takeWorlds = [] ∧
    rule.makeWorlds = []

/-- **With no worlds, a firing is a rewrite of a multiset of atoms** with the ledger: its atoms are taken and read
beside a rest, replaced by those it makes beside the same rest. -/
theorem fires_flat_iff (flat : ∀ rule fresh, Rules rule fresh → rule.Flat) {issued : Set N} {atoms : List T}
    {world' : World T} {fresh : List N} :
    Fires Rules issued (.mk [] atoms []) world' fresh ↔
      ∃ (rule : Rule T) (rest : List T), Rules rule fresh ∧ fresh.Nodup ∧ (∀ name ∈ fresh, name ∉ issued) ∧
        atoms.Perm (rule.take ++ rule.read ++ rest) ∧ world' = .mk [] (rule.make ++ rule.read ++ rest) [] := by
  constructor
  · intro fires
    cases fires with
    | here fire =>
        cases fire with
        | @mk rule _ _ _ _ boundaryRest atomsRest taken worldsRest admitted distinct unissued onBoundary inside among
            _ =>
            obtain ⟨takeB, readB, makeB, takeW, makeW⟩ := flat rule _ admitted
            rw [takeB, readB] at onBoundary
            have noRest : boundaryRest = [] := List.Perm.nil_eq onBoundary |>.symm
            have noWorlds : taken ++ worldsRest = [] := List.Perm.nil_eq among |>.symm
            obtain ⟨-, noOthers⟩ := List.append_eq_nil_iff.mp noWorlds
            refine ⟨rule, atomsRest, admitted, distinct, unissued, inside, ?_⟩
            rw [makeB, readB, makeW, noRest, noOthers]
            rfl
    | inside _ among => exact absurd (List.Perm.nil_eq among) (List.cons_ne_nil _ _).symm
  · rintro ⟨rule, rest, admitted, distinct, unissued, inside, rfl⟩
    obtain ⟨takeB, readB, makeB, takeW, makeW⟩ := flat rule fresh admitted
    have fire := Fire.mk (Rules := Rules) (issued := issued) (boundary := []) (boundaryRest := [])
      (taken := []) (worldsRest := []) admitted distinct unissued (by rw [takeB, readB]; rfl) inside (.refl [])
      (by rw [takeW]; exact .nil)
    rw [makeB, readB, makeW] at fire
    exact .here fire

/-! ## Separating examples -/

section Examples

/-- A rule set taking `true` and `false` together and making nothing. -/
def pairRules (rule : Rule Bool) (fresh : List Nat) : Prop := rule = { take := [true, false] } ∧ fresh = []

/-- **Atoms in one world fire together.** -/
theorem together_fires (issued : Set Nat) :
    Fires pairRules issued (.mk [] [] [.mk [] [true, false] []]) (.mk [] [] [.mk [] [] []]) [] := by
  refine .inside (worldsRest := []) (.here ?_) (.refl _)
  exact Fire.mk (rule := { take := [true, false] }) (boundaryRest := []) (atomsRest := []) (taken := [])
    (worldsRest := []) ⟨rfl, rfl⟩ List.nodup_nil (fun _ none => absurd none List.not_mem_nil) (.refl [])
    (.refl _) (.refl []) .nil

/-- No firing of `pairRules` from a world holding at most one atom and no worlds. -/
theorem lone_never_fires {issued : Set Nat} {atoms : List Bool} (lone : atoms.length ≤ 1) {world' : World Bool}
    {fresh : List Nat} : ¬ Fires pairRules issued (.mk [] atoms []) world' fresh := by
  intro fires
  cases fires with
  | here fire =>
      cases fire with
      | mk admitted _ _ _ inside _ _ =>
          obtain ⟨rfl, -⟩ := admitted
          have := inside.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega
  | inside _ among => exact absurd (List.Perm.nil_eq among) (List.cons_ne_nil _ _).symm

/-- **Atoms in two worlds never fire together**: a rule takes and reads in one world. -/
theorem crossing_never_fires {issued : Set Nat} {world' : World Bool} {fresh : List Nat} :
    ¬ Fires pairRules issued (.mk [] [] [.mk [] [true] [], .mk [] [false] []]) world' fresh := by
  intro fires
  cases fires with
  | here fire =>
      cases fire with
      | mk admitted _ _ _ inside _ _ =>
          obtain ⟨rfl, -⟩ := admitted
          have := inside.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega
  | @inside inner _ _ _ _ _ _ innerFires among =>
      have member : inner ∈ [World.mk [] [true] [], World.mk [] [false] []] := among.symm.subset List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact lone_never_fires (by decide) innerFires
      · exact lone_never_fires (by decide) innerFires

/-- A rule set over located atoms that does not mention places: it takes `true` and `false` at any two places. -/
def placeFreeRules (rule : Rule (Bool × Nat)) (fresh : List Nat) : Prop :=
  ∃ first second : Nat, rule = { take := [(true, first), (false, second)] } ∧ fresh = []

/-- **On a flat store, a rule that does not mention places fires across them**: locality there is a property of each
rule, not of the step. -/
theorem flat_crossing_fires (issued : Set Nat) :
    Fires placeFreeRules issued (.mk [] [(true, 1), (false, 2)] []) (.mk [] [] []) [] :=
  .here (Fire.mk (rule := { take := [(true, 1), (false, 2)] }) (boundaryRest := []) (atomsRest := [])
    (taken := []) (worldsRest := []) ⟨1, 2, rfl, rfl⟩ List.nodup_nil (fun _ none => absurd none List.not_mem_nil)
    (.refl []) (.refl _) (.refl []) .nil)

end Examples

/-! ## Copying a world -/

/-- **A firing makes at most the atoms of its rule**: the atoms after it are at most those before and those its rule
makes. -/
theorem Fire.count_le {issued : Set N} {world world' : World T} {fresh : List N}
    (fire : Fire Rules issued world world' fresh) :
    ∃ rule, Rules rule fresh ∧ count world' ≤ count world + rule.madeCount := by
  cases fire with
  | @mk rule _ boundary atoms worlds boundaryRest atomsRest taken worldsRest admitted _ _ onBoundary inside among
      _ =>
      refine ⟨rule, admitted, ?_⟩
      have boundaryLength := onBoundary.length_eq
      have atomsLength := inside.length_eq
      have worldsCount := World.countList_perm among
      simp only [List.length_append] at boundaryLength atomsLength
      rw [World.countList_append] at worldsCount
      simp only [count, Rule.madeCount, List.length_append, World.countList_append]
      omega

/-- **A firing makes at most `c` atoms** when every admitted rule instance makes at most `c`. -/
theorem Fires.count_le {c : Nat} (bound : ∀ rule fresh, Rules rule fresh → rule.madeCount ≤ c) {issued : Set N}
    {world world' : World T} {fresh : List N} (fires : Fires Rules issued world world' fresh) :
    count world' ≤ count world + c := by
  induction fires with
  | here fire =>
      obtain ⟨rule, admitted, le⟩ := fire.count_le
      exact le.trans (Nat.add_le_add_left (bound rule _ admitted) _)
  | @inside inner inner' _ boundary atoms worlds worldsRest _ among recurse =>
      have worldsCount := World.countList_perm among
      simp only [count, World.count.countList] at worldsCount ⊢
      omega

/-- **Runs of firings**, counted. -/
inductive Runs (Rules : Rule T → List N → Prop) : Nat → World T × Set N → World T × Set N → Prop
  | refl (state : World T × Set N) : Runs Rules 0 state state
  | step {count : Nat} {first second third : World T × Set N} (step : Step Rules first second)
      (rest : Runs Rules count second third) : Runs Rules (count + 1) first third

/-- **A run of `n` firings makes at most `n * c` atoms** when every admitted rule instance makes at most `c`. -/
theorem Runs.count_le {c : Nat} (bound : ∀ rule fresh, Rules rule fresh → rule.madeCount ≤ c) {n : Nat}
    {first last : World T × Set N} (runs : Runs Rules n first last) : count last.1 ≤ count first.1 + n * c := by
  induction runs with
  | refl => simp
  | step step _ recurse =>
      obtain ⟨_, fires, _⟩ := step
      have one := fires.count_le bound
      rw [Nat.succ_mul]
      omega

/-- **Making `k` atoms takes at least `k / c` firings**: a run whose rules make at most `c` atoms a firing, ending with
`k` atoms more than it started with, has at least `k / c` firings. -/
theorem copies_need_firings {c k : Nat} (bound : ∀ rule fresh, Rules rule fresh → rule.madeCount ≤ c) {n : Nat}
    {first last : World T × Set N} (runs : Runs Rules n first last) (grown : count first.1 + k ≤ count last.1) :
    k ≤ n * c := by
  have := runs.count_le bound
  omega

/-- A rule set copying a world beside itself. -/
def divideRules (rule : Rule T) (fresh : List N) : Prop :=
  ∃ world : World T, rule = { takeWorlds := [world], makeWorlds := [world, world] } ∧ fresh = []

/-- **Copying a world is one firing**, whatever the world holds. -/
theorem divide_fires (issued : Set N) (world : World T) :
    Fires (divideRules (N := N)) issued (.mk [] [] [world]) (.mk [] [] [world, world]) [] := by
  have fire := Fire.mk (Rules := divideRules (N := N)) (issued := issued)
    (rule := { takeWorlds := [world], makeWorlds := [world, world] }) (boundaryRest := []) (atomsRest := [])
    (taken := [world]) (worldsRest := []) ⟨world, rfl, rfl⟩ List.nodup_nil
    (fun _ none => absurd none List.not_mem_nil) (.refl []) (.refl []) (by rw [List.append_nil])
    (.cons (World.Equiv.refl world) .nil)
  simpa using Fires.here fire

/-- The world copied has the atoms of two. -/
theorem divide_count (world : World T) :
    count (World.mk [] [] [world, world]) = count (World.mk [] [] [world]) + count world := by
  simp only [count, World.count.countList]
  omega

/-! ## Discarding a world whole

Flat rewriting is monotone, as Petri nets are: what fires beside some atoms fires beside more, and leaves the
others as they are. So no flat firing, and no flat run, can know that a place is empty. Taking a world whole knows
it: a world's contents are a parameter of the instance, and nothing else is inside. Discarding a world whole is a
reset arc, and moving it whole a transfer arc. -/

/-- **A flat firing fires beside more atoms**, leaving them as they are. -/
theorem Fires.flat_frame (flat : ∀ rule fresh, Rules rule fresh → rule.Flat) {issued : Set N}
    {atoms after extra : List T} {fresh : List N}
    (fires : Fires Rules issued (.mk [] atoms []) (.mk [] after []) fresh) :
    Fires Rules issued (.mk [] (atoms ++ extra) []) (.mk [] (after ++ extra) []) fresh := by
  obtain ⟨rule, rest, admitted, distinct, unissued, inside, same⟩ := (fires_flat_iff flat).mp fires
  obtain ⟨-, rfl, -⟩ := World.mk.inj same
  refine (fires_flat_iff flat).mpr ⟨rule, rest ++ extra, admitted, distinct, unissued, ?_, ?_⟩
  · simpa only [List.append_assoc] using inside.append_right extra
  · simp only [List.append_assoc]

/-- **A flat run runs beside more atoms**, leaving them as they are. -/
theorem Runs.flat_frame (flat : ∀ rule fresh, Rules rule fresh → rule.Flat) {n : Nat}
    {first last : World T × Set N} (runs : Runs Rules n first last) :
    ∀ {atoms : List T}, first.1 = .mk [] atoms [] →
      ∃ after : List T, last.1 = .mk [] after [] ∧
        ∀ extra : List T, Runs Rules n (.mk [] (atoms ++ extra) [], first.2) (.mk [] (after ++ extra) [], last.2) := by
  induction runs with
  | refl state =>
      intro atoms start
      exact ⟨atoms, start, fun extra => .refl _⟩
  | @step count first second third step _ recurse =>
      intro atoms start
      obtain ⟨fresh, fires, ledger⟩ := step
      rw [start] at fires
      obtain ⟨rule, rest, admitted, distinct, unissued, inside, middle⟩ := (fires_flat_iff flat).mp fires
      obtain ⟨after, finish, runsBeside⟩ := recurse middle
      refine ⟨after, finish, fun extra => ?_⟩
      rw [middle] at fires
      exact Runs.step (second := (.mk [] (rule.make ++ rule.read ++ rest ++ extra) [], second.2))
        ⟨fresh, fires.flat_frame flat, ledger⟩ (runsBeside extra)

/-- **No flat firing discards a place whole.** If every firing of a flat rule set removes exactly the atoms at a
place, none fires from a state holding one atom there: it would fire beside a second one and leave it. -/
theorem flat_never_discards {L : Type*} [DecidableEq L] (flat : ∀ rule fresh, Rules rule fresh → rule.Flat)
    (place : T → L) (doomed : L)
    (exact : ∀ {issued : Set N} {atoms after : List T} {fresh : List N},
      Fires Rules issued (.mk [] atoms []) (.mk [] after []) fresh →
        after.Perm (atoms.filter fun atom => decide (place atom ≠ doomed)))
    {issued : Set N} {atom : T} (there : place atom = doomed) {after : List T} {fresh : List N} :
    ¬ Fires Rules issued (.mk [] [atom] []) (.mk [] after []) fresh := by
  intro fires
  have gone := exact fires
  simp only [List.filter_cons, there, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
    List.filter_nil, List.perm_nil] at gone
  subst gone
  have twice := exact (fires.flat_frame flat (extra := [atom]))
  simp only [List.nil_append, List.singleton_append, List.filter_cons, there, ne_eq, not_true_eq_false,
    decide_false, Bool.false_eq_true, ite_false, List.filter_nil, List.perm_nil] at twice
  exact List.cons_ne_nil _ _ twice

/-- **No flat run announces that a place is empty.** If a flat rule set makes an atom `done` only when no atom is at
a place, it makes `done` from no state at all: the same run beside an atom at the place makes it too. -/
theorem flat_never_announces_empty {L : Type*} (flat : ∀ rule fresh, Rules rule fresh → rule.Flat)
    (place : T → L) (doomed : L) (done : T)
    (honest : ∀ {n : Nat} {atoms after : List T} {issued issued' : Set N},
      Runs Rules n (.mk [] atoms [], issued) (.mk [] after [], issued') → done ∈ after →
        ∀ atom ∈ after, place atom ≠ doomed)
    {straggler : T} (there : place straggler = doomed) {n : Nat} {atoms after : List T} {issued issued' : Set N}
    (runs : Runs Rules n (.mk [] atoms [], issued) (.mk [] after [], issued')) : done ∉ after := by
  intro announced
  obtain ⟨after', finish, beside⟩ := runs.flat_frame flat rfl
  obtain rfl : after' = after := (World.mk.inj finish).2.1.symm
  have besideStraggler := beside [straggler]
  exact honest besideStraggler (List.mem_append_left _ announced) straggler
    (List.mem_append_right _ (List.mem_singleton_self _)) there

/-- A rule set discarding a world with everything in it. -/
def discardRules (rule : Rule T) (fresh : List N) : Prop :=
  ∃ world : World T, rule = { takeWorlds := [world] } ∧ fresh = []

/-- **Discarding a world is one firing**, whatever the world holds. -/
theorem discard_fires (issued : Set N) (world : World T) :
    Fires (discardRules (N := N)) issued (.mk [] [] [world]) (.mk [] [] []) [] :=
  .here (Fire.mk (rule := { takeWorlds := [world] }) (boundaryRest := []) (atomsRest := []) (taken := [world])
    (worldsRest := []) ⟨world, rfl, rfl⟩ List.nodup_nil (fun _ none => absurd none List.not_mem_nil) (.refl [])
    (.refl []) (by rw [List.append_nil]) (.cons (World.Equiv.refl world) .nil))

/-- No firing of `discardRules` in a world without worlds. -/
theorem discard_needs_world {issued : Set N} {boundary atoms : List T} {world' : World T} {fresh : List N} :
    ¬ Fires (discardRules (N := N)) issued (.mk boundary atoms []) world' fresh := by
  intro fires
  cases fires with
  | here fire =>
      cases fire with
      | mk admitted _ _ _ _ among matched =>
          obtain ⟨world, rfl, -⟩ := admitted
          have lengths := among.length_eq
          have one := matched.length_eq
          simp only [List.length_append, List.length_nil, List.length_cons] at lengths one
          omega
  | inside _ among => exact absurd (List.Perm.nil_eq among) (List.cons_ne_nil _ _).symm

/-- **Discarding takes a world whole**: nothing of the world is left behind. -/
theorem discard_whole {issued : Set N} {atoms : List T} {world' : World T} {fresh : List N}
    (fires : Fires (discardRules (N := N)) issued (.mk [] [] [.mk [] atoms []]) world' fresh) :
    world' = .mk [] [] [] := by
  cases fires with
  | here fire =>
      cases fire with
      | @mk rule _ _ _ _ boundaryRest atomsRest taken worldsRest admitted _ _ onBoundary inside among matched =>
          obtain ⟨world, rfl, -⟩ := admitted
          have lengths := among.length_eq
          have one := matched.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at lengths one
          have noOthers : worldsRest = [] := List.eq_nil_of_length_eq_zero (by omega)
          have noBoundary : boundaryRest = [] := (List.Perm.nil_eq onBoundary).symm
          have noAtoms : atomsRest = [] := (List.Perm.nil_eq inside).symm
          subst noOthers noBoundary noAtoms
          rfl
  | @inside inner _ _ _ _ _ _ innerFires among =>
      have member : inner ∈ [World.mk [] atoms []] := among.symm.subset List.mem_cons_self
      rw [List.mem_singleton] at member
      subst member
      exact absurd innerFires discard_needs_world

#print axioms fires_iff_position
#print axioms commute_inside
#print axioms commute_here_inside
#print axioms fires_flat_iff
#print axioms crossing_never_fires
#print axioms copies_need_firings
#print axioms divide_fires
#print axioms flat_never_discards
#print axioms flat_never_announces_empty
#print axioms discard_whole

end Mettapedia.GSLT.Compilation.Hosting.Nested
