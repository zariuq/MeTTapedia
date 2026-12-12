module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Store

/-!
# Replacing a world: a move takes the world of the run whole

A run that is at a term can be kept inside one world. Its rule instances then fall in two kinds. A *quiet* instance
fires inside the world, by the membrane law, and rewrites the world's atoms. A *moving* instance, one that changes the
term the run is at, becomes an instance of the parent that takes the whole world, whatever else it holds, and makes a
new world holding only the atoms the move made (`Rule.replacing`, `replacingRules`). What the run built at the old
term goes with the old world, in the same firing.

* **A move is one firing** (`replacing_fires`): where a moving instance applies to the atoms of the world, its
  replacing instance fires at the root and ends at the world holding only the atoms the instance makes, whatever the
  rest.
* **The firings from one world** (`fires_oneWorld_iff`): from a root holding exactly one world of atoms, every firing
  is a quiet firing inside the world, which rewrites its atoms as multiset rewriting does, or a replacing firing, after
  which the root holds one world with exactly the atoms the move made. So every state a run reaches holds one world
  (`runs_oneWorld`).
* **On a flat store a move leaves the rest** (`flat_move_leaves_rest`): the same moving instance, fired on the atoms
  themselves, ends at the atoms it makes, the atoms it read and the rest, by `Fires.flat_frame`.
* **No flat rule set replaces a world's contents** (`flat_never_replaces`): if every firing of a flat rule set from
  some atoms, beside any further atoms, ends at the same atoms, then it never fires from them, since beside one more
  atom it would leave that atom. **A flat rule set whose instances take and read at most `k` atoms never ends at atoms
  lacking an atom of which the world held more than `k` occurrences** (`flat_bounded_never_replaces`). Without a bound
  on its instances a flat rule set can end at the made atoms from every rest, with one instance for each rest
  (`Controls.perRest_replaces`), but it also fires to the made atoms beside the rest (`Controls.perRest_leaves`), so
  it replaces nothing.

Controls (`Controls`), on the move `0 ⇝ 1`: on the nested store the move from `0` beside any atoms ends at the world
holding `1` alone, and so does every firing from there (`Controls.nested_leaves_nothing`); on the flat store the move
from `0` beside the atom `2` ends at `1` and `2`, and never at `1` alone (`Controls.flat_leaves_junk`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested

universe u v

variable {T : Type u} {N : Type v}

/-- **The root holding one world**: a root with no atoms and no boundary, holding one world with the atoms `atoms`, no
boundary and no worlds. -/
def oneWorld (atoms : List T) : World T := .mk [] [] [.mk [] atoms []]

/-- Roots holding one world are the same exactly when the worlds hold the same atoms in the same order. -/
theorem oneWorld_injective : Function.Injective (oneWorld (T := T)) := by
  intro atoms atoms' same
  simp only [oneWorld, World.mk.injEq, List.cons.injEq, and_true, true_and] at same
  exact same

/-- **The replacing instance** of a rule instance beside the atoms `rest`: it takes the world holding the atoms the
instance takes and reads beside `rest`, and makes the world holding only the atoms the instance makes. -/
def Rule.replacing (rule : Rule T) (rest : List T) : Rule T :=
  { takeWorlds := [.mk [] (rule.take ++ rule.read ++ rest) []], makeWorlds := [.mk [] rule.make []] }

/-- **The replacing rule set**: the quiet instances as they are, and the replacing instance of every moving instance
beside every rest, issuing the moving instance's fresh names. -/
def replacingRules (Quiet Moving : Rule T → List N → Prop) (rule : Rule T) (fresh : List N) : Prop :=
  Quiet rule fresh ∨ ∃ (moving : Rule T) (rest : List T), Moving moving fresh ∧ rule = moving.replacing rest

/-- **A firing by some instances is a firing by every rule set that admits them.** -/
theorem Fires.mono {Rules Rules' : Rule T → List N → Prop}
    (included : ∀ rule fresh, Rules rule fresh → Rules' rule fresh) {issued : Set N} {world world' : World T}
    {fresh : List N} (fires : Fires Rules issued world world' fresh) : Fires Rules' issued world world' fresh := by
  induction fires with
  | here fire =>
      cases fire with
      | mk admitted distinct unissued onBoundary inside among matched =>
          exact .here (.mk (included _ _ admitted) distinct unissued onBoundary inside among matched)
  | inside _ among recurse => exact .inside recurse among

variable {Quiet Moving : Rule T → List N → Prop}

/-! ## A move is one firing -/

/-- **A move is one firing.** Where a moving instance applies to the atoms of the world, beside any rest, its
replacing instance fires at the root, and the root then holds one world with only the atoms the instance makes. -/
theorem replacing_fires {rule : Rule T} {fresh : List N} (admitted : Moving rule fresh) (distinct : fresh.Nodup)
    {issued : Set N} (unissued : ∀ name ∈ fresh, name ∉ issued) {atoms rest : List T}
    (applies : atoms.Perm (rule.take ++ rule.read ++ rest)) :
    Fires (replacingRules Quiet Moving) issued (oneWorld atoms) (oneWorld rule.make) fresh :=
  .here (Fire.mk (rule := rule.replacing rest) (boundaryRest := []) (atomsRest := []) (taken := [.mk [] atoms []])
    (worldsRest := []) (.inr ⟨rule, rest, admitted, rfl⟩) distinct unissued (.refl []) (.refl [])
    (.refl _) (.cons (.mk (.refl []) applies (.refl []) .nil) .nil))

/-! ## The firings from one world -/

/-- **In a world with no worlds only quiet instances fire**: a replacing instance takes a world. -/
theorem fires_quiet_of_no_worlds {issued : Set N} {atoms : List T} {world' : World T} {fresh : List N}
    (fires : Fires (replacingRules Quiet Moving) issued (.mk [] atoms []) world' fresh) :
    Fires Quiet issued (.mk [] atoms []) world' fresh := by
  cases fires with
  | here fire =>
      cases fire with
      | mk admitted distinct unissued onBoundary inside among matched =>
          rcases admitted with quiet | ⟨moving, rest, -, rfl⟩
          · exact .here (.mk quiet distinct unissued onBoundary inside among matched)
          · have one := matched.length_eq
            have none := among.length_eq
            simp only [Rule.replacing, List.length_cons, List.length_nil, List.length_append] at one none
            omega
  | inside _ among => exact absurd (List.Perm.nil_eq among) (List.cons_ne_nil _ _).symm

/-- **The firings from a root holding one world.** When the quiet instances are flat and each takes or reads an atom,
so that none fires at the empty root, a firing from the root holding one world of atoms is one of two kinds. A quiet
instance applies to the atoms and fires inside the world, as multiset rewriting does: the world then holds what it
makes, what it read and the rest. Or a moving instance applies to the atoms and its replacing instance fires at the
root: the root then holds one world with exactly the atoms the moving instance makes. -/
theorem fires_oneWorld_iff (quietFlat : ∀ rule fresh, Quiet rule fresh → rule.Flat)
    (quietUses : ∀ rule fresh, Quiet rule fresh → rule.take ++ rule.read ≠ [])
    {issued : Set N} {atoms : List T} {world' : World T} {fresh : List N} :
    Fires (replacingRules Quiet Moving) issued (oneWorld atoms) world' fresh ↔
      ∃ (rule : Rule T) (rest : List T), fresh.Nodup ∧ (∀ name ∈ fresh, name ∉ issued) ∧
        atoms.Perm (rule.take ++ rule.read ++ rest) ∧
        ((Quiet rule fresh ∧ world' = oneWorld (rule.make ++ rule.read ++ rest)) ∨
          (Moving rule fresh ∧ world' = oneWorld rule.make)) := by
  constructor
  · intro fires
    cases fires with
    | here fire =>
        cases fire with
        | @mk rule _ _ _ _ boundaryRest atomsRest taken worldsRest admitted distinct unissued onBoundary inside among
            matched =>
            rcases admitted with quiet | ⟨moving, rest, admitted, rfl⟩
            · obtain ⟨takeRead, -⟩ := List.append_eq_nil_iff.mp (List.Perm.nil_eq inside).symm
              exact absurd takeRead (quietUses rule _ quiet)
            · have noBoundary : boundaryRest = [] := (List.Perm.nil_eq onBoundary).symm
              have noAtoms : atomsRest = [] := (List.Perm.nil_eq inside).symm
              cases matched with
              | cons equiv others =>
                  cases others
                  have lengths := among.length_eq
                  simp only [List.length_cons, List.length_nil, List.length_append] at lengths
                  have noOthers : worldsRest = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst noBoundary noAtoms noOthers
                  have single := List.singleton_perm.mp among
                  simp only [List.append_nil, List.cons.injEq, and_true] at single
                  subst single
                  cases equiv with
                  | mk _ applies _ _ =>
                      exact ⟨moving, rest, distinct, unissued, applies, .inr ⟨admitted, rfl⟩⟩
    | @inside inner inner' _ _ _ _ worldsRest fires among =>
        have single := List.singleton_perm.mp among
        simp only [List.cons.injEq] at single
        obtain ⟨rfl, rfl⟩ := single
        obtain ⟨rule, rest, quiet, distinct, unissued, applies, rfl⟩ :=
          (fires_flat_iff quietFlat).mp (fires_quiet_of_no_worlds fires)
        exact ⟨rule, rest, distinct, unissued, applies, .inl ⟨quiet, rfl⟩⟩
  · rintro ⟨rule, rest, distinct, unissued, applies, ⟨quiet, rfl⟩ | ⟨moving, rfl⟩⟩
    · have inside : Fires Quiet issued (.mk [] atoms []) (.mk [] (rule.make ++ rule.read ++ rest) []) fresh :=
        (fires_flat_iff quietFlat).mpr ⟨rule, rest, quiet, distinct, unissued, applies, rfl⟩
      exact (inside.mono fun _ _ quiet => .inl quiet).within (.inside [] [] [] .hole)
    · exact replacing_fires moving distinct unissued applies

/-- **Every state a run reaches holds one world**, when the quiet instances are flat and each takes or reads an
atom. -/
theorem runs_oneWorld (quietFlat : ∀ rule fresh, Quiet rule fresh → rule.Flat)
    (quietUses : ∀ rule fresh, Quiet rule fresh → rule.take ++ rule.read ≠ []) {n : Nat}
    {first last : World T × Set N} (runs : Runs (replacingRules Quiet Moving) n first last) :
    ∀ {atoms : List T}, first.1 = oneWorld atoms → ∃ atoms' : List T, last.1 = oneWorld atoms' := by
  induction runs with
  | refl state => exact fun {atoms} start => ⟨atoms, start⟩
  | step step _ recurse =>
      intro atoms start
      obtain ⟨fresh, fires, -⟩ := step
      rw [start] at fires
      obtain ⟨rule, rest, -, -, -, ⟨-, after⟩ | ⟨-, after⟩⟩ := (fires_oneWorld_iff quietFlat quietUses).mp fires
      · exact recurse after
      · exact recurse after

/-! ## The flat store keeps the rest -/

/-- **On a flat store a move leaves the rest.** A flat moving instance fired on the atoms it takes and reads beside
`rest` ends at the atoms it makes, the atoms it read and `rest`, by `Fires.flat_frame`; its replacing firing ends at
the world holding only the atoms it makes. -/
theorem flat_move_leaves_rest (movingFlat : ∀ rule fresh, Moving rule fresh → rule.Flat) {rule : Rule T}
    {fresh : List N} (admitted : Moving rule fresh) (distinct : fresh.Nodup) {issued : Set N}
    (unissued : ∀ name ∈ fresh, name ∉ issued) (rest : List T) :
    Fires Moving issued (.mk [] (rule.take ++ rule.read ++ rest) []) (.mk [] (rule.make ++ rule.read ++ rest) [])
        fresh ∧
      Fires (replacingRules Quiet Moving) issued (oneWorld (rule.take ++ rule.read ++ rest)) (oneWorld rule.make)
        fresh := by
  have alone : Fires Moving issued (.mk [] (rule.take ++ rule.read) []) (.mk [] (rule.make ++ rule.read) []) fresh :=
    (fires_flat_iff movingFlat).mpr ⟨rule, [], admitted, distinct, unissued, by rw [List.append_nil],
      by rw [List.append_nil]⟩
  exact ⟨alone.flat_frame movingFlat, replacing_fires admitted distinct unissued (.refl _)⟩

/-- **No flat rule set replaces a world's contents.** If every firing of a flat rule set from the atoms `start`,
beside any further atoms, ends at the same atoms `made`, then the rule set never fires from `start`: by
`Fires.flat_frame` the same firing beside one more atom would end at `made` and that atom. It assumes only that the
rule set is flat and that there is an atom. -/
theorem flat_never_replaces {Rules : Rule T → List N → Prop} (flat : ∀ rule fresh, Rules rule fresh → rule.Flat)
    {issued : Set N} {start made : List T}
    (replaces : ∀ {extra : List T} {world' : World T} {fresh : List N},
      Fires Rules issued (.mk [] (start ++ extra) []) world' fresh → world' = .mk [] made [])
    (junk : T) {world' : World T} {fresh : List N} : ¬ Fires Rules issued (.mk [] start []) world' fresh := by
  intro fires
  have alone : world' = .mk [] made [] := replaces (extra := []) (by rw [List.append_nil]; exact fires)
  subst alone
  have beside := replaces (fires.flat_frame flat (extra := [junk]))
  have lengths := congrArg (fun world => world.atoms.length) beside
  simp at lengths

/-- **A flat rule set with bounded instances never discards what it cannot take.** If every instance of a flat rule
set takes and reads at most `k` atoms, no firing from a world holding more than `k` occurrences of an atom `junk` ends
at atoms without `junk`: at least one occurrence is left in the rest. So for every `k` no such rule set replaces the
atoms `take ++ read ++ rest` by atoms without `junk` for every rest. -/
theorem flat_bounded_never_replaces [DecidableEq T] {Rules : Rule T → List N → Prop}
    (flat : ∀ rule fresh, Rules rule fresh → rule.Flat) {k : Nat}
    (bounded : ∀ rule fresh, Rules rule fresh → (rule.take ++ rule.read).length ≤ k)
    {atoms made : List T} {junk : T} (absent : junk ∉ made) (many : k < atoms.count junk)
    {issued : Set N} {fresh : List N} : ¬ Fires Rules issued (.mk [] atoms []) (.mk [] made []) fresh := by
  intro fires
  obtain ⟨rule, rest, admitted, -, -, inside, same⟩ := (fires_flat_iff flat).mp fires
  obtain ⟨-, rfl, -⟩ := World.mk.inj same
  have counted := inside.count_eq junk
  rw [List.count_append] at counted
  have few := (List.count_le_length (a := junk) (l := rule.take ++ rule.read)).trans (bounded rule fresh admitted)
  have present : junk ∈ rest := List.count_pos_iff.mp (by omega)
  exact absent (List.mem_append_right _ present)

/-! ## Controls -/

namespace Controls

/-- The move `0 ⇝ 1`: the instance taking the atom `0` and making the atom `1`, issuing no names. -/
def moveRules (rule : Rule Nat) (fresh : List Nat) : Prop := rule = { take := [0], make := [1] } ∧ fresh = []

/-- No quiet instance. -/
def noRules (_ : Rule Nat) (_ : List Nat) : Prop := False

/-- The move is flat. -/
theorem moveRules_flat : ∀ rule fresh, moveRules rule fresh → rule.Flat := by
  rintro rule fresh ⟨rfl, -⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Positive: on the nested store the move leaves nothing behind.** From the world holding `0` beside any atoms, the
atom `2` among them, the move ends at the world holding `1` alone, and so does every firing from there: the replacing
rule set replaces the world's contents, which no flat rule set does (`flat_never_replaces`). -/
theorem nested_leaves_nothing (issued : Set Nat) (rest : List Nat) :
    Fires (replacingRules noRules moveRules) issued (oneWorld (0 :: rest)) (oneWorld [1]) [] ∧
      ∀ {world' : World Nat} {fresh : List Nat},
        Fires (replacingRules noRules moveRules) issued (oneWorld (0 :: rest)) world' fresh →
          world' = oneWorld [1] := by
  refine ⟨replacing_fires (rule := { take := [0], make := [1] }) (rest := rest) ⟨rfl, rfl⟩ List.nodup_nil
    (fun _ none => absurd none List.not_mem_nil) (.refl _), ?_⟩
  intro world' fresh fires
  obtain ⟨rule, rest, -, -, -, ⟨none, -⟩ | ⟨⟨rfl, -⟩, rfl⟩⟩ :=
    (fires_oneWorld_iff (fun _ _ none => none.elim) (fun _ _ none => none.elim)).mp fires
  · exact none.elim
  · rfl

/-- **Negative: on the flat store the move leaves the junk.** From `0` and `2` the move ends at `1` and `2`, and no
firing ends at `1` alone. -/
theorem flat_leaves_junk (issued : Set Nat) :
    Fires moveRules issued (.mk [] [0, 2] []) (.mk [] [1, 2] []) [] ∧
      ∀ {fresh : List Nat}, ¬ Fires moveRules issued (.mk [] [0, 2] []) (.mk [] [1] []) fresh := by
  refine ⟨(fires_flat_iff moveRules_flat).mpr ⟨_, [2], ⟨rfl, rfl⟩, List.nodup_nil,
    fun _ none => absurd none List.not_mem_nil, .refl _, rfl⟩, ?_⟩
  intro fresh fires
  obtain ⟨rule, rest, ⟨rfl, -⟩, -, -, inside, same⟩ := (fires_flat_iff moveRules_flat).mp fires
  have taken := inside.length_eq
  have made := congrArg (fun world => world.atoms.length) same
  simp only [World.atoms_mk, List.length_append, List.length_cons, List.length_nil] at taken made
  omega

/-- A flat rule set with an instance for every rest: it takes `0` beside the rest and makes `1`. -/
def perRestRules (rule : Rule Nat) (fresh : List Nat) : Prop :=
  ∃ rest : List Nat, rule = { take := 0 :: rest, make := [1] } ∧ fresh = []

/-- Each of its instances is flat. -/
theorem perRestRules_flat : ∀ rule fresh, perRestRules rule fresh → rule.Flat := by
  rintro rule fresh ⟨rest, rfl, -⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Without a bound on its instances a flat rule set ends at `1` alone from `0` beside every rest**, one instance
for each rest. So the bound of `flat_bounded_never_replaces` is needed. -/
theorem perRest_replaces (issued : Set Nat) (rest : List Nat) :
    Fires perRestRules issued (.mk [] (0 :: rest) []) (.mk [] [1] []) [] :=
  (fires_flat_iff perRestRules_flat).mpr ⟨{ take := 0 :: rest, make := [1] }, [], ⟨rest, rfl, rfl⟩, List.nodup_nil,
    fun _ none => absurd none List.not_mem_nil, by simp, by simp⟩

/-- **But it also leaves the rest**: from `0` and `2` it ends at `1` and `2` too, so it replaces nothing, as
`flat_never_replaces` says. -/
theorem perRest_leaves (issued : Set Nat) :
    Fires perRestRules issued (.mk [] [0, 2] []) (.mk [] [1, 2] []) [] :=
  (fires_flat_iff perRestRules_flat).mpr ⟨{ take := [0], make := [1] }, [2], ⟨[], rfl, rfl⟩, List.nodup_nil,
    fun _ none => absurd none List.not_mem_nil, .refl _, rfl⟩

end Controls

#print axioms replacing_fires
#print axioms fires_oneWorld_iff
#print axioms runs_oneWorld
#print axioms flat_move_leaves_rest
#print axioms flat_never_replaces
#print axioms flat_bounded_never_replaces
#print axioms Controls.nested_leaves_nothing
#print axioms Controls.flat_leaves_junk
#print axioms Controls.perRest_replaces
#print axioms Controls.perRest_leaves

end Mettapedia.GSLT.Compilation.Hosting.Nested
