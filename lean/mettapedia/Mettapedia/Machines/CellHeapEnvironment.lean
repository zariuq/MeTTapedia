import Mettapedia.Machines.CellHeapTrail
import Mathlib.Data.List.OfFn

/-!
# A direct finite environment for the ordered cell heap

The reference environment stores a direct denotation for each allocated
variable. Linking or binding substitutes through its whole finite domain;
it has no alias chains, path compression, or chronological undo entries.
The cell heap writes only a representative; resolving a variable follows
its aliases. The relation below connects those two different updates.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapEnvironment

open OrderedCellHeap CellHeapTrail

universe u
variable {Term : Type u}

inductive Reading (Term : Type u) where
  | openClass (representative : Nat)
  | bound (value : Term)
  deriving DecidableEq, Repr

abbrev FiniteEnv (Term : Type u) := List (Reading Term)

def Reading.replace (source : Nat) (replacement : Reading Term) : Reading Term → Reading Term
  | .openClass representative => if representative = source then replacement else .openClass representative
  | .bound value => .bound value

def FiniteEnv.replace (env : FiniteEnv Term) (source : Nat) (replacement : Reading Term) : FiniteEnv Term :=
  env.map (Reading.replace source replacement)

def FiniteEnv.union (env : FiniteEnv Term) (left right : Nat) : FiniteEnv Term :=
  if left < right then env.replace right (.openClass left)
  else if right < left then env.replace left (.openClass right)
  else env

def terminal (heap : Heap Term) (root : Nat) : Option (Reading Term) :=
  match heap.read root with
  | some .free => some (.openClass root)
  | some (.value value) => some (.bound value)
  | _ => none

def Denotes (heap : Heap Term) (slot : Nat) (value : Reading Term) : Prop :=
  ∃ representative, Resolves heap slot representative ∧ terminal heap representative = some value

theorem Denotes.allocated {heap : Heap Term} {slot : Nat} {value : Reading Term}
    (seen : Denotes heap slot value) : slot < heap.top := by
  obtain ⟨_, path, _⟩ := seen
  exact path.allocated

theorem Denotes.unique {heap : Heap Term} {slot : Nat} {first second : Reading Term}
    (left : Denotes heap slot first) (right : Denotes heap slot second) : first = second := by
  obtain ⟨_, leftPath, leftEnd⟩ := left
  obtain ⟨_, rightPath, rightEnd⟩ := right
  have equal := leftPath.unique rightPath
  rw [equal, rightEnd] at leftEnd
  exact (Option.some.inj leftEnd).symm

theorem Denotes.total {heap : Heap Term} (ordered : Backwards heap) {slot : Nat} (live : slot < heap.top) :
    ∃ reading, Denotes heap slot reading := by
  obtain ⟨root, path⟩ := resolves_of_acyclic (backwards_live ordered) (backwards_acyclic ordered) slot live
  rcases path.terminal with vacant | ⟨value, stored⟩
  · exact ⟨.openClass root, root, path, by simp [terminal, vacant]⟩
  · exact ⟨.bound value, root, path, by simp [terminal, stored]⟩

def observe (heap : Heap Term) (slot : Nat) : Option (Reading Term) :=
  (derefFuel heap heap.top slot).bind (terminal heap)

theorem observe_of_denotes {heap : Heap Term} (ordered : Backwards heap) {slot : Nat} {reading : Reading Term}
    (seen : Denotes heap slot reading) : observe heap slot = some reading := by
  obtain ⟨root, path, ends⟩ := seen
  obtain ⟨found, reached⟩ := deref_at_heap_top ordered path.allocated
  have same := (derefFuel_sound reached).unique path
  unfold observe
  rw [reached, same]
  exact ends

structure Represents (heap : Heap Term) (env : FiniteEnv Term) : Prop where
  width : env.length = heap.top
  read : ∀ slot value, env[slot]? = some value ↔ Denotes heap slot value

/-- A total finite table of the right size and sound entries also reflects
every heap read: a different heap denotation at a live key is impossible. -/
theorem Represents.of_sound {heap : Heap Term} {env : FiniteEnv Term} (width : env.length = heap.top)
    (sound : ∀ slot value, env[slot]? = some value → Denotes heap slot value) : Represents heap env := by
  refine ⟨width, fun slot value => ⟨sound slot value, ?_⟩⟩
  intro actual
  have within : slot < env.length := by rw [width]; exact actual.allocated
  have found := List.getElem?_eq_getElem within
  exact ((sound slot env[slot] found).unique actual) ▸ found

/-- Build the finite readout from the executable bounded dereferencer. The
fallback cannot be reached at an allocated address of an ordered heap. -/
def snapshot (heap : Heap Term) : FiniteEnv Term :=
  List.ofFn (fun slot : Fin heap.top => (observe heap slot).getD (.openClass slot))

theorem snapshot_represents {heap : Heap Term} (ordered : Backwards heap) : Represents heap (snapshot heap) := by
  refine ⟨by simp [snapshot], ?_⟩
  intro slot value
  by_cases inside : slot < heap.top
  · obtain ⟨actual, present⟩ := Denotes.total ordered inside
    have found : (snapshot heap)[slot]? = some actual := by
      simp [snapshot, inside, observe_of_denotes ordered present]
    constructor
    · intro lookup
      rw [found] at lookup
      cases lookup
      exact present
    · intro resolves
      exact (present.unique resolves) ▸ found
  · have missing : (snapshot heap)[slot]? = none := by simp [snapshot, inside]
    constructor
    · rw [missing]
      intro impossible
      cases impossible
    · intro resolves
      exact (inside resolves.allocated).elim

private theorem terminal_keeps_other {heap : Heap Term} {root source : Nat} {cell : Cell Term}
    (separate : root ≠ source) : terminal (heap.write source cell) root = terminal heap root := by
  simp [terminal, Heap.read_write_other _ _ separate]

private theorem reading_replaces_only_the_root {heap : Heap Term} {root source : Nat} {given : Reading Term}
    (separate : root ≠ source) (ended : terminal heap root = some given) (replacement : Reading Term) :
    Reading.replace source replacement given = given := by
  unfold terminal at ended
  split at ended <;> cases ended <;> simp [Reading.replace, separate]

/-- A write at a free representative changes exactly its old alias class.
The replacement has to actually be the reached denotation of that write. -/
theorem Denotes.after_replace {heap : Heap Term} {source slot : Nat} {written : Cell Term}
    {given replacement : Reading Term} (vacant : heap.read source = some .free)
    (begins : Denotes heap slot given)
    (bound : Denotes (heap.write source written) source replacement) :
    Denotes (heap.write source written) slot (Reading.replace source replacement given) := by
  obtain ⟨old, original, before⟩ := begins
  obtain ⟨reached, redirect, after⟩ := bound
  have changePath := original.after_write_free vacant redirect
  by_cases same : old = source
  · subst old
    have readout : given = .openClass source := by simpa [terminal, vacant] using before.symm
    rw [readout]
    rw [if_pos (rfl : source = source)] at changePath
    exact ⟨reached, changePath, by simpa [Reading.replace] using after⟩
  · exact ⟨old, by simpa only [if_neg same] using changePath, by
      rw [terminal_keeps_other same, reading_replaces_only_the_root same before]
      exact before⟩

theorem free_write_refines_substitution {heap : Heap Term} {env : FiniteEnv Term}
    {source : Nat} {written : Cell Term} {replacement : Reading Term}
    (related : Represents heap env) (vacant : heap.read source = some .free)
    (bound : Denotes (heap.write source written) source replacement) :
    Represents (heap.write source written) (env.replace source replacement) := by
  refine Represents.of_sound (by simpa [FiniteEnv.replace, Heap.write] using related.width) ?_
  intro slot reading updated
  rw [FiniteEnv.replace, List.getElem?_map] at updated
  obtain ⟨old, lookup, rfl⟩ := Option.map_eq_some_iff.mp updated
  exact Denotes.after_replace vacant ((related.read slot old).mp lookup) bound

theorem bind_value_refines {heap : Heap Term} {env : FiniteEnv Term} {slot : Nat}
    (related : Represents heap env) (vacant : heap.read slot = some .free) (value : Term) :
    Represents (heap.write slot (.value value)) (env.replace slot (.bound value)) := by
  have stored := Heap.read_write_same (heap.read_bound vacant) (.value value)
  exact free_write_refines_substitution related vacant ⟨slot, .term stored, by simp [terminal, stored]⟩

private theorem bind_older_refines {heap : Heap Term} {env : FiniteEnv Term}
    {older younger : Nat} (related : Represents heap env) (first : heap.read older = some .free)
    (second : heap.read younger = some .free) (ages : older < younger) :
    Represents (heap.write younger (.alias older)) (env.replace younger (.openClass older)) := by
  have old := (heap.read_write_other (.alias older) (Nat.ne_of_lt ages)).trans first
  have edge := Heap.read_write_same (heap.read_bound second) (.alias older)
  exact free_write_refines_substitution related second
    ⟨older, .follow edge (.free old), by simp [terminal, old]⟩

/-- Younger-to-older binding is the direct finite substitution of the old
representative throughout the younger class, not an overwrite at one key. -/
theorem link_free_refines {heap next : Heap Term} {env : FiniteEnv Term} {left right : Nat}
    (related : Represents heap env) (first : heap.read left = some .free)
    (second : heap.read right = some .free) (linked : linkFree heap left right = some next) :
    Represents next (env.union left right) := by
  simp only [linkFree, first, second, Option.some.injEq] at linked
  subst next
  unfold bindRepresentatives FiniteEnv.union
  by_cases older : left < right
  · simp only [if_pos older]
    exact bind_older_refines related first second older
  · simp only [if_neg older]
    by_cases younger : right < left
    · simp only [if_pos younger]
      exact bind_older_refines related second first younger
    · simp only [if_neg younger]
      exact related

private theorem path_after_allocation {heap : Heap Term} {slot root : Nat} (path : Resolves heap slot root) :
    Resolves heap.allocate slot root := by
  induction path with
  | free stored => exact .free ((heap.allocate_preserves (heap.read_bound stored)).trans stored)
  | term stored => exact .term ((heap.allocate_preserves (heap.read_bound stored)).trans stored)
  | follow edge _ ih => exact .follow ((heap.allocate_preserves (heap.read_bound edge)).trans edge) ih

def FiniteEnv.extend (env : FiniteEnv Term) : FiniteEnv Term := env ++ [.openClass env.length]

theorem allocate_refines {heap : Heap Term} {env : FiniteEnv Term} (related : Represents heap env) :
    Represents heap.allocate env.extend := by
  refine Represents.of_sound (by simp [FiniteEnv.extend, related.width]) ?_
  intro slot reading found
  by_cases prior : slot < env.length
  · rw [FiniteEnv.extend, List.getElem?_append_left prior] at found
    obtain ⟨root, path, endValue⟩ := (related.read slot reading).mp found
    have bound : root < heap.top := by
      rcases path.terminal with free | ⟨_, value⟩
      · exact heap.read_bound free
      · exact heap.read_bound value
    exact ⟨root, path_after_allocation path, by simpa [terminal, heap.allocate_preserves bound] using endValue⟩
  · rw [FiniteEnv.extend, List.getElem?_append_right (Nat.le_of_not_gt prior)] at found
    have index : slot - env.length = 0 := by
      cases h : slot - env.length with
      | zero => rfl
      | succ index => simp [h] at found
    have position : slot = heap.top := by rw [← related.width]; omega
    have record : reading = .openClass heap.top := by
      rw [index, related.width] at found
      exact (Option.some.inj found).symm
    subst slot
    subst reading
    exact ⟨heap.top, .free heap.allocate_at_end, by simp [terminal, heap.allocate_at_end]⟩

private theorem terminal_after_shortcut {heap : Heap Term} {source previous target root : Nat}
    (old : Edge heap source previous) : terminal (heap.write source (.alias target)) root = terminal heap root := by
  by_cases same : root = source
  · subst root
    simp [terminal, heap.read_write_same (heap.read_bound old), old]
  · exact terminal_keeps_other same

/-- Compression is an implementation write, not a substitution in the
reference evaluator. It leaves the complete finite environment unchanged. -/
theorem compress_refines {machine : Machine Term} {env : FiniteEnv Term}
    (related : Represents machine.heap env) (source : Nat) : Represents (machine.compress source).heap env := by
  refine Represents.of_sound (by simpa using related.width) ?_
  intro slot reading found
  obtain ⟨root, path, endValue⟩ := (related.read slot reading).mp found
  unfold Machine.compress
  split
  · rename_i direct stored
    split
    · exact ⟨root, path, endValue⟩
    · rename_i representative reached
      split
      · exact ⟨root, path, endValue⟩
      · simp only [Machine.write, stored]
        exact ⟨root, Resolves.shortcut stored (derefFuel_sound reached) path,
          (terminal_after_shortcut stored).trans endValue⟩
  · exact ⟨root, path, endValue⟩

theorem same_reads_resolve {heap other : Heap Term} (same : ∀ slot, heap.read slot = other.read slot)
    {slot root : Nat} (path : Resolves heap slot root) : Resolves other slot root := by
  induction path with
  | free stored => exact .free ((same _).symm.trans stored)
  | term stored => exact .term ((same _).symm.trans stored)
  | follow edge _ ih => exact .follow ((same _).symm.trans edge) ih

theorem Represents.of_equal_heap_reads {heap other : Heap Term} {env : FiniteEnv Term} (related : Represents heap env)
    (width : heap.top = other.top) (same : ∀ slot, heap.read slot = other.read slot) : Represents other env := by
  refine ⟨related.width.trans width, fun slot value => (related.read slot value).trans ?_⟩
  constructor
  · rintro ⟨root, path, found⟩
    refine ⟨root, same_reads_resolve same path, ?_⟩
    simpa [terminal, ← same] using found
  · rintro ⟨root, path, found⟩
    refine ⟨root, same_reads_resolve (fun slot => (same slot).symm) path, ?_⟩
    simpa [terminal, same] using found

/-- The reference choice can keep the original finite map. Running arbitrary
local allocation, write and compression actions and undoing the cell choice
restores an implementation of that same map. -/
theorem backtrack_refines_saved_env {machine : Machine Term} {env : FiniteEnv Term}
    (represented : Represents machine.heap env) (operations : List (LocalAction Term)) :
    ∃ after, (machine.push.performAll operations).backtrackTo 0 = some after ∧ Represents after.heap env := by
  obtain ⟨after, resumed, _, width, same⟩ := backtrack_interval_exact machine operations
  exact ⟨after, resumed, represented.of_equal_heap_reads width.symm (fun slot => (same slot).symm)⟩

namespace Examples

def source : Heap Nat := (Heap.empty.allocate.allocate.allocate).write 2 (.alias 1)

theorem union_changes_every_alias_in_the_finite_map :
    (linkFree source 0 1).map (fun next => snapshot next) =
      some ((snapshot source).union 0 1) ∧
    ((snapshot source).union 0 1)[2]? = some (.openClass 0) := ⟨rfl, rfl⟩

theorem overwriting_only_the_bound_key_preserves_a_stale_alias :
    ((snapshot source).set 1 (.openClass 0))[2]? = some (.openClass 1) ∧
      ((snapshot source).union 0 1)[2]? ≠ some (.openClass 1) := ⟨rfl, by decide⟩

end Examples

#print axioms snapshot_represents
#print axioms free_write_refines_substitution
#print axioms bind_value_refines
#print axioms link_free_refines
#print axioms allocate_refines
#print axioms compress_refines
#print axioms backtrack_refines_saved_env
#print axioms Examples.overwriting_only_the_bound_key_preserves_a_stale_alias

end Mettapedia.Machines.CellHeapEnvironment
