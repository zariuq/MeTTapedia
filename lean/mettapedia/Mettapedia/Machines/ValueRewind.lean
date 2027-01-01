module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# When the tail of a value store can be reused

A live reader starts with a set of addresses and can learn new
addresses from the values it has read. The store can be cyclic.
Rewind can give every released address arbitrary new contents. This
models immediate re-use as well as truncation. An empty row is still
observable if its address is reachable.

Equality at the reachable cells is necessary and sufficient for
agreement on all such readers. It includes a late link from a retained
cell into temporary storage. A high address in an inaccessible cell
does not by itself prevent collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ValueRewind

open ReadOnlyQuery

variable {K V A : Type}

inductive Reach (edges : V → Set K) (store : K → V) (roots : Set K) : K → Prop
  | start {k} (known : k ∈ roots) : Reach edges store roots k
  | follow {j k} (atSource : Reach edges store roots j) (edge : k ∈ edges (store j)) :
      Reach edges store roots k

inductive Walk (edges : V → Set K) : Set K → Program K V A → Prop
  | done {roots a} : Walk edges roots (.pure a)
  | visit {roots k next} (known : k ∈ roots)
      (rest : ∀ v, Walk edges (roots ∪ edges v) (next v)) :
      Walk edges roots (.read k next)

variable {edges : V → Set K} {roots : Set K} {s t : K → V} {k : K}

theorem reachable_from {sources : Set K}
    (given : ∀ j ∈ sources, Reach edges s roots j)
    (reached : Reach edges s sources k) : Reach edges s roots k := by
  induction reached with
  | start h => exact given _ h
  | follow _ step ih => exact .follow ih step

theorem same_run {p : Program K V A} (ok : Walk edges roots p)
    (fixed : ∀ i, Reach edges s roots i → t i = s i) :
    run t p = run s p := by
  induction ok with
  | done => rfl
  | @visit roots i next here _ rest =>
    have exactHead : t i = s i := fixed i (.start here)
    have includes : ∀ j ∈ roots ∪ edges (s i), Reach edges s roots j := by
      intro j hit
      exact Or.elim hit Reach.start (Reach.follow (.start here))
    have later := rest (s i) fun j path => fixed j (reachable_from includes path)
    simp only [run, exactHead, later]

/-- It suffices to compare readers returning just one value. -/
def Same (edges : V → Set K) (roots : Set K) (s t : K → V) :=
  ∀ p : Program K V V, Walk edges roots p → (run t p).answer = (run s p).answer

theorem Same.peek (h : Same edges roots s t) (known : k ∈ roots) : t k = s k :=
  h (.read k .pure) (.visit known fun _ => .done)

theorem Same.learn [DecidableEq V] (h : Same edges roots s t) (known : k ∈ roots) :
    Same edges (roots ∪ edges (s k)) s t := by
  intro p valid
  let next := fun v => if v = s k then p else Program.pure v
  have allowed : Walk edges roots (.read k next) := by
    refine .visit known fun v => ?_
    dsimp only [next]
    split
    · next eq => cases eq; exact valid
    · exact .done
  simpa only [run, h.peek known, next, ite_true] using h _ allowed

theorem Same.reached (h : Same edges roots s t)
    (path : Reach edges s roots k) : t k = s k := by
  classical
  suffices ∃ seen, Same edges seen s t ∧ k ∈ seen by
    obtain ⟨_, ok, here⟩ := this
    exact ok.peek here
  induction path with
  | start here => exact ⟨_, h, here⟩
  | follow _ edge ih =>
    obtain ⟨_, ok, here⟩ := ih
    exact ⟨_, ok.learn here, Or.inr edge⟩

theorem same_iff :
    Same edges roots s t ↔ ∀ i, Reach edges s roots i → t i = s i :=
  ⟨fun h _ => h.reached, fun fixed _ allowed => congrArg Observation.answer (same_run allowed fixed)⟩

def replace (keep : K → Bool) (s extra : K → V) (i : K) :=
  if keep i then s i else extra i

theorem private_iff [Nontrivial V] (keep : K → Bool) :
    (∀ extra, Same edges roots s (replace keep s extra)) ↔
      ∀ i, Reach edges s roots i → keep i = true := by
  constructor
  · intro retained i path
    obtain ⟨v, ne⟩ := exists_ne (s i)
    have hit := (retained (fun _ => v)).reached path
    cases ok : keep i
    · simp [replace, ok, ne] at hit
    · rfl
  · intro safe extra
    exact same_iff.mpr fun i path => ite_eq_left (safe i path)

def Closed (edges : V → Set K) (store : K → V) (keep : K → Bool) :=
  ∀ i, keep i = true → ∀ j ∈ edges (store i), keep j = true

theorem Closed.safe {keep : K → Bool} (guard : Closed edges s keep)
    (live : ∀ i ∈ roots, keep i = true) (path : Reach edges s roots k) :
    keep k = true := by
  induction path with
  | start hit => exact live _ hit
  | follow _ edge ih => exact guard _ ih _ edge

/-- Interned rows may all be found again by a cold key lookup.
For such a store every retained address is a possible entry. -/
theorem whole_prefix [Nontrivial V] (keep : K → Bool) :
    (∀ extra, Same edges {i | keep i = true} s (replace keep s extra)) ↔
      Closed edges s keep := by
  rw [private_iff]
  exact ⟨fun safe i old j hit => safe j (.follow (.start old) hit),
    fun closed _ path => closed.safe (fun _ h => h) path⟩

end Mettapedia.Machines.ValueRewind
