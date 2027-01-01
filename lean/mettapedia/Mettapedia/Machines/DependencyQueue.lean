module

public import Mettapedia.Machines.DependencyWalkReads
public import Mettapedia.Machines.IndexedWorklist

/-!
# Discovery by advancing an index through a growing table

Insertion records the order of the first discovery of each key. The
prefix before the cursor has supplied its children, the remaining
suffix is pending. A lookup can discover a key already in either part.
Only genuinely new keys extend the suffix. This also handles cycles.

The program returns the rows it inspected, with their payloads. Its
inspection set agrees with a separate stack walk. The order can differ.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk.Queue

open IndexedWorklist ReadOnlyQuery

variable {α β : Type} [DecidableEq α]

def inside (u : Finset α) (xs : List α) := xs.filter (fun x => decide (x ∈ u))

theorem mem_inside {u : Finset α} {xs : List α} {x : α} :
    x ∈ inside u xs ↔ x ∈ xs ∧ x ∈ u := by simp [inside]

/-- A spent budget never returns an incomplete collection as the answer. -/
def scan (edges : β → List α) (u : Finset α) (known : Array α) (i : Nat) :
    Nat → Program α β (Option (Reads α β))
  | 0 => .pure none
  | fuel + 1 =>
    match known[i]? with
    | none => .pure (some [])
    | some a => .read a fun row =>
      map (Option.map (List.cons (a, row)))
        (scan edges u (extend known (inside u (edges row))) (i + 1) fuel)

def discover (edges : β → List α) (u : Finset α) (roots : List α) :
    Program α β (Option (Reads α β)) :=
  scan edges u (extend #[] (inside u roots)) 0 (u.card + 1)

variable {edges : β → List α} {store : α → β} {u : Finset α}
    {roots done : List α} {known : Array α}

structure Valid (g : α → List α) (u : Finset α) (roots done : List α)
    (known : Array α) : Prop where
  starts : done <+: known.toList
  unique : known.toList.Nodup
  sound : ∀ a ∈ known.toList, Reached g u roots a
  initial : ∀ a ∈ roots, a ∈ u → a ∈ known.toList
  children : ∀ a ∈ done, ∀ b ∈ g a, b ∈ u → b ∈ known.toList

variable {g : α → List α}

theorem begin_valid (g : α → List α) (u : Finset α) (roots : List α) :
    Valid g u roots [] (extend #[] (inside u roots)) where
  starts := by simp
  unique := extend_unique _ _ (by simp)
  sound := by
    intro a h
    obtain ⟨entry, member⟩ := mem_inside.mp ((mem_extend ..).mp h |>.resolve_left (by simp))
    exact .root entry member
  initial a root member := (mem_extend ..).mpr (.inr (mem_inside.mpr ⟨root, member⟩))
  children := by simp

theorem Valid.next {a : α} (h : Valid g u roots done known)
    (found : known[done.length]? = some a) :
    Valid g u roots (done ++ [a]) (extend known (inside u (g a))) := by
  have reached := h.sound a (by simpa using Array.mem_of_getElem? found)
  have extendRows := extend_prefix known (inside u (g a))
  refine ⟨(prefix_with_next h.starts found).trans extendRows, extend_unique _ _ h.unique, ?_, ?_, ?_⟩
  · intro b mem
    rcases (mem_extend ..).mp mem with old | new
    · exact h.sound b old
    · obtain ⟨edge, member⟩ := mem_inside.mp new
      exact .step reached edge member
  · exact fun b root member => extendRows.subset (h.initial b root member)
  · intro b mem c edge member
    rcases List.mem_append.mp mem with old | last
    · exact extendRows.subset (h.children b old c edge member)
    · obtain rfl := List.mem_singleton.mp last
      exact (mem_extend ..).mpr (.inr (mem_inside.mpr ⟨edge, member⟩))

omit [DecidableEq α] in
theorem Valid.finished (h : Valid g u roots done known)
    (empty : known[done.length]? = none) :
    done.Nodup ∧ ∀ a, a ∈ done ↔ Reached g u roots a := by
  have len : known.toList.length ≤ done.length := by simpa using Array.getElem?_eq_none_iff.mp empty
  have eq := h.starts.eq_of_length (Nat.le_antisymm h.starts.length_le len)
  rw [eq]
  refine ⟨h.unique, fun a => ⟨h.sound a, fun reach => ?_⟩⟩
  induction reach with
  | root first member => exact h.initial _ first member
  | step _ link member ih => exact h.children _ (eq.symm ▸ ih) _ link member

theorem Valid.bound (h : Valid g u roots done known) : done.length ≤ u.card := by
  apply h.starts.length_le.trans
  rw [← List.toFinset_card_of_nodup h.unique]
  exact Finset.card_le_card fun a mem => (h.sound a (List.mem_toFinset.mp mem)).inside

theorem scan_exact {fuel : Nat} (valid : Valid (edges ∘ store) u roots done known)
    (enough : u.card < done.length + fuel) :
    let obs := run store (scan edges u known done.length fuel)
    let all := done ++ obs.reads.map Prod.fst
    obs.answer = some obs.reads ∧ all.Nodup ∧
      ∀ a, a ∈ all ↔ Reached (edges ∘ store) u roots a := by
  induction fuel generalizing done known with
  | zero => have := valid.bound; omega
  | succ fuel ih =>
    cases found : known[done.length]? with
    | none =>
      simpa only [scan, found, run, List.map_nil, List.append_nil, true_and] using valid.finished found
    | some a =>
      have step := ih (valid.next found) (by simp only [List.length_append, List.length_singleton]; omega)
      simp only [Function.comp_apply, List.length_append, List.length_singleton, List.append_assoc,
        List.cons_append, List.nil_append] at step
      simp only [scan, found, run, run_map, List.map_cons, step.1, Option.map_some, true_and]
      exact step.2

theorem exact (edges : β → List α) (store : α → β) (u : Finset α) (roots : List α) :
    let obs := run store (discover edges u roots)
    obs.answer = some obs.reads ∧ (obs.reads.map Prod.fst).Nodup ∧
      ∀ a, a ∈ obs.reads.map Prod.fst ↔ Reached (edges ∘ store) u roots a := by
  simpa only [discover, List.nil_append, List.length_nil] using
    (scan_exact (fuel := u.card + 1) (store := store) (edges := edges)
      (begin_valid _ u roots) (by simp))

theorem inspections (edges : β → List α) (store : α → β) (u : Finset α) (roots : List α) :
    (run store (discover edges u roots)).reads.length =
      (run (edges ∘ store) (visit u roots)).reads.length := by
  obtain ⟨_, unique, members⟩ := exact edges store u roots
  rw [questions, ← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup unique]
  congr 1
  ext a
  simp only [List.mem_toFinset, members, reached_iff]

end Mettapedia.Machines.DependencyWalk.Queue
