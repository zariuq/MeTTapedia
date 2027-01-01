module

public import Mettapedia.Machines.TIsa.Places.Deferred

/-!
# Settling live values at a join

Each arriving edge can carry a different set of pending reads.
The shared destination asks for registers, except for constants
established at every arrival. A pending value which reads another
value's destination must be saved first. Such an order allows one
copy per pending word, without a second bank of scratch registers.

Here a copy writes just its destination. A sequence which also writes
flags must protect those bits before using this schedule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


namespace Settlement

variable {P F : Type}

/-- Facts entering the common continuation. -/
def joint (p : Reg ↪ P) (known : Reg → Option Word) (live : Finset Reg) : Edge P F :=
  ⟨fun i => match known i with
    | some k => literal k
    | none => register (p i), live⟩

/-- Smaller rank means earlier materialization. A self-read is safe
because the source of a copy is read before the destination is written. -/
structure Ordered (a : Edge P F) (p : Reg ↪ P) (known : Reg → Option Word)
    (todo : Finset Reg) (rank : Reg → ℕ) : Prop where
  needed : todo ⊆ a.live
  home : ∀ i ∈ todo, known i = none
  already : ∀ i ∈ a.live, i ∉ todo → a.layout i = (joint p known a.live).layout i
  earlier : ∀ i ∈ todo, ∀ j ∈ todo, i ≠ j →
    ∀ m, Key.reg (p j) ∈ (a.layout i).uses m → rank i < rank j

variable {a : Edge P F} {p : Reg ↪ P} {known : Reg → Option Word}
    {todo : Finset Reg} {rank : Reg → ℕ} {i : Reg}

theorem Ordered.protect (h : Ordered a p known todo rank) (hi : i ∈ todo)
    (first : ∀ j ∈ todo, rank i ≤ rank j) (m : Machine P F) :
    Protected a.layout m (a.live.erase i) {.reg (p i)} := by
  intro j hj
  obtain ⟨ne,live⟩ := Finset.mem_erase.mp hj
  rw [Finset.disjoint_singleton_right]
  by_cases pending : j ∈ todo
  · exact fun depends => (first j pending).not_gt (h.earlier j pending i hi ne m depends)
  rw [h.already j live pending]
  cases eq : known j <;> simp [joint, eq, register, literal, View.map, View.reg, View.pure,
    p.injective.ne ne.symm]

theorem Ordered.drop (h : Ordered a p known todo rank) (hi : i ∈ todo) :
    Ordered (a.replace i (register (p i))) p known (todo.erase i) rank := by
  refine ⟨fun _ hj => h.needed (Finset.mem_of_mem_erase hj),
    fun _ hj => h.home _ (Finset.mem_of_mem_erase hj), ?_, ?_⟩
  · intro j live done
    by_cases ne : j = i
    · subst j
      simp [Edge.replace, joint, h.home i hi]
    · have old : j ∉ todo := fun hj => done (Finset.mem_erase.mpr ⟨ne,hj⟩)
      simpa only [Edge.replace, Function.update_of_ne ne] using h.already j live old
  · intro j hj k hk ne
    obtain ⟨away, earlier⟩ := Finset.mem_erase.mp hj
    simpa only [Edge.replace, Function.update_of_ne away] using
      h.earlier j earlier k (Finset.mem_of_mem_erase hk) ne

variable [DecidableEq P]

def copy (a : Edge P F) (p : Reg ↪ P) (i : Reg) : Move P F := fun m => do
  let value ← (a.layout i).get m.cpu
  some {m with cpu := m.cpu.put (p i) value}

theorem Ordered.copy (h : Ordered a p known todo rank) (hi : i ∈ todo)
    (first : ∀ j ∈ todo, rank i ≤ rank j) :
    Aligns a (a.replace i (register (p i))) (Settlement.copy a p i) := by
  intro s m ready
  let n := m.cpu.put (p i) (s.registers i)
  have old := (ready.words.restrict (Finset.erase_subset i a.live)).after
    (put_writes m.cpu (p i) (s.registers i)) (h.protect hi first m.cpu)
  refine ⟨{m with cpu := n}, ?_, ?_, ready.regions, ready.frame, ready.memory,
    ready.budget, ready.spent⟩
  · simp [Settlement.copy, ready.words i (h.needed hi), n]
  · intro j live
    by_cases same : j = i
    · subst j
      simp [Edge.replace, register, View.map, View.reg, n, Machine.put]
    · simpa only [Edge.replace, Function.update_of_ne same] using
        old j (Finset.mem_erase.mpr ⟨same,live⟩)

def sequence (p : Reg ↪ P) (a : Edge P F) : List Reg → Move P F
  | [] => some
  | i :: rest => fun m =>
    (copy a p i m).bind (sequence p (a.replace i (register (p i))) rest)

theorem Ordered.schedule (h : Ordered a p known todo rank) :
    ∃ moves, moves.Nodup ∧ moves.toFinset = todo ∧ moves.length = todo.card ∧
      Aligns a (joint p known a.live) (sequence p a moves) := by
  induction todo using Finset.strongInductionOn generalizing a with
  | _ todo ih =>
    rcases todo.eq_empty_or_nonempty with empty | nonempty
    · subst todo
      refine ⟨[], by simp, by simp, by simp, Aligns.weaken ⟨fun _ hj => hj, ?_⟩⟩
      intro j hj m
      exact congrArg (fun v => v.get m) (h.already j hj (Finset.notMem_empty _)).symm
    obtain ⟨j,hj,minimum⟩ := todo.exists_min_image rank nonempty
    obtain ⟨xs,distinct,members,len,rest⟩ :=
      ih (todo.erase j) (Finset.erase_ssubset hj) (h.drop hj)
    have fresh : j ∉ xs := by simp [← List.mem_toFinset, members]
    refine ⟨j::xs, List.nodup_cons.mpr ⟨fresh,distinct⟩, ?_, ?_, (h.copy hj minimum).trans rest⟩
    · simp [members, Finset.insert_erase hj]
    · rw [List.length_cons, len, Finset.card_erase_add_one hj]

/-- Each predecessor computes its own schedule. Nothing requires the
two sets of pending reads or their orders to agree. -/
theorem join {E : Type} {ops : E → Block} {b c d r : Edge P F}
    {x y : Extended.Form E} {u v : RegionCode P F} {test : Reg}
    {todo' : Finset Reg} {rank' : Reg → ℕ}
    (read : test ∈ a.live) (ret : Supplies a r)
    (left : Emits ops r x a b d u) (right : Emits ops r y a c d v)
    (xs : Ordered b p known todo rank) (ys : Ordered c p known todo' rank')
    (live : c.live = b.live) :
    ∃ t, Emits ops r (.branch test x y) a (joint p known b.live) d t := by
  obtain ⟨_, _, _, _, l⟩ := xs.schedule
  obtain ⟨_, _, _, _, g⟩ := ys.schedule
  rw [live] at g
  exact ⟨_, .branch read ret (left.after l) (right.after g)⟩

end Settlement

end Mettapedia.Machines.TIsa.Places
