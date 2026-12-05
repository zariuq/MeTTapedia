module
public import Mettapedia.Logic.TierZero.ChronologicalClosure

/-! A declaration can license a type in a theorem without occurring as a
logical premise. A single backwards traversal computes both closures. -/
@[expose] public section
namespace Mettapedia.Logic.TierZero.DeclarationSlice
open ChronologicalClosure

structure Row where
  premises : List Nat
  dependencies : List Nat

def Row.all (row : Row) := row.premises ++ row.dependencies

/-- The first set retains the submitted declaration context and proof. The
second traces the primitive logical premises of the selected root. -/
def mark (retain support : Finset Nat) (pc : Nat) : List Row → Finset Nat × Finset Nat
  | [] => (retain, support)
  | row :: rest =>
    let (keep, used) := mark retain support (pc + 1) rest
    if pc ∈ keep then
      (keep ∪ row.all.toFinset,
       if pc ∈ used then used ∪ row.premises.toFinset else used)
    else (keep, used)

theorem mark_spec (retain support : Finset Nat) (incl : support ⊆ retain)
    (pc : Nat) (rows : List Row) :
    let m := mark retain support pc rows
    m.1 = live Row.all retain pc rows ∧
      m.2 = live Row.premises support pc rows ∧ m.2 ⊆ m.1 := by
  induction rows generalizing pc with
  | nil => exact ⟨rfl, rfl, incl⟩
  | cons row rest ih =>
    obtain ⟨lhs, rhs, sub⟩ := ih (pc + 1)
    generalize h : mark retain support (pc + 1) rest = m at lhs rhs sub ⊢
    obtain ⟨keep, used⟩ := m
    dsimp only at lhs rhs sub
    simp only [mark, h, live, ← lhs, ← rhs]
    by_cases k : pc ∈ keep
    · by_cases s : pc ∈ used
      · simp only [k, s, ↓reduceIte, true_and]
        apply Finset.union_subset_union sub
        intro i mem
        exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp mem))
      · simpa [k, s] using (sub.trans (Finset.subset_union_left (s₂ := row.all.toFinset)))
    · have ns : pc ∉ used := fun u => k (sub u)
      simpa [k, ns] using sub

/-- Each result is smallest for the observation it answers. Incidental
signature dependencies do not inflate the reported logical support. -/
theorem least (retain support : Finset Nat) (incl : support ⊆ retain) (pc : Nat)
    (rows : List Row) (timely : Earlier Row.all pc rows) :
    let m := mark retain support pc rows
    (retain ⊆ m.1 ∧ Closed Row.all m.1 pc rows ∧
      ∀ s, retain ⊆ s → Closed Row.all s pc rows → m.1 ⊆ s) ∧
    (support ⊆ m.2 ∧ Closed Row.premises m.2 pc rows ∧
      ∀ s, support ⊆ s → Closed Row.premises s pc rows → m.2 ⊆ s) := by
  have earlier : Earlier Row.premises pc rows := by
    induction rows generalizing pc with
    | nil => trivial
    | cons row rest ih =>
      exact ⟨fun i h => timely.1 i (List.mem_append_left _ h), ih _ timely.2⟩
  obtain ⟨a, b, _⟩ := mark_spec retain support incl pc rows
  dsimp only
  rw [a, b]
  exact ⟨least_closed _ _ _ _ timely, least_closed _ _ _ _ earlier⟩

def timely (pc : Nat) : List Row → Bool
  | [] => true
  | row :: rest => row.all.all (· < pc) && timely (pc + 1) rest

theorem timely_iff (pc : Nat) (rows : List Row) :
    timely pc rows = true ↔ Earlier Row.all pc rows := by
  induction rows generalizing pc with
  | nil => simp [timely, Earlier]
  | cons row rest ih => simp [timely, Earlier, ih, List.all_eq_true]

def check (rows : List Row) (retain support kept used : Finset Nat) : Bool :=
  timely 0 rows && decide (support ⊆ retain) && decide (mark retain support 0 rows = (kept, used))

/-- The two bitmaps returned by an accepted external trace are precisely the
least closed supersets under the respective edge relations. -/
theorem checked_least (rows : List Row) (retain support kept used : Finset Nat)
    (ok : check rows retain support kept used = true) :
    (retain ⊆ kept ∧ Closed Row.all kept 0 rows ∧
      ∀ s, retain ⊆ s → Closed Row.all s 0 rows → kept ⊆ s) ∧
    (support ⊆ used ∧ Closed Row.premises used 0 rows ∧
      ∀ s, support ⊆ s → Closed Row.premises s 0 rows → used ⊆ s) := by
  obtain ⟨⟨ordered, incl⟩, same⟩ := (show
    (Earlier Row.all 0 rows ∧ support ⊆ retain) ∧ mark retain support 0 rows = (kept, used) by
      simpa [check, timely_iff] using ok)
  have result := least retain support incl 0 rows ordered
  simpa [same] using result

-- A type definition uses an axiom as its existence witness. Reflexivity at
-- that type has no logical parents. The unused grant has a distinct origin.
private def witnessExample : List Row := [⟨[], []⟩, ⟨[], []⟩, ⟨[0], []⟩, ⟨[], [2]⟩]

example : mark {3} {3} 0 witnessExample = ({0, 2, 3}, {3}) := by decide
example : (mark {2} {2} 0 witnessExample).2 = {0, 2} := by decide

#print axioms mark_spec
#print axioms least
#print axioms checked_least
end Mettapedia.Logic.TierZero.DeclarationSlice
