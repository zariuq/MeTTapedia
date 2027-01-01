module

public import Mettapedia.Machines.TIsa.EquationCompiler.Turn

/-!
# The public frame is outside all speculative writes

The footprint includes both sides of every branch and every assignment,
even the ones in blocks that later decline. It covers the intermediate
writes, before there is an answer or even a successful turn.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X L V : Type}

def Block.writes : Block L V → List L
  | .set i _ => [i]
  | .seq a b | .branch _ _ a b => a.writes ++ b.writes
  | .skip | .decline => []

def Turn.writes : Turn L V → List L
  | .seq block b => block.writes ++ b.writes
  | .back block => block.writes
  | .choose _ _ a b => a.writes ++ b.writes
  | .answer _ | .elsewhere => []

theorem Plan.confined (p : Plan X V) (ρ : Layout X L) {y : L} (safe : ρ.Outside y) :
    y ∉ (p.emit ρ).writes := by
  induction p generalizing ρ with
  | done => simp [emit, Block.writes]
  | early m p ih =>
    simp only [emit, Block.writes, List.mem_append, List.mem_singleton, not_or]
    exact ⟨(safe.1 _).symm,ih _ safe⟩
  | wait m p ih =>
    simp only [emit, Block.writes, List.mem_append, List.mem_singleton, not_or]
    exact ⟨(safe.2 _).symm,ih _ safe.reserve,(safe.1 _).symm⟩

theorem Value.confined (v : Value V X) (ρ : Layout X L) {d y : L}
    (away : ∀ i, ρ.spare i ≠ y) (other : d ≠ y) : y ∉ (v.put ρ d).writes := by
  induction v generalizing d with
  | answer => simpa only [put,Block.writes,List.mem_singleton] using other.symm
  | other => simp [put,Block.writes]
  | choose _ _ _ _ ha hb =>
    rw [put,Block.writes,List.mem_append,not_or]
    exact ⟨ha _ away other,hb _ away other⟩
  | bind a b ha hb =>
    rw [put,Block.writes,List.mem_append,not_or]
    exact ⟨ha ρ.reserve (fun i => away (i+1)) (away 0),
      hb ρ.push (fun i => away (i+1)) other⟩

theorem Body.confined [instX : DecidableEq X] (b : Body V X) (ρ : Layout X L)
    {y : L} (safe : ρ.Outside y) : y ∉ (b.compile ρ).writes := by
  revert ρ
  revert instX
  induction b <;> intro dec ρ safe
  case answer => simp [compile,Turn.writes]
  case other => simp [compile,Turn.writes]
  case again ms => exact Plan.confined _ ρ safe
  case choose e truth a b ha hb =>
    rw [compile,Turn.writes,List.mem_append,not_or]
    exact ⟨ha _ safe,hb _ safe⟩
  case bind a b ih =>
    rw [compile,Turn.writes,List.mem_append,not_or]
    exact ⟨a.confined ρ.reserve (fun i => safe.2 (i+1)) (safe.2 0),ih _ safe.push⟩

/-- This covers the reserved control words as well as parameters. -/
theorem Body.prefix {n : Nat} (b : Body V (Fin n)) (r : Room) (i : Nat)
    (hi : i < r.behind) : Place.frame i ∉ (b.compile (r.opened n)).writes :=
  b.confined _ (Room.protected_word hi _)

/-- Even a prefix that ends in the middle of a sequence leaves the
word alone. The values written may be arbitrary. -/
theorem unchanged_prefix [DecidableEq L] (initial : L → V) (changes : List (L × V))
    {allowed : List L} {y : L} (seen : ∀ p ∈ changes, p.1 ∈ allowed) (safe : y ∉ allowed) :
    changes.foldl (fun s p => Function.update s p.1 p.2) initial y = initial y := by
  induction changes generalizing initial with
  | nil => rfl
  | cons p ps ih =>
    have ne : y ≠ p.1 := fun same => safe (same.symm ▸ seen p List.mem_cons_self)
    rw [List.foldl_cons,ih _ (fun j h => seen j (List.mem_cons_of_mem _ h)),
      Function.update_of_ne ne]

end Mettapedia.Machines.TIsa.EquationCompiler
