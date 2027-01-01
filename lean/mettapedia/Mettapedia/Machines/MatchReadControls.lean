module

public import Mettapedia.Machines.MatchImage
public import Mettapedia.Machines.MatchAdversary
public import Mettapedia.Machines.MatchReadPrefix

/-!
# Separating examples for the interpretation of a compiled match

An index can be decisive without being in source order. The first
binding and first successful activation only agree under the extra
condition in PreparedProjection. A projection also matters when
replaying over a changed space.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery.Examples

def keepPositive (n : ℕ) := if n = 0 then [] else [n]

def two (x : ℕ) : Fit ℕ := if x = 0 then .miss else .hit x

theorem reordered :
    ask .first two two [2,0,1] [0,1,2] = some (some 1) ∧
    ask .any two two [2,0,1] [0,1,2] = some (some 2) ∧
    ask .one two two [2,0,1] [0,1,2] = none ∧
    ask .one two two [0,2,0] [0,0,2] = some (some 2) := by decide

theorem duplicates :
    scan two false [7,7] = some .several ∧
    ask .one two two [7,7] [7,7] = none ∧
    ask .one two two [0] [0] = some none ∧
    ask .one (fun _ => .defer) two [0] [0] = none := by decide

theorem incomplete :
    presence [.defer, .hit 9] = some true ∧
    earliest [.defer, .hit 9] = none ∧
    multiplicity [.defer, .hit 9] = none ∧
    multiplicity [.hit 9, .defer, .hit 9] = some .several ∧
    earliest [.hit 9, .defer] = some (.one 9) := by decide

theorem erasure :
    resume .first keepPositive (some 0) ≠ observe .first keepPositive [0,9] ∧
    resume .any keepPositive (some 0) = observe .any keepPositive [0,9] ∧
    resume .any keepPositive (some 0) ≠ observe .any keepPositive [0,0] ∧
    resume .first keepPositive (some 0) = observe .first keepPositive [0,0] := by decide

/-- If every possible payload is equal, two different rows can supply
the same first answer. An undecided earlier bucket need not matter. -/
theorem one_payload :
    earliest [.defer, .hit ()] = none ∧
    Forced [.defer, .hit ()] (summarize true) (.one ()) := by
  refine ⟨rfl, ?_⟩
  intro xs h
  have n : 1 ≤ xs.length := h.length
  cases xs with
  | nil => contradiction
  | cons x _ => cases x; rfl

/-- Re-ordering retains presence, while the first result changes.
Changing one occurrence into two can preserve the first and change
the answer list. -/
def listing (q : Demand) (rows : List ℕ) : Request ℕ ℕ ℕ where
  rows := rows
  want := q
  matcher := fun x _ => [x]
  seed := 0
  body := fun x => [x]

theorem edits :
    (listing .any [7,8]).meaning = (listing .any [8,7]).meaning ∧
    (listing .first [7,8]).meaning ≠ (listing .first [8,7]).meaning ∧
    (listing .first [7]).meaning = (listing .first [7,7]).meaning ∧
    (listing .one [7]).meaning ≠ (listing .one [7,7]).meaning := by
  simp only [Request.meaning_eq]
  decide

theorem read_cost :
    let s := uniqueAt 3 [4,4]
    Attainable s [1,2,3,4] someHit [3] ∧
    Attainable s [1,2,3,4] (summarize false) [3] ∧
    ¬ Attainable s [1,2,3,4] (summarize true) [3] ∧
    Attainable s [1,2,3,4] (summarize true) [1,2,3] := by
  intro s
  have fresh : ([1,2,3,4] : List ℕ).Nodup := by decide
  rw [existence_iff fresh, cardinality_iff fresh, order_iff fresh, order_iff fresh]
  unfold s
  decide

end Mettapedia.Machines.PreparedQuery.Examples
