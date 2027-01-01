module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.IndexedReads

/-!
# Negative controls for reusing a matching index

A one-field pattern asks for its register to be bound to the natural
number on an occurrence. Two identities can carry exactly the same
label. A change to the matcher can affect only previously absent rows.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources.Indexed.Controls

def field : Matcher Bool ℕ Bool := fun p s n =>
  match s p with
  | none => [Function.update s p (some n)]
  | some seen => if seen = n then [s] else []

def label (i : ℕ) := if i < 2 then 7 else 3

def key (s : Subst Bool ℕ) := (s true).getD 0

def positions (m : Matcher Bool ℕ Bool) (xs : List ℕ) :=
  (index m label true key xs).map (fun r => (r.1,key r.2))

open Mettapedia.Machines.Step.StableRuns

private theorem ordered_cons {A : Type*} (order : A → ℕ) (x : A) (xs : List A) :
    sort order (x :: xs) = List.merge [x] (sort order xs) (before order) := by
  simpa [sort,combine] using sort_append order [x] xs

private theorem ordered_nil {A : Type*} (order : A → ℕ) :
    sort order [] = [] := by simp [sort]

/-- The order on equal keys is exactly the supplied enumeration. -/
theorem tied :
    positions field [1,0,2] = [(2,3),(1,7),(0,7)] ∧
    positions field [0,1,2] = [(2,3),(0,7),(1,7)] := by
  simp [positions,index,scan,field,ordered_cons,ordered_nil,before,key,label]

/-- Deleting all entries with that label would also lose position 0. -/
theorem retract_one :
    positions field ([1,0,2].filter (· != 1)) = [(2,3),(0,7)] ∧
    positions field ([1,0,2].filter (fun i => label i != label 1)) = [(2,3)] := by
  simp [positions,index,scan,field,ordered_cons,ordered_nil,before,key,label]

theorem repeated_identifier :
    (positions field [1,0,0]).length = 3 ∧
    (positions field [1,0,0].dedup).length = 2 := by
  simp [positions,index,scan,field,ordered_cons,ordered_nil,before,key,label]

/-- The old *whole* stream cannot in general be used as a prefix after
an append, even though its order at each old key survives. -/
theorem earlier_key :
    (positions field [0,1]).head? = some (0,7) ∧
    (positions field [0,1,2]).head? = some (2,3) := by
  simp [positions,index,scan,field,ordered_cons,ordered_nil,before,key,label]

def selectSeven : Matcher Bool ℕ Bool :=
  fun p s n => if n = 7 then field p s n else []

theorem missed_absence :
    (∀ i ∈ [0,1,2], selectSeven true unbound (label i) ≠ [] →
      selectSeven true unbound (label i) = field true unbound (label i)) ∧
    positions selectSeven [0,1,2] ≠ positions field [0,1,2] := by
  constructor
  · intro i _ h
    unfold selectSeven at *
    split
    · rfl
    · rename_i no
      simp [no] at h
  · simp [positions,index,scan,selectSeven,field,ordered_cons,ordered_nil,before,key,label]

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources.Indexed.Controls
