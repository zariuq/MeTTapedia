module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Merge
public import Mettapedia.GSLT.Memo.Recursion

/-!
# An arbitrary history of insertions and erasures

A posting update asks for a compiled body once for each insertion.
An erase identifies the occurrence and the bucket of the old row.
It never requests compilation. We count requests to this service,
not the time to find the requested posting or to remove a cell in it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

open Mettapedia.GSLT.Memo

inductive Edit (R : Type*) where
  | put (e : Row R)
  | erase (e : Row R)

variable {R P K : Type*}

def Edit.apply : Edit R → Book R → Book R
  | .put e, rows => e :: rows
  | .erase e, rows => dropAt e.1 rows

def Edit.Admitted (rows : Book R) : Edit R → Prop
  | .put e => Before e.1 rows
  | .erase e => e ∈ rows

inductive History : Book R → List (Edit R) → Prop
  | nil {rows} : History rows []
  | cons {rows change edits} (ok : change.Admitted rows)
      (later : History (change.apply rows) edits) : History rows (change::edits)

def applyAll (rows : Book R) (edits : List (Edit R)) :=
  edits.foldl (fun old change => change.apply old) rows

def requests : List (Edit R) → Book R
  | [] => []
  | .put row :: rest => row :: requests rest
  | .erase _ :: rest => requests rest

theorem Edit.ordered {rows : Book R} {edit : Edit R}
    (ordered : Ordered rows) (valid : edit.Admitted rows) : Ordered (edit.apply rows) := by
  cases edit with
  | put e => exact ordered.add valid
  | erase e => exact ordered.dropAt e.1

theorem History.final_order {rows : Book R} {edits : List (Edit R)}
    (path : History rows edits) (ordered : Ordered rows) : Ordered (applyAll rows edits) := by
  induction path with
  | nil => exact ordered
  | cons ok _ ih => exact ih (Edit.ordered ordered ok)

variable [DecidableEq K] (key : R → Option K)

/-- Compilation is an external query, so the trace counts actual
requests even if their results happen to be equal. -/
def update : List (Edit R) → Index K P → Calls (Row R) P (Index K P)
  | [], db => .pure db
  | .put e :: later, db => .call e fun code =>
      update later (insert key (fun _ => code) e db)
  | .erase e :: later, db => update later (retire e.1 (key e.2) db)

theorem requested (edits : List (Edit R)) (db : Index K P) (service : Row R → P) :
    (update key edits db).trace service = requests edits := by
  induction edits generalizing db with
  | nil => rfl
  | cons edit _ ih =>
    cases edit <;> simp only [update,Calls.trace,requests,ih]

theorem updated {rows : Book R} {edits : List (Edit R)} (build : R → P)
    (ordered : Ordered rows) (path : History rows edits) :
    (update key edits (index key build rows)).run (fun e => build e.2) =
      index key build (applyAll rows edits) := by
  induction path with
  | nil => rfl
  | @cons rows edit edits ok later ih =>
    specialize ih (Edit.ordered ordered ok)
    cases edit with
    | put e =>
      rw [update,Calls.run]
      change (update key edits (insert key build e (index key build rows))).run _ = _
      rw [inserted]
      exact ih
    | erase e =>
      rw [update,retired key build (ordered.owns key ok)]
      exact ih

theorem selected {rows : Book R} {edits : List (Edit R)} (build : R → P)
    (ordered : Ordered rows) (path : History rows edits)
    {X : Type*} (k : K) (ask : P → List X) (source : R → List X)
    (localCode : ∀ r, ask (build r) = source r)
    (cover : ∀ r, source r ≠ [] → allowed key k r) :
    let db := (update key edits (index key build rows)).run (fun e => build e.2)
    (candidates db k).flatMap (fun e => ask e.2) =
      (applyAll rows edits).reverse.flatMap (fun e => source e.2) := by
  dsimp only
  rw [updated key build ordered path]
  exact answers key build _ (path.final_order ordered) k ask source localCode cover

end Mettapedia.GSLT.Compilation.BottomUp.Growing
