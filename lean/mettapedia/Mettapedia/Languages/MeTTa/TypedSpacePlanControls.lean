module

public import Mettapedia.Languages.MeTTa.TypedSpacePlanLive
public import Mettapedia.Languages.MeTTa.TypedSpacePlanSwitch
public import Mettapedia.Languages.MeTTa.TypedSpacePlanWhere

/-!
# Controls for typed writes and reads

Examples separate local retyping from permission to write, type closure
from preservation of a key, and a weighted result from the list of raw
occurrences. The live catalogue counterexample is in
`TypedSpacePlan.Live.Replacement`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.TypedSpacePlan

open SpaceKindEngine SpaceKindRefinement SpaceKindTheories SpacePlanBasis

universe u v w i j
variable {α : Type u} {T U : α → Prop} {xs ys : List α} {x : α}
  {P R : Plan α} {cmd : Command α} {E : Engine.{u,v} α}

namespace Controls

def small (n : Nat) := n < 6
def even (n : Nat) := n % 2 = 0

instance : DecidablePred small := fun n => inferInstanceAs (Decidable (n < 6))
instance : DecidablePred even := fun n => inferInstanceAs (Decidable (n % 2 = 0))

theorem narrower_now :
    Valid small [2,4,4] ∧ retype? even [2,4,4] = some [2,4,4] ∧
    retype? even [2,3,4] = none ∧
    ¬ (∀ xs, Valid small xs → Valid even xs) ∧
    ¬ (∀ cmd, Allowed small cmd → Allowed even cmd) := by
  have mismatch : ¬ (∀ x, small x → even x) := fun h => (by decide : ¬ even 3) (h 3 (by decide))
  rw [weakening_iff, allow_writes_iff]
  exact ⟨by simp [Valid, small], rfl, rfl, mismatch, mismatch⟩

/-- An ignored out-of-type insertion and an unrestricted erase against
a real engine. -/
theorem interleaved :
    let E := listEngine Nat
    let P := checked small bagPlan
    let edits : List (Command Nat) := [.add 2, .add 8, .add 2, .remove 2, .remove 99]
    (P.over E).behaviour edits = [2] := rfl

/-- A plan can be safe at commit while its intermediate physical writes
require private storage. -/
def temporary : Plan Nat where
  read := id
  read_perm _ := rfl
  add _ _ := [.append 99, .erase 99]
  remove _ x := [.erase x]

theorem public_private :
    Closed small temporary ∧ ¬ SafeWrites small temporary := by
  constructor
  · intro rows valid cmd _
    cases cmd with
    | add x =>
      have absent : 99 ∉ rows := fun mem => (by decide : ¬ small 99) (valid _ mem)
      change Valid small ((rows ++ [99]).erase 99)
      rw [List.erase_append_right _ absent]
      simpa using valid
    | remove x => exact fun a mem => valid a (List.erase_subset mem)
  · intro safe
    have invalid := safe [] (by simp [Valid]) (.add 1) (.add (by decide)) 99 List.mem_cons_self
    exact (by decide : ¬ small 99) invalid

abbrev Row := Bool × Nat

def key : Row → Bool := Prod.fst

def bounded (r : Row) : Prop := r.2 < 3

instance : DecidablePred bounded := fun r => inferInstanceAs (Decidable (r.2 < 3))

def addValues : Resolution key :=
  ⟨fun old x => (x.1, old.2 + x.2), fun _ _ _ => rfl⟩

theorem bad_collision :
    Valid bounded [(true,1)] ∧ bounded (true,2) ∧
      edit (mapPlan key addValues) [(true,1)] (.add (true,2)) = [(true,3)] ∧
      ¬ Closed bounded (mapPlan key addValues) ∧
      ¬ Closed bounded (unorderedMapPlan key addValues) := by
  have bad : ¬ CollisionClosed bounded addValues := by
    intro closed
    have out := closed (true,1) (true,2) (by decide) (by decide) rfl
    exact (by decide : ¬ bounded (true,3)) out
  rw [ordered_map_iff, unordered_map_iff]
  exact ⟨(valid_single ..).mpr (by decide), by decide, rfl, bad, bad⟩

/-- The same resolver preserves parity. -/
theorem good_collision : CollisionClosed (fun r => even r.2) addValues := by
  intro old x first second _
  change even (old.2 + x.2)
  unfold even at *
  omega

def keepLarge : Resolution key where
  resolve old x := if bounded old then x else old
  key_resolve old x same := by split <;> first | exact same | rfl

theorem restricted_switch :
    StepLaw (checked bounded (mapPlan key (.replace key)))
      (checked bounded (unorderedMapPlan key keepLarge)) bag
      (domain bounded id (uniqueKeys key)) bag ∧
    ¬ StepLaw (mapPlan key (.replace key)) (unorderedMapPlan key keepLarge)
      bag (uniqueKeys key) bag := by
  constructor
  · apply map_switch_typed_iff.mpr
    exact ⟨replace_closed bounded key, fun old x held _ _ => by simp [keepLarge, held, Resolution.replace]⟩
  · intro all
    have impossible := map_switch_iff.mp all (true,3) (true,1) rfl
    exact (by decide : (true,1) ≠ ((true,3) : Row)) impossible

open Mettapedia.Machines.Cursor.Polling

def hit (n : Nat) := decide (n % 2 = 0)
def low (n : Nat) := decide (n < 5)

theorem covered : Covers small hit low := by
  intro n hn yes
  simp [small, hit, low] at *
  omega

theorem typed_only :
    (∀ rows, Valid small rows → (rows.filter low).filter hit = rows.filter hit) ∧
    ¬ (∀ rows : List Nat, (rows.filter low).filter hit = rows.filter hit) := by
  constructor
  · exact (select_iff ..).mpr covered
  · intro all
    cases (Snapshot.select_iff hit low).mp all 6 rfl

theorem duplicate_rows :
    Reads (Snapshot.scan hit) .all ([5,4,4,1,2,5].filter low) 5 [4,4,2] .exhausted [] ∧
    Reads (Snapshot.scan hit) .first ([5,4,4,1,2,5].filter low) 1 [4] .cut [4,1,2] := by
  have typed : Valid small [5,4,4,1,2,5] := by simp [small, Valid]
  exact ⟨((poll_iff ..).mpr covered _ typed).1, .first rfl⟩

open GradedWhere (gmatch plain)
open WeightedAnswerAlgebra (Ans)

def grade (x : Nat) : Nat := if x = 0 then 0 else 2
def nonzero (x : Nat) : Bool := x != 0

theorem weight_only :
    (∀ rows, Valid small rows →
      gmatch (plain (bag (rows.filter nonzero))) Ans.pure grade Ans.pure =
      gmatch (plain (bag rows)) Ans.pure grade Ans.pure) ∧
    ¬ Covers small (fun _ => true) nonzero := by
  constructor
  · apply (weight_iff small nonzero grade id).mpr
    intro x _ contributes
    by_cases zero : x = 0 <;> simp [grade, nonzero, zero] at *
  · intro retains
    cases retains 0 (by decide) rfl

open OSLFCore (Atom)
open SpaceTheory

def anyDefinition (a : Atom) := (Atoms.classify a).kind = .definition

theorem wildcard :
    ¬ Covers anyDefinition
      (Mettapedia.GSLT.Contracts.LiveTheoryProjections.selects Live.classifier .rewrite "answer")
      (fun a => decide ((Atoms.classify a).head = some "answer")) := by
  rw [Live.rigid_index_iff]
  intro all
  exact all (.expression [.symbol "=", .var "head", .symbol "out"]) rfl rfl rfl

end Controls

end Mettapedia.Languages.MeTTa.TypedSpacePlan
